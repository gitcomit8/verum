use std::collections::HashMap;
use std::fmt;

use crate::ast::{
	AssignStmt, BinaryOp, Block, ContractKind, Expr, ExprKind, FnDecl, Item, Literal, Program,
	Stmt, TypeExpr, TypeKind, UnaryOp, VarDecl, WhileStmt,
};
use crate::span::Span;

/// Static Verum type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ty {
	I64,
	Usize,
	Bool,
	Void,
	Arena,
	Ptr(Box<Ty>),
	Slice(Box<Ty>),
}

impl Ty {
	/// Converts an AST `TypeExpr` into a `Ty`.
	pub fn from_type_expr(te: &TypeExpr) -> Self {
		match &te.kind {
			TypeKind::I64 => Self::I64,
			TypeKind::Usize => Self::Usize,
			TypeKind::Bool => Self::Bool,
			TypeKind::Void => Self::Void,
			TypeKind::Arena => Self::Arena,
			TypeKind::Ptr(inner) => Self::Ptr(Box::new(Self::from_type_expr(inner))),
			TypeKind::Slice(inner) => Self::Slice(Box::new(Self::from_type_expr(inner))),
		}
	}

	fn is_int(&self) -> bool {
		matches!(self, Self::I64 | Self::Usize)
	}

	fn is_reference(&self) -> bool {
		matches!(self, Self::Ptr(_) | Self::Slice(_))
	}
}

impl fmt::Display for Ty {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		match self {
			Self::I64 => write!(f, "i64"),
			Self::Usize => write!(f, "usize"),
			Self::Bool => write!(f, "bool"),
			Self::Void => write!(f, "void"),
			Self::Arena => write!(f, "Arena"),
			Self::Ptr(inner) => write!(f, "*{inner}"),
			Self::Slice(inner) => write!(f, "[]{inner}"),
		}
	}
}

/// Lexical arena region for escape analysis.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Region {
	/// Caller-supplied `*Arena` / `Arena` parameter (outlives the function).
	Caller,
	/// Local `Arena` declared at lexical scope `depth`.
	Local { depth: usize, id: usize },
}

#[derive(Debug, Clone)]
struct VarInfo {
	ty: Ty,
	region: Option<Region>,
	depth: usize,
}

#[derive(Debug, Clone)]
struct FnSig {
	params: Vec<Ty>,
	ret: Ty,
}

#[derive(Debug, Clone, Copy)]
struct TypedVal {
	region: Option<Region>,
}

/// Error emitted during type and region checking.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeError {
	pub message: String,
	pub span: Span,
}

impl TypeError {
	pub fn new(message: impl Into<String>, span: Span) -> Self {
		Self {
			message: message.into(),
			span,
		}
	}
}

impl fmt::Display for TypeError {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		write!(f, "type error at {}: {}", self.span, self.message)
	}
}

impl std::error::Error for TypeError {}

/// Type-checks and region-checks an expanded `Program` AST.
pub fn check_program(program: &Program) -> Result<(), TypeError> {
	let mut fn_sigs = HashMap::new();
	let mut fns = Vec::new();

	for item in &program.items {
		match item {
			Item::Fn(f) => {
				if fn_sigs.contains_key(&f.name.name) {
					return Err(TypeError::new(
						format!("duplicate function definition `{}`", f.name.name),
						f.name.span,
					));
				}
				let params = f.params.iter().map(|p| Ty::from_type_expr(&p.ty)).collect();
				let ret = Ty::from_type_expr(&f.ret_type);
				fn_sigs.insert(f.name.name.clone(), FnSig { params, ret });
				fns.push(f);
			}
			Item::Macro(m) => {
				return Err(TypeError::new(
					format!("unexpanded macro declaration `{}`", m.name.name),
					m.span,
				));
			}
		}
	}

	let mut checker = TypeChecker {
		fn_sigs,
		scopes: Vec::new(),
		next_region_id: 0,
	};

	for func in fns {
		checker.check_fn(func)?;
	}

	Ok(())
}

struct TypeChecker {
	fn_sigs: HashMap<String, FnSig>,
	scopes: Vec<HashMap<String, VarInfo>>,
	next_region_id: usize,
}

impl TypeChecker {
	fn push_scope(&mut self) {
		self.scopes.push(HashMap::new());
	}

	fn pop_scope(&mut self) {
		self.scopes.pop();
	}

	fn current_depth(&self) -> usize {
		self.scopes.len().saturating_sub(1)
	}

	fn fresh_local_region(&mut self, depth: usize) -> Region {
		self.next_region_id += 1;
		Region::Local {
			depth,
			id: self.next_region_id,
		}
	}

	fn declare_var(
		&mut self,
		name: &str,
		ty: Ty,
		region: Option<Region>,
		span: Span,
	) -> Result<(), TypeError> {
		let depth = self.current_depth();
		let scope = self.scopes.last_mut().expect("active scope required");
		if scope.contains_key(name) {
			return Err(TypeError::new(
				format!("duplicate declaration of `{name}` in the same scope"),
				span,
			));
		}
		scope.insert(name.to_string(), VarInfo { ty, region, depth });
		Ok(())
	}

	fn lookup_var(&self, name: &str, span: Span) -> Result<&VarInfo, TypeError> {
		for scope in self.scopes.iter().rev() {
			if let Some(info) = scope.get(name) {
				return Ok(info);
			}
		}
		Err(TypeError::new(format!("undefined variable `{name}`"), span))
	}

	fn check_fn(&mut self, func: &FnDecl) -> Result<(), TypeError> {
		self.push_scope();
		let ret_ty = Ty::from_type_expr(&func.ret_type);

		for param in &func.params {
			let ty = Ty::from_type_expr(&param.ty);
			let region = if matches!(ty, Ty::Arena)
				|| matches!(&ty, Ty::Ptr(inner) if matches!(inner.as_ref(), Ty::Arena))
				|| ty.is_reference()
			{
				Some(Region::Caller)
			} else {
				None
			};
			self.declare_var(&param.name.name, ty, region, param.name.span)?;
		}

		// Type-check `requires` contracts before binding `result`.
		for contract in &func.contracts {
			if contract.kind == ContractKind::Requires {
				self.check_expr_expect(&contract.expr, &Ty::Bool)?;
			}
		}

		// Type-check `ensures` contracts in a child scope with `result` bound.
		let has_ensures = func
			.contracts
			.iter()
			.any(|c| c.kind == ContractKind::Ensures);
		if has_ensures {
			self.push_scope();
			let result_region = if ret_ty.is_reference() {
				Some(Region::Caller)
			} else {
				None
			};
			self.declare_var("result", ret_ty.clone(), result_region, func.ret_type.span)?;
			for contract in &func.contracts {
				if contract.kind == ContractKind::Ensures {
					self.check_expr_expect(&contract.expr, &Ty::Bool)?;
				}
			}
			self.pop_scope();
		}

		let (body_ty, body_val) = self.check_block(&func.body, Some(&ret_ty))?;
		if body_ty != ret_ty {
			return Err(TypeError::new(
				format!(
					"function `{}` returns `{body_ty}`, expected `{ret_ty}`",
					func.name.name
				),
				func.body.tail.as_deref().map_or(func.body.span, |e| e.span),
			));
		}

		if ret_ty.is_reference()
			&& let Some(Region::Local { .. }) = body_val.region
		{
			let err_span = func.body.tail.as_deref().map_or(func.body.span, |e| e.span);
			return Err(TypeError::new(
				"cannot return pointer or slice allocated from a local Arena; allocation escapes its lexical scope",
				err_span,
			));
		}

		self.pop_scope();
		Ok(())
	}

	fn check_block(
		&mut self,
		block: &Block,
		expected: Option<&Ty>,
	) -> Result<(Ty, TypedVal), TypeError> {
		self.push_scope();
		for stmt in &block.stmts {
			self.check_stmt(stmt)?;
		}
		let result = match &block.tail {
			Some(tail) => self.check_expr(tail, expected)?,
			None => (Ty::Void, TypedVal { region: None }),
		};
		self.pop_scope();
		Ok(result)
	}

	fn check_stmt(&mut self, stmt: &Stmt) -> Result<(), TypeError> {
		match stmt {
			Stmt::VarDecl(v) => self.check_var_decl(v),
			Stmt::Assign(a) => self.check_assign(a),
			Stmt::While(w) => self.check_while(w),
			Stmt::Expr { expr, .. } => {
				self.check_expr(expr, None)?;
				Ok(())
			}
		}
	}

	fn check_var_decl(&mut self, decl: &VarDecl) -> Result<(), TypeError> {
		let declared_ty = Ty::from_type_expr(&decl.ty);
		if declared_ty == Ty::Void {
			return Err(TypeError::new(
				"cannot declare variable of type `void`",
				decl.ty.span,
			));
		}
		let (init_ty, init_val) = self.check_expr_expect(&decl.init, &declared_ty)?;
		if init_ty != declared_ty {
			return Err(TypeError::new(
				format!(
					"type mismatch in declaration of `{}`: expected `{declared_ty}`, found `{init_ty}`",
					decl.name.name
				),
				decl.init.span,
			));
		}

		let depth = self.current_depth();
		let region = if declared_ty == Ty::Arena {
			Some(self.fresh_local_region(depth))
		} else {
			if let Some(Region::Local {
				depth: src_depth, ..
			}) = init_val.region
				&& src_depth > depth
			{
				return Err(TypeError::new(
					"arena allocation escapes its inner lexical scope",
					decl.init.span,
				));
			}
			init_val.region
		};

		self.declare_var(&decl.name.name, declared_ty, region, decl.name.span)
	}

	fn check_assign(&mut self, assign: &AssignStmt) -> Result<(), TypeError> {
		let (target_ty, target_depth) = self.check_lvalue(&assign.target)?;
		let (val_ty, val_meta) = self.check_expr_expect(&assign.value, &target_ty)?;
		if val_ty != target_ty {
			return Err(TypeError::new(
				format!("type mismatch in assignment: expected `{target_ty}`, found `{val_ty}`"),
				assign.value.span,
			));
		}
		if let (
			Some(t_depth),
			Some(Region::Local {
				depth: src_depth, ..
			}),
		) = (target_depth, val_meta.region)
			&& src_depth > t_depth
		{
			return Err(TypeError::new(
				"assigned arena allocation escapes its lexical scope",
				assign.value.span,
			));
		}
		Ok(())
	}

	fn check_lvalue(&mut self, expr: &Expr) -> Result<(Ty, Option<usize>), TypeError> {
		match &expr.kind {
			ExprKind::Var(name) => {
				let info = self.lookup_var(name, expr.span)?;
				Ok((info.ty.clone(), Some(info.depth)))
			}
			ExprKind::Index { target, index } => {
				let (ty, _) = self.check_expr(expr, None)?;
				let depth = match &target.kind {
					ExprKind::Var(name) => Some(self.lookup_var(name, target.span)?.depth),
					_ => None,
				};
				let _ = index;
				Ok((ty, depth))
			}
			ExprKind::Field { .. } => {
				let (ty, _) = self.check_expr(expr, None)?;
				Ok((ty, None))
			}
			ExprKind::Unary {
				op: UnaryOp::Deref, ..
			} => {
				let (ty, _) = self.check_expr(expr, None)?;
				Ok((ty, None))
			}
			_ => Err(TypeError::new("invalid assignment target", expr.span)),
		}
	}

	fn check_while(&mut self, while_stmt: &WhileStmt) -> Result<(), TypeError> {
		self.check_expr_expect(&while_stmt.cond, &Ty::Bool)?;
		for inv in &while_stmt.invariants {
			self.check_expr_expect(&inv.expr, &Ty::Bool)?;
		}
		let (body_ty, _) = self.check_block(&while_stmt.body, Some(&Ty::Void))?;
		if body_ty != Ty::Void {
			return Err(TypeError::new(
				format!("while loop body must evaluate to `void`, found `{body_ty}`"),
				while_stmt
					.body
					.tail
					.as_deref()
					.map_or(while_stmt.body.span, |e| e.span),
			));
		}
		Ok(())
	}

	fn check_expr_expect(
		&mut self,
		expr: &Expr,
		expected: &Ty,
	) -> Result<(Ty, TypedVal), TypeError> {
		let (ty, val) = self.check_expr(expr, Some(expected))?;
		if &ty != expected {
			return Err(TypeError::new(
				format!("expected `{expected}`, found `{ty}`"),
				expr.span,
			));
		}
		Ok((ty, val))
	}

	fn check_expr(
		&mut self,
		expr: &Expr,
		expected: Option<&Ty>,
	) -> Result<(Ty, TypedVal), TypeError> {
		match &expr.kind {
			ExprKind::Literal(lit) => match lit {
				Literal::Int(val) => {
					let ty = match expected {
						Some(Ty::Usize) => Ty::Usize,
						Some(Ty::I64) | None => {
							if *val > i64::MAX as u64 {
								return Err(TypeError::new(
									format!("integer literal `{val}` overflows `i64`"),
									expr.span,
								));
							}
							Ty::I64
						}
						Some(other) => {
							return Err(TypeError::new(
								format!("expected `{other}`, found integer literal"),
								expr.span,
							));
						}
					};
					Ok((ty, TypedVal { region: None }))
				}
				Literal::Bool(_) => Ok((Ty::Bool, TypedVal { region: None })),
				Literal::Str(_) => Err(TypeError::new(
					"string literals are not a first-class value type in Verum MVP",
					expr.span,
				)),
			},
			ExprKind::Var(name) => {
				let info = self.lookup_var(name, expr.span)?;
				Ok((
					info.ty.clone(),
					TypedVal {
						region: info.region,
					},
				))
			}
			ExprKind::TypeArg(_) => Err(TypeError::new(
				"type argument is only valid in `arena.alloc(T, len)`",
				expr.span,
			)),
			ExprKind::Unary { op, expr: inner } => match op {
				UnaryOp::Neg => {
					let inner_exp = match expected {
						Some(Ty::I64) | None => Ty::I64,
						Some(other) => {
							return Err(TypeError::new(
								format!("unary `-` requires `i64`, cannot produce `{other}`"),
								expr.span,
							));
						}
					};
					let (ty, _) = self.check_expr_expect(inner, &inner_exp)?;
					Ok((ty, TypedVal { region: None }))
				}
				UnaryOp::Not => {
					let (ty, _) = self.check_expr_expect(inner, &Ty::Bool)?;
					Ok((ty, TypedVal { region: None }))
				}
				UnaryOp::Deref => {
					let (inner_ty, inner_val) = self.check_expr(inner, None)?;
					match inner_ty {
						Ty::Ptr(pointee) => Ok((*pointee, inner_val)),
						other => Err(TypeError::new(
							format!("cannot dereference non-pointer type `{other}`"),
							expr.span,
						)),
					}
				}
				UnaryOp::AddrOf => {
					if !inner.is_lvalue() {
						return Err(TypeError::new(
							"cannot take address of non-lvalue expression",
							inner.span,
						));
					}
					let (inner_ty, inner_val) = self.check_expr(inner, None)?;
					let region = if let ExprKind::Var(name) = &inner.kind {
						let info = self.lookup_var(name, inner.span)?;
						if info.ty == Ty::Arena {
							info.region
						} else {
							Some(Region::Local {
								depth: info.depth,
								id: 0,
							})
						}
					} else {
						inner_val.region
					};
					Ok((Ty::Ptr(Box::new(inner_ty)), TypedVal { region }))
				}
			},
			ExprKind::Binary { op, left, right } => {
				self.check_binary(*op, left, right, expected, expr.span)
			}
			ExprKind::If {
				cond,
				then_block,
				else_block,
			} => {
				self.check_expr_expect(cond, &Ty::Bool)?;
				let (then_ty, then_val) = self.check_block(then_block, expected)?;
				if let Some(eb) = else_block {
					let (else_ty, else_val) = self.check_block(eb, Some(&then_ty))?;
					if then_ty != else_ty {
						return Err(TypeError::new(
							format!(
								"`if` and `else` branches have incompatible types: `{then_ty}` vs `{else_ty}`"
							),
							eb.span,
						));
					}
					Ok((
						then_ty,
						TypedVal {
							region: merge_regions(then_val.region, else_val.region),
						},
					))
				} else {
					if let Some(exp) = expected
						&& *exp != Ty::Void
					{
						return Err(TypeError::new(
							format!("`if` without `else` evaluates to `void`, expected `{exp}`"),
							expr.span,
						));
					}
					Ok((Ty::Void, TypedVal { region: None }))
				}
			}
			ExprKind::Call { callee, args } => self.check_call(callee, args, expr.span),
			ExprKind::MacroCall { name, .. } => Err(TypeError::new(
				format!(
					"unexpanded macro call `{}!` reached type checker",
					name.name
				),
				expr.span,
			)),
			ExprKind::Index { target, index } => {
				let (target_ty, target_val) = self.check_expr(target, None)?;
				let elem_ty = match target_ty {
					Ty::Slice(elem) => *elem,
					other => {
						return Err(TypeError::new(
							format!("cannot index into non-slice type `{other}`"),
							target.span,
						));
					}
				};
				self.check_expr_expect(index, &Ty::Usize)?;
				let region = if elem_ty.is_reference() {
					target_val.region
				} else {
					None
				};
				Ok((elem_ty, TypedVal { region }))
			}
			ExprKind::Field { target, field } => {
				let (target_ty, _) = self.check_expr(target, None)?;
				match (&target_ty, field.name.as_str()) {
					(Ty::Slice(_), "len") => Ok((Ty::Usize, TypedVal { region: None })),
					_ => Err(TypeError::new(
						format!("no field `{}` on type `{target_ty}`", field.name),
						field.span,
					)),
				}
			}
			ExprKind::Block(block) => self.check_block(block, expected),
		}
	}

	fn check_binary(
		&mut self,
		op: BinaryOp,
		left: &Expr,
		right: &Expr,
		expected: Option<&Ty>,
		span: Span,
	) -> Result<(Ty, TypedVal), TypeError> {
		match op {
			BinaryOp::And | BinaryOp::Or => {
				self.check_expr_expect(left, &Ty::Bool)?;
				self.check_expr_expect(right, &Ty::Bool)?;
				Ok((Ty::Bool, TypedVal { region: None }))
			}
			BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Mod => {
				let (lty, rty) = self.check_operand_pair(left, right, expected)?;
				if !lty.is_int() {
					return Err(TypeError::new(
						format!("arithmetic operator requires `i64` or `usize`, found `{lty}`"),
						left.span,
					));
				}
				if lty != rty {
					return Err(TypeError::new(
						format!("mismatched operand types: `{lty}` and `{rty}`"),
						span,
					));
				}
				Ok((lty, TypedVal { region: None }))
			}
			BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
				let (lty, rty) = self.check_operand_pair(left, right, None)?;
				if !lty.is_int() {
					return Err(TypeError::new(
						format!("ordering comparison requires `i64` or `usize`, found `{lty}`"),
						left.span,
					));
				}
				if lty != rty {
					return Err(TypeError::new(
						format!("mismatched operand types in comparison: `{lty}` and `{rty}`"),
						span,
					));
				}
				Ok((Ty::Bool, TypedVal { region: None }))
			}
			BinaryOp::Eq | BinaryOp::Ne => {
				let (lty, rty) = self.check_operand_pair(left, right, None)?;
				if lty != rty {
					return Err(TypeError::new(
						format!("mismatched operand types in equality: `{lty}` and `{rty}`"),
						span,
					));
				}
				if lty == Ty::Void || lty == Ty::Arena {
					return Err(TypeError::new(
						format!("cannot compare values of type `{lty}`"),
						span,
					));
				}
				Ok((Ty::Bool, TypedVal { region: None }))
			}
		}
	}

	fn check_operand_pair(
		&mut self,
		left: &Expr,
		right: &Expr,
		expected: Option<&Ty>,
	) -> Result<(Ty, Ty), TypeError> {
		if matches!(left.kind, ExprKind::Literal(Literal::Int(_)))
			&& !matches!(right.kind, ExprKind::Literal(Literal::Int(_)))
		{
			let (rty, _) = self.check_expr(right, expected)?;
			let hint = if rty.is_int() { Some(&rty) } else { expected };
			let (lty, _) = self.check_expr(left, hint)?;
			Ok((lty, rty))
		} else {
			let (lty, _) = self.check_expr(left, expected)?;
			let (rty, _) = self.check_expr(right, Some(&lty))?;
			Ok((lty, rty))
		}
	}

	fn check_call(
		&mut self,
		callee: &Expr,
		args: &[Expr],
		span: Span,
	) -> Result<(Ty, TypedVal), TypeError> {
		// Built-in: `arena.alloc(T, len)`
		if let ExprKind::Field { target, field } = &callee.kind
			&& field.name == "alloc"
		{
			let (target_ty, target_val) = self.check_expr(target, None)?;
			let is_arena = matches!(target_ty, Ty::Arena)
				|| matches!(&target_ty, Ty::Ptr(inner) if matches!(inner.as_ref(), Ty::Arena));
			if !is_arena {
				return Err(TypeError::new(
					format!("`alloc` requires `Arena` or `*Arena`, found `{target_ty}`"),
					target.span,
				));
			}
			if args.len() != 2 {
				return Err(TypeError::new(
					format!(
						"`arena.alloc` expects 2 arguments (T, len), found {}",
						args.len()
					),
					span,
				));
			}
			let elem_ty = match &args[0].kind {
				ExprKind::TypeArg(te) => {
					let t = Ty::from_type_expr(te);
					if t == Ty::Void {
						return Err(TypeError::new(
							"cannot allocate slice of `void`",
							args[0].span,
						));
					}
					t
				}
				_ => {
					return Err(TypeError::new(
						"first argument to `arena.alloc` must be a type",
						args[0].span,
					));
				}
			};
			self.check_expr_expect(&args[1], &Ty::Usize)?;
			return Ok((
				Ty::Slice(Box::new(elem_ty)),
				TypedVal {
					region: target_val.region,
				},
			));
		}

		let fn_name = match &callee.kind {
			ExprKind::Var(name) => name.clone(),
			_ => {
				return Err(TypeError::new(
					"callee must be a function name",
					callee.span,
				));
			}
		};

		let sig = self
			.fn_sigs
			.get(&fn_name)
			.ok_or_else(|| TypeError::new(format!("undefined function `{fn_name}`"), callee.span))?
			.clone();

		if args.len() != sig.params.len() {
			return Err(TypeError::new(
				format!(
					"function `{fn_name}` expects {} argument(s), found {}",
					sig.params.len(),
					args.len()
				),
				span,
			));
		}

		for (arg, param_ty) in args.iter().zip(&sig.params) {
			self.check_expr_expect(arg, param_ty)?;
		}

		Ok((sig.ret, TypedVal { region: None }))
	}
}

fn merge_regions(a: Option<Region>, b: Option<Region>) -> Option<Region> {
	match (a, b) {
		(Some(Region::Local { depth: d1, id: i1 }), Some(Region::Local { depth: d2, id: i2 })) => {
			if d1 >= d2 {
				Some(Region::Local { depth: d1, id: i1 })
			} else {
				Some(Region::Local { depth: d2, id: i2 })
			}
		}
		(Some(local @ Region::Local { .. }), _) | (_, Some(local @ Region::Local { .. })) => {
			Some(local)
		}
		(Some(Region::Caller), _) | (_, Some(Region::Caller)) => Some(Region::Caller),
		(None, None) => None,
	}
}
