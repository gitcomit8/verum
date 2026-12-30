use std::collections::{BTreeSet, HashMap};
use std::fmt::Write;

use crate::ast::{
	BinaryOp, Block, Expr, ExprKind, FnDecl, Item, Literal, Program, Stmt, TypeExpr, TypeKind,
	UnaryOp,
};

/// Embedded C11 runtime header providing `Arena` and standard `Slice_*` types.
pub const RUNTIME_HEADER: &str = include_str!("../runtime/verum_runtime.h");

/// Emits a self-contained C11 source file for a verified `Program` AST.
pub fn emit_c(program: &Program) -> String {
	let mut cg = CCodegen::new();
	cg.emit_program(program)
}

struct CCodegen {
	out: String,
	var_types: HashMap<String, TypeKind>,
	tmp_counter: usize,
}

impl CCodegen {
	fn new() -> Self {
		Self {
			out: String::new(),
			var_types: HashMap::new(),
			tmp_counter: 0,
		}
	}

	fn fresh_tmp(&mut self) -> String {
		self.tmp_counter += 1;
		format!("_v_tmp_{}", self.tmp_counter)
	}

	fn emit_program(&mut self, program: &Program) -> String {
		self.out.push_str(RUNTIME_HEADER);
		self.out.push('\n');

		// Emit any custom slice typedefs beyond the built-in i64/usize/bool ones.
		let mut extra_slices = BTreeSet::new();
		for item in &program.items {
			if let Item::Fn(f) = item {
				collect_custom_slices(&f.ret_type, &mut extra_slices);
				for p in &f.params {
					collect_custom_slices(&p.ty, &mut extra_slices);
				}
				collect_custom_slices_in_block(&f.body, &mut extra_slices);
			}
		}
		for (slice_name, elem_c_type) in extra_slices {
			let _ = writeln!(
				self.out,
				"typedef struct {{\n\t{elem_c_type} *ptr;\n\tsize_t len;\n}} {slice_name};\n"
			);
		}

		// Forward declarations
		for item in &program.items {
			if let Item::Fn(f) = item {
				self.emit_fn_signature(f);
				self.out.push_str(";\n");
			}
		}
		if !program.items.is_empty() {
			self.out.push('\n');
		}

		// Function definitions
		for item in &program.items {
			if let Item::Fn(f) = item {
				self.emit_fn_def(f);
				self.out.push('\n');
			}
		}

		std::mem::take(&mut self.out)
	}

	fn emit_fn_signature(&mut self, func: &FnDecl) {
		let ret = c_type(&func.ret_type);
		let _ = write!(self.out, "{ret} {}(", func.name.name);
		if func.params.is_empty() {
			self.out.push_str("void");
		} else {
			for (i, param) in func.params.iter().enumerate() {
				if i > 0 {
					self.out.push_str(", ");
				}
				let pty = c_type(&param.ty);
				let _ = write!(self.out, "{pty} {}", param.name.name);
			}
		}
		self.out.push(')');
	}

	fn emit_fn_def(&mut self, func: &FnDecl) {
		self.var_types.clear();
		for param in &func.params {
			self.var_types
				.insert(param.name.name.clone(), param.ty.kind.clone());
		}

		self.emit_fn_signature(func);
		self.out.push_str(" {\n");

		let ret_is_void = matches!(func.ret_type.kind, TypeKind::Void);
		if ret_is_void {
			self.emit_block_stmts(&func.body, 1);
			if let Some(tail) = &func.body.tail {
				let expr_str = self.emit_expr_value(tail, 1);
				write_indent(&mut self.out, 1);
				let _ = writeln!(self.out, "(void)({expr_str});");
			}
		} else {
			self.emit_block_stmts(&func.body, 1);
			if let Some(tail) = &func.body.tail {
				let ret_ty_str = c_type(&func.ret_type);
				if is_simple_expr(tail) {
					let expr_str = self.emit_expr_value(tail, 1);
					write_indent(&mut self.out, 1);
					let _ = writeln!(self.out, "return {expr_str};");
				} else {
					let tmp = self.fresh_tmp();
					write_indent(&mut self.out, 1);
					let _ = writeln!(self.out, "{ret_ty_str} {tmp};");
					self.emit_expr_into(tail, &tmp, 1);
					write_indent(&mut self.out, 1);
					let _ = writeln!(self.out, "return {tmp};");
				}
			}
		}

		self.out.push_str("}\n");
	}

	fn emit_block_stmts(&mut self, block: &Block, indent: usize) {
		for stmt in &block.stmts {
			self.emit_stmt(stmt, indent);
		}
	}

	fn emit_stmt(&mut self, stmt: &Stmt, indent: usize) {
		match stmt {
			Stmt::VarDecl(v) => {
				self.var_types
					.insert(v.name.name.clone(), v.ty.kind.clone());
				let ty_str = c_type(&v.ty);
				if is_simple_expr(&v.init) {
					let init_str = self.emit_expr_value(&v.init, indent);
					write_indent(&mut self.out, indent);
					let _ = writeln!(self.out, "{ty_str} {} = {init_str};", v.name.name);
				} else {
					write_indent(&mut self.out, indent);
					let _ = writeln!(self.out, "{ty_str} {};", v.name.name);
					self.emit_expr_into(&v.init, &v.name.name, indent);
				}
			}
			Stmt::Assign(a) => {
				let target_str = self.emit_lvalue(&a.target, indent);
				if is_simple_expr(&a.value) {
					let val_str = self.emit_expr_value(&a.value, indent);
					write_indent(&mut self.out, indent);
					let _ = writeln!(self.out, "{target_str} = {val_str};");
				} else {
					self.emit_expr_into(&a.value, &target_str, indent);
				}
			}
			Stmt::While(w) => {
				let cond_str = self.emit_expr_value(&w.cond, indent);
				write_indent(&mut self.out, indent);
				let _ = writeln!(self.out, "while ({cond_str}) {{");
				self.emit_block_stmts(&w.body, indent + 1);
				if let Some(tail) = &w.body.tail {
					let tail_str = self.emit_expr_value(tail, indent + 1);
					write_indent(&mut self.out, indent + 1);
					let _ = writeln!(self.out, "(void)({tail_str});");
				}
				write_indent(&mut self.out, indent);
				self.out.push_str("}\n");
			}
			Stmt::Expr { expr, .. } => {
				if let ExprKind::If {
					cond,
					then_block,
					else_block,
				} = &expr.kind
				{
					self.emit_if_stmt(cond, then_block, else_block.as_ref(), indent);
				} else {
					let expr_str = self.emit_expr_value(expr, indent);
					write_indent(&mut self.out, indent);
					let _ = writeln!(self.out, "{expr_str};");
				}
			}
		}
	}

	fn emit_if_stmt(
		&mut self,
		cond: &Expr,
		then_block: &Block,
		else_block: Option<&Block>,
		indent: usize,
	) {
		let cond_str = self.emit_expr_value(cond, indent);
		write_indent(&mut self.out, indent);
		let _ = writeln!(self.out, "if ({cond_str}) {{");
		self.emit_block_stmts(then_block, indent + 1);
		if let Some(tail) = &then_block.tail {
			let t_str = self.emit_expr_value(tail, indent + 1);
			write_indent(&mut self.out, indent + 1);
			let _ = writeln!(self.out, "{t_str};");
		}
		if let Some(eb) = else_block {
			write_indent(&mut self.out, indent);
			self.out.push_str("} else {\n");
			self.emit_block_stmts(eb, indent + 1);
			if let Some(tail) = &eb.tail {
				let e_str = self.emit_expr_value(tail, indent + 1);
				write_indent(&mut self.out, indent + 1);
				let _ = writeln!(self.out, "{e_str};");
			}
		}
		write_indent(&mut self.out, indent);
		self.out.push_str("}\n");
	}

	/// Emits a complex block/if expression by assigning its value into `target_var`.
	fn emit_expr_into(&mut self, expr: &Expr, target_var: &str, indent: usize) {
		match &expr.kind {
			ExprKind::Block(block) => {
				write_indent(&mut self.out, indent);
				self.out.push_str("{\n");
				self.emit_block_stmts(block, indent + 1);
				if let Some(tail) = &block.tail {
					if is_simple_expr(tail) {
						let t_str = self.emit_expr_value(tail, indent + 1);
						write_indent(&mut self.out, indent + 1);
						let _ = writeln!(self.out, "{target_var} = {t_str};");
					} else {
						self.emit_expr_into(tail, target_var, indent + 1);
					}
				}
				write_indent(&mut self.out, indent);
				self.out.push_str("}\n");
			}
			ExprKind::If {
				cond,
				then_block,
				else_block,
			} => {
				let cond_str = self.emit_expr_value(cond, indent);
				write_indent(&mut self.out, indent);
				let _ = writeln!(self.out, "if ({cond_str}) {{");
				self.emit_block_stmts(then_block, indent + 1);
				if let Some(tail) = &then_block.tail {
					if is_simple_expr(tail) {
						let t_str = self.emit_expr_value(tail, indent + 1);
						write_indent(&mut self.out, indent + 1);
						let _ = writeln!(self.out, "{target_var} = {t_str};");
					} else {
						self.emit_expr_into(tail, target_var, indent + 1);
					}
				}
				if let Some(eb) = else_block {
					write_indent(&mut self.out, indent);
					self.out.push_str("} else {\n");
					self.emit_block_stmts(eb, indent + 1);
					if let Some(tail) = &eb.tail {
						if is_simple_expr(tail) {
							let e_str = self.emit_expr_value(tail, indent + 1);
							write_indent(&mut self.out, indent + 1);
							let _ = writeln!(self.out, "{target_var} = {e_str};");
						} else {
							self.emit_expr_into(tail, target_var, indent + 1);
						}
					}
				}
				write_indent(&mut self.out, indent);
				self.out.push_str("}\n");
			}
			_ => {
				let val_str = self.emit_expr_value(expr, indent);
				write_indent(&mut self.out, indent);
				let _ = writeln!(self.out, "{target_var} = {val_str};");
			}
		}
	}

	fn emit_lvalue(&mut self, expr: &Expr, indent: usize) -> String {
		match &expr.kind {
			ExprKind::Var(name) => name.clone(),
			ExprKind::Index { target, index } => {
				let t = self.emit_expr_value(target, indent);
				let idx = self.emit_expr_value(index, indent);
				format!("{t}.ptr[{idx}]")
			}
			ExprKind::Field { target, field } => {
				let t = self.emit_expr_value(target, indent);
				format!("{t}.{}", field.name)
			}
			ExprKind::Unary {
				op: UnaryOp::Deref,
				expr: inner,
			} => {
				let p = self.emit_expr_value(inner, indent);
				format!("(*{p})")
			}
			_ => self.emit_expr_value(expr, indent),
		}
	}

	fn emit_expr_value(&mut self, expr: &Expr, indent: usize) -> String {
		match &expr.kind {
			ExprKind::Literal(lit) => match lit {
				Literal::Int(n) => n.to_string(),
				Literal::Bool(b) => b.to_string(),
				Literal::Str(s) => format!("\"{}\"", escape_c_string(s)),
			},
			ExprKind::Var(name) => name.clone(),
			ExprKind::TypeArg(te) => c_type(te),
			ExprKind::Unary { op, expr: inner } => {
				let inner_str = self.emit_expr_value(inner, indent);
				let op_str = match op {
					UnaryOp::Neg => "-",
					UnaryOp::Not => "!",
					UnaryOp::Deref => "*",
					UnaryOp::AddrOf => "&",
				};
				format!("({op_str}{inner_str})")
			}
			ExprKind::Binary { op, left, right } => {
				let l = self.emit_expr_value(left, indent);
				let r = self.emit_expr_value(right, indent);
				let op_str = match op {
					BinaryOp::Add => "+",
					BinaryOp::Sub => "-",
					BinaryOp::Mul => "*",
					BinaryOp::Div => "/",
					BinaryOp::Mod => "%",
					BinaryOp::Eq => "==",
					BinaryOp::Ne => "!=",
					BinaryOp::Lt => "<",
					BinaryOp::Le => "<=",
					BinaryOp::Gt => ">",
					BinaryOp::Ge => ">=",
					BinaryOp::And => "&&",
					BinaryOp::Or => "||",
				};
				format!("({l} {op_str} {r})")
			}
			ExprKind::If {
				cond,
				then_block,
				else_block,
			} => {
				if is_simple_if(then_block, else_block.as_ref()) {
					let c = self.emit_expr_value(cond, indent);
					let t =
						self.emit_expr_value(then_block.tail.as_deref().expect("checked"), indent);
					let e = self.emit_expr_value(
						else_block
							.as_ref()
							.and_then(|b| b.tail.as_deref())
							.expect("checked"),
						indent,
					);
					format!("({c} ? {t} : {e})")
				} else {
					// Fallback: hoist multi-statement if-expression into a temporary variable.
					let tmp = self.fresh_tmp();
					write_indent(&mut self.out, indent);
					let _ = writeln!(self.out, "int64_t {tmp} = 0;");
					self.emit_expr_into(expr, &tmp, indent);
					tmp
				}
			}
			ExprKind::Block(block) => {
				if block.stmts.is_empty()
					&& let Some(tail) = &block.tail
				{
					self.emit_expr_value(tail, indent)
				} else {
					let tmp = self.fresh_tmp();
					write_indent(&mut self.out, indent);
					let _ = writeln!(self.out, "int64_t {tmp} = 0;");
					self.emit_expr_into(expr, &tmp, indent);
					tmp
				}
			}
			ExprKind::Call { callee, args } => {
				if let ExprKind::Field { target, field } = &callee.kind
					&& field.name == "alloc"
					&& args.len() == 2
				{
					let arena_ptr = self.emit_arena_ptr(target, indent);
					let elem_ty = match &args[0].kind {
						ExprKind::TypeArg(te) => te,
						_ => unreachable!("typeck guarantees TypeArg"),
					};
					let elem_c = c_type(elem_ty);
					let slice_c = c_slice_name(elem_ty);
					let len_str = self.emit_expr_value(&args[1], indent);
					return format!(
						"({slice_c}){{ .ptr = ({elem_c} *)verum_arena_alloc({arena_ptr}, sizeof({elem_c}), {len_str}), .len = {len_str} }}"
					);
				}

				let callee_str = self.emit_expr_value(callee, indent);
				let mut arg_strs = Vec::with_capacity(args.len());
				for arg in args {
					arg_strs.push(self.emit_expr_value(arg, indent));
				}
				format!("{callee_str}({})", arg_strs.join(", "))
			}
			ExprKind::Index { target, index } => {
				let t = self.emit_expr_value(target, indent);
				let idx = self.emit_expr_value(index, indent);
				format!("{t}.ptr[{idx}]")
			}
			ExprKind::Field { target, field } => {
				let t = self.emit_expr_value(target, indent);
				format!("{t}.{}", field.name)
			}
			ExprKind::MacroCall { name, .. } => {
				format!("/* unexpanded macro {}! */ 0", name.name)
			}
		}
	}

	fn emit_arena_ptr(&mut self, target: &Expr, indent: usize) -> String {
		if let ExprKind::Var(name) = &target.kind
			&& let Some(TypeKind::Ptr(_)) = self.var_types.get(name)
		{
			return name.clone();
		}
		let t = self.emit_expr_value(target, indent);
		format!("(&{t})")
	}
}

fn is_simple_if(then_block: &Block, else_block: Option<&Block>) -> bool {
	then_block.stmts.is_empty()
		&& then_block.tail.is_some()
		&& matches!(
			else_block,
			Some(eb) if eb.stmts.is_empty() && eb.tail.is_some()
		)
}

fn is_simple_expr(expr: &Expr) -> bool {
	match &expr.kind {
		ExprKind::If {
			cond,
			then_block,
			else_block,
		} => {
			is_simple_expr(cond)
				&& is_simple_if(then_block, else_block.as_ref())
				&& then_block.tail.as_deref().is_some_and(is_simple_expr)
				&& else_block
					.as_ref()
					.and_then(|b| b.tail.as_deref())
					.is_some_and(is_simple_expr)
		}
		ExprKind::Block(b) => b.stmts.is_empty() && b.tail.as_deref().is_some_and(is_simple_expr),
		_ => true,
	}
}

fn c_type(te: &TypeExpr) -> String {
	match &te.kind {
		TypeKind::I64 => "int64_t".to_string(),
		TypeKind::Usize => "size_t".to_string(),
		TypeKind::Bool => "bool".to_string(),
		TypeKind::Void => "void".to_string(),
		TypeKind::Arena => "Arena".to_string(),
		TypeKind::Ptr(inner) => format!("{} *", c_type(inner)),
		TypeKind::Slice(inner) => c_slice_name(inner),
	}
}

fn c_slice_name(elem: &TypeExpr) -> String {
	format!("Slice_{}", mangle_type(elem))
}

fn mangle_type(te: &TypeExpr) -> String {
	match &te.kind {
		TypeKind::I64 => "i64".to_string(),
		TypeKind::Usize => "usize".to_string(),
		TypeKind::Bool => "bool".to_string(),
		TypeKind::Void => "void".to_string(),
		TypeKind::Arena => "Arena".to_string(),
		TypeKind::Ptr(inner) => format!("ptr_{}", mangle_type(inner)),
		TypeKind::Slice(inner) => format!("slice_{}", mangle_type(inner)),
	}
}

fn collect_custom_slices(te: &TypeExpr, out: &mut BTreeSet<(String, String)>) {
	match &te.kind {
		TypeKind::Slice(inner) => {
			if !matches!(inner.kind, TypeKind::I64 | TypeKind::Usize | TypeKind::Bool) {
				out.insert((c_slice_name(inner), c_type(inner)));
			}
			collect_custom_slices(inner, out);
		}
		TypeKind::Ptr(inner) => collect_custom_slices(inner, out),
		_ => {}
	}
}

fn collect_custom_slices_in_block(block: &Block, out: &mut BTreeSet<(String, String)>) {
	for stmt in &block.stmts {
		match stmt {
			Stmt::VarDecl(v) => collect_custom_slices(&v.ty, out),
			Stmt::While(w) => collect_custom_slices_in_block(&w.body, out),
			_ => {}
		}
	}
}

fn write_indent(out: &mut String, indent: usize) {
	for _ in 0..indent {
		out.push('\t');
	}
}

fn escape_c_string(s: &str) -> String {
	let mut out = String::with_capacity(s.len());
	for ch in s.chars() {
		match ch {
			'\n' => out.push_str("\\n"),
			'\r' => out.push_str("\\r"),
			'\t' => out.push_str("\\t"),
			'\\' => out.push_str("\\\\"),
			'"' => out.push_str("\\\""),
			'\0' => out.push_str("\\0"),
			c => out.push(c),
		}
	}
	out
}
