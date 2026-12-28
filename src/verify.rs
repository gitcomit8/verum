use std::collections::{HashMap, HashSet};
use std::fmt;
use std::io::Write;
use std::process::{Command, Stdio};

use crate::ast::{
	BinaryOp, Block, ContractKind, Expr, ExprKind, FnDecl, Item, Literal, Program, Stmt, TypeExpr,
	TypeKind, UnaryOp, WhileStmt,
};
use crate::span::Span;

/// Error emitted when formal verification fails or Z3 cannot be invoked.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifyError {
	pub message: String,
	pub span: Span,
	pub counterexample: Option<String>,
}

impl VerifyError {
	pub fn new(message: impl Into<String>, span: Span, counterexample: Option<String>) -> Self {
		Self {
			message: message.into(),
			span,
			counterexample,
		}
	}
}

impl fmt::Display for VerifyError {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		write!(f, "verification error at {}: {}", self.span, self.message)?;
		if let Some(model) = &self.counterexample {
			write!(f, "\ncounterexample:\n{model}")?;
		}
		Ok(())
	}
}

impl std::error::Error for VerifyError {}

/// SMT-LIB2 verification script generated for a single function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnSmtReport {
	pub fn_name: String,
	pub smt_script: String,
}

/// Verifies all functions in an expanded, type-checked `Program` using Z3.
pub fn verify_program(program: &Program) -> Result<Vec<FnSmtReport>, VerifyError> {
	let mut reports = Vec::new();
	for item in &program.items {
		if let Item::Fn(func) = item {
			let script = verify_fn(func)?;
			reports.push(FnSmtReport {
				fn_name: func.name.name.clone(),
				smt_script: script,
			});
		}
	}
	Ok(reports)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SmtSort {
	Int,
	Bool,
}

impl SmtSort {
	fn as_smt(self) -> &'static str {
		match self {
			Self::Int => "Int",
			Self::Bool => "Bool",
		}
	}

	fn from_type_expr(te: &TypeExpr) -> Self {
		match &te.kind {
			TypeKind::Bool => Self::Bool,
			_ => Self::Int,
		}
	}
}

#[derive(Debug, Clone)]
struct SymVar {
	smt_name: String,
	sort: SmtSort,
	is_usize: bool,
	slice_len_smt: Option<String>,
}

#[derive(Debug, Clone)]
struct SmtVal {
	expr: String,
	slice_len: Option<String>,
}

struct VcContext {
	decls: Vec<(String, SmtSort)>,
	assumptions: Vec<String>,
	env: HashMap<String, SymVar>,
	ssa_counter: usize,
	obligations: Vec<(String, Span, String)>,
}

impl VcContext {
	fn new() -> Self {
		Self {
			decls: Vec::new(),
			assumptions: Vec::new(),
			env: HashMap::new(),
			ssa_counter: 0,
			obligations: Vec::new(),
		}
	}

	fn fresh_sym(&mut self, base: &str, sort: SmtSort) -> String {
		self.ssa_counter += 1;
		let name = format!("{base}__{}", self.ssa_counter);
		self.decls.push((name.clone(), sort));
		name
	}

	fn declare_var(
		&mut self,
		verum_name: &str,
		sort: SmtSort,
		is_usize: bool,
		is_slice: bool,
	) -> SymVar {
		let smt_name = self.fresh_sym(verum_name, sort);
		if is_usize {
			self.assumptions.push(format!("(>= {smt_name} 0)"));
		}
		let slice_len_smt = if is_slice {
			let len_sym = self.fresh_sym(&format!("{verum_name}_len"), SmtSort::Int);
			self.assumptions.push(format!("(>= {len_sym} 0)"));
			Some(len_sym)
		} else {
			None
		};
		let var = SymVar {
			smt_name,
			sort,
			is_usize,
			slice_len_smt,
		};
		self.env.insert(verum_name.to_string(), var.clone());
		var
	}

	fn add_obligation(&mut self, description: impl Into<String>, span: Span, prop: String) {
		self.obligations.push((description.into(), span, prop));
	}

	fn build_full_script(&self) -> String {
		let mut out = String::new();
		out.push_str("(set-logic ALL)\n");
		for (name, sort) in &self.decls {
			out.push_str(&format!("(declare-const {name} {})\n", sort.as_smt()));
		}
		for assumption in &self.assumptions {
			out.push_str(&format!("(assert {assumption})\n"));
		}
		for (desc, _span, prop) in &self.obligations {
			out.push_str(&format!("; VC: {desc}\n"));
			out.push_str("(push 1)\n");
			out.push_str(&format!("(assert (not {prop}))\n"));
			out.push_str("(check-sat)\n");
			out.push_str("(pop 1)\n");
		}
		out
	}

	fn build_single_vc_script(&self, prop: &str) -> String {
		let mut out = String::new();
		out.push_str("(set-logic ALL)\n");
		for (name, sort) in &self.decls {
			out.push_str(&format!("(declare-const {name} {})\n", sort.as_smt()));
		}
		for assumption in &self.assumptions {
			out.push_str(&format!("(assert {assumption})\n"));
		}
		out.push_str(&format!("(assert (not {prop}))\n"));
		out.push_str("(check-sat)\n");
		out.push_str("(get-model)\n");
		out
	}
}

fn verify_fn(func: &FnDecl) -> Result<String, VerifyError> {
	let mut ctx = VcContext::new();

	for param in &func.params {
		let sort = SmtSort::from_type_expr(&param.ty);
		let is_usize = matches!(param.ty.kind, TypeKind::Usize);
		let is_slice = matches!(param.ty.kind, TypeKind::Slice(_));
		ctx.declare_var(&param.name.name, sort, is_usize, is_slice);
	}

	for contract in &func.contracts {
		if contract.kind == ContractKind::Requires {
			let val = encode_expr(&mut ctx, &contract.expr)?;
			ctx.assumptions.push(val.expr);
		}
	}

	let tail_val = encode_block(&mut ctx, &func.body)?;

	let has_ensures = func
		.contracts
		.iter()
		.any(|c| c.kind == ContractKind::Ensures);
	if has_ensures {
		let ret_sort = SmtSort::from_type_expr(&func.ret_type);
		let is_usize = matches!(func.ret_type.kind, TypeKind::Usize);
		let is_slice = matches!(func.ret_type.kind, TypeKind::Slice(_));
		let res_var = ctx.declare_var("result", ret_sort, is_usize, is_slice);
		if let Some(val) = tail_val {
			ctx.assumptions
				.push(format!("(= {} {})", res_var.smt_name, val.expr));
			if let (Some(res_len), Some(val_len)) = (&res_var.slice_len_smt, &val.slice_len) {
				ctx.assumptions.push(format!("(= {res_len} {val_len})"));
			}
		}

		for contract in &func.contracts {
			if contract.kind == ContractKind::Ensures {
				let cond = encode_expr(&mut ctx, &contract.expr)?;
				ctx.add_obligation(
					format!("postcondition of `{}`", func.name.name),
					contract.span,
					cond.expr,
				);
			}
		}
	}

	discharge_all(&ctx)?;
	Ok(ctx.build_full_script())
}

fn encode_block(ctx: &mut VcContext, block: &Block) -> Result<Option<SmtVal>, VerifyError> {
	for stmt in &block.stmts {
		encode_stmt(ctx, stmt)?;
	}
	match &block.tail {
		Some(expr) => Ok(Some(encode_expr(ctx, expr)?)),
		None => Ok(None),
	}
}

fn encode_stmt(ctx: &mut VcContext, stmt: &Stmt) -> Result<(), VerifyError> {
	match stmt {
		Stmt::VarDecl(v) => {
			let val = encode_expr(ctx, &v.init)?;
			let sort = SmtSort::from_type_expr(&v.ty);
			let is_usize = matches!(v.ty.kind, TypeKind::Usize);
			let is_slice = matches!(v.ty.kind, TypeKind::Slice(_));
			let var = ctx.declare_var(&v.name.name, sort, is_usize, is_slice);
			ctx.assumptions
				.push(format!("(= {} {})", var.smt_name, val.expr));
			if let (Some(var_len), Some(val_len)) = (&var.slice_len_smt, &val.slice_len) {
				ctx.assumptions.push(format!("(= {var_len} {val_len})"));
			}
			Ok(())
		}
		Stmt::Assign(a) => {
			let val = encode_expr(ctx, &a.value)?;
			match &a.target.kind {
				ExprKind::Var(name) => {
					let existing = ctx.env.get(name).cloned().ok_or_else(|| {
						VerifyError::new(
							format!("undefined variable `{name}` in verifier"),
							a.target.span,
							None,
						)
					})?;
					let fresh = ctx.declare_var(
						name,
						existing.sort,
						existing.is_usize,
						existing.slice_len_smt.is_some(),
					);
					ctx.assumptions
						.push(format!("(= {} {})", fresh.smt_name, val.expr));
					if let (Some(len_sym), Some(val_len)) = (&fresh.slice_len_smt, &val.slice_len) {
						ctx.assumptions.push(format!("(= {len_sym} {val_len})"));
					}
					Ok(())
				}
				ExprKind::Index { target, index } => {
					// Bounds check on the target slice index; slice length itself is unchanged.
					let slice_val = encode_expr(ctx, target)?;
					let idx_val = encode_expr(ctx, index)?;
					if let Some(len_sym) = slice_val.slice_len {
						ctx.add_obligation(
							"slice index bounds check",
							a.target.span,
							format!(
								"(and (<= 0 {}) (< {} {len_sym}))",
								idx_val.expr, idx_val.expr
							),
						);
					}
					Ok(())
				}
				_ => Ok(()),
			}
		}
		Stmt::While(w) => encode_while(ctx, w),
		Stmt::Expr { expr, .. } => {
			encode_expr(ctx, expr)?;
			Ok(())
		}
	}
}

fn encode_while(ctx: &mut VcContext, w: &WhileStmt) -> Result<(), VerifyError> {
	// 1. Base case: prove every invariant holds on loop entry.
	for inv in &w.invariants {
		let inv_val = encode_expr(ctx, &inv.expr)?;
		ctx.add_obligation("loop invariant base case", inv.span, inv_val.expr);
	}

	let modified = collect_modified_vars(&w.body);
	let saved_env = ctx.env.clone();

	// 2. Inductive step: havoc modified variables, assume invariants & condition, check body & invariants.
	let mut ind_ctx = VcContext {
		decls: ctx.decls.clone(),
		assumptions: ctx.assumptions.clone(),
		env: saved_env.clone(),
		ssa_counter: ctx.ssa_counter,
		obligations: Vec::new(),
	};

	for name in &modified {
		if let Some(info) = saved_env.get(name) {
			ind_ctx.declare_var(name, info.sort, info.is_usize, info.slice_len_smt.is_some());
		}
	}

	for inv in &w.invariants {
		let inv_val = encode_expr(&mut ind_ctx, &inv.expr)?;
		ind_ctx.assumptions.push(inv_val.expr);
	}
	let cond_ind = encode_expr(&mut ind_ctx, &w.cond)?;
	ind_ctx.assumptions.push(cond_ind.expr);

	encode_block(&mut ind_ctx, &w.body)?;

	for inv in &w.invariants {
		let inv_post = encode_expr(&mut ind_ctx, &inv.expr)?;
		ind_ctx.add_obligation("loop invariant inductive step", inv.span, inv_post.expr);
	}

	// Discharge inductive obligations under the inductive context before continuing.
	discharge_all(&ind_ctx)?;
	ctx.ssa_counter = ind_ctx.ssa_counter;

	// 3. Exit state: havoc modified variables, assume invariants && !cond.
	for name in &modified {
		if let Some(info) = saved_env.get(name) {
			ctx.declare_var(name, info.sort, info.is_usize, info.slice_len_smt.is_some());
		}
	}
	for inv in &w.invariants {
		let inv_exit = encode_expr(ctx, &inv.expr)?;
		ctx.assumptions.push(inv_exit.expr);
	}
	let cond_exit = encode_expr(ctx, &w.cond)?;
	ctx.assumptions.push(format!("(not {})", cond_exit.expr));

	Ok(())
}

fn encode_expr(ctx: &mut VcContext, expr: &Expr) -> Result<SmtVal, VerifyError> {
	match &expr.kind {
		ExprKind::Literal(lit) => match lit {
			Literal::Int(n) => Ok(SmtVal {
				expr: n.to_string(),
				slice_len: None,
			}),
			Literal::Bool(b) => Ok(SmtVal {
				expr: b.to_string(),
				slice_len: None,
			}),
			Literal::Str(_) => Ok(SmtVal {
				expr: "0".to_string(),
				slice_len: None,
			}),
		},
		ExprKind::Var(name) => {
			let info = ctx.env.get(name).ok_or_else(|| {
				VerifyError::new(format!("undefined variable `{name}`"), expr.span, None)
			})?;
			Ok(SmtVal {
				expr: info.smt_name.clone(),
				slice_len: info.slice_len_smt.clone(),
			})
		}
		ExprKind::TypeArg(_) => Ok(SmtVal {
			expr: "0".to_string(),
			slice_len: None,
		}),
		ExprKind::Unary { op, expr: inner } => {
			let inner_val = encode_expr(ctx, inner)?;
			let smt = match op {
				UnaryOp::Neg => format!("(- {})", inner_val.expr),
				UnaryOp::Not => format!("(not {})", inner_val.expr),
				UnaryOp::Deref | UnaryOp::AddrOf => inner_val.expr,
			};
			Ok(SmtVal {
				expr: smt,
				slice_len: None,
			})
		}
		ExprKind::Binary { op, left, right } => {
			let l = encode_expr(ctx, left)?;
			let r = encode_expr(ctx, right)?;
			let op_str = match op {
				BinaryOp::Add => "+",
				BinaryOp::Sub => "-",
				BinaryOp::Mul => "*",
				BinaryOp::Div => "div",
				BinaryOp::Mod => "mod",
				BinaryOp::Eq => "=",
				BinaryOp::Lt => "<",
				BinaryOp::Le => "<=",
				BinaryOp::Gt => ">",
				BinaryOp::Ge => ">=",
				BinaryOp::And => "and",
				BinaryOp::Or => "or",
				BinaryOp::Ne => {
					return Ok(SmtVal {
						expr: format!("(not (= {} {}))", l.expr, r.expr),
						slice_len: None,
					});
				}
			};
			Ok(SmtVal {
				expr: format!("({op_str} {} {})", l.expr, r.expr),
				slice_len: None,
			})
		}
		ExprKind::If {
			cond,
			then_block,
			else_block,
		} => {
			let cond_val = encode_expr(ctx, cond)?;
			let then_val = encode_block(ctx, then_block)?;
			let else_val = match else_block {
				Some(eb) => encode_block(ctx, eb)?,
				None => None,
			};
			match (then_val, else_val) {
				(Some(tv), Some(ev)) => {
					let slice_len = match (tv.slice_len, ev.slice_len) {
						(Some(tl), Some(el)) => Some(format!("(ite {} {tl} {el})", cond_val.expr)),
						_ => None,
					};
					Ok(SmtVal {
						expr: format!("(ite {} {} {})", cond_val.expr, tv.expr, ev.expr),
						slice_len,
					})
				}
				_ => Ok(SmtVal {
					expr: "0".to_string(),
					slice_len: None,
				}),
			}
		}
		ExprKind::Call { callee, args } => {
			if let ExprKind::Field { field, .. } = &callee.kind
				&& field.name == "alloc"
				&& args.len() == 2
			{
				let len_val = encode_expr(ctx, &args[1])?;
				let ptr_sym = ctx.fresh_sym("alloc", SmtSort::Int);
				return Ok(SmtVal {
					expr: ptr_sym,
					slice_len: Some(len_val.expr),
				});
			}
			for arg in args {
				encode_expr(ctx, arg)?;
			}
			let call_sym = ctx.fresh_sym("call", SmtSort::Int);
			Ok(SmtVal {
				expr: call_sym,
				slice_len: None,
			})
		}
		ExprKind::Index { target, index } => {
			let slice_val = encode_expr(ctx, target)?;
			let idx_val = encode_expr(ctx, index)?;
			if let Some(len_sym) = slice_val.slice_len {
				ctx.add_obligation(
					"slice index bounds check",
					expr.span,
					format!(
						"(and (<= 0 {}) (< {} {len_sym}))",
						idx_val.expr, idx_val.expr
					),
				);
			}
			let elem_sym = ctx.fresh_sym("elem", SmtSort::Int);
			Ok(SmtVal {
				expr: elem_sym,
				slice_len: None,
			})
		}
		ExprKind::Field { target, field } => {
			let target_val = encode_expr(ctx, target)?;
			if field.name == "len"
				&& let Some(len_sym) = target_val.slice_len
			{
				return Ok(SmtVal {
					expr: len_sym,
					slice_len: None,
				});
			}
			let field_sym = ctx.fresh_sym(&field.name, SmtSort::Int);
			Ok(SmtVal {
				expr: field_sym,
				slice_len: None,
			})
		}
		ExprKind::Block(block) => {
			let val = encode_block(ctx, block)?;
			Ok(val.unwrap_or(SmtVal {
				expr: "0".to_string(),
				slice_len: None,
			}))
		}
		ExprKind::MacroCall { name, .. } => Err(VerifyError::new(
			format!("unexpanded macro call `{}!` reached verifier", name.name),
			expr.span,
			None,
		)),
	}
}

fn collect_modified_vars(block: &Block) -> HashSet<String> {
	let mut modified = HashSet::new();
	collect_modified_in_block(block, &mut modified);
	modified
}

fn collect_modified_in_block(block: &Block, out: &mut HashSet<String>) {
	for stmt in &block.stmts {
		match stmt {
			Stmt::VarDecl(_) => {}
			Stmt::Assign(a) => {
				if let ExprKind::Var(name) = &a.target.kind {
					out.insert(name.clone());
				}
			}
			Stmt::While(w) => collect_modified_in_block(&w.body, out),
			Stmt::Expr { expr, .. } => collect_modified_in_expr(expr, out),
		}
	}
	if let Some(tail) = &block.tail {
		collect_modified_in_expr(tail, out);
	}
}

fn collect_modified_in_expr(expr: &Expr, out: &mut HashSet<String>) {
	match &expr.kind {
		ExprKind::If {
			then_block,
			else_block,
			..
		} => {
			collect_modified_in_block(then_block, out);
			if let Some(eb) = else_block {
				collect_modified_in_block(eb, out);
			}
		}
		ExprKind::Block(b) => collect_modified_in_block(b, out),
		_ => {}
	}
}

fn discharge_all(ctx: &VcContext) -> Result<(), VerifyError> {
	for (desc, span, prop) in &ctx.obligations {
		let script = ctx.build_single_vc_script(prop);
		let output = run_z3(&script, *span)?;
		let mut lines = output.lines();
		let status = lines.next().unwrap_or("").trim();
		match status {
			"unsat" => {}
			"sat" => {
				let model = lines.collect::<Vec<_>>().join("\n").trim().to_string();
				return Err(VerifyError::new(
					format!("verification condition falsified: {desc}"),
					*span,
					if model.is_empty() { None } else { Some(model) },
				));
			}
			other => {
				return Err(VerifyError::new(
					format!("Z3 returned `{other}` for {desc}:\n{output}"),
					*span,
					None,
				));
			}
		}
	}
	Ok(())
}

fn run_z3(script: &str, span: Span) -> Result<String, VerifyError> {
	let mut child = Command::new("z3")
		.arg("-in")
		.stdin(Stdio::piped())
		.stdout(Stdio::piped())
		.stderr(Stdio::piped())
		.spawn()
		.map_err(|e| VerifyError::new(format!("failed to spawn `z3`: {e}"), span, None))?;

	if let Some(mut stdin) = child.stdin.take() {
		stdin.write_all(script.as_bytes()).map_err(|e| {
			VerifyError::new(format!("failed to write to `z3` stdin: {e}"), span, None)
		})?;
	}

	let output = child
		.wait_with_output()
		.map_err(|e| VerifyError::new(format!("failed to wait on `z3`: {e}"), span, None))?;

	let stdout = String::from_utf8_lossy(&output.stdout).to_string();
	let stderr = String::from_utf8_lossy(&output.stderr).to_string();
	if !output.status.success() && stdout.trim().is_empty() {
		return Err(VerifyError::new(
			format!("`z3` exited with status {}: {stderr}", output.status),
			span,
			None,
		));
	}
	Ok(stdout)
}
