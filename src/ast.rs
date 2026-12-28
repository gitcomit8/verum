use std::fmt::Write;

use crate::span::Span;

/// Top-level compilation unit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Program {
	pub items: Vec<Item>,
	pub span: Span,
}

/// Top-level declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Item {
	Macro(MacroDecl),
	Fn(FnDecl),
}

/// Identifier with source span.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Ident {
	pub name: String,
	pub span: Span,
}

impl Ident {
	pub fn new(name: impl Into<String>, span: Span) -> Self {
		Self {
			name: name.into(),
			span,
		}
	}
}

/// Macro declaration: `macro name(a, b) { ... }`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MacroDecl {
	pub name: Ident,
	pub params: Vec<Ident>,
	pub body: Block,
	pub span: Span,
}

/// Function declaration: `ret_type name(params...) contracts... { ... }`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnDecl {
	pub ret_type: TypeExpr,
	pub name: Ident,
	pub params: Vec<Param>,
	pub contracts: Vec<Contract>,
	pub body: Block,
	pub span: Span,
}

/// Function parameter: `type name`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Param {
	pub ty: TypeExpr,
	pub name: Ident,
	pub span: Span,
}

/// Function contract clause: `requires(expr)` or `ensures(expr)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Contract {
	pub kind: ContractKind,
	pub expr: Expr,
	pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ContractKind {
	Requires,
	Ensures,
}

/// Loop invariant clause: `invariant(expr)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Invariant {
	pub expr: Expr,
	pub span: Span,
}

/// Explicit static type annotation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeExpr {
	pub kind: TypeKind,
	pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeKind {
	I64,
	Usize,
	Bool,
	Void,
	Arena,
	Ptr(Box<TypeExpr>),
	Slice(Box<TypeExpr>),
}

/// Expression-oriented block `{ stmt* [expr] }`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Block {
	pub stmts: Vec<Stmt>,
	pub tail: Option<Box<Expr>>,
	pub span: Span,
}

/// Statement inside a block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Stmt {
	VarDecl(VarDecl),
	Assign(AssignStmt),
	While(WhileStmt),
	Expr { expr: Expr, span: Span },
}

/// Variable declaration: `type name = expr;`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VarDecl {
	pub ty: TypeExpr,
	pub name: Ident,
	pub init: Expr,
	pub span: Span,
}

/// Assignment statement: `lvalue = expr;`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AssignStmt {
	pub target: Expr,
	pub value: Expr,
	pub span: Span,
}

/// While loop: `while (cond) invariant(...) { ... }`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WhileStmt {
	pub cond: Expr,
	pub invariants: Vec<Invariant>,
	pub body: Block,
	pub span: Span,
}

/// Expression node.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Expr {
	pub kind: ExprKind,
	pub span: Span,
}

impl Expr {
	pub fn new(kind: ExprKind, span: Span) -> Self {
		Self { kind, span }
	}

	/// Returns true if this expression is a valid assignment target (lvalue).
	pub fn is_lvalue(&self) -> bool {
		matches!(
			&self.kind,
			ExprKind::Var(_)
				| ExprKind::Index { .. }
				| ExprKind::Field { .. }
				| ExprKind::Unary {
					op: UnaryOp::Deref,
					..
				}
		)
	}
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExprKind {
	Literal(Literal),
	Var(String),
	TypeArg(TypeExpr),
	Unary {
		op: UnaryOp,
		expr: Box<Expr>,
	},
	Binary {
		op: BinaryOp,
		left: Box<Expr>,
		right: Box<Expr>,
	},
	If {
		cond: Box<Expr>,
		then_block: Block,
		else_block: Option<Block>,
	},
	Call {
		callee: Box<Expr>,
		args: Vec<Expr>,
	},
	MacroCall {
		name: Ident,
		args: Vec<Expr>,
	},
	Index {
		target: Box<Expr>,
		index: Box<Expr>,
	},
	Field {
		target: Box<Expr>,
		field: Ident,
	},
	Block(Block),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Literal {
	Int(u64),
	Bool(bool),
	Str(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnaryOp {
	Neg,
	Not,
	Deref,
	AddrOf,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinaryOp {
	Add,
	Sub,
	Mul,
	Div,
	Mod,
	Eq,
	Ne,
	Lt,
	Le,
	Gt,
	Ge,
	And,
	Or,
}

impl Program {
	/// Formats the AST as a deterministic S-expression string for snapshot testing.
	pub fn to_sexpr(&self) -> String {
		let mut out = String::new();
		out.push_str("(program");
		for item in &self.items {
			out.push(' ');
			write_item(&mut out, item);
		}
		out.push(')');
		out
	}
}

fn write_item(out: &mut String, item: &Item) {
	match item {
		Item::Macro(m) => {
			let _ = write!(out, "(macro {} (", m.name.name);
			for (i, p) in m.params.iter().enumerate() {
				if i > 0 {
					out.push(' ');
				}
				out.push_str(&p.name);
			}
			out.push_str(") ");
			write_block(out, &m.body);
			out.push(')');
		}
		Item::Fn(f) => {
			let _ = write!(out, "(fn {} ", f.name.name);
			write_type(out, &f.ret_type);
			out.push_str(" (");
			for (i, p) in f.params.iter().enumerate() {
				if i > 0 {
					out.push(' ');
				}
				out.push_str("(param ");
				write_type(out, &p.ty);
				let _ = write!(out, " {})", p.name.name);
			}
			out.push(')');
			for c in &f.contracts {
				let kind = match c.kind {
					ContractKind::Requires => "requires",
					ContractKind::Ensures => "ensures",
				};
				let _ = write!(out, " ({kind} ");
				write_expr(out, &c.expr);
				out.push(')');
			}
			out.push(' ');
			write_block(out, &f.body);
			out.push(')');
		}
	}
}

fn write_type(out: &mut String, ty: &TypeExpr) {
	match &ty.kind {
		TypeKind::I64 => out.push_str("i64"),
		TypeKind::Usize => out.push_str("usize"),
		TypeKind::Bool => out.push_str("bool"),
		TypeKind::Void => out.push_str("void"),
		TypeKind::Arena => out.push_str("Arena"),
		TypeKind::Ptr(inner) => {
			out.push_str("(ptr ");
			write_type(out, inner);
			out.push(')');
		}
		TypeKind::Slice(inner) => {
			out.push_str("(slice ");
			write_type(out, inner);
			out.push(')');
		}
	}
}

fn write_block(out: &mut String, block: &Block) {
	out.push_str("(block");
	for stmt in &block.stmts {
		out.push(' ');
		write_stmt(out, stmt);
	}
	if let Some(tail) = &block.tail {
		out.push(' ');
		write_expr(out, tail);
	}
	out.push(')');
}

fn write_stmt(out: &mut String, stmt: &Stmt) {
	match stmt {
		Stmt::VarDecl(v) => {
			out.push_str("(var ");
			write_type(out, &v.ty);
			let _ = write!(out, " {} ", v.name.name);
			write_expr(out, &v.init);
			out.push(')');
		}
		Stmt::Assign(a) => {
			out.push_str("(assign ");
			write_expr(out, &a.target);
			out.push(' ');
			write_expr(out, &a.value);
			out.push(')');
		}
		Stmt::While(w) => {
			out.push_str("(while ");
			write_expr(out, &w.cond);
			out.push_str(" (");
			for (i, inv) in w.invariants.iter().enumerate() {
				if i > 0 {
					out.push(' ');
				}
				out.push_str("(invariant ");
				write_expr(out, &inv.expr);
				out.push(')');
			}
			out.push_str(") ");
			write_block(out, &w.body);
			out.push(')');
		}
		Stmt::Expr { expr, .. } => {
			out.push_str("(expr ");
			write_expr(out, expr);
			out.push(')');
		}
	}
}

fn write_expr(out: &mut String, expr: &Expr) {
	match &expr.kind {
		ExprKind::Literal(lit) => match lit {
			Literal::Int(n) => {
				let _ = write!(out, "{n}");
			}
			Literal::Bool(b) => {
				let _ = write!(out, "{b}");
			}
			Literal::Str(s) => {
				let _ = write!(out, "\"{s}\"");
			}
		},
		ExprKind::Var(name) => out.push_str(name),
		ExprKind::TypeArg(ty) => {
			out.push_str("(type ");
			write_type(out, ty);
			out.push(')');
		}
		ExprKind::Unary { op, expr } => {
			let sym = match op {
				UnaryOp::Neg => "-",
				UnaryOp::Not => "!",
				UnaryOp::Deref => "*",
				UnaryOp::AddrOf => "&",
			};
			let _ = write!(out, "({sym} ");
			write_expr(out, expr);
			out.push(')');
		}
		ExprKind::Binary { op, left, right } => {
			let sym = match op {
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
			let _ = write!(out, "({sym} ");
			write_expr(out, left);
			out.push(' ');
			write_expr(out, right);
			out.push(')');
		}
		ExprKind::If {
			cond,
			then_block,
			else_block,
		} => {
			out.push_str("(if ");
			write_expr(out, cond);
			out.push(' ');
			write_block(out, then_block);
			if let Some(eb) = else_block {
				out.push(' ');
				write_block(out, eb);
			}
			out.push(')');
		}
		ExprKind::Call { callee, args } => {
			out.push_str("(call ");
			write_expr(out, callee);
			for arg in args {
				out.push(' ');
				write_expr(out, arg);
			}
			out.push(')');
		}
		ExprKind::MacroCall { name, args } => {
			let _ = write!(out, "(macro-call {}", name.name);
			for arg in args {
				out.push(' ');
				write_expr(out, arg);
			}
			out.push(')');
		}
		ExprKind::Index { target, index } => {
			out.push_str("(index ");
			write_expr(out, target);
			out.push(' ');
			write_expr(out, index);
			out.push(')');
		}
		ExprKind::Field { target, field } => {
			out.push_str("(field ");
			write_expr(out, target);
			let _ = write!(out, " {})", field.name);
		}
		ExprKind::Block(block) => {
			write_block(out, block);
		}
	}
}
