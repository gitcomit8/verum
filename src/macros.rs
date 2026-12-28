use std::collections::HashMap;
use std::fmt;

use crate::ast::{
	AssignStmt, Block, Contract, Expr, ExprKind, FnDecl, Ident, Invariant, Item, MacroDecl,
	Program, Stmt, TypeExpr, TypeKind, VarDecl, WhileStmt,
};
use crate::span::Span;

/// Maximum nested macro expansion depth before aborting with an error.
pub const MAX_RECURSION_DEPTH: usize = 64;

/// Error emitted during macro registration or expansion.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MacroError {
	pub message: String,
	pub span: Span,
}

impl MacroError {
	pub fn new(message: impl Into<String>, span: Span) -> Self {
		Self {
			message: message.into(),
			span,
		}
	}
}

impl fmt::Display for MacroError {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		write!(f, "macro error at {}: {}", self.span, self.message)
	}
}

impl std::error::Error for MacroError {}

/// Expands all `MacroCall` nodes in `program` and strips top-level `MacroDecl` items.
pub fn expand_program(program: Program) -> Result<Program, MacroError> {
	let mut registry = HashMap::new();
	let mut fns = Vec::new();

	for item in program.items {
		match item {
			Item::Macro(decl) => {
				if registry.contains_key(&decl.name.name) {
					return Err(MacroError::new(
						format!("duplicate macro definition `{}`", decl.name.name),
						decl.name.span,
					));
				}
				registry.insert(decl.name.name.clone(), decl);
			}
			Item::Fn(func) => fns.push(func),
		}
	}

	let mut expander = MacroExpander {
		registry,
		gensym_counter: 0,
	};

	let mut expanded_items = Vec::with_capacity(fns.len());
	for func in fns {
		expanded_items.push(Item::Fn(expander.expand_fn(func)?));
	}

	Ok(Program {
		items: expanded_items,
		span: program.span,
	})
}

struct MacroExpander {
	registry: HashMap<String, MacroDecl>,
	gensym_counter: usize,
}

impl MacroExpander {
	fn next_gensym(&mut self, base: &str) -> String {
		self.gensym_counter += 1;
		format!("{base}__m{}", self.gensym_counter)
	}

	fn expand_fn(&mut self, func: FnDecl) -> Result<FnDecl, MacroError> {
		let mut contracts = Vec::with_capacity(func.contracts.len());
		for c in func.contracts {
			contracts.push(Contract {
				kind: c.kind,
				expr: self.expand_expr(c.expr, 0)?,
				span: c.span,
			});
		}

		let body = self.expand_block(func.body, 0)?;
		Ok(FnDecl {
			ret_type: func.ret_type,
			name: func.name,
			params: func.params,
			contracts,
			body,
			span: func.span,
		})
	}

	fn expand_block(&mut self, block: Block, depth: usize) -> Result<Block, MacroError> {
		let mut stmts = Vec::with_capacity(block.stmts.len());
		for stmt in block.stmts {
			stmts.push(self.expand_stmt(stmt, depth)?);
		}
		let tail = match block.tail {
			Some(expr) => Some(Box::new(self.expand_expr(*expr, depth)?)),
			None => None,
		};
		Ok(Block {
			stmts,
			tail,
			span: block.span,
		})
	}

	fn expand_stmt(&mut self, stmt: Stmt, depth: usize) -> Result<Stmt, MacroError> {
		match stmt {
			Stmt::VarDecl(v) => Ok(Stmt::VarDecl(VarDecl {
				ty: v.ty,
				name: v.name,
				init: self.expand_expr(v.init, depth)?,
				span: v.span,
			})),
			Stmt::Assign(a) => Ok(Stmt::Assign(AssignStmt {
				target: self.expand_expr(a.target, depth)?,
				value: self.expand_expr(a.value, depth)?,
				span: a.span,
			})),
			Stmt::While(w) => {
				let cond = self.expand_expr(w.cond, depth)?;
				let mut invariants = Vec::with_capacity(w.invariants.len());
				for inv in w.invariants {
					invariants.push(Invariant {
						expr: self.expand_expr(inv.expr, depth)?,
						span: inv.span,
					});
				}
				let body = self.expand_block(w.body, depth)?;
				Ok(Stmt::While(WhileStmt {
					cond,
					invariants,
					body,
					span: w.span,
				}))
			}
			Stmt::Expr { expr, span } => Ok(Stmt::Expr {
				expr: self.expand_expr(expr, depth)?,
				span,
			}),
		}
	}

	fn expand_expr(&mut self, expr: Expr, depth: usize) -> Result<Expr, MacroError> {
		let span = expr.span;
		match expr.kind {
			ExprKind::Literal(_) | ExprKind::Var(_) | ExprKind::TypeArg(_) => Ok(expr),
			ExprKind::Unary { op, expr: inner } => Ok(Expr::new(
				ExprKind::Unary {
					op,
					expr: Box::new(self.expand_expr(*inner, depth)?),
				},
				span,
			)),
			ExprKind::Binary { op, left, right } => Ok(Expr::new(
				ExprKind::Binary {
					op,
					left: Box::new(self.expand_expr(*left, depth)?),
					right: Box::new(self.expand_expr(*right, depth)?),
				},
				span,
			)),
			ExprKind::If {
				cond,
				then_block,
				else_block,
			} => {
				let cond = Box::new(self.expand_expr(*cond, depth)?);
				let then_block = self.expand_block(then_block, depth)?;
				let else_block = match else_block {
					Some(eb) => Some(self.expand_block(eb, depth)?),
					None => None,
				};
				Ok(Expr::new(
					ExprKind::If {
						cond,
						then_block,
						else_block,
					},
					span,
				))
			}
			ExprKind::Call { callee, args } => {
				let callee = Box::new(self.expand_expr(*callee, depth)?);
				let mut expanded_args = Vec::with_capacity(args.len());
				for arg in args {
					expanded_args.push(self.expand_expr(arg, depth)?);
				}
				Ok(Expr::new(
					ExprKind::Call {
						callee,
						args: expanded_args,
					},
					span,
				))
			}
			ExprKind::Index { target, index } => Ok(Expr::new(
				ExprKind::Index {
					target: Box::new(self.expand_expr(*target, depth)?),
					index: Box::new(self.expand_expr(*index, depth)?),
				},
				span,
			)),
			ExprKind::Field { target, field } => Ok(Expr::new(
				ExprKind::Field {
					target: Box::new(self.expand_expr(*target, depth)?),
					field,
				},
				span,
			)),
			ExprKind::Block(block) => Ok(Expr::new(
				ExprKind::Block(self.expand_block(block, depth)?),
				span,
			)),
			ExprKind::MacroCall { name, args } => self.expand_macro_call(name, args, span, depth),
		}
	}

	fn expand_macro_call(
		&mut self,
		name: Ident,
		args: Vec<Expr>,
		call_span: Span,
		depth: usize,
	) -> Result<Expr, MacroError> {
		if depth >= MAX_RECURSION_DEPTH {
			return Err(MacroError::new(
				format!(
					"macro expansion exceeded maximum recursion depth ({MAX_RECURSION_DEPTH}) while expanding `{}`",
					name.name
				),
				call_span,
			));
		}

		let decl = self
			.registry
			.get(&name.name)
			.ok_or_else(|| MacroError::new(format!("undefined macro `{}`", name.name), name.span))?
			.clone();

		if args.len() != decl.params.len() {
			return Err(MacroError::new(
				format!(
					"macro `{}` expects {} argument(s), found {}",
					name.name,
					decl.params.len(),
					args.len()
				),
				call_span,
			));
		}

		// Expand nested macro calls in arguments first (applicative order).
		let mut expanded_args = Vec::with_capacity(args.len());
		for arg in args {
			expanded_args.push(self.expand_expr(arg, depth)?);
		}

		let mut params_map = HashMap::with_capacity(decl.params.len());
		for (param, arg) in decl.params.into_iter().zip(expanded_args) {
			params_map.insert(param.name, arg);
		}

		let locals = HashMap::new();
		let substituted = self.substitute_block(decl.body, &params_map, &locals, call_span);

		// Unwrap single-expression macro blocks directly so `max_of!(a, b)` becomes `if (...) { ... } else { ... }`.
		let unexpanded = if substituted.stmts.is_empty() {
			if let Some(tail) = substituted.tail {
				*tail
			} else {
				Expr::new(ExprKind::Block(substituted), call_span)
			}
		} else {
			Expr::new(ExprKind::Block(substituted), call_span)
		};

		// Recursively expand any macro calls produced by the macro body.
		self.expand_expr(unexpanded, depth + 1)
	}

	fn substitute_block(
		&mut self,
		block: Block,
		params: &HashMap<String, Expr>,
		outer_locals: &HashMap<String, String>,
		call_span: Span,
	) -> Block {
		let mut locals = outer_locals.clone();
		let mut stmts = Vec::with_capacity(block.stmts.len());
		for stmt in block.stmts {
			stmts.push(self.substitute_stmt(stmt, params, &mut locals, call_span));
		}
		let tail = block
			.tail
			.map(|expr| Box::new(self.substitute_expr(*expr, params, &locals, call_span)));
		Block {
			stmts,
			tail,
			span: call_span,
		}
	}

	fn substitute_stmt(
		&mut self,
		stmt: Stmt,
		params: &HashMap<String, Expr>,
		locals: &mut HashMap<String, String>,
		call_span: Span,
	) -> Stmt {
		match stmt {
			Stmt::VarDecl(v) => {
				// Substitute initializer before introducing the alpha-renamed local binding.
				let init = self.substitute_expr(v.init, params, locals, call_span);
				let fresh = self.next_gensym(&v.name.name);
				locals.insert(v.name.name, fresh.clone());
				Stmt::VarDecl(VarDecl {
					ty: respan_type(v.ty, call_span),
					name: Ident::new(fresh, call_span),
					init,
					span: call_span,
				})
			}
			Stmt::Assign(a) => Stmt::Assign(AssignStmt {
				target: self.substitute_expr(a.target, params, locals, call_span),
				value: self.substitute_expr(a.value, params, locals, call_span),
				span: call_span,
			}),
			Stmt::While(w) => {
				let cond = self.substitute_expr(w.cond, params, locals, call_span);
				let invariants = w
					.invariants
					.into_iter()
					.map(|inv| Invariant {
						expr: self.substitute_expr(inv.expr, params, locals, call_span),
						span: call_span,
					})
					.collect();
				let body = self.substitute_block(w.body, params, locals, call_span);
				Stmt::While(WhileStmt {
					cond,
					invariants,
					body,
					span: call_span,
				})
			}
			Stmt::Expr { expr, .. } => Stmt::Expr {
				expr: self.substitute_expr(expr, params, locals, call_span),
				span: call_span,
			},
		}
	}

	fn substitute_expr(
		&mut self,
		expr: Expr,
		params: &HashMap<String, Expr>,
		locals: &HashMap<String, String>,
		call_span: Span,
	) -> Expr {
		match expr.kind {
			ExprKind::Literal(lit) => Expr::new(ExprKind::Literal(lit), call_span),
			ExprKind::TypeArg(ty) => {
				Expr::new(ExprKind::TypeArg(respan_type(ty, call_span)), call_span)
			}
			ExprKind::Var(name) => {
				if let Some(renamed) = locals.get(&name) {
					Expr::new(ExprKind::Var(renamed.clone()), call_span)
				} else if let Some(arg) = params.get(&name) {
					arg.clone()
				} else {
					Expr::new(ExprKind::Var(name), call_span)
				}
			}
			ExprKind::Unary { op, expr: inner } => Expr::new(
				ExprKind::Unary {
					op,
					expr: Box::new(self.substitute_expr(*inner, params, locals, call_span)),
				},
				call_span,
			),
			ExprKind::Binary { op, left, right } => Expr::new(
				ExprKind::Binary {
					op,
					left: Box::new(self.substitute_expr(*left, params, locals, call_span)),
					right: Box::new(self.substitute_expr(*right, params, locals, call_span)),
				},
				call_span,
			),
			ExprKind::If {
				cond,
				then_block,
				else_block,
			} => Expr::new(
				ExprKind::If {
					cond: Box::new(self.substitute_expr(*cond, params, locals, call_span)),
					then_block: self.substitute_block(then_block, params, locals, call_span),
					else_block: else_block
						.map(|eb| self.substitute_block(eb, params, locals, call_span)),
				},
				call_span,
			),
			ExprKind::Call { callee, args } => Expr::new(
				ExprKind::Call {
					callee: Box::new(self.substitute_expr(*callee, params, locals, call_span)),
					args: args
						.into_iter()
						.map(|a| self.substitute_expr(a, params, locals, call_span))
						.collect(),
				},
				call_span,
			),
			ExprKind::MacroCall { name, args } => Expr::new(
				ExprKind::MacroCall {
					name: Ident::new(name.name, call_span),
					args: args
						.into_iter()
						.map(|a| self.substitute_expr(a, params, locals, call_span))
						.collect(),
				},
				call_span,
			),
			ExprKind::Index { target, index } => Expr::new(
				ExprKind::Index {
					target: Box::new(self.substitute_expr(*target, params, locals, call_span)),
					index: Box::new(self.substitute_expr(*index, params, locals, call_span)),
				},
				call_span,
			),
			ExprKind::Field { target, field } => Expr::new(
				ExprKind::Field {
					target: Box::new(self.substitute_expr(*target, params, locals, call_span)),
					field: Ident::new(field.name, call_span),
				},
				call_span,
			),
			ExprKind::Block(block) => Expr::new(
				ExprKind::Block(self.substitute_block(block, params, locals, call_span)),
				call_span,
			),
		}
	}
}

fn respan_type(ty: TypeExpr, span: Span) -> TypeExpr {
	let kind = match ty.kind {
		TypeKind::Ptr(inner) => TypeKind::Ptr(Box::new(respan_type(*inner, span))),
		TypeKind::Slice(inner) => TypeKind::Slice(Box::new(respan_type(*inner, span))),
		primitive => primitive,
	};
	TypeExpr { kind, span }
}
