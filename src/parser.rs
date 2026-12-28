use std::fmt;

use crate::ast::{
	AssignStmt, BinaryOp, Block, Contract, ContractKind, Expr, ExprKind, FnDecl, Ident, Invariant,
	Item, Literal, MacroDecl, Param, Program, Stmt, TypeExpr, TypeKind, UnaryOp, VarDecl,
	WhileStmt,
};
use crate::lexer::{Token, TokenKind};
use crate::span::Span;

/// Error emitted during parsing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError {
	pub message: String,
	pub span: Span,
}

impl ParseError {
	pub fn new(message: impl Into<String>, span: Span) -> Self {
		Self {
			message: message.into(),
			span,
		}
	}
}

impl fmt::Display for ParseError {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		write!(f, "parse error at {}: {}", self.span, self.message)
	}
}

impl std::error::Error for ParseError {}

/// Parses a slice of tokens (ending with `TokenKind::Eof`) into a `Program` AST.
pub fn parse(tokens: &[Token]) -> Result<Program, ParseError> {
	Parser::new(tokens).parse_program()
}

struct Parser<'a> {
	tokens: &'a [Token],
	pos: usize,
}

impl<'a> Parser<'a> {
	fn new(tokens: &'a [Token]) -> Self {
		Self { tokens, pos: 0 }
	}

	fn current(&self) -> &Token {
		self.tokens
			.get(self.pos)
			.unwrap_or_else(|| self.tokens.last().expect("token stream must end with Eof"))
	}

	fn peek_at(&self, offset: usize) -> Option<&Token> {
		self.tokens.get(self.pos + offset)
	}

	fn kind(&self) -> &TokenKind {
		&self.current().kind
	}

	fn span(&self) -> Span {
		self.current().span
	}

	fn prev_span(&self) -> Span {
		if self.pos > 0 {
			self.tokens[self.pos - 1].span
		} else {
			self.span()
		}
	}

	fn advance(&mut self) -> &Token {
		let idx = self.pos;
		if self.pos + 1 < self.tokens.len() {
			self.pos += 1;
		}
		&self.tokens[idx]
	}

	fn check(&self, expected: &TokenKind) -> bool {
		self.kind() == expected
	}

	fn eat(&mut self, expected: &TokenKind) -> bool {
		if self.check(expected) {
			self.advance();
			true
		} else {
			false
		}
	}

	fn expect(&mut self, expected: &TokenKind) -> Result<Span, ParseError> {
		if self.check(expected) {
			let sp = self.span();
			self.advance();
			Ok(sp)
		} else {
			Err(ParseError::new(
				format!("expected `{expected}`, found `{}`", self.kind()),
				self.span(),
			))
		}
	}

	fn expect_ident(&mut self) -> Result<Ident, ParseError> {
		match self.kind().clone() {
			TokenKind::Ident(name) => {
				let sp = self.span();
				self.advance();
				Ok(Ident::new(name, sp))
			}
			other => Err(ParseError::new(
				format!("expected identifier, found `{other}`"),
				self.span(),
			)),
		}
	}

	/// Returns true if the upcoming tokens form a valid `type` annotation.
	fn looks_like_type(&self) -> bool {
		let mut offset = 0;
		loop {
			match self.peek_at(offset).map(|t| &t.kind) {
				Some(
					TokenKind::KwI64
					| TokenKind::KwUsize
					| TokenKind::KwBool
					| TokenKind::KwVoid
					| TokenKind::KwArena,
				) => return true,
				Some(TokenKind::Star) => offset += 1,
				Some(TokenKind::LBracket) => {
					if matches!(
						self.peek_at(offset + 1).map(|t| &t.kind),
						Some(TokenKind::RBracket)
					) {
						offset += 2;
					} else {
						return false;
					}
				}
				_ => return false,
			}
		}
	}

	fn parse_program(&mut self) -> Result<Program, ParseError> {
		let start = self.span().start;
		let mut items = Vec::new();
		while !self.check(&TokenKind::Eof) {
			if self.check(&TokenKind::KwMacro) {
				items.push(Item::Macro(self.parse_macro_decl()?));
			} else {
				items.push(Item::Fn(self.parse_fn_decl()?));
			}
		}
		let end = self.prev_span().end.max(start);
		Ok(Program {
			items,
			span: Span::new(start, end),
		})
	}

	fn parse_macro_decl(&mut self) -> Result<MacroDecl, ParseError> {
		let start = self.expect(&TokenKind::KwMacro)?.start;
		let name = self.expect_ident()?;
		self.expect(&TokenKind::LParen)?;
		let mut params = Vec::new();
		if !self.check(&TokenKind::RParen) {
			loop {
				params.push(self.expect_ident()?);
				if !self.eat(&TokenKind::Comma) {
					break;
				}
			}
		}
		self.expect(&TokenKind::RParen)?;
		let body = self.parse_block()?;
		let span = Span::new(start, body.span.end);
		Ok(MacroDecl {
			name,
			params,
			body,
			span,
		})
	}

	fn parse_fn_decl(&mut self) -> Result<FnDecl, ParseError> {
		let ret_type = self.parse_type()?;
		let start = ret_type.span.start;
		let name = self.expect_ident()?;
		self.expect(&TokenKind::LParen)?;
		let mut params = Vec::new();
		if !self.check(&TokenKind::RParen) {
			loop {
				let ty = self.parse_type()?;
				let pname = self.expect_ident()?;
				let pspan = ty.span.merge(pname.span);
				params.push(Param {
					ty,
					name: pname,
					span: pspan,
				});
				if !self.eat(&TokenKind::Comma) {
					break;
				}
			}
		}
		self.expect(&TokenKind::RParen)?;

		let mut contracts = Vec::new();
		loop {
			let kind = if self.check(&TokenKind::KwRequires) {
				ContractKind::Requires
			} else if self.check(&TokenKind::KwEnsures) {
				ContractKind::Ensures
			} else {
				break;
			};
			let c_start = self.advance().span.start;
			self.expect(&TokenKind::LParen)?;
			let expr = self.parse_expr()?;
			let c_end = self.expect(&TokenKind::RParen)?.end;
			contracts.push(Contract {
				kind,
				expr,
				span: Span::new(c_start, c_end),
			});
		}

		let body = self.parse_block()?;
		let span = Span::new(start, body.span.end);
		Ok(FnDecl {
			ret_type,
			name,
			params,
			contracts,
			body,
			span,
		})
	}

	fn parse_type(&mut self) -> Result<TypeExpr, ParseError> {
		let start = self.span().start;
		match self.kind().clone() {
			TokenKind::KwI64 => {
				let sp = self.advance().span;
				Ok(TypeExpr {
					kind: TypeKind::I64,
					span: sp,
				})
			}
			TokenKind::KwUsize => {
				let sp = self.advance().span;
				Ok(TypeExpr {
					kind: TypeKind::Usize,
					span: sp,
				})
			}
			TokenKind::KwBool => {
				let sp = self.advance().span;
				Ok(TypeExpr {
					kind: TypeKind::Bool,
					span: sp,
				})
			}
			TokenKind::KwVoid => {
				let sp = self.advance().span;
				Ok(TypeExpr {
					kind: TypeKind::Void,
					span: sp,
				})
			}
			TokenKind::KwArena => {
				let sp = self.advance().span;
				Ok(TypeExpr {
					kind: TypeKind::Arena,
					span: sp,
				})
			}
			TokenKind::Star => {
				self.advance();
				let inner = self.parse_type()?;
				let span = Span::new(start, inner.span.end);
				Ok(TypeExpr {
					kind: TypeKind::Ptr(Box::new(inner)),
					span,
				})
			}
			TokenKind::LBracket => {
				self.advance();
				self.expect(&TokenKind::RBracket)?;
				let inner = self.parse_type()?;
				let span = Span::new(start, inner.span.end);
				Ok(TypeExpr {
					kind: TypeKind::Slice(Box::new(inner)),
					span,
				})
			}
			other => Err(ParseError::new(
				format!("expected type, found `{other}`"),
				self.span(),
			)),
		}
	}

	fn parse_block(&mut self) -> Result<Block, ParseError> {
		let start = self.expect(&TokenKind::LBrace)?.start;
		let mut stmts = Vec::new();
		let mut tail = None;

		while !self.check(&TokenKind::RBrace) {
			if self.check(&TokenKind::Eof) {
				return Err(ParseError::new(
					"unterminated block; expected `}`",
					self.span(),
				));
			}

			if self.looks_like_type() {
				stmts.push(Stmt::VarDecl(self.parse_var_decl()?));
			} else if self.check(&TokenKind::KwWhile) {
				stmts.push(Stmt::While(self.parse_while_stmt()?));
			} else {
				let expr = self.parse_expr()?;
				if self.eat(&TokenKind::Eq) {
					if !expr.is_lvalue() {
						return Err(ParseError::new("invalid assignment target", expr.span));
					}
					let value = self.parse_expr()?;
					let end = self.expect(&TokenKind::Semi)?.end;
					let span = Span::new(expr.span.start, end);
					stmts.push(Stmt::Assign(AssignStmt {
						target: expr,
						value,
						span,
					}));
				} else if self.eat(&TokenKind::Semi) {
					let span = Span::new(expr.span.start, self.prev_span().end);
					stmts.push(Stmt::Expr { expr, span });
				} else if self.check(&TokenKind::RBrace) {
					tail = Some(Box::new(expr));
					break;
				} else if matches!(expr.kind, ExprKind::If { .. }) {
					let span = expr.span;
					stmts.push(Stmt::Expr { expr, span });
				} else {
					return Err(ParseError::new(
						format!("expected `;` or `}}`, found `{}`", self.kind()),
						self.span(),
					));
				}
			}
		}

		let end = self.expect(&TokenKind::RBrace)?.end;
		Ok(Block {
			stmts,
			tail,
			span: Span::new(start, end),
		})
	}

	fn parse_var_decl(&mut self) -> Result<VarDecl, ParseError> {
		let ty = self.parse_type()?;
		let start = ty.span.start;
		let name = self.expect_ident()?;
		self.expect(&TokenKind::Eq)?;
		let init = self.parse_expr()?;
		let end = self.expect(&TokenKind::Semi)?.end;
		Ok(VarDecl {
			ty,
			name,
			init,
			span: Span::new(start, end),
		})
	}

	fn parse_while_stmt(&mut self) -> Result<WhileStmt, ParseError> {
		let start = self.expect(&TokenKind::KwWhile)?.start;
		self.expect(&TokenKind::LParen)?;
		let cond = self.parse_expr()?;
		self.expect(&TokenKind::RParen)?;

		let mut invariants = Vec::new();
		while self.check(&TokenKind::KwInvariant) {
			let inv_start = self.advance().span.start;
			self.expect(&TokenKind::LParen)?;
			let expr = self.parse_expr()?;
			let inv_end = self.expect(&TokenKind::RParen)?.end;
			invariants.push(Invariant {
				expr,
				span: Span::new(inv_start, inv_end),
			});
		}

		let body = self.parse_block()?;
		let span = Span::new(start, body.span.end);
		Ok(WhileStmt {
			cond,
			invariants,
			body,
			span,
		})
	}

	fn parse_expr(&mut self) -> Result<Expr, ParseError> {
		self.parse_expr_bp(0)
	}

	/// Pratt parser for expressions.
	fn parse_expr_bp(&mut self, min_bp: u8) -> Result<Expr, ParseError> {
		let mut lhs = self.parse_prefix()?;

		loop {
			// Postfix operators (highest precedence: 15)
			if min_bp <= 15 {
				match self.kind() {
					TokenKind::LParen => {
						self.advance();
						let args = self.parse_call_args()?;
						let end = self.expect(&TokenKind::RParen)?.end;
						let span = Span::new(lhs.span.start, end);
						lhs = Expr::new(
							ExprKind::Call {
								callee: Box::new(lhs),
								args,
							},
							span,
						);
						continue;
					}
					TokenKind::LBracket => {
						self.advance();
						let index = self.parse_expr()?;
						let end = self.expect(&TokenKind::RBracket)?.end;
						let span = Span::new(lhs.span.start, end);
						lhs = Expr::new(
							ExprKind::Index {
								target: Box::new(lhs),
								index: Box::new(index),
							},
							span,
						);
						continue;
					}
					TokenKind::Dot => {
						self.advance();
						let field = self.expect_ident()?;
						let span = lhs.span.merge(field.span);
						lhs = Expr::new(
							ExprKind::Field {
								target: Box::new(lhs),
								field,
							},
							span,
						);
						continue;
					}
					_ => {}
				}
			}

			// Infix binary operators
			let Some((op, l_bp, r_bp)) = infix_binding_power(self.kind()) else {
				break;
			};
			if l_bp < min_bp {
				break;
			}

			self.advance();
			let rhs = self.parse_expr_bp(r_bp)?;
			let span = lhs.span.merge(rhs.span);
			lhs = Expr::new(
				ExprKind::Binary {
					op,
					left: Box::new(lhs),
					right: Box::new(rhs),
				},
				span,
			);
		}

		Ok(lhs)
	}

	fn parse_prefix(&mut self) -> Result<Expr, ParseError> {
		let start = self.span().start;
		match self.kind().clone() {
			TokenKind::Int(val) => {
				let sp = self.advance().span;
				Ok(Expr::new(ExprKind::Literal(Literal::Int(val)), sp))
			}
			TokenKind::KwTrue => {
				let sp = self.advance().span;
				Ok(Expr::new(ExprKind::Literal(Literal::Bool(true)), sp))
			}
			TokenKind::KwFalse => {
				let sp = self.advance().span;
				Ok(Expr::new(ExprKind::Literal(Literal::Bool(false)), sp))
			}
			TokenKind::Str(s) => {
				let sp = self.advance().span;
				Ok(Expr::new(ExprKind::Literal(Literal::Str(s)), sp))
			}
			TokenKind::Ident(name) => {
				let sp = self.advance().span;
				let ident = Ident::new(name.clone(), sp);
				if self.eat(&TokenKind::Bang) {
					self.expect(&TokenKind::LParen)?;
					let args = self.parse_call_args()?;
					let end = self.expect(&TokenKind::RParen)?.end;
					Ok(Expr::new(
						ExprKind::MacroCall { name: ident, args },
						Span::new(start, end),
					))
				} else {
					Ok(Expr::new(ExprKind::Var(name), sp))
				}
			}
			TokenKind::KwIf => self.parse_if_expr(),
			TokenKind::LParen => {
				self.advance();
				let inner = self.parse_expr()?;
				let end = self.expect(&TokenKind::RParen)?.end;
				Ok(Expr::new(inner.kind, Span::new(start, end)))
			}
			TokenKind::Minus => {
				self.advance();
				let expr = self.parse_expr_bp(13)?;
				let span = Span::new(start, expr.span.end);
				Ok(Expr::new(
					ExprKind::Unary {
						op: UnaryOp::Neg,
						expr: Box::new(expr),
					},
					span,
				))
			}
			TokenKind::Bang => {
				self.advance();
				let expr = self.parse_expr_bp(13)?;
				let span = Span::new(start, expr.span.end);
				Ok(Expr::new(
					ExprKind::Unary {
						op: UnaryOp::Not,
						expr: Box::new(expr),
					},
					span,
				))
			}
			TokenKind::Star => {
				self.advance();
				let expr = self.parse_expr_bp(13)?;
				let span = Span::new(start, expr.span.end);
				Ok(Expr::new(
					ExprKind::Unary {
						op: UnaryOp::Deref,
						expr: Box::new(expr),
					},
					span,
				))
			}
			TokenKind::Amp => {
				self.advance();
				let expr = self.parse_expr_bp(13)?;
				let span = Span::new(start, expr.span.end);
				Ok(Expr::new(
					ExprKind::Unary {
						op: UnaryOp::AddrOf,
						expr: Box::new(expr),
					},
					span,
				))
			}
			other => Err(ParseError::new(
				format!("expected expression, found `{other}`"),
				self.span(),
			)),
		}
	}

	fn parse_if_expr(&mut self) -> Result<Expr, ParseError> {
		let start = self.expect(&TokenKind::KwIf)?.start;
		self.expect(&TokenKind::LParen)?;
		let cond = self.parse_expr()?;
		self.expect(&TokenKind::RParen)?;
		let then_block = self.parse_block()?;
		let mut end = then_block.span.end;

		let else_block = if self.eat(&TokenKind::KwElse) {
			let eb = if self.check(&TokenKind::KwIf) {
				let nested = self.parse_if_expr()?;
				let nspan = nested.span;
				Block {
					stmts: Vec::new(),
					tail: Some(Box::new(nested)),
					span: nspan,
				}
			} else {
				self.parse_block()?
			};
			end = eb.span.end;
			Some(eb)
		} else {
			None
		};

		Ok(Expr::new(
			ExprKind::If {
				cond: Box::new(cond),
				then_block,
				else_block,
			},
			Span::new(start, end),
		))
	}

	fn parse_call_args(&mut self) -> Result<Vec<Expr>, ParseError> {
		let mut args = Vec::new();
		if self.check(&TokenKind::RParen) {
			return Ok(args);
		}
		loop {
			let arg = if self.looks_like_type() {
				let ty = self.parse_type()?;
				let sp = ty.span;
				Expr::new(ExprKind::TypeArg(ty), sp)
			} else {
				self.parse_expr()?
			};
			args.push(arg);
			if !self.eat(&TokenKind::Comma) {
				break;
			}
		}
		Ok(args)
	}
}

fn infix_binding_power(kind: &TokenKind) -> Option<(BinaryOp, u8, u8)> {
	match kind {
		TokenKind::PipePipe => Some((BinaryOp::Or, 1, 2)),
		TokenKind::AmpAmp => Some((BinaryOp::And, 3, 4)),
		TokenKind::EqEq => Some((BinaryOp::Eq, 5, 6)),
		TokenKind::BangEq => Some((BinaryOp::Ne, 5, 6)),
		TokenKind::Lt => Some((BinaryOp::Lt, 7, 8)),
		TokenKind::LtEq => Some((BinaryOp::Le, 7, 8)),
		TokenKind::Gt => Some((BinaryOp::Gt, 7, 8)),
		TokenKind::GtEq => Some((BinaryOp::Ge, 7, 8)),
		TokenKind::Plus => Some((BinaryOp::Add, 9, 10)),
		TokenKind::Minus => Some((BinaryOp::Sub, 9, 10)),
		TokenKind::Star => Some((BinaryOp::Mul, 11, 12)),
		TokenKind::Slash => Some((BinaryOp::Div, 11, 12)),
		TokenKind::Percent => Some((BinaryOp::Mod, 11, 12)),
		_ => None,
	}
}
