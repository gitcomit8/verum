use std::fmt;

use crate::span::Span;

/// A lexical token with its kind and byte-offset span.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Token {
	pub kind: TokenKind,
	pub span: Span,
}

impl Token {
	pub fn new(kind: TokenKind, span: Span) -> Self {
		Self { kind, span }
	}
}

/// All token kinds produced by the Verum lexer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
	// Type keywords
	KwI64,
	KwUsize,
	KwBool,
	KwVoid,
	KwArena,

	// Language keywords
	KwMacro,
	KwWhile,
	KwIf,
	KwElse,
	KwRequires,
	KwEnsures,
	KwInvariant,
	KwTrue,
	KwFalse,

	// Identifiers and literals
	Ident(String),
	Int(u64),
	Str(String),

	// Delimiters and punctuation
	LParen,
	RParen,
	LBrace,
	RBrace,
	LBracket,
	RBracket,
	Comma,
	Semi,
	Dot,

	// Operators
	Eq,
	EqEq,
	Bang,
	BangEq,
	Lt,
	LtEq,
	Gt,
	GtEq,
	Plus,
	Minus,
	Star,
	Slash,
	Percent,
	Amp,
	AmpAmp,
	PipePipe,

	// End of input
	Eof,
}

impl fmt::Display for TokenKind {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		match self {
			Self::KwI64 => write!(f, "i64"),
			Self::KwUsize => write!(f, "usize"),
			Self::KwBool => write!(f, "bool"),
			Self::KwVoid => write!(f, "void"),
			Self::KwArena => write!(f, "Arena"),
			Self::KwMacro => write!(f, "macro"),
			Self::KwWhile => write!(f, "while"),
			Self::KwIf => write!(f, "if"),
			Self::KwElse => write!(f, "else"),
			Self::KwRequires => write!(f, "requires"),
			Self::KwEnsures => write!(f, "ensures"),
			Self::KwInvariant => write!(f, "invariant"),
			Self::KwTrue => write!(f, "true"),
			Self::KwFalse => write!(f, "false"),
			Self::Ident(name) => write!(f, "{name}"),
			Self::Int(val) => write!(f, "{val}"),
			Self::Str(s) => write!(f, "\"{s}\""),
			Self::LParen => write!(f, "("),
			Self::RParen => write!(f, ")"),
			Self::LBrace => write!(f, "{{"),
			Self::RBrace => write!(f, "}}"),
			Self::LBracket => write!(f, "["),
			Self::RBracket => write!(f, "]"),
			Self::Comma => write!(f, ","),
			Self::Semi => write!(f, ";"),
			Self::Dot => write!(f, "."),
			Self::Eq => write!(f, "="),
			Self::EqEq => write!(f, "=="),
			Self::Bang => write!(f, "!"),
			Self::BangEq => write!(f, "!="),
			Self::Lt => write!(f, "<"),
			Self::LtEq => write!(f, "<="),
			Self::Gt => write!(f, ">"),
			Self::GtEq => write!(f, ">="),
			Self::Plus => write!(f, "+"),
			Self::Minus => write!(f, "-"),
			Self::Star => write!(f, "*"),
			Self::Slash => write!(f, "/"),
			Self::Percent => write!(f, "%"),
			Self::Amp => write!(f, "&"),
			Self::AmpAmp => write!(f, "&&"),
			Self::PipePipe => write!(f, "||"),
			Self::Eof => write!(f, "<eof>"),
		}
	}
}

/// Error emitted during lexical analysis.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LexError {
	pub message: String,
	pub span: Span,
}

impl LexError {
	pub fn new(message: impl Into<String>, span: Span) -> Self {
		Self {
			message: message.into(),
			span,
		}
	}
}

impl fmt::Display for LexError {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		write!(f, "lex error at {}: {}", self.span, self.message)
	}
}

impl std::error::Error for LexError {}

/// Tokenizes a UTF-8 Verum source string into a stream of `Token`s ending with `TokenKind::Eof`.
pub fn tokenize(input: &str) -> Result<Vec<Token>, LexError> {
	Lexer::new(input).tokenize()
}

struct Lexer<'a> {
	src: &'a str,
	pos: usize,
}

impl<'a> Lexer<'a> {
	fn new(src: &'a str) -> Self {
		Self { src, pos: 0 }
	}

	fn peek(&self) -> Option<char> {
		self.src[self.pos..].chars().next()
	}

	fn peek_second(&self) -> Option<char> {
		let mut chars = self.src[self.pos..].chars();
		chars.next()?;
		chars.next()
	}

	fn bump(&mut self) -> Option<char> {
		let ch = self.peek()?;
		self.pos += ch.len_utf8();
		Some(ch)
	}

	fn eat(&mut self, expected: char) -> bool {
		if self.peek() == Some(expected) {
			self.bump();
			true
		} else {
			false
		}
	}

	fn skip_whitespace_and_comments(&mut self) -> Result<(), LexError> {
		loop {
			while let Some(ch) = self.peek() {
				if ch.is_whitespace() {
					self.bump();
				} else {
					break;
				}
			}

			if self.peek() == Some('/') && self.peek_second() == Some('/') {
				while let Some(ch) = self.bump() {
					if ch == '\n' {
						break;
					}
				}
				continue;
			}

			if self.peek() == Some('/') && self.peek_second() == Some('*') {
				let start = self.pos;
				self.bump();
				self.bump();
				let mut depth = 1usize;
				while depth > 0 {
					match self.bump() {
						Some('/') if self.peek() == Some('*') => {
							self.bump();
							depth += 1;
						}
						Some('*') if self.peek() == Some('/') => {
							self.bump();
							depth -= 1;
						}
						Some(_) => {}
						None => {
							return Err(LexError::new(
								"unterminated block comment",
								Span::new(start, self.pos),
							));
						}
					}
				}
				continue;
			}

			break;
		}
		Ok(())
	}

	fn tokenize(&mut self) -> Result<Vec<Token>, LexError> {
		let mut tokens = Vec::new();
		loop {
			self.skip_whitespace_and_comments()?;
			let start = self.pos;
			let Some(ch) = self.bump() else {
				tokens.push(Token::new(TokenKind::Eof, Span::new(start, start)));
				break;
			};

			let kind = match ch {
				'(' => TokenKind::LParen,
				')' => TokenKind::RParen,
				'{' => TokenKind::LBrace,
				'}' => TokenKind::RBrace,
				'[' => TokenKind::LBracket,
				']' => TokenKind::RBracket,
				',' => TokenKind::Comma,
				';' => TokenKind::Semi,
				'.' => TokenKind::Dot,
				'+' => TokenKind::Plus,
				'-' => TokenKind::Minus,
				'*' => TokenKind::Star,
				'/' => TokenKind::Slash,
				'%' => TokenKind::Percent,
				'=' => {
					if self.eat('=') {
						TokenKind::EqEq
					} else {
						TokenKind::Eq
					}
				}
				'!' => {
					if self.eat('=') {
						TokenKind::BangEq
					} else {
						TokenKind::Bang
					}
				}
				'<' => {
					if self.eat('=') {
						TokenKind::LtEq
					} else {
						TokenKind::Lt
					}
				}
				'>' => {
					if self.eat('=') {
						TokenKind::GtEq
					} else {
						TokenKind::Gt
					}
				}
				'&' => {
					if self.eat('&') {
						TokenKind::AmpAmp
					} else {
						TokenKind::Amp
					}
				}
				'|' => {
					if self.eat('|') {
						TokenKind::PipePipe
					} else {
						return Err(LexError::new(
							"unexpected character '|'; expected '||'",
							Span::new(start, self.pos),
						));
					}
				}
				'"' => self.lex_string(start)?,
				c if c.is_ascii_digit() => self.lex_number(start, c)?,
				c if is_ident_start(c) => self.lex_ident_or_keyword(start),
				other => {
					return Err(LexError::new(
						format!("unexpected character '{other}'"),
						Span::new(start, self.pos),
					));
				}
			};

			tokens.push(Token::new(kind, Span::new(start, self.pos)));
		}
		Ok(tokens)
	}

	fn lex_ident_or_keyword(&mut self, start: usize) -> TokenKind {
		while let Some(ch) = self.peek() {
			if is_ident_continue(ch) {
				self.bump();
			} else {
				break;
			}
		}
		let word = &self.src[start..self.pos];
		match word {
			"i64" => TokenKind::KwI64,
			"usize" => TokenKind::KwUsize,
			"bool" => TokenKind::KwBool,
			"void" => TokenKind::KwVoid,
			"Arena" => TokenKind::KwArena,
			"macro" => TokenKind::KwMacro,
			"while" => TokenKind::KwWhile,
			"if" => TokenKind::KwIf,
			"else" => TokenKind::KwElse,
			"requires" => TokenKind::KwRequires,
			"ensures" => TokenKind::KwEnsures,
			"invariant" => TokenKind::KwInvariant,
			"true" => TokenKind::KwTrue,
			"false" => TokenKind::KwFalse,
			_ => TokenKind::Ident(word.to_string()),
		}
	}

	fn lex_number(&mut self, start: usize, first: char) -> Result<TokenKind, LexError> {
		let mut radix = 10;
		if first == '0' {
			match self.peek() {
				Some('x') | Some('X') => {
					self.bump();
					radix = 16;
				}
				Some('b') | Some('B') => {
					self.bump();
					radix = 2;
				}
				_ => {}
			}
		}

		let digit_start = if radix == 10 { start } else { self.pos };
		while let Some(ch) = self.peek() {
			if ch == '_' || ch.is_digit(radix) {
				self.bump();
			} else {
				break;
			}
		}

		let raw: String = self.src[digit_start..self.pos]
			.chars()
			.filter(|&c| c != '_')
			.collect();
		if raw.is_empty() {
			return Err(LexError::new(
				"expected digits in integer literal",
				Span::new(start, self.pos),
			));
		}

		let val = u64::from_str_radix(&raw, radix).map_err(|_| {
			LexError::new(
				"integer literal out of range for u64",
				Span::new(start, self.pos),
			)
		})?;
		Ok(TokenKind::Int(val))
	}

	fn lex_string(&mut self, start: usize) -> Result<TokenKind, LexError> {
		let mut out = String::new();
		loop {
			match self.bump() {
				Some('"') => return Ok(TokenKind::Str(out)),
				Some('\\') => {
					let esc = self.bump().ok_or_else(|| {
						LexError::new("unterminated string literal", Span::new(start, self.pos))
					})?;
					match esc {
						'n' => out.push('\n'),
						'r' => out.push('\r'),
						't' => out.push('\t'),
						'\\' => out.push('\\'),
						'"' => out.push('"'),
						'0' => out.push('\0'),
						other => {
							return Err(LexError::new(
								format!("unknown escape sequence '\\{other}'"),
								Span::new(start, self.pos),
							));
						}
					}
				}
				Some(c) => out.push(c),
				None => {
					return Err(LexError::new(
						"unterminated string literal",
						Span::new(start, self.pos),
					));
				}
			}
		}
	}
}

fn is_ident_start(ch: char) -> bool {
	ch == '_' || ch.is_ascii_alphabetic()
}

fn is_ident_continue(ch: char) -> bool {
	ch == '_' || ch.is_ascii_alphanumeric()
}
