use verum::ast::{Block, Expr, ExprKind, Item, Stmt};
use verum::lexer::tokenize;
use verum::macros::{MAX_RECURSION_DEPTH, expand_program};
use verum::parser::parse;

const CLAMP_VR: &str = r#"macro max_of(a, b) {
	if (a > b) { a } else { b }
}

[]i64 alloc_clamped(*Arena arena, usize len, i64 val, i64 limit)
	requires(len > 0)
	requires(limit >= 0)
	ensures(result.len == len)
{
	[]i64 buf = arena.alloc(i64, len);
	i64 clamped = if (val > limit) { limit } else { val };

	usize i = 0;
	while (i < len)
		invariant(i <= len)
	{
		buf[i] = max_of!(clamped, 0);
		i = i + 1;
	}

	buf
}
"#;

fn count_macro_calls_in_expr(expr: &Expr) -> usize {
	match &expr.kind {
		ExprKind::Literal(_) | ExprKind::Var(_) | ExprKind::TypeArg(_) => 0,
		ExprKind::Unary { expr, .. } => count_macro_calls_in_expr(expr),
		ExprKind::Binary { left, right, .. } => {
			count_macro_calls_in_expr(left) + count_macro_calls_in_expr(right)
		}
		ExprKind::If {
			cond,
			then_block,
			else_block,
		} => {
			count_macro_calls_in_expr(cond)
				+ count_macro_calls_in_block(then_block)
				+ else_block.as_ref().map_or(0, count_macro_calls_in_block)
		}
		ExprKind::Call { callee, args } => {
			count_macro_calls_in_expr(callee)
				+ args.iter().map(count_macro_calls_in_expr).sum::<usize>()
		}
		ExprKind::MacroCall { args, .. } => {
			1 + args.iter().map(count_macro_calls_in_expr).sum::<usize>()
		}
		ExprKind::Index { target, index } => {
			count_macro_calls_in_expr(target) + count_macro_calls_in_expr(index)
		}
		ExprKind::Field { target, .. } => count_macro_calls_in_expr(target),
		ExprKind::Block(block) => count_macro_calls_in_block(block),
	}
}

fn count_macro_calls_in_block(block: &Block) -> usize {
	let stmt_count: usize = block
		.stmts
		.iter()
		.map(|s| match s {
			Stmt::VarDecl(v) => count_macro_calls_in_expr(&v.init),
			Stmt::Assign(a) => {
				count_macro_calls_in_expr(&a.target) + count_macro_calls_in_expr(&a.value)
			}
			Stmt::While(w) => {
				count_macro_calls_in_expr(&w.cond)
					+ w.invariants
						.iter()
						.map(|inv| count_macro_calls_in_expr(&inv.expr))
						.sum::<usize>()
					+ count_macro_calls_in_block(&w.body)
			}
			Stmt::Expr { expr, .. } => count_macro_calls_in_expr(expr),
		})
		.sum();
	let tail_count = block.tail.as_deref().map_or(0, count_macro_calls_in_expr);
	stmt_count + tail_count
}

#[test]
fn expand_canonical_clamp_vr() {
	let tokens = tokenize(CLAMP_VR).expect("clamp.vr should lex");
	let pre_ast = parse(&tokens).expect("clamp.vr should parse");
	println!("Pre-Expansion AST:\n{}\n", pre_ast.to_sexpr());

	// Grab call-site span of `max_of!(clamped, 0)` before expansion.
	let call_site_span = match &pre_ast.items[1] {
		Item::Fn(f) => match &f.body.stmts[3] {
			Stmt::While(w) => match &w.body.stmts[0] {
				Stmt::Assign(a) => a.value.span,
				_ => panic!("expected assign"),
			},
			_ => panic!("expected while"),
		},
		_ => panic!("expected fn"),
	};

	let post_ast = expand_program(pre_ast).expect("clamp.vr should expand cleanly");
	let post_sexpr = post_ast.to_sexpr();
	println!("Post-Expansion AST:\n{}\n", post_sexpr);

	// Top-level macro_decl is stripped; only alloc_clamped remains.
	assert_eq!(post_ast.items.len(), 1);
	let Item::Fn(func) = &post_ast.items[0] else {
		panic!("expected Fn item");
	};
	assert_eq!(func.name.name, "alloc_clamped");

	// Zero MacroCall nodes remain anywhere in the AST.
	let total_macro_calls: usize = func
		.contracts
		.iter()
		.map(|c| count_macro_calls_in_expr(&c.expr))
		.sum::<usize>()
		+ count_macro_calls_in_block(&func.body);
	assert_eq!(total_macro_calls, 0);

	// `max_of!(clamped, 0)` expanded to `if (clamped > 0) { clamped } else { 0 }` with call-site span.
	assert!(
		post_sexpr.contains("(assign (index buf i) (if (> clamped 0) (block clamped) (block 0)))")
	);
	let Stmt::While(w) = &func.body.stmts[3] else {
		panic!("expected while");
	};
	let Stmt::Assign(a) = &w.body.stmts[0] else {
		panic!("expected assign");
	};
	assert_eq!(a.value.span, call_site_span);
}

#[test]
fn hygiene_alpha_renaming_prevents_collision() {
	let src = r#"
macro add_via_tmp(x, y) {
	i64 tmp = x + 1;
	tmp + y
}

i64 compute(i64 a) {
	i64 tmp = 10;
	add_via_tmp!(a, tmp)
}
"#;
	let tokens = tokenize(src).unwrap();
	let ast = parse(&tokens).unwrap();
	let expanded = expand_program(ast).unwrap();

	assert_eq!(
		expanded.to_sexpr(),
		"(program (fn compute i64 ((param i64 a)) (block (var i64 tmp 10) (block (var i64 tmp__m1 (+ a 1)) (+ tmp__m1 tmp)))))"
	);
}

#[test]
fn nested_and_chained_macro_calls() {
	let src = r#"
macro inc(x) { x + 1 }
macro double_inc(y) { inc!(inc!(y)) }

i64 test_nested(i64 n) {
	double_inc!(inc!(n))
}
"#;
	let tokens = tokenize(src).unwrap();
	let ast = parse(&tokens).unwrap();
	let expanded = expand_program(ast).unwrap();

	assert_eq!(
		expanded.to_sexpr(),
		"(program (fn test_nested i64 ((param i64 n)) (block (+ (+ (+ n 1) 1) 1))))"
	);
}

#[test]
fn macro_in_contracts_and_invariants() {
	let src = r#"
macro pos(v) { v > 0 }

i64 f(i64 n)
	requires(pos!(n))
	ensures(pos!(result))
{
	i64 i = n;
	while (i > 1)
		invariant(pos!(i))
	{
		i = i - 1;
	}
	i
}
"#;
	let tokens = tokenize(src).unwrap();
	let ast = parse(&tokens).unwrap();
	let expanded = expand_program(ast).unwrap();
	let sexpr = expanded.to_sexpr();
	assert!(sexpr.contains("(requires (> n 0))"));
	assert!(sexpr.contains("(ensures (> result 0))"));
	assert!(sexpr.contains("(invariant (> i 0))"));
}

#[test]
fn error_undefined_macro() {
	let src = "void f() { nope!(1); }";
	let tokens = tokenize(src).unwrap();
	let ast = parse(&tokens).unwrap();
	let err = expand_program(ast).unwrap_err();
	assert!(err.message.contains("undefined macro `nope`"));
	let start = src.find("nope").unwrap();
	assert_eq!(err.span.start, start);
}

#[test]
fn error_arity_mismatch() {
	let src = r#"
macro pair(a, b) { a + b }
i64 f() { pair!(1) }
"#;
	let tokens = tokenize(src).unwrap();
	let ast = parse(&tokens).unwrap();
	let err = expand_program(ast).unwrap_err();
	assert!(err.message.contains("expects 2 argument(s), found 1"));
	let start = src.find("pair!(1)").unwrap();
	assert_eq!(err.span.start, start);
}

#[test]
fn error_max_recursion_depth_exceeded() {
	let src = r#"
macro inf(x) { inf!(x) }
i64 f() { inf!(1) }
"#;
	let tokens = tokenize(src).unwrap();
	let ast = parse(&tokens).unwrap();
	let err = expand_program(ast).unwrap_err();
	assert!(
		err.message
			.contains(&format!("maximum recursion depth ({MAX_RECURSION_DEPTH})"))
	);
}
