# Verum

**Verum** (`.vr`; Latin for *truth*) is an expression-oriented, C-style systems programming language featuring explicit static typing, lexical arena-based memory management, hygienic AST macros, and built-in formal verification discharged to Z3.

See [VERUM_SPEC.md](VERUM_SPEC.md) for the full language specification, EBNF grammar, and compiler architecture.

## Language Highlights

- **C-style syntax, expression-oriented blocks:** Blocks `{ ... }` evaluate to their final expression when the trailing semicolon is omitted.
- **Explicit static types:** `i64`, `usize`, `bool`, `void`, `Arena`, pointers (`*T`), and fat-pointer slices (`[]T`) with no implicit coercions.
- **Lexical arena allocation:** Manual memory management via scoped `Arena`s without a garbage collector or borrow checker.
- **Hygienic AST macros:** Declared with `macro name(args...) { ... }` and invoked with `name!(args...)`.
- **Design-by-Contract:** Function `requires(...)` / `ensures(...)` clauses and loop `invariant(...)` clauses verified statically via SMT-LIB2 / Z3.

## Example (`clamp.vr`)

```verum
macro max_of(a, b) {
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
```

## Compiler Pipeline & Status

| Milestone | Phase | Module | Status |
| :--- | :--- | :--- | :--- |
| **M1** | Lexer & Parser | `src/lexer.rs`, `src/ast.rs`, `src/parser.rs` | Complete |
| **M2** | Macro Expander | `src/macros.rs` | Planned |
| **M3** | Type & Region Checker | `src/typeck.rs` | Planned |
| **M4** | Verification Condition Generator (Z3) | `src/verify.rs` | Planned |
| **M5** | C11 Codegen & Runtime | `src/codegen.rs` | Planned |

## Building & Testing

```sh
cargo test
cargo fmt --check
RUSTFLAGS="-D warnings" cargo test
```
