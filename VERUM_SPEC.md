
# Verum Language Specification & Compiler Architecture (v0.1 MVP)

## 1. Overview
* **Name:** Verum (`.vr` file extension; Latin for *truth*).
* **Paradigm:** Expression-oriented, C-style systems language.
* **Type System:** Explicit static typing (no implicit coercions).
* **Memory Model:** Manual, lexical **Arena-based** allocation (no garbage collector, no borrow checker).
* **Core Features:** Compile-time AST macros and built-in **Formal Verification** (Design-by-Contract discharged to Z3 via SMT-LIB2).
* **Implementation Stack:**
	* **Host Language:** Rust (recommended for ADT-based ASTs and `z3` bindings).
	* **v1 Backend:** Transpile verified IR to C11 (fast path to native binaries and zero-friction ABI).

---

## 2. Syntax Rules
* **Functions:** C/Java-style prototypes (`ReturnType name(Type param, ...)`).
* **Variables & Assignments:** C-style declarations (`Type name = expr;`) and assignments (`name = expr;`).
* **Expression-Oriented Blocks:** Blocks `{ ... }` evaluate to their final expression if the trailing semicolon is omitted (e.g., `i64 x = if (a > b) { a } else { b };`).
* **Contracts:** Function signatures accept `requires(...)` (preconditions) and `ensures(...)` (postconditions, referencing `result`). Loops accept `invariant(...)`.
* **Macros:** Declared with `macro name(args...) { ... }` and invoked with a `!` suffix (`name!(args...)`) to disambiguate from function calls during parsing.

---

## 3. Canonical Example (`clamp.vr`)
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

---

## 4. Core EBNF Grammar (MVP)

```ebnf
program        = { macro_decl | fn_decl } ;

macro_decl     = "macro" IDENT "(" [ ident_list ] ")" block ;
fn_decl        = type IDENT "(" [ param_list ] ")" { contract } block ;
param_list     = param { "," param } ;
param          = type IDENT ;

contract       = ( "requires" | "ensures" ) "(" expr ")" ;
invariant      = "invariant" "(" expr ")" ;

type           = "i64" | "usize" | "bool" | "void" | "Arena"
               | "*" type
               | "[]" type ;

block          = "{" { stmt } [ expr ] "}" ;
stmt           = var_decl | assign_stmt | while_stmt | expr ";" ;
var_decl       = type IDENT "=" expr ";" ;
assign_stmt    = lvalue "=" expr ";" ;
while_stmt     = "while" "(" expr ")" { invariant } block ;

expr           = if_expr | binary_expr | call_expr | macro_call | literal | lvalue ;
if_expr        = "if" "(" expr ")" block [ "else" block ] ;
macro_call     = IDENT "!" "(" [ expr_list ] ")" ;

```

---

## 5. Compiler Pipeline

1. **Lexer (`src/lexer.rs`):** UTF-8 scanner emitting `Token`s with byte-offset `Span { start, end }` for diagnostics.
2. **Parser (`src/parser.rs`):** Recursive Descent for declarations/statements; **Pratt Parser** for expressions. Emits an untyped AST.
3. **Macro Expander (`src/macros.rs`):** Hygienic AST-to-AST substitution pass. Must run *before* type-checking and verification so Z3 verifies expanded code.
4. **Type & Region Checker (`src/typeck.rs`):** Enforces explicit static types and lexical arena lifetime bounds (prevents arena-allocated slices/pointers from escaping their owning `Arena` scope).
5. **Verification Condition Generator (`src/verify.rs`):** Computes Weakest Preconditions (WP) from contracts, loop invariants, and array indexing (`0 <= idx < buf.len`), encodes them in SMT-LIB2, and queries **Z3**. Fails compilation with a counterexample model if any VC is `SAT` (falsifiable).
6. **C11 Codegen (`src/codegen.rs`):** Emits C11 source with a minimal `verum_runtime.h` header providing the bump-allocator `Arena` struct and fat-pointer slice types (`struct { T* ptr; size_t len; }`).

---

## 6. Agent Implementation Milestones

* **M1 — Lexer & Parser:** Implement tokenization, AST definitions, Pratt expression parsing, and an S-expression AST pretty-printer. *Test:* Parse `clamp.vr` with zero errors.
* **M2 — Macro Expander:** Implement AST substitution for `macro_decl` / `macro_call`. *Test:* `max_of!(clamped, 0)` expands to `if (clamped > 0) { clamped } else { 0 }`.
* **M3 — Type Checker:** Implement symbol tables, lexical scoping, and explicit type validation. *Test:* Reject mismatched types and undefined symbols with `Span`-annotated errors.
* **M4 — Verification Pass (Z3):** Encode arithmetic, `requires`/`ensures`, `invariant`, and bounds checks into Z3. *Test:* Verify `clamp.vr` passes; verify removing `requires(len > 0)` triggers a Z3 counterexample.
* **M5 — C11 Codegen & Runtime:** Emit C11 + `verum_runtime.h` and invoke `cc`/`clang` to produce an executable. *Test:* Compile and run a `.vr` program allocating from an `Arena`.

