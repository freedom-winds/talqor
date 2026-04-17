# tree-sitter-talqor

Initial Tree-sitter grammar for Talqor, kept aligned with `docs/spec/grammar.md` and the handwritten lexer/parser in `crates/talqor`.

This package is intentionally small:

- `grammar.js` defines the syntax.
- `queries/` contains basic highlight and fold queries.
- `corpus/` contains a few smoke-test examples.

It is a syntax-only starting point. Semantic validation still belongs to the Rust compiler.
