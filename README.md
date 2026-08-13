# term-rewriting-lean

A Lean 4 port with Claude Opus 5 of the Haskell [`term-rewriting`](https://hackage.haskell.org/package/term-rewriting)
library: basic data types and functionality for first-order term rewriting.

The port covers the whole public API of the Haskell package — terms, positions,
contexts, rules, substitutions, matching, unification, rewriting strategies,
critical pairs and the WST termination-problem format, including the parsers
and pretty printers.  It has no dependencies beyond Lean core.

## Building

```bash
lake build
```

Run the demo program:

```bash
lake exe term-rewriting-lean
```

Run the test suite:

```bash
lake exe tests
```

## Browsing the API

`Search.lean` is a small Loogle-like declaration browser built on the Lean
environment.  It is not part of any build target and adds no dependencies; edit
the queries at the bottom of the file and run:

```bash
lake env lean Search.lean
```

| Query | Meaning |
| --- | --- |
| `#index` | every declaration in `TermRewriting`, with its type (426 of them) |
| `#index TermRewriting.Subst` | only declarations under that prefix |
| `#uses TermRewriting.Rule TermRewriting.Pos` | declarations whose *type* mentions all the given constants |
| `#named "unif"` | declarations whose name contains the substring |
