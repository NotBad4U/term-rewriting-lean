# Module map

The Lean module structure mirrors the Haskell one; the `Data.Rewriting` prefix
becomes `TermRewritingLean`, and the Lean namespace root is `TermRewriting`.

| Haskell module | Lean module | Lean namespace |
| --- | --- | --- |
| `Data.Rewriting.Utils` | `TermRewritingLean.Utils` | `TermRewriting.Utils` |
| `Data.Rewriting.Utils.Parse` | `TermRewritingLean.Utils.Parse` | `TermRewriting.Parse` |
| — (`ansi-wl-pprint`) | `TermRewritingLean.Utils.Pretty` | `TermRewriting.Pretty` |
| `Data.Rewriting.Pos` | `TermRewritingLean.Pos` | `TermRewriting.Pos` |
| `Data.Rewriting.Term.Type` | `TermRewritingLean.Term.Type` | `TermRewriting.Term` |
| `Data.Rewriting.Term.Ops` | `TermRewritingLean.Term.Ops` | `TermRewriting.Term` |
| `Data.Rewriting.Term.Pretty` | `TermRewritingLean.Term.Pretty` | `TermRewriting.Term` |
| `Data.Rewriting.Term.Parse` | `TermRewritingLean.Term.Parse` | `TermRewriting.Term` |
| `Data.Rewriting.Term` | `TermRewritingLean.Term` | — |
| `Data.Rewriting.Context.Type` | `TermRewritingLean.Context.Type` | `TermRewriting.Ctxt` |
| `Data.Rewriting.Context.Ops` | `TermRewritingLean.Context.Ops` | `TermRewriting.Ctxt` |
| `Data.Rewriting.Context` | `TermRewritingLean.Context` | — |
| `Data.Rewriting.Rule.Type` | `TermRewritingLean.Rule.Type` | `TermRewriting.Rule` |
| `Data.Rewriting.Rule.Ops` | `TermRewritingLean.Rule.Ops` | `TermRewriting.Rule` |
| `Data.Rewriting.Rule.Pretty` | `TermRewritingLean.Rule.Pretty` | `TermRewriting.Rule` |
| `Data.Rewriting.Rule` | `TermRewritingLean.Rule` | — |
| `Data.Rewriting.Substitution.Type` | `TermRewritingLean.Substitution.Type` | `TermRewriting.Subst` |
| `Data.Rewriting.Substitution.Ops` | `TermRewritingLean.Substitution.Ops` | `TermRewriting.Subst` |
| `Data.Rewriting.Substitution.Match` | `TermRewritingLean.Substitution.Match` | `TermRewriting.Subst` |
| `Data.Rewriting.Substitution.Unify` | `TermRewritingLean.Substitution.Unify` | `TermRewriting.Subst` |
| `Data.Rewriting.Substitution.Pretty` | `TermRewritingLean.Substitution.Pretty` | `TermRewriting.Subst` |
| `Data.Rewriting.Substitution.Parse` | `TermRewritingLean.Substitution.Parse` | `TermRewriting.Subst` |
| `Data.Rewriting.Substitution` | `TermRewritingLean.Substitution` | — |
| `Data.Rewriting.Rules.Rewrite` | `TermRewritingLean.Rules.Rewrite` | `TermRewriting.Rules` |
| `Data.Rewriting.Rules.Ops` | `TermRewritingLean.Rules.Ops` | `TermRewriting.Rules` |
| `Data.Rewriting.Rules` | `TermRewritingLean.Rules` | — |
| `Data.Rewriting.CriticalPair.Type` | `TermRewritingLean.CriticalPair.Type` | `TermRewriting` (`CP`) |
| `Data.Rewriting.CriticalPair.Ops` | `TermRewritingLean.CriticalPair.Ops` | `TermRewriting.CriticalPair` |
| `Data.Rewriting.CriticalPair` | `TermRewritingLean.CriticalPair` | — |
| `Data.Rewriting.Problem.Type` | `TermRewritingLean.Problem.Type` | `TermRewriting.Problem` |
| `Data.Rewriting.Problem.Parse` | `TermRewritingLean.Problem.Parse` | `TermRewriting.Problem` |
| `Data.Rewriting.Problem.Pretty` | `TermRewritingLean.Problem.Pretty` | `TermRewriting.Problem` |
| `Data.Rewriting.Problem` | `TermRewritingLean.Problem` | — |

`src/Data/Rewriting/Signature.hs` is **not** ported: it is not listed in the
cabal file, is not valid Haskell, and only sketches possible designs for
signatures in comments.

## How Haskell abstractions were translated

| Haskell | Lean |
| --- | --- |
| `data Term f v = Var v \| Fun f [Term f v]` | `inductive Term (f v : Type)` with the same constructors |
| `deriving (Eq, Ord, Show)` | `deriving BEq, Ord, Repr` (Lean's `Ord`/`BEq` follow the same constructor/field/list order as GHC's derived instances) |
| `type Pos = [Int]` with `p >= 0` guards | `abbrev Pos := List Nat` — the guards become unnecessary |
| `Either v f` (`root`) and `Either v v'` (critical pairs) | `v ⊕ f` / `v ⊕ v'`, with an `Ord (α ⊕ β)` instance matching GHC's derived one |
| `Data.Map` (`Ord` keys) | `Std.TreeMap … compare` (also ordered, so iteration order and pretty-printing match) |
| `Data.MultiSet` / `Data.Set` | `TermRewriting.MultiSet` / `TermRewriting.VarSet`, thin layers over `Std.TreeMap` |
| difference lists (`varsDL`, `funsDL`) | kept as-is — they are just functions |
| `parsec` | `TermRewriting.Parse`, a small Parsec-compatible combinator library (consumed-input tracking, `try`, user state) |
| `ansi-wl-pprint` (`Doc`) | `Std.Format`, wrapped by `TermRewriting.Pretty` with the same combinator names |
| `union-find-array` + `ST` (unification) | an array-based union-find threaded through `StateM` |
| `Maybe`, `Either e` | `Option`, `Except e` |
| `MonadFail` pattern matches in list/parser do-blocks | explicit `match … | … => failure` |

Naming had to change in a few places, always for a Lean-specific reason:

* `Substitution.match` → `Subst.matchTerm` (`match` is a Lean keyword);
* the `Ctxt` constructor of `Ctxt` → `Ctxt.Fun` (a constructor may not shadow
  its own type inside the type's namespace);
* the test suite's `-->` rule constructor → `⟶` (`--` starts a Lean comment);
* the parsers in `Problem.Parse` are suffixed with `P` (`rulesP`, `theoryP`, …)
  because `Problem` already has fields with those names.

`Data.Rewriting.Substitution.Type.toMap` is the structure projection
`GSubst.toMap`, so `s.toMap` works for both `Subst` and `GSubst` values.

## Deliberate behavioural notes

* **Rewriting strategies.** Haskell defines `fullRewrite`, `outerRewrite` and
  `innerRewrite` by recursion *through* the higher-order combinator `nested`,
  which Lean's termination checker cannot see through.  The three share one
  structurally recursive traversal, `Rules.rewriteWith`, parameterised by a
  `Rules.Order`.  `nested` and `listContexts` are still exported and behave
  exactly as in Haskell.  The results (order and content) are unchanged.
* **Unification.** `Subst.unify` reproduces the union-find algorithm of the
  Haskell version, including the fact that the resulting substitution binds
  *every* variable it encountered (possibly to itself), while `Subst.unifyRef`
  binds only the variables it actually solved.  The test suite checks that the
  two agree in the same sense the Haskell test suite does.
  A few definitions in `Substitution.Unify` are `partial`: termination of
  first-order unification needs a lexicographic measure whose formalisation is
  a substantial proof effort, and the graph traversals terminate because of
  union-find invariants rather than structurally.  There is no `sorry`,
  `admit`, or unimplemented function anywhere in the port.
* **Pretty printing.** `Std.Format` has no `align` and no ANSI support, so
  `ansi-wl-pprint`'s `align` is the identity here and `underline` emits plain
  text.  `encloseSep` never breaks lines, which makes terms, rules and
  substitutions render exactly like the *flat* rendering of the Haskell
  version (`f(x,y)`, and `c()` for a constant, as in the original).
* **Problem parser.** The Haskell parser runs over `Either ProblemParseError`
  so that it could abort from the base monad; no branch ever does, so the Lean
  port uses a plain parser.  As in Haskell, only `SomeParseError` and
  `FileReadError` are ever produced.
* **Substitution syntax.** As in the Haskell library, `Subst.fromString` reads
  bindings in *parentheses* (`(x/f(y), y/c)`) while `Subst.prettySubst` writes
  them in *braces* (`{x/f(y),y/c()}`).  This asymmetry is preserved.

## Tests

`Tests/` ports the Haskell `test/` directory:

| Haskell | Lean |
| --- | --- |
| `test/Arbitrary.hs` | `Tests/Arbitrary.lean` (plus `Tests/Gen.lean`, a miniature QuickCheck) |
| `test/Samples.hs` | `Tests/Samples.lean` |
| `test/Pos.hs` | `Tests/Pos.lean` |
| `test/Term.hs` | `Tests/Term.lean` |
| `test/Rule.hs` | `Tests/Rule.lean` |
| `test/Substitution.hs` | `Tests/Substitution.lean` |
| `test/CriticalPair.hs` | `Tests/CriticalPair.lean` |
| `test/Main.hs` | `Tests/Main.lean` |

QuickCheck and HUnit are unavailable, so `Tests/Gen.lean` provides a
deterministic SplitMix64 generator, a sized `Gen` monad and a driver that
reports the first counterexample; HUnit assertions become `assertEqual` /
`assertBool` test cases.

Two files have no Haskell counterpart:

* `Tests/Extra.lean` covers what the Haskell suite does not test at all —
  contexts, the term and problem parsers, the pretty printers, the WST format,
  and the utility helpers.
* `Tests/DocExamples.lean` checks every `>>>` example from the Haskell
  haddocks with `#guard`, i.e. at compile time.
