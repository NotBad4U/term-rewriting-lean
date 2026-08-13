import TermRewritingLean.Term.Type

/-!
# Rewrite rules

Port of the Haskell module `Data.Rewriting.Rule.Type`.
-/

namespace TermRewriting

/-- Rewrite rule with left-hand side and right-hand side. -/
structure Rule (f v : Type) where
  /-- Left-hand side. -/
  lhs : Term f v
  /-- Right-hand side. -/
  rhs : Term f v
  deriving Repr, BEq, Ord

instance {f v : Type} [Inhabited v] : Inhabited (Rule f v) := ⟨⟨default, default⟩⟩

namespace Rule

variable {f f' v v' : Type}

/-- Apply a term transformation to both sides of a rule. -/
def mapSides (fn : Term f v → Term f' v') (r : Rule f v) : Rule f' v' :=
  { lhs := fn r.lhs, rhs := fn r.rhs }

/-- Rename function symbols and variables in both sides of a rule. -/
def map (fn : f → f') (var : v → v') : Rule f v → Rule f' v' :=
  mapSides (Term.map fn var)

/--
`l ⟶ r` builds the rule with left-hand side `l` and right-hand side `r`.

This is the `-->` of the Haskell test suite; Lean cannot use `-->` as a token
because `--` starts a line comment.
-/
def arrow (l r : Term f v) : Rule f v := { lhs := l, rhs := r }

@[inherit_doc] infix:50 " ⟶ " => arrow

end Rule

end TermRewriting
