import TermRewritingLean.Term.Type

/-!
# Contexts

Port of the Haskell module `Data.Rewriting.Context.Type`.
-/

namespace TermRewriting

/-- A context: a term with exactly one hole. -/
inductive Ctxt (f v : Type) where
  /-- Hole -/
  | Hole : Ctxt f v
  /-- Non-empty context: a function symbol, the arguments to the left of the
  hole, the context below the hole, and the arguments to its right.

  This is the constructor Haskell calls `Ctxt`; it is renamed here because a
  constructor may not shadow the name of its own type inside the type's
  namespace. -/
  | Fun : f → List (Term f v) → Ctxt f v → List (Term f v) → Ctxt f v
  deriving Repr, BEq, Ord

instance {f v : Type} : Inhabited (Ctxt f v) := ⟨.Hole⟩

end TermRewriting
