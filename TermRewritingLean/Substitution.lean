import TermRewritingLean.Substitution.Type
import TermRewritingLean.Substitution.Ops
import TermRewritingLean.Substitution.Match
import TermRewritingLean.Substitution.Unify
import TermRewritingLean.Substitution.Pretty
import TermRewritingLean.Substitution.Parse

/-!
# Substitutions

Port of the Haskell module `Data.Rewriting.Substitution`.

Important operations: `Subst.gApply`, `Subst.apply`, `Subst.compose`.
-/
