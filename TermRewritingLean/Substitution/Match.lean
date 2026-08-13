import TermRewritingLean.Substitution.Type

/-!
# Matching

Port of the Haskell module `Data.Rewriting.Substitution.Match`.

Haskell's `match` is called `matchTerm` here, because `match` is a Lean
keyword.
-/

namespace TermRewriting.Subst

open Std

variable {f v v' : Type} [Ord v]

section

variable [BEq f] [BEq v']

private abbrev MatchMap (f v v' : Type) [Ord v] := TreeMap v (Term f v') compare

mutual

private def matchAux : Term f v → Term f v' → MatchMap f v v' → Option (MatchMap f v v')
  | .Var x, u, m =>
    match m.get? x with
    | none    => some (m.insert x u)
    | some u' => if u == u' then some m else none
  | .Fun g ts, .Fun g' us, m =>
    if g == g' && ts.length == us.length then matchListAux ts us m else none
  | .Fun _ _, .Var _, _ => none

private def matchListAux :
    List (Term f v) → List (Term f v') → MatchMap f v v' → Option (MatchMap f v v')
  | t :: ts, u :: us, m => matchAux t u m >>= matchListAux ts us
  | _, _, m => some m

end

/--
Match two terms.  If matching succeeds, return the resulting substitution.
We have the following property:

> `matchTerm t u = some s` implies `apply s t = gApply s t = some u`

(This is Haskell's `Data.Rewriting.Substitution.Match.match`.)
-/
def matchTerm (t : Term f v) (u : Term f v') : Option (GSubst v f v') :=
  (matchAux t u TreeMap.empty).map fromMap

end

end TermRewriting.Subst
