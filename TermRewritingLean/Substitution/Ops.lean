import TermRewritingLean.Substitution.Type
import TermRewritingLean.Rule.Type
import TermRewritingLean.Context.Type

/-!
# Operations on substitutions

Port of the Haskell module `Data.Rewriting.Substitution.Ops`.
-/

namespace TermRewriting.Subst

open Std

variable {f v v' : Type} [Ord v]

/--
Apply a substitution, assuming that it is the identity on variables not
mentioned in the substitution.
-/
def apply (s : Subst f v) (t : Term f v) : Term f v :=
  Term.fold (fun x => s.toMap.getD x (.Var x)) .Fun t

/--
Lifting of `apply` to rules: applies the given substitution to left- and
right-hand side.
-/
def applyRule (s : Subst f v) (r : Rule f v) : Rule f v :=
  { lhs := apply s r.lhs, rhs := apply s r.rhs }

/-- Lifting of `apply` to contexts. -/
def applyCtxt (s : Subst f v) : Ctxt f v → Ctxt f v
  | .Hole => .Hole
  | .Fun g ts1 c ts2 =>
    .Fun g (ts1.map (apply s)) (applyCtxt s c) (ts2.map (apply s))

/--
Apply a substitution, assuming that it is total.  If the term contains a
variable not defined by the substitution, return `none`.
-/
def gApply (s : GSubst v f v') (t : Term f v) : Option (Term f v') :=
  Term.fold (fun x => s.toMap.get? x) (fun g ts => (ts.mapM id).map (Term.Fun g)) t

/--
Compose substitutions.  We have

> `apply (compose s1 s2) t = apply s1 (apply s2 t)`
-/
def compose (s s' : Subst f v) : Subst f v :=
  fromMap (TreeMap.mergeWith (fun _ l _ => l) (s'.toMap.map fun _ t => apply s t) s.toMap)

/--
Merge two substitutions.  The operation fails if some variable is mapped to
different terms by the substitutions.
-/
def merge [BEq f] [BEq v'] (s s' : GSubst v f v') : Option (GSubst v f v') :=
  if s.toMap.all (fun x t => match s'.toMap.get? x with
                             | some t' => t == t'
                             | none => true) then
    some (fromMap (TreeMap.mergeWith (fun _ l _ => l) s.toMap s'.toMap))
  else
    none

end TermRewriting.Subst
