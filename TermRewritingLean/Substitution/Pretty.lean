import TermRewritingLean.Substitution.Type
import TermRewritingLean.Term.Pretty

/-!
# Pretty-printing substitutions

Port of the Haskell module `Data.Rewriting.Substitution.Pretty`.
-/

namespace TermRewriting

open Pretty

namespace Subst

variable {f v v' : Type} [Ord v]

/-- Pretty-print a generalised substitution. -/
def prettyGSubst (var : v → Doc) (fn : f → Doc) (var' : v' → Doc) (s : GSubst v f v') : Doc :=
  encloseSep (text "{") (text "}") (text ",")
    (s.toMap.toList.map fun (x, t) => var x ++ text "/" ++ Term.prettyTerm fn var' t)

/-- Pretty-print a substitution. -/
def prettySubst (fn : f → Doc) (var : v → Doc) (s : Subst f v) : Doc :=
  prettyGSubst var fn var s

end Subst

instance {f v v' : Type} [Ord v] [Pretty v] [Pretty f] [Pretty v'] : Pretty (GSubst v f v') where
  pretty := Subst.prettyGSubst pretty pretty pretty

end TermRewriting
