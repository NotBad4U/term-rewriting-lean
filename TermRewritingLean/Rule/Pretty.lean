import TermRewritingLean.Rule.Type
import TermRewritingLean.Term.Pretty

/-!
# Pretty-printing rules

Port of the Haskell module `Data.Rewriting.Rule.Pretty`.
-/

namespace TermRewriting

open Pretty

namespace Rule

variable {f v : Type}

/--
`prettyRule arr fn var` pretty-prints a rule, using `arr` for the arrow and
`fn`/`var` for function symbols and variables.
-/
def prettyRule (arr : Doc) (fn : f → Doc) (var : v → Doc) (r : Rule f v) : Doc :=
  let term := Term.prettyTerm fn var
  hang 2 (group (term r.lhs <+> arr </> term r.rhs))

end Rule

instance {f v : Type} [Pretty f] [Pretty v] : Pretty (Rule f v) where
  pretty := Rule.prettyRule (Pretty.text "->") pretty pretty

end TermRewriting
