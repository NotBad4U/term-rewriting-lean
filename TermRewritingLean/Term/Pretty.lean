import TermRewritingLean.Term.Type
import TermRewritingLean.Utils.Pretty

/-!
# Pretty-printing terms

Port of the Haskell module `Data.Rewriting.Term.Pretty`.
-/

namespace TermRewriting

open Pretty

namespace Term

variable {f v : Type}

/--
Given a pretty printer `fn` for function symbols and a pretty printer `var`
for variables, `prettyTerm fn var` produces a pretty printer for terms.
-/
def prettyTerm (fn : f → Doc) (var : v → Doc) : Term f v → Doc
  | .Var x => var x
  | .Fun g ts =>
    fn g ++ encloseSep (text "(") (text ")") (text ",") (ts.map (prettyTerm fn var))

end Term

/--
The `Pretty` class of `ansi-wl-pprint`, i.e. "has a default pretty printer".
-/
class Pretty (α : Type) where
  /-- The default pretty printer for `α`. -/
  pretty : α → Pretty.Doc

export Pretty (pretty)

instance : Pretty String where pretty s := Pretty.text s
instance : Pretty Nat where pretty n := Pretty.int n
instance : Pretty Char where pretty c := Pretty.text (String.singleton c)
instance : Pretty Int where pretty n := Pretty.text (toString n)

instance {α β : Type} [Pretty α] [Pretty β] : Pretty (α ⊕ β) where
  pretty
    | .inl a => pretty a
    | .inr b => pretty b

instance {f v : Type} [Pretty f] [Pretty v] : Pretty (Term f v) where
  pretty := Term.prettyTerm pretty pretty

end TermRewriting
