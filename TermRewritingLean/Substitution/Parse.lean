import TermRewritingLean.Substitution.Type
import TermRewritingLean.Term.Parse
import TermRewritingLean.Utils.Parse

/-!
# Parsing substitutions

Port of the Haskell module `Data.Rewriting.Substitution.Parse`.
-/

namespace TermRewriting.Subst

open TermRewriting.Parse

variable {u f v : Type} [Ord v]

/-- Parse a single binding `x/t`. -/
def binding (fn : Parser u f) (var : Parser u v) : Parser u (v × Term f v) :=
  (do
    let x ← var
    let _ ← lex (char '/')
    let t ← Term.parse fn var
    return (x, t))
  <?> "binding"

/--
`parse fn var` is a parser for substitutions, written as a comma-separated
list of bindings `x/t` in parentheses.
-/
def parse (fn : Parser u f) (var : Parser u v) : Parser u (Subst f v) :=
  par (do
    let bs ← sepBy (binding fn var) (lex (char ','))
    return fromList bs)

/--
`fromString xs s` parses a substitution from `s`, where the elements of `xs`
are considered variables.
-/
def fromString (xs : List String) (s : String) :
    Except Parse.Error (Subst String String) :=
  let var := Term.parseVar (ident "(),{}/" []) xs
  let fn := Term.parseFun (ident "(),{}" [])
  runParser (parse fn var) () s

/-- Like `fromString`, but in `IO`, which is useful for interactive testing. -/
def parseIO (xs : List String) (s : String) : IO (Subst String String) :=
  match fromString xs s with
  | .error err => throw (IO.userError s!"parse error at {err}")
  | .ok t => return t

end TermRewriting.Subst
