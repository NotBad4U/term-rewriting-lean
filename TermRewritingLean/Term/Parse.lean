import TermRewritingLean.Term.Type
import TermRewritingLean.Utils.Parse

/-!
# Parsing terms

Port of the Haskell module `Data.Rewriting.Term.Parse`.
-/

namespace TermRewriting.Term

open TermRewriting.Parse

variable {u f v : Type}

/--
The recursive core of `parse`, driven by a fuel argument.  Every nesting level
consumes at least one character (an opening parenthesis), so the amount of
input left is a valid bound for the nesting depth; this makes the definition
structurally recursive, hence total.
-/
private def parseAux (fn : Parser u f) (var : Parser u v) : Nat → Parser u (Term f v)
  | 0 => failure
  | fuel + 1 =>
    (try' (do let x ← var; return Term.Var x)
     <|> (do
       let g ← fn
       let args ← par (sepBy (parseAux fn var fuel) (lex (char ','))) <|> pure []
       return Term.Fun g args))
    <?> "term"

/--
`parse fn var` is a parser for terms, where `fn` and `var` are parsers for
function symbols and variables, respectively.  The `var` parser has a higher
priority than the `fn` parser: whenever `var` succeeds, the token is treated
as a variable.

Note that the user has to take care of handling trailing white space in `fn`
and `var`.
-/
def parse (fn : Parser u f) (var : Parser u v) : Parser u (Term f v) := fun s =>
  parseAux fn var (s.input.size - s.pos + 1) s

/-- `parseFun ident` parses function symbols defined by `ident`. -/
def parseFun (id : Parser u String) : Parser u String :=
  lex id <?> "function symbol"

/--
`parseVar ident vars` parses variables as defined by `ident`, with the
additional requirement that the result is a member of `vars`.
-/
def parseVar (id : Parser u String) (xs : List String) : Parser u String :=
  (do
    let x ← lex id
    if xs.contains x then return x else failure)
  <?> "variable"

/--
Identifiers following the conventions of the ancient ASCII input format of the
termination competition.
-/
def identWST : Parser u String := ident "()," []

/--
`parseWST xs` is a parser for terms following the conventions of the ancient
ASCII input format of the termination competition: every character that is
neither white space nor one of `(`, `)` or `,` is considered a letter.  An
identifier is a non-empty sequence of letters, and it is treated as a variable
iff it is contained in `xs`.
-/
def parseWST (xs : List String) : Parser u (Term String String) :=
  parse (parseFun identWST) (parseVar identWST xs)

/--
`fromString xs s` parses a term from the string `s`, where the elements of
`xs` are considered variables.
-/
def fromString (xs : List String) (s : String) : Except Parse.Error (Term String String) :=
  runParser (parseWST xs) () s

/--
Like `fromString`, but the result lives in `IO`, which makes this function
useful for interactive testing.

```
#eval parseIO ["x","y"] "f(x,c)"   -- Fun "f" [Var "x", Fun "c" []]
```
-/
def parseIO (xs : List String) (s : String) : IO (Term String String) :=
  match fromString xs s with
  | .error err => throw (IO.userError s!"parse error at {err}")
  | .ok t => return t

end TermRewriting.Term
