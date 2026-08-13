import TermRewritingLean.Problem.Type
import TermRewritingLean.Term.Parse
import TermRewritingLean.Rules.Ops
import TermRewritingLean.Utils
import TermRewritingLean.Utils.Parse

/-!
# Parsing termination problems

Port of the Haskell module `Data.Rewriting.Problem.Parse`.

The Haskell parser runs in `ParsecT s ParserState (Either ProblemParseError)`,
so that it could in principle abort with a `ProblemParseError` from the base
monad.  No branch of the parser actually does that, so the Lean port uses a
plain parser with the problem as user state.  As in Haskell, only
`SomeParseError` and `FileReadError` are ever produced; the remaining
constructors exist for API compatibility.
-/

namespace TermRewriting.Problem

open TermRewriting.Parse

/-- The errors `fromString`/`fromFile` can report. -/
inductive ProblemParseError where
  /-- An error that does not fit any of the other cases. -/
  | UnknownParseError : String → ProblemParseError
  /-- A strategy that this parser does not support. -/
  | UnsupportedStrategy : String → ProblemParseError
  /-- The input file could not be read. -/
  | FileReadError : String → ProblemParseError
  /-- A declaration that this parser does not support. -/
  | UnsupportedDeclaration : String → ProblemParseError
  /-- A syntax error. -/
  | SomeParseError : Parse.Error → ProblemParseError
  deriving Repr

instance : ToString ProblemParseError where
  toString
    | .UnknownParseError s => s!"unknown parse error: {s}"
    | .UnsupportedStrategy s => s!"unsupported strategy: {s}"
    | .FileReadError s => s!"file read error: {s}"
    | .UnsupportedDeclaration s => s!"unsupported declaration: {s}"
    | .SomeParseError e => toString e

/-- The user state carried by the problem parser. -/
abbrev ParserState := Problem String String

/-- A parser for the WST problem format. -/
abbrev WSTParser (α : Type) := Parser ParserState α

/-- Modify the problem under construction. -/
def modifyProblem (fn : ParserState → ParserState) : WSTParser Unit := modifyState fn

/-- The variables declared so far. -/
def parsedVariables : WSTParser (List String) := do
  let p ← getState
  return p.variables

/-- Parse the body of a `VAR` block. -/
def varsP : WSTParser (List String) := many (lex (ident "()," []))

/-- Parse the body of a `SIG` block. -/
def signatureP : WSTParser (List (String × Nat)) :=
  many (par (do
    let f ← lex (ident "()," [])
    let ar ← lex (do
      let ds ← many1 digit
      match (String.ofList ds).toNat? with
      | some n => return n
      | none => failure)
    return (f, ar)))

/-- Parse a single equation `l == r`. -/
def equationP (vs : List String) : WSTParser (Rule String String) := do
  let l ← Term.parseWST vs
  let _ ← lex (string "==")
  let r ← Term.parseWST vs
  return { lhs := l, rhs := r }

/-- Parse the body of a `THEORY` block. -/
def theoryP : WSTParser (List (Theory String String)) :=
  many (par
    ((try' (do
        let vs ← parsedVariables
        let _ ← lex (string "EQUATIONS")
        let es ← many (equationP vs)
        return Theory.Equations es)
      <?> "EQUATIONS block")
     <|> (do
       let ids ← many1 (lex (ident "()," []))
       match ids with
       | x :: xs => return Theory.SymbolProperty x xs
       | [] => failure)))

/-- Parse the body of a `RULES` block. -/
def rulesP : WSTParser (RulesPair String String) := do
  let vs ← parsedVariables
  let rs ← many (do
    let l ← Term.parseWST vs
    let sep ← lex (try' (string "->=") <|> string "->")
    let r ← Term.parseWST vs
    return (sep == "->", ({ lhs := l, rhs := r } : Rule String String)))
  let (s, w) := rs.partition (fun p => p.1)
  return { strictRules := s.map (·.2), weakRules := w.map (·.2) }

/-- Parse the body of a `STRATEGY` block. -/
def strategyP : WSTParser Strategy :=
  (do let _ ← string "INNERMOST"; return Strategy.Innermost)
  <|> (do let _ ← string "OUTERMOST"; return Strategy.Outermost)

/-- Parse the body of a `STARTTERM` block. -/
def starttermsP : WSTParser StartTerms :=
  (do let _ ← string "CONSTRUCTOR-BASED"; return StartTerms.BasicTerms)
  <|> (do let _ ← string "FULL"; return StartTerms.AllTerms)

/--
Parse a comment: balanced parentheses and arbitrary other characters.  The
fuel argument bounds the nesting depth by the amount of input left; every
recursive call is preceded by consuming at least one character.
-/
def commentAux : Nat → WSTParser String
  | 0 => pure ""
  | fuel + 1 =>
    (do
      let _ ← char '('
      let pre ← commentAux fuel
      let _ ← char ')'
      let suf ← commentAux fuel
      return "(" ++ pre ++ ")" ++ suf)
    <|> (do
      let ids ← many1 (noneOf "()")
      let rest ← commentAux fuel
      return String.ofList ids ++ rest)
    <|> pure ""

/-- Parse a comment. -/
def commentP : WSTParser String := fun s => commentAux (s.input.size - s.pos + 1) s

private def maybeAppend {α : Type} (fld : ParserState → Option (List α)) (e : List α)
    (p : ParserState) : Option (List α) :=
  some ((fld p).getD [] ++ e)

private def decl {α : Type} (name : String) (p : WSTParser α)
    (fn : α → ParserState → ParserState) : WSTParser Unit :=
  (try' (par (do
    let _ ← lex (string name)
    let r ← p
    modifyProblem (fn r))))
  <?> (name ++ " block")

/-- Parse a complete problem. -/
def parseProblem : WSTParser (Problem String String) := do
  let _ ← spaces
  let _ ← many1
    (   decl "VAR" varsP (fun e p => { p with variables := Utils.union e p.variables })
    <|> decl "THEORY" theoryP (fun e p => { p with theory := maybeAppend (·.theory) e p })
    <|> decl "SIG" signatureP (fun e p => { p with signature := maybeAppend (·.signature) e p })
    <|> decl "RULES" rulesP (fun e p =>
          { p with rules := e, symbols := Rules.funsDL (allRules e) [] })
    <|> decl "STRATEGY" strategyP (fun e p => { p with strategy := e })
    <|> decl "STARTTERM" starttermsP (fun e p => { p with startTerms := e })
    <|> (decl "COMMENT" commentP (fun e p => { p with comment := some ((p.comment.getD "") ++ e) })
         <?> "comment")
    <|> ((do
           let e ← par commentP
           modifyProblem (fun p => { p with comment := some ((p.comment.getD "") ++ e) }))
         <?> "comment"))
  let _ ← eof
  getState

/--
Parse a problem from a character stream, reporting `sourceName` in error
messages.
-/
def fromCharStream (sourceName : String) (input : String) :
    Except ProblemParseError (Problem String String) :=
  match runParser parseProblem ({} : ParserState) input with
  | .ok p => .ok p
  | .error e =>
    .error (.SomeParseError { e with messages := e.messages ++ [s!"in {sourceName}"] })

/-- Parse a problem from a string. -/
def fromString (input : String) : Except ProblemParseError (Problem String String) :=
  fromCharStream "supplied string" input

/-- Parse a problem from a file. -/
def fromFile (file : System.FilePath) :
    IO (Except ProblemParseError (Problem String String)) := do
  try
    let contents ← IO.FS.readFile file
    return fromCharStream s!"<file {file}>" contents
  catch e =>
    return .error (.FileReadError (toString e))

/-- Parse a problem from a string, throwing in `IO` on failure. -/
def parseIO (input : String) : IO (Problem String String) :=
  match fromString input with
  | .error err => throw (IO.userError s!"following error occured: {err}")
  | .ok p => return p

/-- Parse a problem from a file, throwing in `IO` on failure. -/
def parseFileIO (file : System.FilePath) : IO (Problem String String) := do
  match ← fromFile file with
  | .error err => throw (IO.userError s!"following error occured: {err}")
  | .ok p => return p

end TermRewriting.Problem
