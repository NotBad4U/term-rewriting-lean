/-!
# Parser combinators

Port of the Haskell module `Data.Rewriting.Utils.Parse`.

The Haskell library builds its parsers on top of `parsec`.  Lean's core
library has no parser-combinator package, so this module provides a small
Parsec-compatible one.  The pieces that matter for the port are faithfully
reproduced:

* a parser reports whether it *consumed input*;
* `p <|> q` only tries `q` when `p` failed **without** consuming input;
* `try p` turns a consuming failure of `p` into a non-consuming one;
* user state is threaded through the parser and rolled back by backtracking.

Every combinator here is total: the looping combinators (`many`, `many1`,
`sepBy`, …) are driven by a fuel argument derived from the amount of input
that is still available, which is a strict upper bound on the number of
iterations that can make progress.
-/

namespace TermRewriting.Parse

/-- The parser state: the input, the current offset and the user state. -/
structure State (u : Type) where
  input : Array Char
  pos   : Nat
  user  : u
  deriving Inhabited

/-- A parse error: the offset at which it occurred plus a description. -/
structure Error where
  pos      : Nat := 0
  expected : List String := []
  messages : List String := []
  deriving Inhabited, Repr, BEq, DecidableEq

/-- The result of running a parser. -/
inductive Result (u α : Type) where
  | ok    (consumed : Bool) (val : α) (state : State u)
  | error (consumed : Bool) (err : Error)

instance {u α : Type} : Inhabited (Result u α) := ⟨.error false default⟩

/--
A parser over a character array, with user state `u`, producing an `α`.
-/
def Parser (u α : Type) := State u → Result u α

instance {u α : Type} : Inhabited (Parser u α) := ⟨fun _ => default⟩

namespace Error

/-- Combine two errors, keeping the one that got further; merge on ties. -/
def merge (e e' : Error) : Error :=
  if e.pos > e'.pos then e
  else if e'.pos > e.pos then e'
  else { pos := e.pos
       , expected := (e.expected ++ e'.expected).eraseDups
       , messages := (e.messages ++ e'.messages).eraseDups }

/-- Line and column (both 1-based) of an offset in the given input. -/
def lineCol (input : Array Char) (pos : Nat) : Nat × Nat := Id.run do
  let mut line := 1
  let mut col := 1
  for i in [0:min pos input.size] do
    if input[i]! == '\n' then
      line := line + 1
      col := 1
    else
      col := col + 1
  return (line, col)

/-- Render an error the way `parsec` roughly would. -/
def render (e : Error) (input : Array Char) : String :=
  let (l, c) := lineCol input e.pos
  let expected :=
    if e.expected.isEmpty then "" else "\nexpecting " ++ String.intercalate ", " e.expected
  let messages :=
    if e.messages.isEmpty then "" else "\n" ++ String.intercalate "\n" e.messages
  s!"(line {l}, column {c})" ++ messages ++ expected

instance : ToString Error where
  toString e :=
    let expected :=
      if e.expected.isEmpty then "" else " expecting " ++ String.intercalate ", " e.expected
    let messages :=
      if e.messages.isEmpty then "" else " " ++ String.intercalate "; " e.messages
    s!"parse error at offset {e.pos}" ++ messages ++ expected

end Error

variable {u α β γ : Type}

instance : Monad (Parser u) where
  pure a := fun s => .ok false a s
  bind p q := fun s =>
    match p s with
    | .error c e => .error c e
    | .ok c a s' =>
      match q a s' with
      | .ok c' b s''  => .ok (c || c') b s''
      | .error c' e   => .error (c || c') e

instance : Alternative (Parser u) where
  failure := fun s => .error false { pos := s.pos }
  orElse p q := fun s =>
    match p s with
    | .error false e =>
      match (q ()) s with
      | .error false e' => .error false (e.merge e')
      | r => r
    | r => r

/-- `try p` behaves like `p` but never reports having consumed input on failure. -/
def try' (p : Parser u α) : Parser u α := fun s =>
  match p s with
  | .error _ e => .error false e
  | r => r

/-- `p <?> msg` replaces the "expected" part of a non-consuming failure of `p`. -/
def label (p : Parser u α) (msg : String) : Parser u α := fun s =>
  match p s with
  | .error false e => .error false { e with expected := [msg] }
  | r => r

@[inherit_doc] infixl:0 " <?> " => label

/-! ## Primitives -/

/-- Fail with an explicit message. -/
def fail (msg : String) : Parser u α := fun s =>
  .error false { pos := s.pos, messages := [msg] }

/-- Succeed only if the condition holds; used to encode `Control.Monad.guard`. -/
def guardP (b : Bool) : Parser u Unit := fun s =>
  if b then .ok false () s else .error false { pos := s.pos }

/-- The current user state. -/
def getState : Parser u u := fun s => .ok false s.user s

/-- Replace the user state. -/
def setState (x : u) : Parser u Unit := fun s => .ok false () { s with user := x }

/-- Modify the user state. -/
def modifyState (f : u → u) : Parser u Unit := fun s =>
  .ok false () { s with user := f s.user }

/-- The current offset. -/
def getPosition : Parser u Nat := fun s => .ok false s.pos s

/-- Consume a single character satisfying the predicate. -/
def satisfy (f : Char → Bool) : Parser u Char := fun s =>
  if h : s.pos < s.input.size then
    let c := s.input[s.pos]
    if f c then .ok true c { s with pos := s.pos + 1 }
    else .error false { pos := s.pos }
  else .error false { pos := s.pos, messages := ["unexpected end of input"] }

/-- Consume the given character. -/
def char (c : Char) : Parser u Char := satisfy (· == c) <?> s!"'{c}'"

/-- Consume any character. -/
def anyChar : Parser u Char := satisfy (fun _ => true)

/-- Consume a character not in the given string. -/
def noneOf (cs : String) : Parser u Char := satisfy (fun c => !cs.contains c)

/-- Consume a character in the given string. -/
def oneOf (cs : String) : Parser u Char := satisfy (fun c => cs.contains c)

/-- Consume a decimal digit. -/
def digit : Parser u Char := satisfy Char.isDigit <?> "digit"

/--
Consume the given string.  Like `parsec`'s `string` this is **not** atomic:
a partial match consumes input.  Wrap it in `try'` when that matters.
-/
def string (str : String) : Parser u String := fun s => Id.run do
  let cs := str.toList
  let mut pos := s.pos
  for c in cs do
    if h : pos < s.input.size then
      if s.input[pos] == c then
        pos := pos + 1
      else
        return .error (pos > s.pos) { pos := pos, expected := [s!"\"{str}\""] }
    else
      return .error (pos > s.pos) { pos := pos, expected := [s!"\"{str}\""] }
  return .ok (pos > s.pos) str { s with pos := pos }

/-- Succeed only at the end of the input. -/
def eof : Parser u Unit := fun s =>
  if s.pos < s.input.size then
    .error false { pos := s.pos, expected := ["end of input"] }
  else .ok false () s

/-! ## Looping combinators

All of these are driven by a fuel argument bounded by the amount of input
left, so they are structurally recursive and hence total. -/

private def manyAux (p : Parser u α) : Nat → Bool → List α → Parser u (List α)
  | 0, consumed, acc => fun s => .ok consumed acc.reverse s
  | fuel + 1, consumed, acc => fun s =>
    match p s with
    | .ok true a s'   => manyAux p fuel true (a :: acc) s'
    | .ok false a s'  => .ok consumed (a :: acc).reverse s'
    | .error true e   => .error true e
    | .error false _  => .ok consumed acc.reverse s

/-- Zero or more occurrences of `p`. -/
def many (p : Parser u α) : Parser u (List α) := fun s =>
  manyAux p (s.input.size - s.pos + 1) false [] s

/-- One or more occurrences of `p`. -/
def many1 (p : Parser u α) : Parser u (List α) := do
  let a ← p
  let as ← many p
  return a :: as

/-- Apply `p` zero or more times, discarding the results. -/
def skipMany (p : Parser u α) : Parser u Unit := do
  let _ ← many p
  return ()

/-- Zero or more occurrences of `p`, separated by `sep`. -/
def sepBy (p : Parser u α) (sep : Parser u β) : Parser u (List α) :=
  (do let a ← p
      let as ← many (do let _ ← sep; p)
      return a :: as)
  <|> pure []

/-- `p` enclosed between `open'` and `close`. -/
def between (open' : Parser u α) (close : Parser u β) (p : Parser u γ) : Parser u γ := do
  let _ ← open'
  let x ← p
  let _ ← close
  return x

/-- Skip white space. -/
def spaces : Parser u Unit := skipMany (satisfy Char.isWhitespace)

/-! ## The combinators exported by `Data.Rewriting.Utils.Parse` -/

/-- `lex p` is similar to `p` but also consumes trailing white space. -/
def lex (p : Parser u α) : Parser u α := do
  let x ← p
  spaces
  return x

/-- `par p` accepts `p` enclosed in parentheses. -/
def par (p : Parser u α) : Parser u α :=
  between (lex (char '(')) (lex (char ')')) p

/--
`ident tabooChars tabooWords` parses a non-empty sequence of non-space
characters not containing elements of `tabooChars`, provided the result is
not one of `tabooWords`.
-/
def ident (tabooChars : String) (tabooWords : List String) : Parser u String :=
  try' do
    let cs ← many1 (satisfy (fun c => !c.isWhitespace && !tabooChars.contains c))
    let s := String.ofList cs
    if tabooWords.contains s then failure else return s

/-! ## Running parsers -/

/-- Run a parser on a string with the given initial user state. -/
def runParser (p : Parser u α) (st : u) (input : String) : Except Error α :=
  match p { input := input.toList.toArray, pos := 0, user := st } with
  | .ok _ a _      => .ok a
  | .error _ e     => .error e

/-- Run a parser, also returning the final user state. -/
def runParser' (p : Parser u α) (st : u) (input : String) : Except Error (α × u) :=
  match p { input := input.toList.toArray, pos := 0, user := st } with
  | .ok _ a s      => .ok (a, s.user)
  | .error _ e     => .error e

end TermRewriting.Parse
