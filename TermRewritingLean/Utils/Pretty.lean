/-!
# Pretty-printing helpers

The Haskell library pretty-prints with `Text.PrettyPrint.ANSI.Leijen`
(`ansi-wl-pprint`).  Lean's core library ships `Std.Format`, which implements
the same Wadler/Leijen algorithm, so the port only needs a thin compatibility
layer that names the combinators the way the Haskell sources do.

Two deliberate deviations:

* `ansi-wl-pprint` can emit ANSI escapes (`underline`); the Lean port renders
  plain text instead, so that the output is usable in files and tests.
* `encloseSep` never inserts line breaks.  `Doc`s produced by this library
  therefore render argument lists exactly as the *flat* rendering of the
  Haskell version does (`f(x,y)` rather than `f(x, y)`).
-/

namespace TermRewriting.Pretty

open Std

/-- A pretty-printing document. -/
abbrev Doc := Std.Format

/-- The empty document. -/
def empty : Doc := Format.nil

/-- A literal string. -/
def text (s : String) : Doc := Format.text s

/-- A line break; renders as a space inside a `group` that fits. -/
def line : Doc := Format.line

/-- An integer literal. -/
def int (n : Nat) : Doc := text (toString n)

/-- Concatenation with an intervening space. -/
def sp (x y : Doc) : Doc := x ++ text " " ++ y

@[inherit_doc] infixr:65 " <+> " => sp

/-- Concatenation with an intervening (soft) line break. -/
def softline (x y : Doc) : Doc := x ++ line ++ y

@[inherit_doc] infixr:60 " </> " => softline

/-- Concatenation with an intervening hard line break. -/
def hardline (x y : Doc) : Doc := x ++ line ++ y

@[inherit_doc] infixr:55 " <$$> " => hardline

/-- `hang i d` indents continuation lines of `d` by `i` columns. -/
def hang (i : Nat) (d : Doc) : Doc := Format.nest i d

/-- Group a document, laying it out on one line if it fits. -/
def group (d : Doc) : Doc := Format.group d

/-- Parenthesise a document. -/
def parens (d : Doc) : Doc := text "(" ++ d ++ text ")"

/-- Vertically concatenate documents. -/
def vcat (ds : List Doc) : Doc := Format.joinSep ds line

/-- Concatenate documents with soft line breaks, filling lines. -/
def fillSep (ds : List Doc) : Doc :=
  Format.group (Format.joinSep ds line) (behavior := .fill)

/-- Concatenate documents, separated by `s`. -/
def joinSep (ds : List Doc) (s : Doc) : Doc := Format.joinSep ds s

/--
`encloseSep l r s ds` wraps `ds`, separated by `s`, between `l` and `r`.
An empty list gives `l ++ r` (so a constant prints as `c()`), matching
`ansi-wl-pprint`.
-/
def encloseSep (l r s : Doc) (ds : List Doc) : Doc :=
  match ds with
  | []  => l ++ r
  | [d] => l ++ d ++ r
  | ds  => l ++ Format.joinSep ds s ++ r

/-- Append `s` to every document but the last one (`ansi-wl-pprint`'s `punctuate`). -/
def punctuate (s : Doc) : List Doc → List Doc
  | [] => []
  | [d] => [d]
  | d :: ds => (d ++ s) :: punctuate s ds

/-- Print the document only when the condition holds. -/
def printWhen (b : Bool) (d : Doc) : Doc := if b then d else empty

/-- Plain-text stand-in for `ansi-wl-pprint`'s `underline`. -/
def underline (d : Doc) : Doc := d

/-- The default rendering width used by `ansi-wl-pprint`'s `putDoc`. -/
def defaultWidth : Nat := 80

/-- Render a document to a string. -/
def render (d : Doc) (width : Nat := defaultWidth) : String := d.pretty width

end TermRewriting.Pretty
