import TermRewritingLean
import Tests.Gen

/-!
# Types and generators for the tests

Port of the Haskell test module `Arbitrary`.

Haskell wraps the symbol types in `newtype`s so that it can attach `Arbitrary`
instances to them.  Lean generators are ordinary values, so the wrappers are
unnecessary and `Var'`/`Fun'` are plain `Char`s here.

The term generator differs slightly from the Haskell one: QuickCheck's version
recurses on a *size* that may stay constant (and relies on the random choice of
a leaf constructor for termination), whereas the version below recurses on a
strictly decreasing depth, so that it is a total function.
-/

namespace Tests

open TermRewriting

/-- Variables used in the tests. -/
abbrev Var' := Char

/-- Function symbols used in the tests. -/
abbrev Fun' := Char

/-- Terms used in the tests. -/
abbrev Term' := Term Fun' Var'

/-- Rules used in the tests. -/
abbrev Rule' := Rule Fun' Var'

/-- Substitutions used in the tests. -/
abbrev Subst' := Subst Fun' Var'

/-- Generate a variable. -/
def genVar : Gen Var' := Gen.elements "xyzuvw".toList

/-- Generate a (non-constant) function symbol. -/
def genFun : Gen Fun' := Gen.elements "fghijk".toList

/-- Generate a constant symbol. -/
def genConst : Gen Fun' := Gen.elements "abcd".toList

/-- Generate a term of depth at most `d`. -/
def genTermD : Nat → Gen Term'
  | 0 => Gen.oneOf [ (do return .Var (← genVar)), (do return .Fun (← genConst) []) ]
  | d + 1 =>
    Gen.oneOf
      [ (do return .Var (← genVar))
      , (do return .Fun (← genConst) [])
      , (do
          let g ← genFun
          let k ← Gen.choose 1 3
          let ts ← Gen.listOfN (genTermD d) k
          return .Fun g ts) ]

/-- Generate a term whose depth is bounded by the size parameter. -/
def genTerm : Gen Term' := do
  let n ← Gen.getSize
  genTermD (min n 4)

/-- Generate a valid rule (see `Rule.isValid`). -/
def genRule : Gen Rule' :=
  Gen.suchThat (do return { lhs := ← genTerm, rhs := ← genTerm }) Rule.isValid 20

/-- Generate a substitution. -/
def genSubst : Gen Subst' := do
  let bs ← Gen.listOf (Gen.pair genVar genTerm)
  return Subst.fromList bs

/-- Generate a position (a list of small indices). -/
def genPos : Gen Pos := do
  let n ← Gen.getSize
  let k ← Gen.choose 0 (min n 4)
  Gen.listOfN (Gen.choose 0 3) k

/-! ## Rendering test values -/

/-- Render a term. -/
def showTerm (t : Term') : String :=
  Pretty.render (Term.prettyTerm (fun c => Pretty.text (String.singleton c))
                                 (fun c => Pretty.text (String.singleton c)) t)

/-- Render a rule. -/
def showRule (r : Rule') : String :=
  Pretty.render (Rule.prettyRule (Pretty.text "->")
                                 (fun c => Pretty.text (String.singleton c))
                                 (fun c => Pretty.text (String.singleton c)) r)

/-- Render a list of rules. -/
def showRules (rs : List Rule') : String :=
  "[" ++ String.intercalate "; " (rs.map showRule) ++ "]"

/-- Render a substitution. -/
def showSubst (s : Subst') : String :=
  Pretty.render (Subst.prettySubst (fun c => Pretty.text (String.singleton c))
                                   (fun c => Pretty.text (String.singleton c)) s)

/-- Render a position. -/
def showPos (p : Pos) : String := toString p

end Tests
