import TermRewritingLean
import Tests.Arbitrary
import Tests.Samples

/-!
# Tests for the components the Haskell test suite does not cover

The Haskell package tests positions, terms, rules, substitutions and critical
pairs.  This module adds tests for contexts, the parsers, the pretty printers
and the WST problem format.
-/

namespace Tests.ExtraTests

open TermRewriting
open Tests
open Tests.Samples

/-! ## Contexts -/

/-- Filling a context obtained from a term at a position gives the term back. -/
def propContextRoundTrip (arg : Pos × Term') : Bool :=
  let (p, t) := arg
  match Ctxt.ofTerm t p, Term.subtermAt t p with
  | some ctxt, some u => Ctxt.apply ctxt u == t
  | none, none => true
  | _, _ => false

/-- Composition of contexts corresponds to nested filling. -/
def propContextCompose (arg : Pos × Pos × Term') : Bool :=
  let (p, q, t) := arg
  match Ctxt.ofTerm t p with
  | none => true
  | some c1 =>
    match Term.subtermAt t p with
    | none => true
    | some u =>
      match Ctxt.ofTerm u q with
      | none => true
      | some c2 =>
        match Term.subtermAt u q with
        | none => true
        | some w => Ctxt.apply (Ctxt.compose c1 c2) w == t

/-! ## Parsing and pretty printing -/

/-- Turn a `Char`-based term into a `String`-based one. -/
def toStringTerm (t : Term') : Term String String :=
  Term.map (fun c => String.singleton c) (fun c => String.singleton c) t

/-- Terms survive a pretty-print/parse round trip. -/
def propTermRoundTrip (t : Term') : Bool :=
  let st := toStringTerm t
  let rendered := Pretty.render (Term.prettyTerm Pretty.text Pretty.text st)
  match Term.fromString ("xyzuvw".toList.map String.singleton) rendered with
  | .ok t' => t' == st
  | .error _ => false

/-- Rules survive a pretty-print/parse round trip through the WST format. -/
def propProblemRoundTrip (rs : List Rule') : Bool :=
  let prob : Problem String String :=
    { variables := "xyzuvw".toList.map String.singleton
    , rules := { strictRules := rs.map (Rule.map (fun c => String.singleton c)
                                                 (fun c => String.singleton c)) } }
  let rendered := Pretty.render (Problem.prettyWST Pretty.text Pretty.text prob) 10000
  match Problem.fromString rendered with
  | .ok p => p.rules.strictRules == prob.rules.strictRules
  | .error _ => false

/-! ## Test cases -/

private def wstInput : String :=
  "(VAR x y)\n\
   (RULES\n\
     plus(0,y) -> y\n\
     plus(s(x),y) -> s(plus(x,y))\n\
     minus(x,0) ->= x\n\
   )\n\
   (COMMENT a (nested) comment)\n"

private def parsedWST : Option (Problem String String) :=
  match Problem.fromString wstInput with
  | .ok p => some p
  | .error _ => none

private def strTerm (s : String) : Term String String :=
  match Term.fromString ["x", "y"] s with
  | .ok t => t
  | .error _ => Term.Var "?"

/-- The test cases of this module. -/
def tests : List TestCase :=
  [ property "Ctxt.propContextRoundTrip" (Gen.pair genPos genTerm)
      (fun a => s!"{showPos a.1} {showTerm a.2}") propContextRoundTrip
  , property "Ctxt.propContextCompose"
      (do let p ← genPos; let q ← genPos; let t ← genTerm; pure (p, q, t))
      (fun a => s!"{showPos a.1} {showPos a.2.1} {showTerm a.2.2}") propContextCompose
  , property "Parse.propTermRoundTrip" genTerm showTerm propTermRoundTrip
  , property "Parse.propProblemRoundTrip"
      (do let k ← Gen.choose 0 3; Gen.listOfN genRule k) showRules propProblemRoundTrip
      (count := 60)
    -- contexts
  , assertEqual "Ctxt.ofTerm" (some (Ctxt.Fun 'g' [a] Ctxt.Hole []))
      (Ctxt.ofTerm (g [a, x]) [1]) (fun o => toString (repr o))
  , assertEqual "Ctxt.apply" (g [a, b]) (Ctxt.apply (Ctxt.Fun 'g' [a] Ctxt.Hole []) b) showTerm
  , assertEqual "Ctxt.compose" (g [f [b]])
      (Ctxt.apply (Ctxt.compose (Ctxt.Fun 'g' [] Ctxt.Hole []) (Ctxt.Fun 'f' [] Ctxt.Hole [])) b)
      showTerm
  , assertEqual "Ctxt.ofTerm at the root" (some Ctxt.Hole) (Ctxt.ofTerm (g [a]) [])
      (fun o => toString (repr o))
  , assertEqual "Ctxt.ofTerm out of range" (none : Option (Ctxt Fun' Var'))
      (Ctxt.ofTerm (g [a]) [3]) (fun o => toString (repr o))
    -- term parsing
  , assertEqual "Term.fromString" (Term.Fun "f" [Term.Var "x", Term.Fun "c" []])
      (strTerm "f(x,c)") (fun t => toString (repr t))
  , assertEqual "Term.fromString constant" (Term.Fun "c" []) (strTerm "c")
      (fun t => toString (repr t))
  , assertEqual "Term.fromString nested" (strTerm "f(g(x),y)")
      (Term.Fun "f" [Term.Fun "g" [Term.Var "x"], Term.Var "y"]) (fun t => toString (repr t))
  , assertBool "Term.fromString rejects garbage"
      (match Term.fromString ["x"] "(" with | .ok _ => false | .error _ => true)
    -- pretty printing
  , assertEqual "prettyTerm" "f(x,g())"
      (showTerm (f [x, g []])) id
  , assertEqual "prettyRule" "f(x,x) -> g(a(),x)"
      (showRule (f [x, x] ⟶ g [a, x])) id
    -- WST problems
  , assertEqual "Problem variables" (some ["x", "y"]) (parsedWST.map (·.variables))
      (fun o => toString o)
  , assertEqual "Problem strict rule count" (some 2)
      (parsedWST.map (·.rules.strictRules.length)) (fun o => toString o)
  , assertEqual "Problem weak rule count" (some 1)
      (parsedWST.map (·.rules.weakRules.length)) (fun o => toString o)
  , assertEqual "Problem comment" (some (some "a (nested) comment"))
      (parsedWST.map (·.comment)) (fun o => toString o)
  , assertEqual "Problem symbols" (some ["plus", "0", "plus", "s", "s", "plus", "minus", "0"])
      (parsedWST.map (·.symbols)) (fun o => toString o)
  , assertEqual "Problem default start terms" (some Problem.StartTerms.AllTerms)
      (parsedWST.map (·.startTerms)) (fun o => toString (repr o))
  , assertEqual "Problem default strategy" (some Problem.Strategy.Full)
      (parsedWST.map (·.strategy)) (fun o => toString (repr o))
  , assertBool "Problem strategy/startterm/sig/theory"
      (match Problem.fromString
          "(VAR x)(STRATEGY INNERMOST)(STARTTERM CONSTRUCTOR-BASED)\
           (SIG (f 2) (a 0))(THEORY (AC f))(RULES f(a,x) -> x)" with
       | .ok p =>
         p.strategy == .Innermost && p.startTerms == .BasicTerms
           && p.signature == some [("f", 2), ("a", 0)]
           && p.theory == some [Problem.Theory.SymbolProperty "AC" ["f"]]
       | .error _ => false)
  , assertBool "Problem rejects unbalanced input"
      (match Problem.fromString "(VAR x" with | .ok _ => false | .error _ => true)
  , assertBool "Problem.map"
      (match parsedWST with
       | some p => (Problem.map (fun s => s ++ "!") id p).symbols
                     == p.symbols.map (fun s => s ++ "!")
       | none => false)
  , assertEqual "allRules" 3
      ((parsedWST.map (fun p => (Problem.allRules p.rules).length)).getD 0) toString
    -- the utility helpers
  , assertEqual "dropCommonPrefix" (([3] : List Nat), ([4, 1] : List Nat))
      (Utils.dropCommonPrefix [1, 2, 3] [1, 2, 4, 1]) (fun p => toString p)
  , assertEqual "tails" [[1, 2], [2], ([] : List Nat)] (Utils.tails [1, 2]) toString
  , assertEqual "listUnion" [1, 2, 3, 4] (Utils.union [1, 2, 3] [3, 4, 4]) toString ]

end Tests.ExtraTests
