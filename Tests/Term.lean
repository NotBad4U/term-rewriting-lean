import TermRewritingLean
import Tests.Arbitrary
import Tests.Samples

/-!
# Tests for `TermRewritingLean.Term`

Port of the Haskell test module `Term`, plus unit tests for the term
operations that the Haskell test suite does not cover.
-/

namespace Tests.TermTests

open TermRewriting
open Tests
open Tests.Samples

/-- Replacing at a position and then reading it back yields the new subterm. -/
def propReplaceAt1 (arg : Pos × Term' × Term') : Bool :=
  let (p, t, t') := arg
  match Term.replaceAt t p t' with
  | none => true
  | some u => match Term.subtermAt u p with
              | none => true
              | some v => t' == v

/-- Replacement is injective in the replacing term. -/
def propReplaceAt2 (arg : Pos × Term' × Term' × Term') : Bool :=
  let (p, t, t1, t2) := arg
  match Term.replaceAt t p t1, Term.replaceAt t p t2 with
  | some u1, some u2 => (u1 == u2) == (t1 == t2)
  | _, _ => true

/-- Replacing a subterm by itself is the identity. -/
def propReplaceAtSelf (arg : Pos × Term') : Bool :=
  let (p, t) := arg
  match Term.subtermAt t p with
  | none => true
  | some u => Term.replaceAt t p u == some t

/-- `Ctxt.ofTerm` and `replaceAt` agree. -/
def propContextOfTerm (arg : Pos × Term' × Term') : Bool :=
  let (p, t, t') := arg
  match Ctxt.ofTerm t p with
  | none => Term.replaceAt t p t' == none
  | some ctxt => Term.replaceAt t p t' == some (Ctxt.apply ctxt t')

/-- Every subterm of `t` is reachable at some position. -/
def propSubterms (t : Term') : Bool :=
  Term.subterms t == t :: Term.properSubterms t

/-- `varsDL`/`funsDL` are difference-list versions of `vars`/`funs`. -/
def propDiffLists (arg : Term' × List Var') : Bool :=
  let (t, vs) := arg
  Term.varsDL t vs == Term.vars t ++ vs

/-- Ground terms have no variables and vice versa. -/
def propGround (t : Term') : Bool :=
  Term.isGround t == (Term.vars t).isEmpty

/-- Renaming with the identity is the identity. -/
def propRenameId (t : Term') : Bool := Term.rename id t == t

/-- A term is always a variant (and an instance) of itself. -/
def propVariantOfSelf (t : Term') : Bool :=
  Term.isInstanceOf t t && Term.isVariantOf t t

/-- Instances of `t` under a substitution really are instances. -/
def propInstance (arg : Subst' × Term') : Bool :=
  let (s, t) := arg
  Term.isInstanceOf (Subst.apply s t) t

/-- The test cases of this module. -/
def tests : List TestCase :=
  let shwP := fun (a : Pos × Term' × Term') =>
    s!"{showPos a.1} {showTerm a.2.1} {showTerm a.2.2}"
  [ property "Term.propReplaceAt1"
      (Gen.pair genPos (Gen.pair genTerm genTerm) >>= fun a => pure (a.1, a.2.1, a.2.2))
      shwP propReplaceAt1
  , property "Term.propReplaceAt2"
      (do let p ← genPos; let t ← genTerm; let t1 ← genTerm; let t2 ← genTerm
          pure (p, t, t1, t2))
      (fun a => s!"{showPos a.1} {showTerm a.2.1} {showTerm a.2.2.1} {showTerm a.2.2.2}")
      propReplaceAt2
  , property "Term.propReplaceAtSelf" (Gen.pair genPos genTerm)
      (fun a => s!"{showPos a.1} {showTerm a.2}") propReplaceAtSelf
  , property "Term.propContextOfTerm"
      (do let p ← genPos; let t ← genTerm; let t' ← genTerm; pure (p, t, t'))
      shwP propContextOfTerm
  , property "Term.propSubterms" genTerm showTerm propSubterms
  , property "Term.propDiffLists" (Gen.pair genTerm (Gen.listOf genVar))
      (fun a => s!"{showTerm a.1} {a.2}") propDiffLists
  , property "Term.propGround" genTerm showTerm propGround
  , property "Term.propRenameId" genTerm showTerm propRenameId
  , property "Term.propVariantOfSelf" genTerm showTerm propVariantOfSelf
  , property "Term.propInstance" (Gen.pair genSubst genTerm)
      (fun a => s!"{showSubst a.1} {showTerm a.2}") propInstance
    -- unit tests
  , assertEqual "Term.vars" ['z', 'x', 'y', 'z']
      (Term.vars (g [z, f [x, y, z]])) toString
  , assertEqual "Term.funs" ['f', 'g', 'f']
      (Term.funs (f [z, g [f []]])) toString
  , assertEqual "Term.root of Fun" (Sum.inr 'f' : Var' ⊕ Fun') (Term.root (f [x])) toString
  , assertEqual "Term.root of Var" (Sum.inl 'x' : Var' ⊕ Fun') (Term.root x) toString
  , assertEqual "Term.withArity" (Term.Fun ('f', 2) [Term.Var 'x', Term.Fun ('f', 0) []])
      (Term.withArity (f [x, f []])) (fun t => toString (repr t))
  , assertEqual "Term.properSubterms" [f [x], x, f [x], x]
      (Term.properSubterms (g [f [x], f [x]])) (fun ts => toString (ts.map showTerm))
  , assertEqual "Term.subtermAt" (some x) (Term.subtermAt (g [a, f [x]]) [1, 0])
      (fun t => toString (t.map showTerm))
  , assertEqual "Term.subtermAt out of range" (none : Option Term')
      (Term.subtermAt (g [a, f [x]]) [2]) (fun t => toString (t.map showTerm))
  , assertEqual "Term.replaceAt" (some (g [a, f [b]])) (Term.replaceAt (g [a, f [x]]) [1, 0] b)
      (fun t => toString (t.map showTerm))
  , assertEqual "Term.fold size" 3
      (Term.fold (fun _ => 1) (fun _ (xs : List Nat) => 1 + xs.foldl (· + ·) 0) (f [x, g []]))
      toString
  , assertBool "Term.isLinear" (Term.isLinear (f [x, y]))
  , assertBool "Term.not isLinear" (!Term.isLinear (f [x, x]))
  , assertBool "Term.isVar" (Term.isVar x && !Term.isVar a)
  , assertBool "Term.isFun" (Term.isFun a && !Term.isFun x)
  , assertBool "Term.isGround" (Term.isGround (f [a, b]) && !Term.isGround (f [a, x]))
  , assertBool "Term.isInstanceOf" (Term.isInstanceOf (f [a, a]) (f [x, x]))
  , assertBool "Term.not isInstanceOf" (!Term.isInstanceOf (f [a, b]) (f [x, x]))
  , assertBool "Term.isVariantOf" (Term.isVariantOf (f [x, y]) (f [y, z]))
  , assertBool "Term.not isVariantOf" (!Term.isVariantOf (f [x, x]) (f [y, z])) ]

end Tests.TermTests
