import TermRewritingLean
import Tests.Arbitrary
import Tests.Samples

/-!
# Tests for `TermRewritingLean.CriticalPair`

Port of the Haskell test module `CriticalPair`.
-/

namespace Tests.CPTests

open TermRewriting
open Tests
open Tests.Samples

/-- Critical pairs over the test symbol types. -/
abbrev CP' := CP Fun' Var' Var'

/-- The bound the Haskell test suite puts on the size of generated systems. -/
def maxSize : Nat := 4

/-- A critical pair satisfies the invariants stated in `CP`'s documentation. -/
def validCP (cp : CP') : Bool :=
  Subst.apply cp.subst (Term.map id Sum.inr cp.rightRule.lhs) == cp.top
    && Subst.apply cp.subst (Term.map id Sum.inr cp.rightRule.rhs) == cp.right
    && Term.subtermAt cp.top cp.leftPos
         == some (Subst.apply cp.subst (Term.map id Sum.inl cp.leftRule.lhs))
    && Term.subtermAt cp.left cp.leftPos
         == some (Subst.apply cp.subst (Term.map id Sum.inl cp.leftRule.rhs))
    && Ctxt.ofTerm cp.top cp.leftPos == Ctxt.ofTerm cp.left cp.leftPos

/-- All critical pairs of a system are valid. -/
def propValidCPs' (rs : List Rule') : Bool :=
  (CriticalPair.cps' (rs.take maxSize)).all validCP

/-- All critical pairs of a pair of systems are valid. -/
def propValidCPs (rs : List Rule' × List Rule') : Bool :=
  (CriticalPair.cps (rs.1.take maxSize) (rs.2.take maxSize)).all validCP

/-- Outer critical pairs use the root position on the left. -/
def propOuterCPs' (rs : List Rule') : Bool :=
  (CriticalPair.cpsOut' (rs.take maxSize)).all fun cp => cp.leftPos.isEmpty

/-- Inner critical pairs do not use the root position on the left. -/
def propInnerCPs' (rs : List Rule') : Bool :=
  (CriticalPair.cpsIn' (rs.take maxSize)).all fun cp => !cp.leftPos.isEmpty

/-- `cps'` is exactly the union of `cpsIn'` and `cpsOut'`. -/
def propCPsSplit (rs : List Rule') : Bool :=
  let trs := rs.take maxSize
  (CriticalPair.cps' trs).length
    == (CriticalPair.cpsIn' trs).length + (CriticalPair.cpsOut' trs).length

/-- A canonical string key for a critical pair, used to compare CPs as sets. -/
def cpKey (cp : CP') : String :=
  toString (repr (cp.top, cp.left, cp.right, cp.leftRule, cp.rightRule, cp.leftPos))

/-- The set of critical pairs, as a sorted list of keys. -/
def cpSet (cps : List CP') : List String :=
  ((cps.map cpKey).eraseDups).mergeSort (fun s t => compare s t != Ordering.gt)

/-- Generate a small rewrite system. -/
def genTRS : Gen (List Rule') := do
  let k ← Gen.choose 1 3
  Gen.listOfN genRule k

/-- The test cases of this module. -/
def tests : List TestCase :=
  [ property "CriticalPair.propValidCPs'" genTRS showRules propValidCPs' (count := 60)
  , property "CriticalPair.propValidCPs" (Gen.pair genTRS genTRS)
      (fun a => showRules a.1 ++ " / " ++ showRules a.2) propValidCPs (count := 40)
  , property "CriticalPair.propOuterCPs'" genTRS showRules propOuterCPs' (count := 60)
  , property "CriticalPair.propInnerCPs'" genTRS showRules propInnerCPs' (count := 60)
  , property "CriticalPair.propCPsSplit" genTRS showRules propCPsSplit (count := 60)
  , assertEqual "CPs of fixed TRS" (cpSet cps1) (cpSet (CriticalPair.cps' trs1))
      (fun l => String.intercalate "\n" l)
  , assertEqual "number of CPs of the fixed TRS" 2 (CriticalPair.cps' trs1).length toString ]

end Tests.CPTests
