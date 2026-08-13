import TermRewritingLean
import Tests.Arbitrary

/-!
# Tests for `TermRewritingLean.Pos`

Port of the Haskell test module `Pos`.
-/

namespace Tests.PosTests

open TermRewriting
open Tests

/-- `parallelTo` agrees with its reference implementation. -/
def propParallelTo (pq : Pos × Pos) : Bool :=
  Pos.parallelTo pq.1 pq.2 == Pos.parallelToRef pq.1 pq.2

/-- `leftOf`/`rightOf` refine `parallelTo` and are mutually converse. -/
def propLeftRightOf (pq : Pos × Pos) : Bool :=
  let (p, q) := pq
  (Pos.leftOf p q → Pos.parallelTo p q)
    && (Pos.rightOf p q → Pos.parallelTo p q)
    && (Pos.leftOf p q == Pos.rightOf q p)

/-- `above`/`below` are converse to each other. -/
def propAboveBelow (pq : Pos × Pos) : Bool :=
  Pos.above pq.1 pq.2 == Pos.below pq.2 pq.1

/-- The test cases of this module. -/
def tests : List TestCase :=
  let genPP := Gen.pair genPos genPos
  let shw := fun (pq : Pos × Pos) => s!"{showPos pq.1} {showPos pq.2}"
  [ property "Pos.propParallelTo" genPP shw propParallelTo
  , property "Pos.propLeftRightOf" genPP shw propLeftRightOf
  , property "Pos.propAboveBelow" genPP shw propAboveBelow
  , assertBool "Pos.above [] [0,1]" (Pos.above [] [0, 1])
  , assertBool "Pos.parallelTo [0] [1]" (Pos.parallelTo [0] [1])
  , assertBool "Pos.not parallelTo [0] [0,1]" (!Pos.parallelTo [0] [0, 1])
  , assertBool "Pos.leftOf [0,3] [1]" (Pos.leftOf [0, 3] [1])
  , assertBool "Pos.rightOf [2] [1,0]" (Pos.rightOf [2] [1, 0]) ]

end Tests.PosTests
