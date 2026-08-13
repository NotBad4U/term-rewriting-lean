import Tests.Gen
import Tests.Arbitrary
import Tests.Samples
import Tests.Pos
import Tests.Term
import Tests.Rule
import Tests.Substitution
import Tests.CriticalPair
import Tests.Extra
import Tests.DocExamples

/-!
# Main test driver

Port of the Haskell test module `Main`.
-/

open Tests

/-- All test groups. -/
def groups : List (String × List TestCase) :=
  [ ("Pos", Tests.PosTests.tests)
  , ("Term", Tests.TermTests.tests)
  , ("Rule / Rules", Tests.RuleTests.tests)
  , ("Substitution", Tests.SubstTests.tests)
  , ("CriticalPair", Tests.CPTests.tests)
  , ("Context / Parse / Pretty / Problem", Tests.ExtraTests.tests) ]

def main : IO UInt32 := do
  let mut failures := 0
  let mut total := 0
  for (name, ts) in groups do
    IO.println s!"- {name}"
    failures := failures + (← runTests ts)
    total := total + ts.length
  IO.println ""
  if failures == 0 then
    IO.println s!"all {total} tests passed"
    return 0
  else
    IO.println s!"{failures} of {total} tests FAILED"
    return 1
