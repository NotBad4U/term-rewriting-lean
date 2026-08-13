/-!
# A miniature QuickCheck

The Haskell test suite uses QuickCheck and HUnit.  Neither is available to
this project (it deliberately has no dependencies beyond Lean core), so this
module provides just enough of QuickCheck to run the ported properties: a
deterministic pseudo-random generator, a sized `Gen` monad, and a driver that
reports the first counterexample it finds.
-/

namespace Tests

/-- A SplitMix64-style pseudo-random number generator. -/
structure StdGen where
  /-- The internal state. -/
  state : UInt64
  deriving Inhabited

namespace StdGen

/-- Advance the generator, returning a pseudo-random 64 bit word. -/
def next (g : StdGen) : UInt64 × StdGen :=
  let s := g.state + 0x9E3779B97F4A7C15
  let z := s
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  let z := z ^^^ (z >>> 31)
  (z, { state := s })

/-- Create a generator from a seed. -/
def ofSeed (seed : UInt64) : StdGen := { state := seed }

end StdGen

/-- A sized random generator, in the style of QuickCheck's `Gen`. -/
def Gen (α : Type) := Nat → StdGen → α × StdGen

namespace Gen

variable {α β : Type}

instance : Monad Gen where
  pure a := fun _ g => (a, g)
  bind m f := fun n g => let (a, g') := m n g; f a n g'

instance [Inhabited α] : Inhabited (Gen α) := ⟨fun _ g => (default, g)⟩

/-- The current size parameter. -/
def getSize : Gen Nat := fun n g => (n, g)

/-- Run a generator with a different size. -/
def resize (m : Nat) (gen : Gen α) : Gen α := fun _ g => gen m g

/-- A uniformly distributed natural number in `[lo, hi]`. -/
def choose (lo hi : Nat) : Gen Nat := fun _ g =>
  let (w, g') := g.next
  if hi ≤ lo then (lo, g')
  else (lo + w.toNat % (hi - lo + 1), g')

/-- Pick an element of a non-empty list. -/
def elements [Inhabited α] (xs : List α) : Gen α := do
  if xs.isEmpty then return default
  let i ← choose 0 (xs.length - 1)
  return xs[i]!

/-- Pick one of the given generators. -/
def oneOf [Inhabited α] (gs : List (Gen α)) : Gen α := fun n g =>
  if gs.isEmpty then (default, g)
  else
    let (i, g') := choose 0 (gs.length - 1) n g
    gs[i]! n g'

/-- Generate a list of exactly `k` elements. -/
def listOfN (gen : Gen α) : Nat → Gen (List α)
  | 0 => pure []
  | k + 1 => do
    let a ← gen
    let as ← listOfN gen k
    return a :: as

/-- Generate a list whose length is at most the size parameter. -/
def listOf (gen : Gen α) : Gen (List α) := do
  let n ← getSize
  let k ← choose 0 n
  listOfN gen k

/-- Generate a pair. -/
def pair (ga : Gen α) (gb : Gen β) : Gen (α × β) := do
  let a ← ga
  let b ← gb
  return (a, b)

/--
Retry `gen` until the predicate holds, giving up after `fuel` attempts and
returning the last value generated.
-/
def suchThat [Inhabited α] (gen : Gen α) (p : α → Bool) : Nat → Gen α
  | 0 => gen
  | fuel + 1 => do
    let a ← gen
    if p a then return a else suchThat gen p fuel

/-- Run a generator with an explicit size and seed. -/
def run (gen : Gen α) (size : Nat) (seed : UInt64) : α := (gen size (StdGen.ofSeed seed)).1

end Gen

/-! ## The test driver -/

/-- A single test case: a name and a check that reports failure details. -/
structure TestCase where
  /-- The name shown in the report. -/
  name : String
  /-- Runs the check; returns `none` on success and a message on failure. -/
  run : IO (Option String)

/--
Check a property on `count` pseudo-random inputs, growing the size parameter
the way QuickCheck does.
-/
def forAll {α : Type} (gen : Gen α) (shw : α → String) (p : α → Bool)
    (count : Nat := 200) : IO (Option String) := do
  let mut i := 0
  while i < count do
    let size := 1 + i % 8
    let seed : UInt64 := UInt64.ofNat (i * 2654435761 + 12345)
    let a := Gen.run gen size seed
    if !p a then
      return some s!"falsified after {i + 1} tests: {shw a}"
    i := i + 1
  return none

/-- A property-based test case. -/
def property {α : Type} (name : String) (gen : Gen α) (shw : α → String) (p : α → Bool)
    (count : Nat := 200) : TestCase :=
  { name := name, run := forAll gen shw p count }

/-- A test case that simply asserts a boolean. -/
def assertBool (name : String) (b : Bool) : TestCase :=
  { name := name, run := return (if b then none else some "assertion failed") }

/-- A test case that asserts two values are equal. -/
def assertEqual {α : Type} [BEq α] (name : String) (expected actual : α)
    (shw : α → String) : TestCase :=
  { name := name
  , run := return (if expected == actual then none
                   else some s!"expected: {shw expected}\n   but got: {shw actual}") }

/-- Run all test cases, printing a report; returns the number of failures. -/
def runTests (tests : List TestCase) : IO Nat := do
  let mut failures := 0
  for t in tests do
    match ← t.run with
    | none => IO.println s!"  ok   {t.name}"
    | some msg =>
      failures := failures + 1
      IO.println s!"  FAIL {t.name}: {msg}"
  return failures

end Tests
