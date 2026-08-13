import Std.Data.TreeMap

/-!
# Utilities

Port of the Haskell module `Data.Rewriting.Utils`, together with a handful of
small helpers that the Haskell library inherits from `base`, `containers` and
`multiset` and for which Lean's core library has no direct counterpart.
-/

namespace TermRewriting

/--
Order on sums, mirroring the `Ord` instance GHC derives for `Either`:
every `inl` is smaller than every `inr`.

The critical-pair machinery uses `v ⊕ v'` as a variable type, and therefore
needs the sum type to be ordered.
-/
instance instOrdSum {α β : Type} [Ord α] [Ord β] : Ord (α ⊕ β) where
  compare
    | .inl a, .inl b => compare a b
    | .inl _, .inr _ => .lt
    | .inr _, .inl _ => .gt
    | .inr a, .inr b => compare a b

namespace Utils

variable {α : Type} {m : Type → Type}

/--
`dropCommonPrefix xs ys` removes the common prefix of `xs` and `ys` and
returns the remaining lists as a pair.

```
#eval dropCommonPrefix [1,2,3] [1,2,4,1]   -- ([3], [4, 1])
```
-/
def dropCommonPrefix [BEq α] : List α → List α → List α × List α
  | x :: xs, y :: ys => if x == y then dropCommonPrefix xs ys else (x :: xs, y :: ys)
  | xs, ys => (xs, ys)

/--
All suffixes of a list, longest first (Haskell's `Data.List.tails`).

```
#eval tails [1,2]   -- [[1, 2], [2], []]
```
-/
def tails : List α → List (List α)
  | [] => [[]]
  | x :: xs => (x :: xs) :: tails xs

/--
List union in the sense of `Data.List.union`: the first list verbatim,
followed by the elements of the (duplicate-free) second list that do not
occur in the first one.
-/
def union [BEq α] (xs ys : List α) : List α :=
  xs ++ ys.eraseDups.filter (fun y => !xs.contains y)

/--
Kleisli composition of a list of monadic endo-functions, applied left to
right; this is Haskell's `foldr (>=>) return`.
-/
def composeM [Monad m] : List (α → m α) → α → m α
  | [], a => pure a
  | f :: fs, a => f a >>= composeM fs

end Utils

/-! ## Multisets and sets of ordered elements -/

open Std in
/-- A multiset, represented as a map from elements to (positive) multiplicities. -/
abbrev MultiSet (α : Type) [Ord α] := TreeMap α Nat compare

namespace MultiSet

open Std

variable {α : Type} [Ord α]

/-- The empty multiset. -/
def empty : MultiSet α := TreeMap.empty

/-- Turn a list into a multiset, counting multiplicities. -/
def fromList (l : List α) : MultiSet α :=
  l.foldl (fun m a => m.alter a (fun o => some (o.getD 0 + 1))) empty

/-- The multiplicity of an element. -/
def count (m : MultiSet α) (a : α) : Nat := m.getD a 0

/-- The list of `(element, multiplicity)` pairs, in ascending order. -/
def toOccurList (m : MultiSet α) : List (α × Nat) := m.toList

/-- Multiset inclusion: every element occurs at least as often on the right. -/
def isSubsetOf (a b : MultiSet α) : Bool := a.all fun k c => c ≤ count b k

end MultiSet

open Std in
/-- A finite set of ordered elements. -/
abbrev VarSet (α : Type) [Ord α] := TreeMap α Unit compare

namespace VarSet

open Std

variable {α : Type} [Ord α]

/-- The empty set. -/
def empty : VarSet α := TreeMap.empty

/-- Turn a list into a set. -/
def fromList (l : List α) : VarSet α :=
  l.foldl (fun s a => s.insert a ()) empty

/-- Set membership. -/
def contains (s : VarSet α) (a : α) : Bool := TreeMap.contains s a

/-- Set inclusion. -/
def isSubsetOf (a b : VarSet α) : Bool := a.all fun k _ => TreeMap.contains b k

/-- The elements, in ascending order. -/
def toList (s : VarSet α) : List α := s.keys

end VarSet

end TermRewriting
