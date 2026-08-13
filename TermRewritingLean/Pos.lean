import TermRewritingLean.Utils

/-!
# Positions

Port of the Haskell module `Data.Rewriting.Pos`.

Haskell uses `type Pos = [Int]` and guards every access with `p >= 0`.  Lean's
`Nat` makes those guards unnecessary, so a position is a list of natural
numbers here.
-/

namespace TermRewriting

/--
A position in a term.  Arguments are counted from 0.

A position describes a path in the tree representation of a term.  The empty
position `[]` denotes the root of the term.  A position `[0,1]` denotes the
2nd child of the 1st child of the root (counting children from left to right).
-/
abbrev Pos := List Nat

namespace Pos

/--
`above p q` checks whether `p` is above `q` (in the tree representation of a
term).  A position `p` is above a position `q` whenever `p` is a prefix of `q`.
-/
def above (p q : Pos) : Bool := p.isPrefixOf q

/-- `below p q` checks whether `p` is below `q`, i.e. whether `q` is above `p`. -/
def below (p q : Pos) : Bool := above q p

/--
`parallelTo p q` checks whether `p` is parallel to `q`, i.e. whether `p` and
`q` do not lie on the same path.
-/
def parallelTo (p q : Pos) : Bool :=
  let (p', q') := Utils.dropCommonPrefix p q
  !p'.isEmpty && !q'.isEmpty

/--
`leftOf p q` checks whether `p` is left of `q`.  This is only possible if `p`
and `q` do not lie on the same path (i.e. are parallel to each other).
-/
def leftOf (p q : Pos) : Bool :=
  match Utils.dropCommonPrefix p q with
  | (i :: _, j :: _) => i < j
  | _ => false

/-- `rightOf p q` checks whether `p` is right of `q`. -/
def rightOf (p q : Pos) : Bool :=
  match Utils.dropCommonPrefix p q with
  | (i :: _, j :: _) => i > j
  | _ => false

/-- Reference implementation of `parallelTo`, used by the test suite. -/
def parallelToRef (p q : Pos) : Bool := !above p q && !below p q

end Pos

end TermRewriting
