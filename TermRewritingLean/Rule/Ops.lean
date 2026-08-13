import TermRewritingLean.Rule.Type
import TermRewritingLean.Term
import TermRewritingLean.Substitution.Match
import TermRewritingLean.Substitution.Ops

/-!
# Operations on rewrite rules

Port of the Haskell module `Data.Rewriting.Rule.Ops`.
-/

namespace TermRewriting.Rule

variable {f v v' : Type}

/-! ## Operations on rules -/

/-- Test whether the given predicate is true for both sides of a rule. -/
def both (p : Term f v → Bool) (r : Rule f v) : Bool := p r.lhs && p r.rhs

/-- Apply a function to the lhs of a rule. -/
def left {α : Type} (fn : Term f v → α) (r : Rule f v) : α := fn r.lhs

/-- Apply a function to the rhs of a rule. -/
def right {α : Type} (fn : Term f v → α) (r : Rule f v) : α := fn r.rhs

/-- Lifting of `Term.rename` to rules: renames left- and right-hand sides. -/
def rename (fn : v → v') (r : Rule f v) : Rule f v' :=
  { lhs := Term.rename fn r.lhs, rhs := Term.rename fn r.rhs }

/--
Difference-list version of `funs`.  We have `funsDL r fs = funs r ++ fs`.
-/
def funsDL (r : Rule f v) (fs : List f) : List f :=
  Term.funsDL r.lhs (Term.funsDL r.rhs fs)

/--
Lifting of `Term.funs` to rules: returns the list of function symbols in left-
and right-hand sides.
-/
def funs (r : Rule f v) : List f := funsDL r []

/--
Difference-list version of `vars`.  We have `varsDL r vs = vars r ++ vs`.
-/
def varsDL (r : Rule f v) (vs : List v) : List v :=
  Term.varsDL r.lhs (Term.varsDL r.rhs vs)

/--
Lifting of `Term.vars` to rules: returns the list of variables in left- and
right-hand sides.
-/
def vars (r : Rule f v) : List v := varsDL r []

/-! ## Predicates on rules -/

/-- Check whether both sides of the given rule are linear. -/
def isLinear [Ord v] (r : Rule f v) : Bool := both Term.isLinear r

/-- Check whether the left-hand side of the given rule is linear. -/
def isLeftLinear [Ord v] (r : Rule f v) : Bool := left Term.isLinear r

/-- Check whether the right-hand side of the given rule is linear. -/
def isRightLinear [Ord v] (r : Rule f v) : Bool := right Term.isLinear r

/-- Check whether both sides of the given rule are ground terms. -/
def isGround (r : Rule f v) : Bool := both Term.isGround r

/-- Check whether the left-hand side of the given rule is a ground term. -/
def isLeftGround (r : Rule f v) : Bool := left Term.isGround r

/-- Check whether the right-hand side of the given rule is a ground term. -/
def isRightGround (r : Rule f v) : Bool := right Term.isGround r

/-- Auxiliary: the variables of a term as a set. -/
private def varsS [Ord v] (t : Term f v) : VarSet v := VarSet.fromList (Term.vars t)

/-- Auxiliary: the variables of a term as a multiset. -/
private def varsMS [Ord v] (t : Term f v) : MultiSet v := MultiSet.fromList (Term.vars t)

/--
Check whether the given rule is erasing, i.e. whether some variable occurs in
the left-hand side but not in the right-hand side.
-/
def isErasing [Ord v] (r : Rule f v) : Bool :=
  !VarSet.isSubsetOf (varsS r.lhs) (varsS r.rhs)

/--
Check whether the given rule is creating, i.e. whether some variable occurs in
its right-hand side that does not occur in its left-hand side.

This is the dual of `isErasing`.  The term *creating* is non-standard.
Creating rules are usually forbidden; see also `isValid`.
-/
def isCreating [Ord v] (r : Rule f v) : Bool :=
  !VarSet.isSubsetOf (varsS r.rhs) (varsS r.lhs)

/--
Check whether the given rule is duplicating, i.e. whether some variable occurs
more often in its right-hand side than in its left-hand side.
-/
def isDuplicating [Ord v] (r : Rule f v) : Bool :=
  !MultiSet.isSubsetOf (varsMS r.rhs) (varsMS r.lhs)

/--
Check whether the given rule is collapsing, i.e. whether its right-hand side
is a variable.
-/
def isCollapsing (r : Rule f v) : Bool := Term.isVar r.rhs

/--
Check whether the given rule is expanding, i.e. whether its left-hand side is
a variable.

This is the dual of `isCollapsing`.  The term *expanding* is non-standard.
Expanding rules are usually forbidden; see also `isValid`.
-/
def isExpanding (r : Rule f v) : Bool := Term.isVar r.lhs

/--
Check whether the given rule is non-creating and non-expanding.  See also
`isCreating` and `isExpanding`.
-/
def isValid [Ord v] (r : Rule f v) : Bool := !isCreating r && !isExpanding r

/-- Check whether the first rule is an instance of the second rule. -/
def isInstanceOf [BEq f] [BEq v] [Ord v'] (r : Rule f v) (r' : Rule f v') : Bool :=
  match Subst.matchTerm r'.lhs r.lhs, Subst.matchTerm r'.rhs r.rhs with
  | some s, some s' => (Subst.merge s s').isSome
  | _, _ => false

/-- Check whether two rules are variants of each other. -/
def isVariantOf [BEq f] [Ord v] [BEq v] [Ord v'] [BEq v'] (r : Rule f v) (r' : Rule f v') : Bool :=
  isInstanceOf r r' && isInstanceOf r' r

end TermRewriting.Rule
