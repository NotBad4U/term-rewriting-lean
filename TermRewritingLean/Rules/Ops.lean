import TermRewritingLean.Rule
import TermRewritingLean.Term

/-!
# Operations on lists of rules

Port of the Haskell module `Data.Rewriting.Rules.Ops`.
-/

namespace TermRewriting.Rules

variable {f f' v v' : Type}

/-! ## Operations on lists of rules -/

/-- `lhss rs` returns the list of left-hand sides of `rs`. -/
def lhss (rs : List (Rule f v)) : List (Term f v) := rs.map Rule.lhs

/-- `rhss rs` returns the list of right-hand sides of `rs`. -/
def rhss (rs : List (Rule f v)) : List (Term f v) := rs.map Rule.rhs

/-- Difference-list version of `funs`.  We have `funsDL rs fs = funs rs ++ fs`. -/
def funsDL (rs : List (Rule f v)) (fs : List f) : List f :=
  rs.foldr Rule.funsDL fs

/-- Lifting of `Term.funs` to lists of rules. -/
def funs (rs : List (Rule f v)) : List f := funsDL rs []

/-- Difference-list version of `vars`.  We have `varsDL rs vs = vars rs ++ vs`. -/
def varsDL (rs : List (Rule f v)) (vs : List v) : List v :=
  rs.foldr Rule.varsDL vs

/-- Lifting of `Term.vars` to lists of rules. -/
def vars (rs : List (Rule f v)) : List v := varsDL rs []

/-- Lifting of `Rule.map` to lists of rules. -/
def map (fn : f → f') (var : v → v') (rs : List (Rule f v)) : List (Rule f' v') :=
  rs.map (Rule.map fn var)

/--
Restrict the rules to those only using function symbols satisfying the given
predicate.
-/
def restrictFuns (funp : f → Bool) (rs : List (Rule f v)) : List (Rule f v) :=
  rs.filter fun r => (Rule.funs r).all funp

/-! ## Predicates on lists of rules -/

/-- Returns `true` iff all given rules satisfy `Rule.isLinear`. -/
def isLinear [Ord v] (rs : List (Rule f v)) : Bool := rs.all Rule.isLinear

/-- Returns `true` iff all given rules satisfy `Rule.isLeftLinear`. -/
def isLeftLinear [Ord v] (rs : List (Rule f v)) : Bool := rs.all Rule.isLeftLinear

/-- Returns `true` iff all given rules satisfy `Rule.isRightLinear`. -/
def isRightLinear [Ord v] (rs : List (Rule f v)) : Bool := rs.all Rule.isRightLinear

/-- Returns `true` iff all given rules satisfy `Rule.isGround`. -/
def isGround (rs : List (Rule f v)) : Bool := rs.all Rule.isGround

/-- Returns `true` iff all given rules satisfy `Rule.isLeftGround`. -/
def isLeftGround (rs : List (Rule f v)) : Bool := rs.all Rule.isLeftGround

/-- Returns `true` iff all given rules satisfy `Rule.isRightGround`. -/
def isRightGround (rs : List (Rule f v)) : Bool := rs.all Rule.isRightGround

/-- Returns `true` iff any of the given rules satisfies `Rule.isErasing`. -/
def isErasing [Ord v] (rs : List (Rule f v)) : Bool := rs.any Rule.isErasing

/-- Returns `true` iff any of the given rules satisfies `Rule.isCreating`. -/
def isCreating [Ord v] (rs : List (Rule f v)) : Bool := rs.any Rule.isCreating

/-- Returns `true` iff any of the given rules satisfies `Rule.isDuplicating`. -/
def isDuplicating [Ord v] (rs : List (Rule f v)) : Bool := rs.any Rule.isDuplicating

/-- Returns `true` iff any of the given rules satisfies `Rule.isCollapsing`. -/
def isCollapsing (rs : List (Rule f v)) : Bool := rs.any Rule.isCollapsing

/-- Returns `true` iff any of the given rules satisfies `Rule.isExpanding`. -/
def isExpanding (rs : List (Rule f v)) : Bool := rs.any Rule.isExpanding

/-- Returns `true` iff all rules satisfy `Rule.isValid`. -/
def isValid [Ord v] (rs : List (Rule f v)) : Bool := rs.all Rule.isValid

end TermRewriting.Rules
