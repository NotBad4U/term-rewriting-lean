import TermRewritingLean
import Tests.Arbitrary

/-!
# Selected samples for the tests

Port of the Haskell test module `Samples`.
-/

namespace Tests.Samples

open TermRewriting
open Tests

/-- The constant `a`. -/
def a : Term' := .Fun 'a' []
/-- The constant `b`. -/
def b : Term' := .Fun 'b' []
/-- The constant `c`. -/
def c : Term' := .Fun 'c' []

/-- Application of the symbol `f`. -/
def f (ts : List Term') : Term' := .Fun 'f' ts
/-- Application of the symbol `g`. -/
def g (ts : List Term') : Term' := .Fun 'g' ts
/-- Application of the symbol `h`. -/
def h (ts : List Term') : Term' := .Fun 'h' ts

/-- The variable `x`. -/
def x : Term' := .Var 'x'
/-- The variable `y`. -/
def y : Term' := .Var 'y'
/-- The variable `z`. -/
def z : Term' := .Var 'z'

/-- The sample rewrite system. -/
def trs1 : List Rule' := [f [x, x] ⟶ g [a, x], f [a, y] ⟶ h [a], a ⟶ b]

/-- Subterm at a position; the position is assumed to be valid. -/
def subterm (t : Term') (p : Pos) : Term' := (Term.subtermAt t p).getD t

/--
Build the critical pair obtained by overlapping `lRule` into `rRule` at
position `pos`, directly from the definition.
-/
def mkCP (lRule rRule : Rule') (pos : Pos) : Option (CP Fun' Var' Var') :=
  let llhs := Term.map id Sum.inl lRule.lhs
  let lrhs := Term.map id Sum.inl lRule.rhs
  let rlhs := Term.map id Sum.inr rRule.lhs
  let rrhs := Term.map id Sum.inr rRule.rhs
  match Term.subtermAt rlhs pos with
  | none => none
  | some sub =>
    match Subst.unify llhs sub, Ctxt.ofTerm rlhs pos with
    | some subst, some ctxt =>
      some { top := Subst.apply subst rlhs
           , right := Subst.apply subst rrhs
           , left := Ctxt.apply ctxt (Subst.apply subst lrhs)
           , leftRule := lRule
           , rightRule := rRule
           , leftPos := pos
           , subst := subst }
    | _, _ => none

/-- The expected critical pairs of `trs1`. -/
def cps1 : List (CP Fun' Var' Var') :=
  match trs1 with
  | [r1, r2, r3] => [mkCP r1 r2 [], mkCP r3 r2 [0]].filterMap id
  | _ => []

end Tests.Samples
