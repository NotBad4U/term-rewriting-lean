import TermRewritingLean.CriticalPair.Type
import TermRewritingLean.Substitution
import TermRewritingLean.Rule.Type
import TermRewritingLean.Term
import TermRewritingLean.Pos
import TermRewritingLean.Rules.Rewrite
import TermRewritingLean.Utils

/-!
# Computing critical pairs

Port of the Haskell module `Data.Rewriting.CriticalPair.Ops`.
-/

namespace TermRewriting.CriticalPair

variable {f v v' : Type}

/--
A context represented as a term-to-term function.

The Haskell sources define this locally in `CriticalPair.Ops` too, with a note
that it would deserve a better home; it is kept here for the same reason.
-/
abbrev Context (f v : Type) := Term f v → Term f v

mutual

/--
Calculate the contexts of a term, in pre-order.  In particular, the root
context is returned first.
-/
def contexts : Term f v → List (Pos × Context f v × Term f v)
  | .Var x => [([], id, .Var x)]
  | .Fun g ts => ([], id, .Fun g ts) :: contextsList g 0 [] ts

/-- Contexts below the arguments of a function application. -/
def contextsList (g : f) (i : Nat) (pre : List (Term f v)) :
    List (Term f v) → List (Pos × Context f v × Term f v)
  | [] => []
  | u :: rest =>
    ((contexts u).map fun c =>
      (i :: c.1, (fun y => .Fun g (pre.reverseAux (c.2.1 y :: rest))), c.2.2))
    ++ contextsList g (i + 1) (u :: pre) rest

end

section

variable [BEq f] [Ord v] [Ord v']

/--
The workhorse: given a function that returns the contexts to consider for
rewriting, unify the contexts of the right rule's lhs with the left rule's
lhs, and return the resulting critical pairs.
-/
def cpW
    (sel : Term f (v ⊕ v') → List (Pos × Context f (v ⊕ v') × Term f (v ⊕ v')))
    (rl : Rule f v) (rr : Rule f v') : List (CP f v v') :=
  let rl' := Term.map id Sum.inl rl.lhs
  let rr' := Term.map id Sum.inr rr.lhs
  (sel rr').flatMap fun c =>
    let pos := c.1
    let ctx := c.2.1
    let rr'' := c.2.2
    if Term.isVar rr'' then []
    else
      match Subst.unify rl' rr'' with
      | none => []
      | some subst =>
        [{ left := Subst.apply subst (ctx (Term.map id Sum.inl rl.rhs))
         , top := Subst.apply subst rr'
         , right := Subst.apply subst (Term.map id Sum.inr rr.rhs)
         , leftRule := rl
         , leftPos := pos
         , rightRule := rr
         , subst := subst }]

/-- Determine critical pairs for a pair of rules. -/
def cp (rl : Rule f v) (rr : Rule f v') : List (CP f v v') := cpW contexts rl rr

/-- Determine outer critical pairs for a pair of rules. -/
def cpOut (rl : Rule f v) (rr : Rule f v') : List (CP f v v') :=
  cpW (fun t => (contexts t).take 1) rl rr

/-- Determine inner critical pairs for a pair of rules. -/
def cpIn (rl : Rule f v) (rr : Rule f v') : List (CP f v v') :=
  cpW (fun t => (contexts t).tail) rl rr

/-- Determine all critical pairs for a pair of TRSs. -/
def cps (trs1 : List (Rule f v)) (trs2 : List (Rule f v')) : List (CP f v v') :=
  trs1.flatMap fun rl => trs2.flatMap fun rr => cp rl rr

/--
Determine all inner critical pairs for a pair of TRSs.

A critical pair is *inner* if the left rewrite step is not a root step.
-/
def cpsIn (trs1 : List (Rule f v)) (trs2 : List (Rule f v')) : List (CP f v v') :=
  trs1.flatMap fun rl => trs2.flatMap fun rr => cpIn rl rr

/--
Determine outer critical pairs for a pair of TRSs.

A critical pair is *outer* if the left rewrite step is a root step.
-/
def cpsOut (trs1 : List (Rule f v)) (trs2 : List (Rule f v')) : List (CP f v v') :=
  trs1.flatMap fun rl => trs2.flatMap fun rr => cpOut rl rr

end

section

variable [BEq f] [Ord v]

/--
Determine all inner critical pairs of a single TRS with itself.

The result of `cpsIn' trs` differs from `cpsIn trs trs` in that overlaps of a
rule with itself are returned once, not twice.
-/
def cpsIn' (trs : List (Rule f v)) : List (CP f v v) :=
  (Utils.tails trs).flatMap fun
    | [] => []
    | r1 :: trs' => cpIn r1 r1 ++ trs'.flatMap fun r2 => cpIn r1 r2 ++ cpIn r2 r1

/--
Determine all outer critical pairs of a single TRS with itself.

The result of `cpsOut' trs` differs from `cpsOut trs trs` in two aspects:

* the trivial overlaps of rules with themselves are omitted;
* symmetry is taken into account: overlaps between distinct rules are returned
  once instead of twice.
-/
def cpsOut' (trs : List (Rule f v)) : List (CP f v v) :=
  (Utils.tails trs).flatMap fun
    | [] => []
    | rl :: trs' => trs'.flatMap fun rr => cpOut rl rr

/--
Determine all critical pairs of a single TRS with itself.

Unlike `cps`, `cps'` takes symmetries into account.  See `cpsIn'` and
`cpsOut'` for details.
-/
def cps' (trs : List (Rule f v)) : List (CP f v v) := cpsIn' trs ++ cpsOut' trs

end

end TermRewriting.CriticalPair
