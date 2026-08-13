import TermRewritingLean.Substitution
import TermRewritingLean.Pos
import TermRewritingLean.Rule

/-!
# Simple rewriting

Port of the Haskell module `Data.Rewriting.Rules.Rewrite`.

Note: the rules are assumed to be non-creating, i.e. variables on the rhs
should also occur on the lhs.  Rules violating this constraint will have no
effect.
-/

namespace TermRewriting.Rules

variable {f v v' : Type}

/--
A reduct.  It contains the resulting term, the position that the term was
rewritten at, the applied rule, and the matching substitution.
-/
structure Reduct (f v v' : Type) [Ord v'] where
  /-- The resulting term. -/
  result : Term f v
  /-- The position the term was rewritten at. -/
  pos : Pos
  /-- The applied rule. -/
  rule : Rule f v'
  /-- The matcher of the rule's left-hand side against the redex. -/
  subst : GSubst v' f v

/-- A rewrite strategy. -/
abbrev Strategy (f v v' : Type) [Ord v'] := Term f v → List (Reduct f v v')

private def listContextsAux {α : Type} (n : Nat) (pre : List α → List α) :
    List α → List (Nat × (α → List α) × α)
  | [] => []
  | x :: xs => (n, fun y => pre (y :: xs), x) :: listContextsAux (n + 1) (fun ys => pre (x :: ys)) xs

/--
Return a list of contexts of a list.  Each returned element is an element
index (starting from 0), a function that replaces the list element by a new
one, and the original element.
-/
def listContexts {α : Type} (l : List α) : List (Nat × (α → List α) × α) :=
  listContextsAux 0 id l

/--
Root rewriting: apply rules only at the root of the term.

This is mainly useful as a building block for various rewriting strategies.
-/
def rootRewrite [BEq f] [BEq v] [Ord v'] (trs : List (Rule f v')) : Strategy f v v' := fun t =>
  trs.flatMap fun r =>
    match Subst.matchTerm r.lhs t with
    | none => []
    | some s =>
      match Subst.gApply s r.rhs with
      | none => []
      | some t' => [{ result := t', pos := [], rule := r, subst := s }]

/--
Nested rewriting: apply a rewriting strategy to all arguments of a function
symbol, left to right.  For variables, the result will be empty.

This is another building block for rewriting strategies.
-/
def nested [Ord v'] (s : Strategy f v v') : Strategy f v v'
  | .Var _ => []
  | .Fun g ts =>
    (listContexts ts).flatMap fun c =>
      (s c.2.2).map fun r => { r with result := .Fun g (c.2.1 r.result), pos := c.1 :: r.pos }

/--
Where in a term a strategy looks for redexes.  Haskell defines `fullRewrite`,
`outerRewrite` and `innerRewrite` by recursion through the higher-order
combinator `nested`; Lean cannot see that such a recursion terminates, so the
three strategies share one structurally recursive traversal that is
parameterised by this flag.
-/
inductive Order where
  /-- Rewrite anywhere. -/
  | full
  /-- Rewrite at outermost redexes only. -/
  | outer
  /-- Rewrite at innermost redexes only. -/
  | inner
  deriving Repr, BEq, DecidableEq

mutual

/-- The traversal shared by `fullRewrite`, `outerRewrite` and `innerRewrite`. -/
def rewriteWith [BEq f] [BEq v] [Ord v'] (o : Order) (trs : List (Rule f v')) :
    Term f v → List (Reduct f v v')
  | .Var x => rootRewrite trs (.Var x)
  | .Fun g ts =>
    match o with
    | .full => rootRewrite trs (.Fun g ts) ++ nestedWith o trs g 0 [] ts
    | .outer =>
      match rootRewrite trs (.Fun g ts) with
      | [] => nestedWith o trs g 0 [] ts
      | rs => rs
    | .inner =>
      match nestedWith o trs g 0 [] ts with
      | [] => rootRewrite trs (.Fun g ts)
      | rs => rs

/--
`nested` specialised to `rewriteWith`: `pre` holds the arguments to the left
of the one currently under consideration, in reverse order, and `i` is its
index.
-/
def nestedWith [BEq f] [BEq v] [Ord v'] (o : Order) (trs : List (Rule f v'))
    (g : f) (i : Nat) (pre : List (Term f v)) : List (Term f v) → List (Reduct f v v')
  | [] => []
  | u :: rest =>
    ((rewriteWith o trs u).map fun r =>
        { r with result := .Fun g (pre.reverseAux (r.result :: rest)), pos := i :: r.pos })
    ++ nestedWith o trs g (i + 1) (u :: pre) rest

end

/--
Full rewriting: apply rules anywhere in the term.

Reducts are returned in pre-order: the first is a leftmost, outermost redex.
-/
def fullRewrite [BEq f] [BEq v] [Ord v'] (trs : List (Rule f v')) : Strategy f v v' :=
  rewriteWith .full trs

/--
Outer rewriting: apply rules at outermost redexes.

Reducts are returned in left to right order.
-/
def outerRewrite [BEq f] [BEq v] [Ord v'] (trs : List (Rule f v')) : Strategy f v v' :=
  rewriteWith .outer trs

/--
Inner rewriting: apply rules at innermost redexes.

Reducts are returned in left to right order.
-/
def innerRewrite [BEq f] [BEq v] [Ord v'] (trs : List (Rule f v')) : Strategy f v v' :=
  rewriteWith .inner trs

end TermRewriting.Rules
