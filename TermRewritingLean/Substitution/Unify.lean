import TermRewritingLean.Substitution.Type
import TermRewritingLean.Substitution.Ops
import TermRewritingLean.Term.Ops

/-!
# Unification

Port of the Haskell module `Data.Rewriting.Substitution.Unify`.

The Haskell version solves the unification problem on a disjoint-set forest
whose nodes are annotated with a description of the subterm they stand for.
That structure is reproduced here on top of Lean `Array`s inside `StateM`;
the `union-find-array` package and the `ST` monad of the original have no
Lean counterpart, but the algorithm — and in particular the shape of the
result, which may contain shared subterms — is the same.

A handful of definitions in this module are `partial`.  This is not a gap in
the port: termination of first-order unification rests on a lexicographic
measure (number of unsolved variables, total term size) whose formalisation is
a substantial proof effort, and the graph traversals below terminate because
of the invariants maintained by the union-find structure rather than
structurally.  Every one of them does terminate on all inputs; only the proof
is missing.
-/

namespace TermRewriting.Subst

open Std

/-! ## The union-find based implementation -/

namespace Unify

variable {f v : Type}

/--
The annotation of a node.  A node either represents

* a variable (in which case it is the only node representing that variable),
* an *expanded* function application whose arguments are represented by nodes,
* or a *pending* function application with ordinary terms as arguments, not
  yet represented in the disjoint-set forest.
-/
inductive Annot (f v : Type) where
  /-- A variable. -/
  | varA : v → Annot f v
  /-- An expanded function application. -/
  | funA : f → List Nat → Annot f v
  /-- A pending function application. -/
  | funP : f → List (Term f v) → Annot f v

/-- Function symbol and arity of a (non-variable) annotation. -/
def Annot.funari : Annot f v → Option (f × Nat)
  | .varA _ => none
  | .funA g ns => some (g, ns.length)
  | .funP g ts => some (g, ts.length)

/--
The state of the unification algorithm: a disjoint-set forest over node
indices (`parent`/`rank`), the annotation of every node, and a map from the
variables encountered so far to their allocated node.
-/
structure UState (f v : Type) [Ord v] where
  /-- Parent pointers of the disjoint-set forest. -/
  parent : Array Nat := #[]
  /-- Union-by-rank information. -/
  rank : Array Nat := #[]
  /-- Node annotations; only the entry of a class representative is current. -/
  annot : Array (Annot f v) := #[]
  /-- Nodes allocated for variables. -/
  vmap : TreeMap v Nat compare := TreeMap.empty

instance [Ord v] : Inhabited (UState f v) := ⟨{}⟩

variable [Ord v]

/-- Allocate a fresh node with the given annotation. -/
def newNode (a : Annot f v) : StateM (UState f v) Nat := do
  let s ← get
  let n := s.parent.size
  set { s with parent := s.parent.push n, rank := s.rank.push 0, annot := s.annot.push a }
  return n

/--
Follow parent pointers to the class representative.  Ranks strictly increase
along parent chains, so the number of nodes is a valid bound on the chain
length and this function is total.
-/
def findAux (par : Array Nat) : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n =>
    let p := par[n]!
    if p == n then n else findAux par fuel p

/-- The class representative of a node. -/
def find (n : Nat) : StateM (UState f v) Nat := do
  let s ← get
  return findAux s.parent s.parent.size n

/--
Create a new node representing a given term.  Variable nodes are shared
whenever possible; function applications are pending initially.
-/
def mkNode : Term f v → StateM (UState f v) Nat
  | .Var x => do
    let s ← get
    match s.vmap.get? x with
    | some n => return n
    | none =>
      let n ← newNode (.varA x)
      modify fun s => { s with vmap := s.vmap.insert x n }
      return n
  | .Fun g ts => newNode (.funP g ts)

/--
Expand a node: if the node is currently a pending function application, turn
it into an expanded one.  The second argument must equal the current
annotation of the node.
-/
def expand (n : Nat) (a : Annot f v) : StateM (UState f v) (Annot f v) :=
  match a with
  | .funP g ts => do
    let ns ← ts.mapM mkNode
    let a' : Annot f v := .funA g ns
    modify fun s => { s with annot := s.annot.set! n a' }
    return a'
  | _ => return a

/-- Merge the classes of two representatives, giving the result annotation `a`. -/
def link (ra rb : Nat) (a : Annot f v) : StateM (UState f v) Unit := do
  let s ← get
  let ka := s.rank[ra]!
  let kb := s.rank[rb]!
  if ka < kb then
    set { s with parent := s.parent.set! ra rb, annot := s.annot.set! rb a }
  else if kb < ka then
    set { s with parent := s.parent.set! rb ra, annot := s.annot.set! ra a }
  else
    set { s with parent := s.parent.set! rb ra
               , rank := s.rank.set! ra (ka + 1)
               , annot := s.annot.set! ra a }

/-- Solve a system of equations between terms that are represented by nodes. -/
partial def solve [BEq f] : List (Nat × Nat) → StateM (UState f v) Bool
  | [] => return true
  | (a, b) :: xs => do
    let ra ← find a
    let rb ← find b
    -- if `ra == rb` then the nodes are already equivalent
    if ra == rb then solve xs
    else
      let s ← get
      match s.annot[ra]?, s.annot[rb]? with
      | some ta, some tb =>
        match ta, tb with
        -- assign term to variable
        | .varA _, _ => do link ra rb tb; solve xs
        | _, .varA _ => do link ra rb ta; solve xs
        | _, _ =>
          match ta.funari, tb.funari with
          | some (g, na), some (g', nb) =>
            if g == g' && na == nb then do
              -- matching function applications: expand ...
              let ta' ← expand ra ta
              let tb' ← expand rb tb
              match ta', tb' with
              | .funA _ ns, .funA _ ms => do
                link ra rb ta'
                -- ... and equate the argument lists
                solve (ns.zip ms ++ xs)
              | _, _ => return false
            else
              -- mismatch, fail
              return false
          | _, _ => return false
      | _, _ => return false

/-- The successors of a node in the resulting graph. -/
def succs (st : UState f v) (n : Nat) : List Nat :=
  match st.annot[findAux st.parent st.parent.size n]? with
  | some (.varA _) => []
  | some (.funA _ ns) => ns
  | some (.funP _ ts) => (ts.flatMap Term.vars).filterMap st.vmap.get?
  | none => []

/--
Depth-first search colouring nodes white (`0`), grey (`1`) while their children
are being visited, and black (`2`) afterwards.  The subgraph is cyclic iff a
grey node is encountered, in which case `none` is returned.
-/
partial def dfs (st : UState f v) (n : Nat) (color : Array Nat) : Option (Array Nat) :=
  match color[n]? with
  | some 0 =>
    match (succs st n).foldlM (fun c m => dfs st m c) (color.set! n 1) with
    | some c => some (c.set! n 2)
    | none => none
  | some 1 => none
  | _ => some color

/-- Check whether the subgraph reachable from the given root is acyclic. -/
def acyclic (st : UState f v) (root : Nat) : Bool :=
  (dfs st root (Array.replicate st.parent.size 0)).isSome

mutual

/--
Translate the class of a node back into a term.  Only called after `acyclic`
has succeeded, which is what makes the recursion terminate.
-/
partial def buildNode (st : UState f v) (n : Nat) : Option (Term f v) :=
  match st.annot[findAux st.parent st.parent.size n]? with
  | some (.varA x) => some (.Var x)
  | some (.funA g ns) => (ns.mapM (buildNode st)).map (Term.Fun g)
  | some (.funP g ts) => (ts.mapM (buildTerm st)).map (Term.Fun g)
  | none => none

/-- Apply the substitution described by the forest to a term. -/
partial def buildTerm (st : UState f v) : Term f v → Option (Term f v)
  | .Var x =>
    match st.vmap.get? x with
    | some n => buildNode st n
    | none => some (.Var x)
  | .Fun g ts => (ts.mapM (buildTerm st)).map (Term.Fun g)

end

end Unify

open Unify in
/--
Unify two terms.  If unification succeeds, return a most general unifier of the
given terms.  We have the following property:

> `unify t u = some s` implies `apply s t = apply s u`

`O(n log n)`, where `n` is the apparent size of the arguments.  Note that the
apparent size of the result may be exponential due to shared subterms.
-/
def unify {f v : Type} [BEq f] [Ord v] (t u : Term f v) : Option (Subst f v) :=
  let act : StateM (UState f v) (Nat × Bool) := do
    let tn ← mkNode t
    let un ← mkNode u
    let ok ← solve [(tn, un)]
    return (tn, ok)
  let ((root, ok), st) := act.run ({} : UState f v)
  if ok && acyclic st root then
    let bindings : Option (List (v × Term f v)) :=
      st.vmap.toList.mapM fun b => (buildNode st b.2).map fun t' => (b.1, t')
    bindings.map fromList
  else
    none

/-! ## Reference implementation -/

variable {f v : Type} [BEq f] [Ord v] [BEq v]

private partial def unifyRefAux :
    List (Term f v × Term f v) → TreeMap v (Term f v) compare →
      Option (TreeMap v (Term f v) compare)
  | [], m => some m
  | (t, u) :: xs, m =>
    let add := fun (x : v) (w : Term f v) =>
      if (Term.Var x : Term f v) == w then unifyRefAux xs m
      else if (Term.vars w).contains x then none
      else
        let app := apply (fromMap (TreeMap.empty.insert x w) : Subst f v)
        unifyRefAux (xs.map fun p => (app p.1, app p.2))
          ((m.map fun _ z => app z).insert x w)
    match t, u with
    | .Var x, w => add x w
    | w, .Var y => add y w
    | .Fun g ts, .Fun g' us =>
      if g == g' && ts.length == us.length then unifyRefAux (ts.zip us ++ xs) m else none

/--
Unify two terms.  This is a simple implementation for testing purposes, and
may be removed in future versions of this library.
-/
def unifyRef (t u : Term f v) : Option (Subst f v) :=
  (unifyRefAux [(t, u)] TreeMap.empty).map fromMap

end TermRewriting.Subst
