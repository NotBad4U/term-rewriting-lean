import TermRewritingLean

/-!
# A small demonstration of the library

Reads a rewrite system in the WST format, prints it back, normalises a term
with the innermost strategy, and computes the critical pairs of a
non-confluent system.
-/

open TermRewriting

/-- A rewrite system for addition and multiplication, in the WST format. -/
def arith : String :=
  "(VAR x y)
   (RULES
     plus(0,y) -> y
     plus(s(x),y) -> s(plus(x,y))
     times(0,y) -> 0
     times(s(x),y) -> plus(times(x,y),y)
   )
   (COMMENT Peano arithmetic)
  "

/-- The numeral for `n`. -/
def numeral : Nat → Term String String
  | 0 => .Fun "0" []
  | n + 1 => .Fun "s" [numeral n]

/-- Repeatedly apply the leftmost innermost reduct until a normal form is reached. -/
def normalise (trs : List (Rule String String)) : Nat → Term String String →
    Term String String × Nat
  | 0, t => (t, 0)
  | fuel + 1, t =>
    match Rules.innerRewrite trs t with
    | [] => (t, 0)
    | red :: _ =>
      let (u, k) := normalise trs fuel red.result
      (u, k + 1)

/-- Render a term over `String` symbols. -/
def showTerm (t : Term String String) : String :=
  Pretty.render (Term.prettyTerm Pretty.text Pretty.text t)

/-- A small non-confluent system, used to show off critical pairs. -/
def nonConfluent : List (Rule String String) :=
  [ .Fun "f" [.Fun "f" [.Var "x"]] ⟶ .Var "x"
  , .Fun "f" [.Var "x"] ⟶ .Fun "g" [.Var "x"] ]

def main : IO Unit := do
  IO.println "== parsing a WST problem =="
  let prob ← Problem.parseIO arith
  IO.println (Pretty.render (Problem.prettyProblem Pretty.text Pretty.text prob))
  IO.println ""

  IO.println "== the same problem, printed back in the WST format =="
  IO.println (Pretty.render (Problem.prettyWST Pretty.text Pretty.text prob))

  let trs := Problem.allRules prob.rules
  let two := numeral 2
  let three := numeral 3
  let t : Term String String := .Fun "times" [two, three]

  IO.println "== innermost normalisation =="
  let (nf, steps) := normalise trs 1000 t
  IO.println s!"{showTerm t}  →*  {showTerm nf}   ({steps} steps)"
  IO.println ""

  IO.println "== full rewriting: all one-step reducts =="
  let branching : Term String String :=
    .Fun "plus" [.Fun "plus" [numeral 1, numeral 0], .Fun "plus" [numeral 0, numeral 1]]
  IO.println s!"  reducts of {showTerm branching}:"
  for red in Rules.fullRewrite trs branching do
    IO.println s!"  at {red.pos}: {showTerm red.result}"
  IO.println ""

  IO.println "== unification and matching =="
  let u : Term String String := .Fun "f" [.Var "x", .Fun "g" [.Var "y"]]
  let w : Term String String := .Fun "f" [.Fun "g" [.Var "z"], .Var "x"]
  match Subst.unify u w with
  | none => IO.println s!"  {showTerm u} and {showTerm w} are not unifiable"
  | some s =>
    IO.println s!"  mgu of {showTerm u} and {showTerm w}:"
    IO.println s!"    {Pretty.render (Subst.prettySubst Pretty.text Pretty.text s)}"
    IO.println s!"    both sides become {showTerm (Subst.apply s u)}"
  match Subst.matchTerm (Term.Fun "plus" [.Var "x", .Var "y"]) (.Fun "plus" [two, three]) with
  | none => IO.println "  no match"
  | some m =>
    IO.println s!"  plus(x,y) matches {showTerm (.Fun "plus" [two, three])} with"
    IO.println s!"    {Pretty.render (Subst.prettySubst Pretty.text Pretty.text m)}"
  IO.println ""

  IO.println "== critical pairs =="
  for cp in CriticalPair.cps' nonConfluent do
    let shw := fun (t : Term String (String ⊕ String)) =>
      Pretty.render (Term.prettyTerm Pretty.text
        (fun x => Pretty.text (match x with | .inl a => a ++ "₁" | .inr b => b ++ "₂")) t)
    IO.println s!"  {shw cp.left}  ←  {shw cp.top}  →  {shw cp.right}   (at {cp.leftPos})"
