import TermRewritingLean.Pos
import TermRewritingLean.Term.Type
import TermRewritingLean.Substitution.Match

/-!
# Operations on terms

Port of the Haskell module `Data.Rewriting.Term.Ops`.
-/

namespace TermRewriting.Term

variable {f v v' : Type}

/-! ## Operations on terms -/

/--
Annotate each occurrence of a function symbol with its actual arity, i.e. its
number of arguments.

```
#eval withArity (Fun 'f' [Var 1, Fun 'f' []])
-- Fun ('f', 2) [Var 1, Fun ('f', 0) []]
```
-/
def withArity : Term f v → Term (f × Nat) v :=
  fold .Var (fun g ts => .Fun (g, ts.length) ts)

/-- Return the subterm at a given position. -/
def subtermAt : Term f v → Pos → Option (Term f v)
  | t, [] => some t
  | .Fun _ ts, i :: p =>
    match ts[i]? with
    | some t => subtermAt t p
    | none => none
  | .Var _, _ :: _ => none

mutual

/--
Return the list of all proper subterms.

```
#eval properSubterms (Fun 'g' [Fun 'f' [Var 1], Fun 'f' [Var 1]])
-- [Fun 'f' [Var 1], Var 1, Fun 'f' [Var 1], Var 1]
```
-/
def properSubterms : Term f v → List (Term f v)
  | .Var _ => []
  | .Fun _ ts => subtermsList ts

/-- Return the list of all subterms, `t :: properSubterms t`. -/
def subterms (t : Term f v) : List (Term f v) :=
  t :: match t with
       | .Var _ => []
       | .Fun _ ts => subtermsList ts

private def subtermsList : List (Term f v) → List (Term f v)
  | [] => []
  | t :: ts => subterms t ++ subtermsList ts

end

/-- Replace the subterm at a given position. -/
def replaceAt : Term f v → Pos → Term f v → Option (Term f v)
  | _, [], t' => some t'
  | .Fun g ts, i :: p, t' =>
    match ts[i]? with
    | some t => (replaceAt t p t').map fun t'' => .Fun g (ts.set i t'')
    | none => none
  | .Var _, _ :: _, _ => none

/--
Difference-list version of `vars`.  We have `varsDL t vs = vars t ++ vs`.
-/
def varsDL : Term f v → List v → List v :=
  fold (fun x acc => x :: acc) (fun _ fs => fs.foldr (· ∘ ·) id)

/--
Return the list of all variables in the term, from left to right.

```
#eval vars (Fun 'g' [Var 3, Fun 'f' [Var 1, Var 2, Var 3]])   -- [3, 1, 2, 3]
```
-/
def vars (t : Term f v) : List v := varsDL t []

/--
Difference-list version of `funs`.  We have `funsDL t fs = funs t ++ fs`.
-/
def funsDL : Term f v → List f → List f :=
  fold (fun _ => id) (fun g xs => (g :: ·) ∘ xs.foldr (· ∘ ·) id)

/--
Return the list of all function symbols in the term, from left to right.

```
#eval funs (Fun 'f' [Var 3, Fun 'g' [Fun 'f' []]])   -- ['f', 'g', 'f']
```
-/
def funs (t : Term f v) : List f := funsDL t []

/--
Return the root symbol of the given term: `Sum.inr f` for a function
application, `Sum.inl x` for a variable (Haskell's `Either v f`).
-/
def root : Term f v → v ⊕ f
  | .Fun g _ => .inr g
  | .Var x => .inl x

/-- Rename the variables in a term. -/
def rename (r : v → v') (t : Term f v) : Term f v' := map id r t

/-! ## Predicates on terms -/

/-- Return `true` if the term is a variable, `false` otherwise. -/
def isVar : Term f v → Bool
  | .Var _ => true
  | .Fun _ _ => false

/-- Return `true` if the term is a function application, `false` otherwise. -/
def isFun : Term f v → Bool
  | .Var _ => false
  | .Fun _ _ => true

/-- Check whether the term is a ground term, i.e. contains no variables. -/
def isGround (t : Term f v) : Bool := (vars t).isEmpty

/-- Check whether the term is linear, i.e. contains each variable at most once. -/
def isLinear [Ord v] (t : Term f v) : Bool :=
  (MultiSet.fromList (vars t)).toOccurList.all fun (_, c) => c == 1

/-- Check whether the first term is an instance of the second term. -/
def isInstanceOf [BEq f] [BEq v] [Ord v'] (t : Term f v) (u : Term f v') : Bool :=
  (Subst.matchTerm u t).isSome

/-- Check whether two terms are variants of each other. -/
def isVariantOf [BEq f] [Ord v] [BEq v] [Ord v'] [BEq v'] (t : Term f v) (u : Term f v') : Bool :=
  isInstanceOf t u && isInstanceOf u t

end TermRewriting.Term
