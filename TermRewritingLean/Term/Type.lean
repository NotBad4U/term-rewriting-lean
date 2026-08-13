/-!
# Terms

Port of the Haskell module `Data.Rewriting.Term.Type`.
-/

namespace TermRewriting

/-- First order terms over function symbols `f` and variables `v`. -/
inductive Term (f v : Type) where
  /-- Variable -/
  | Var : v → Term f v
  /-- Function application -/
  | Fun : f → List (Term f v) → Term f v
  deriving Repr, BEq, Ord, Hashable

instance {f v : Type} [Inhabited v] : Inhabited (Term f v) := ⟨.Var default⟩

namespace Term

variable {f f' v v' α : Type}

/--
Folding terms.

```
#eval fold (fun _ => 1) (fun _ xs => 1 + xs.sum) (Fun 'f' [Var 1, Fun 'g' []])
-- 3, the size of the given term
```
-/
def fold (var : v → α) (fn : f → List α → α) : Term f v → α
  | .Var x    => var x
  | .Fun g ts => fn g (ts.map (fold var fn))

/--
Mapping terms: rename function symbols and variables.

```
#eval map (fun c => Char.ofNat (c.toNat + 1)) (fun n => n - 1) (Fun 'f' [Var 2, Fun 'g' []])
-- Fun 'g' [Var 1, Fun 'h' []]
```
-/
def map (fn : f → f') (var : v → v') : Term f v → Term f' v' :=
  fold (fun x => .Var (var x)) (fun g ts => .Fun (fn g) ts)

end Term

end TermRewriting
