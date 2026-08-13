import TermRewritingLean

/-!
# The examples from the Haskell documentation

Every `>>>` example in the haddocks of the Haskell library, checked at compile
time with `#guard`.

One example is *not* reproduced verbatim: the haddock of
`Data.Rewriting.Term.Type.map` claims that

```
map succ pred (Fun 'f' [Var 2, Fun 'g' []]) == Fun 'e' [Var 3, Fun 'f' []]
```

which swaps the roles of the two functions; the result of the code as written
is `Fun 'g' [Var 1, Fun 'h' []]`, and that is what is checked below.
-/

namespace Tests.DocExamples

open TermRewriting
open Term (Var Fun)

/-! ## `Data.Rewriting.Term.Type` -/

-- `fold (\v -> 1) (\f xs -> 1 + sum xs) (Fun 'f' [Var 1, Fun 'g' []])  ==  3`
#guard Term.fold (fun _ => 1) (fun (_ : Char) (xs : List Nat) => 1 + xs.foldl (· + ·) 0)
         (Fun 'f' [Var (1 : Nat), Fun 'g' []]) == 3

-- `map succ pred (Fun 'f' [Var 2, Fun 'g' []])`
#guard Term.map (fun c : Char => Char.ofNat (c.toNat + 1)) (fun n : Nat => n - 1)
         (Fun 'f' [Var 2, Fun 'g' []]) == Fun 'g' [Var 1, Fun 'h' []]

/-! ## `Data.Rewriting.Term.Ops` -/

-- `withArity (Fun 'f' [Var 1, Fun 'f' []])  ==  Fun ('f',2) [Var 1, Fun ('f',0) []]`
#guard Term.withArity (Fun 'f' [Var (1 : Nat), Fun 'f' []])
         == Fun ('f', 2) [Var 1, Fun ('f', 0) []]

-- `properSubterms (Fun 'g' [Fun 'f' [Var 1], Fun 'f' [Var 1]])`
#guard Term.properSubterms (Fun 'g' [Fun 'f' [Var (1 : Nat)], Fun 'f' [Var 1]])
         == [Fun 'f' [Var 1], Var 1, Fun 'f' [Var 1], Var 1]

-- `subterms t == t : properSubterms t`
#guard Term.subterms (Fun 'g' [Fun 'f' [Var (1 : Nat)]])
         == Fun 'g' [Fun 'f' [Var 1]] :: Term.properSubterms (Fun 'g' [Fun 'f' [Var (1 : Nat)]])

-- `vars (Fun 'g' [Var 3, Fun 'f' [Var 1, Var 2, Var 3]])  ==  [3,1,2,3]`
#guard Term.vars (Fun 'g' [Var (3 : Nat), Fun 'f' [Var 1, Var 2, Var 3]]) == [3, 1, 2, 3]

-- `root (Fun 'f' [Var 1, Fun 'g' []])  ==  Right 'f'`
#guard Term.root (Fun 'f' [Var (1 : Nat), Fun 'g' []]) == Sum.inr 'f'

-- `root (Var 1)  ==  Left 1`
#guard Term.root (Var (1 : Nat) : Term Char Nat) == Sum.inl 1

-- `funs (Fun 'f' [Var 3, Fun 'g' [Fun 'f' []]])  ==  "fgf"`
#guard Term.funs (Fun 'f' [Var (3 : Nat), Fun 'g' [Fun 'f' []]]) == ['f', 'g', 'f']

-- `rename (+ 1) (Fun 'f' [Var 1, Fun 'g' [Var 2]])`
#guard Term.rename (· + 1) (Fun 'f' [Var (1 : Nat), Fun 'g' [Var 2]])
         == Fun 'f' [Var 2, Fun 'g' [Var 3]]

/-! ## `Data.Rewriting.Rule.Ops` -/

-- `rename (+ 1) $ Rule {lhs = Fun 'f' [Var 1, Fun 'g' [Var 2]], rhs = Fun 'g' [Var 1]}`
#guard Rule.rename (· + 1)
         ({ lhs := Fun 'f' [Var (1 : Nat), Fun 'g' [Var 2]], rhs := Fun 'g' [Var 1] })
         == ({ lhs := Fun 'f' [Var 2, Fun 'g' [Var 3]], rhs := Fun 'g' [Var 2] } : Rule Char Nat)

-- `funs $ Rule {lhs = Fun 'f' [Var 3, Fun 'g' [Fun 'f' []]], rhs = Fun 'h' [Fun 'f' []]}`
#guard Rule.funs
         ({ lhs := Fun 'f' [Var (3 : Nat), Fun 'g' [Fun 'f' []]], rhs := Fun 'h' [Fun 'f' []] })
         == ['f', 'g', 'f', 'h', 'f']

-- `vars $ Rule {lhs = Fun 'g' [Var 3, Fun 'f' [Var 1, Var 2, Var 3]], rhs = Fun 'g' [Var 4, Var 3]}`
#guard Rule.vars
         ({ lhs := Fun 'g' [Var (3 : Nat), Fun 'f' [Var 1, Var 2, Var 3]]
          , rhs := Fun 'g' [Var 4, Var 3] })
         == [3, 1, 2, 3, 4, 3]

/-! ## `Data.Rewriting.Utils` -/

-- `dropCommonPrefix [1,2,3] [1,2,4,1]  ==  ([3], [4,1])`
#guard Utils.dropCommonPrefix [1, 2, 3] [1, 2, 4, 1] == (([3] : List Nat), ([4, 1] : List Nat))

/-! ## `Data.Rewriting.Term.Parse` -/

-- `parseIO ["x","y"] "f(x,c)"  ==  Fun "f" [Var "x", Fun "c" []]`
#guard (match Term.fromString ["x", "y"] "f(x,c)" with
        | .ok t => t == Fun "f" [Var "x", Fun "c" []]
        | .error _ => false)

/-! ## `Data.Rewriting.Substitution.Match` -/

-- `match t u == Just s   ==>   apply s t == gApply s t == u`
#guard (match Subst.matchTerm (Fun 'f' [Var 'x', Var 'y'])
                              (Fun 'f' [Fun 'a' [], Fun 'b' []]) with
        | some s =>
          Subst.apply s (Fun 'f' [Var 'x', Var 'y']) == Fun 'f' [Fun 'a' [], Fun 'b' []]
            && Subst.gApply s (Fun 'f' [Var 'x', Var 'y'])
                 == some (Fun 'f' [Fun 'a' [], Fun 'b' []])
        | none => false)

/-! ## `Data.Rewriting.Substitution.Unify` -/

-- `unify t u == Just s   ==>   apply s t == apply s u`
#guard (match Subst.unify (Fun 'f' [Var 'x', Fun 'g' [Var 'y']])
                          (Fun 'f' [Fun 'g' [Var 'z'], Var 'x']) with
        | some s =>
          Subst.apply s (Fun 'f' [Var 'x', Fun 'g' [Var 'y']])
            == Subst.apply s (Fun 'f' [Fun 'g' [Var 'z'], Var 'x'])
        | none => false)

/-! ## `Data.Rewriting.Substitution.Ops` -/

-- `(s1 compose s2) apply t  ==  s1 apply (s2 apply t)`
#guard (let s1 : Subst Char Char := Subst.fromList [('y', Fun 'a' [])]
        let s2 : Subst Char Char := Subst.fromList [('x', Fun 'g' [Var 'y'])]
        let t : Term Char Char := Fun 'f' [Var 'x', Var 'y']
        Subst.apply (Subst.compose s1 s2) t == Subst.apply s1 (Subst.apply s2 t))

end Tests.DocExamples
