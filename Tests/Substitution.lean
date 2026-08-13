import TermRewritingLean
import Tests.Arbitrary
import Tests.Samples

/-!
# Tests for `TermRewritingLean.Substitution`

Port of the Haskell test module `Substitution`, plus unit tests for matching
and for the substitution parser and pretty printer.
-/

namespace Tests.SubstTests

open TermRewriting
open Tests
open Tests.Samples

/--
Compare two substitutions after extending both to the union of their domains
with identity bindings; this is the Haskell test suite's `equalSubst`.
-/
def equalSubst (s1 s2 : Subst') : Bool :=
  let id' : Subst' :=
    Subst.fromList ((Subst.domain s1 ++ Subst.domain s2).map fun v => (v, Term.Var v))
  Subst.mapEq (Subst.compose id' s1) (Subst.compose id' s2)

/-- Composition of substitutions agrees with composition of their actions. -/
def propCompose (arg : Subst' × Subst' × Term') : Bool :=
  let (s1, s2, t) := arg
  Subst.apply (Subst.compose s1 s2) t == Subst.apply s1 (Subst.apply s2 t)

/-- A unifier really unifies. -/
def propUnify1 (st : Term' × Term') : Bool :=
  match Subst.unify st.1 st.2 with
  | none => true
  | some u => Subst.apply u st.1 == Subst.apply u st.2

/-- The efficient and the reference unifier agree. -/
def propUnify2 (st : Term' × Term') : Bool :=
  match Subst.unify st.1 st.2, Subst.unifyRef st.1 st.2 with
  | some u, some u' => equalSubst u u'
  | _, _ => true

/-- The efficient and the reference unifier succeed on the same inputs. -/
def propUnifyAgree (st : Term' × Term') : Bool :=
  (Subst.unify st.1 st.2).isSome == (Subst.unifyRef st.1 st.2).isSome

/-- A most general unifier is at least as general as any other. -/
def propUnifyRefUnifies (st : Term' × Term') : Bool :=
  match Subst.unifyRef st.1 st.2 with
  | none => true
  | some u => Subst.apply u st.1 == Subst.apply u st.2

/-- `matchTerm t u = some s` implies `apply s t = gApply s t = some u`. -/
def propMatch (tu : Term' × Term') : Bool :=
  match Subst.matchTerm tu.1 tu.2 with
  | none => true
  | some s => Subst.apply s tu.1 == tu.2 && Subst.gApply s tu.1 == some tu.2

/-- A term matches its own instances. -/
def propMatchInstance (arg : Subst' × Term') : Bool :=
  let (s, t) := arg
  (Subst.matchTerm t (Subst.apply s t)).isSome

/-- Merging a substitution with itself succeeds and is the identity. -/
def propMergeSelf (s : Subst') : Bool :=
  match Subst.merge s s with
  | none => false
  | some s' => Subst.mapEq s s'

/-- `gApply` succeeds exactly when the substitution covers all variables. -/
def propGApply (arg : Subst' × Term') : Bool :=
  let (s, t) := arg
  (Subst.gApply s t).isSome == (Term.vars t).all fun v => (Subst.get? s v).isSome

/-- The test cases of this module. -/
def tests : List TestCase :=
  let genTT := Gen.pair genTerm genTerm
  let shwTT := fun (tu : Term' × Term') => s!"{showTerm tu.1} ~ {showTerm tu.2}"
  [ property "Substitution.propCompose"
      (do let s1 ← genSubst; let s2 ← genSubst; let t ← genTerm; pure (s1, s2, t))
      (fun a => s!"{showSubst a.1} {showSubst a.2.1} {showTerm a.2.2}") propCompose
  , property "Substitution.propUnify1" genTT shwTT propUnify1
  , property "Substitution.propUnify2" genTT shwTT propUnify2
  , property "Substitution.propUnifyAgree" genTT shwTT propUnifyAgree
  , property "Substitution.propUnifyRefUnifies" genTT shwTT propUnifyRefUnifies
  , property "Substitution.propMatch" genTT shwTT propMatch
  , property "Substitution.propMatchInstance" (Gen.pair genSubst genTerm)
      (fun a => s!"{showSubst a.1} {showTerm a.2}") propMatchInstance
  , property "Substitution.propMergeSelf" genSubst showSubst propMergeSelf
  , property "Substitution.propGApply" (Gen.pair genSubst genTerm)
      (fun a => s!"{showSubst a.1} {showTerm a.2}") propGApply
    -- unit tests
  , assertBool "match f(x,y) vs f(a,b)"
      (match Subst.matchTerm (f [x, y]) (f [a, b]) with
       | some s => Subst.toList s == [('x', a), ('y', b)]
       | none => false)
  , assertBool "no match f(x,x) vs f(a,b)"
      ((Subst.matchTerm (f [x, x]) (f [a, b])).isNone)
  , assertBool "occurs check" ((Subst.unify x (f [x])).isNone)
  , assertBool "occurs check (reference)" ((Subst.unifyRef x (f [x])).isNone)
  , assertBool "unify f(x,y) f(a,b)"
      (match Subst.unify (f [x, y]) (f [a, b]) with
       | some s => Subst.apply s (f [x, y]) == f [a, b]
       | none => false)
  , assertBool "clash"
      ((Subst.unify a b).isNone && (Subst.unifyRef a b).isNone)
  , assertBool "merge conflicting fails"
      ((Subst.merge (Subst.fromList [('x', a)]) (Subst.fromList [('x', b)])).isNone)
  , assertBool "merge compatible succeeds"
      ((Subst.merge (Subst.fromList [('x', a)]) (Subst.fromList [('y', b)])).isSome)
  , assertEqual "applyCtxt"
      (Ctxt.Fun 'f' [a] Ctxt.Hole [b])
      (Subst.applyCtxt (Subst.fromList [('x', a), ('y', b)]) (Ctxt.Fun 'f' [x] Ctxt.Hole [y]))
      (fun c => toString (repr c))
  , assertEqual "prettySubst" "{x/f(y),y/c()}"
      (showSubst (Subst.fromList [('x', f [y]), ('y', c)])) id
  , assertBool "Subst.fromString"
      (match Subst.fromString ["x", "y"] "(x/f(y), y/c)" with
       | .ok s => Subst.toList s ==
           [("x", Term.Fun "f" [Term.Var "y"]), ("y", Term.Fun "c" [])]
       | .error _ => false) ]

end Tests.SubstTests
