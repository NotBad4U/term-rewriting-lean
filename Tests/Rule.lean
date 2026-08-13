import TermRewritingLean
import Tests.Arbitrary
import Tests.Samples

/-!
# Tests for `TermRewritingLean.Rule` and `TermRewritingLean.Rules`

Port of the Haskell test module `Rule`, plus unit tests for the rewriting
strategies, which the Haskell test suite does not cover.
-/

namespace Tests.RuleTests

open TermRewriting
open Tests
open Tests.Samples

/-- Turn a pair of terms into a rule. -/
private def rule (lr : Term' × Term') : Rule' := { lhs := lr.1, rhs := lr.2 }

/-- `p` holds for `l -> r` iff `q` holds for `r -> l`. -/
private def dual (p q : Rule' → Bool) (lr : Term' × Term') : Bool :=
  p (rule lr) == q (rule (lr.2, lr.1))

/-- Left and right linearity are dual. -/
def propLeftRightLinearDual := dual Rule.isLeftLinear Rule.isRightLinear

/-- Collapsing and expanding are dual. -/
def propCollapsingExpandingDual := dual Rule.isCollapsing Rule.isExpanding

/-- Erasing and creating are dual. -/
def propErasingCreatingDual := dual Rule.isErasing Rule.isCreating

/-- A rule is linear iff both its sides are. -/
def propLinear (lr : Term' × Term') : Bool :=
  Rule.isLinear (rule lr) == (Rule.isLeftLinear (rule lr) && Rule.isRightLinear (rule lr))

/-- A rule is valid iff it is neither creating nor expanding. -/
def propValid (lr : Term' × Term') : Bool :=
  Rule.isValid (rule lr) == !(Rule.isCreating (rule lr) || Rule.isExpanding (rule lr))

/-- `Rule.funs`/`Rule.vars` collect both sides. -/
def propFunsVars (lr : Term' × Term') : Bool :=
  let r := rule lr
  Rule.funs r == Term.funs r.lhs ++ Term.funs r.rhs
    && Rule.vars r == Term.vars r.lhs ++ Term.vars r.rhs

/-- Every rule is a variant of itself. -/
def propVariantOfSelf (lr : Term' × Term') : Bool :=
  Rule.isVariantOf (rule lr) (rule lr)

/-- An instance of a rule really is an instance of it. -/
def propInstance (arg : Subst' × Term' × Term') : Bool :=
  let (s, l, r) := arg
  Rule.isInstanceOf (Subst.applyRule s (rule (l, r))) (rule (l, r))

/-- A reduct of a full rewrite step is reachable at the reported position. -/
def propRewriteSound (t : Term') : Bool :=
  (Rules.fullRewrite trs1 t).all fun red =>
    match Term.subtermAt t red.pos, Term.subtermAt red.result red.pos with
    | some redex, some contractum =>
      Subst.gApply red.subst red.rule.lhs == some redex
        && Subst.gApply red.subst red.rule.rhs == some contractum
        && Term.replaceAt t red.pos contractum == some red.result
    | _, _ => false

/-- Outer reducts are not below another reduct's position. -/
def propOuterRewrite (t : Term') : Bool :=
  let outer := Rules.outerRewrite trs1 t
  let full := Rules.fullRewrite trs1 t
  outer.all fun r => full.any fun r' => r.pos == r'.pos && r.result == r'.result

/-- Inner reducts are also full reducts. -/
def propInnerRewrite (t : Term') : Bool :=
  let inner := Rules.innerRewrite trs1 t
  let full := Rules.fullRewrite trs1 t
  inner.all fun r => full.any fun r' => r.pos == r'.pos && r.result == r'.result

/-- Structural equality of reducts, comparing substitutions as maps. -/
def reductEq (r r' : Rules.Reduct Fun' Var' Var') : Bool :=
  r.result == r'.result && r.pos == r'.pos && r.rule == r'.rule
    && Subst.mapEq r.subst r'.subst

/-- Structural equality of lists of reducts. -/
def reductsEq (rs rs' : List (Rules.Reduct Fun' Var' Var')) : Bool :=
  rs.length == rs'.length && (rs.zip rs').all fun p => reductEq p.1 p.2

/--
`fullRewrite` satisfies the Haskell definition
`fullRewrite trs t = rootRewrite trs t ++ nested (fullRewrite trs) t`.
-/
def propFullRewriteDef (t : Term') : Bool :=
  reductsEq (Rules.fullRewrite trs1 t)
    (Rules.rootRewrite trs1 t ++ Rules.nested (Rules.fullRewrite trs1) t)

/--
`outerRewrite` satisfies the Haskell definition
`outerRewrite trs t = case rootRewrite trs t of [] -> nested (outerRewrite trs) t; rs -> rs`.
-/
def propOuterRewriteDef (t : Term') : Bool :=
  reductsEq (Rules.outerRewrite trs1 t)
    (match Rules.rootRewrite trs1 t with
     | [] => Rules.nested (Rules.outerRewrite trs1) t
     | rs => rs)

/--
`innerRewrite` satisfies the Haskell definition
`innerRewrite trs t = case nested (innerRewrite trs) t of [] -> rootRewrite trs t; rs -> rs`.
-/
def propInnerRewriteDef (t : Term') : Bool :=
  reductsEq (Rules.innerRewrite trs1 t)
    (match Rules.nested (Rules.innerRewrite trs1) t with
     | [] => Rules.rootRewrite trs1 t
     | rs => rs)

/-- The test cases of this module. -/
def tests : List TestCase :=
  let genLR := Gen.pair genTerm genTerm
  let shwLR := fun (lr : Term' × Term') => s!"{showTerm lr.1} -> {showTerm lr.2}"
  [ property "Rule.propLeftRightLinearDual" genLR shwLR propLeftRightLinearDual
  , property "Rule.propCollapsingExpandingDual" genLR shwLR propCollapsingExpandingDual
  , property "Rule.propErasingCreatingDual" genLR shwLR propErasingCreatingDual
  , property "Rule.propLinear" genLR shwLR propLinear
  , property "Rule.propValid" genLR shwLR propValid
  , property "Rule.propFunsVars" genLR shwLR propFunsVars
  , property "Rule.propVariantOfSelf" genLR shwLR propVariantOfSelf
  , property "Rule.propInstance"
      (do let s ← genSubst; let l ← genTerm; let r ← genTerm; pure (s, l, r))
      (fun a => s!"{showSubst a.1} {showTerm a.2.1} -> {showTerm a.2.2}") propInstance
  , property "Rules.propRewriteSound" genTerm showTerm propRewriteSound
  , property "Rules.propOuterRewrite" genTerm showTerm propOuterRewrite
  , property "Rules.propInnerRewrite" genTerm showTerm propInnerRewrite
  , property "Rules.propFullRewriteDef" genTerm showTerm propFullRewriteDef
  , property "Rules.propOuterRewriteDef" genTerm showTerm propOuterRewriteDef
  , property "Rules.propInnerRewriteDef" genTerm showTerm propInnerRewriteDef
    -- the HUnit tests of the Haskell test suite
  , assertEqual "isLeftLinear" true (Rule.isLeftLinear (x ⟶ f [x, x])) toString
  , assertEqual "~isLeftLinear" false
      (Rule.isLeftLinear (f [x, g [a, b, x], y] ⟶ z)) toString
  , assertEqual "isCollapsing" true (Rule.isCollapsing (g [a, b] ⟶ x)) toString
  , assertEqual "~isCollapsing" false (Rule.isCollapsing (z ⟶ g [x, h [x]])) toString
    -- additional unit tests
  , assertEqual "Rules.funs" ['f', 'g', 'a', 'f', 'a', 'h', 'a', 'a', 'b']
      (Rules.funs trs1) toString
  , assertEqual "Rules.lhss" [f [x, x], f [a, y], a] (Rules.lhss trs1)
      (fun ts => toString (ts.map showTerm))
  , assertEqual "Rule.rename"
      ((Term.Fun 'f' [Term.Var 1, Term.Fun 'g' [Term.Var 2]] : Term Fun' Nat)
        ⟶ Term.Fun 'g' [Term.Var 1])
      (Rule.rename (fun (c : Char) => if c == 'x' then 1 else 2)
        ((f [x, g [y]]) ⟶ (g [x])))
      (fun r => toString (repr r))
  , assertEqual "fullRewrite count" 4
      (Rules.fullRewrite trs1 (f [a, a])).length toString
  , assertEqual "outerRewrite positions" [([] : Pos), []]
      ((Rules.outerRewrite trs1 (f [a, a])).map (·.pos)) toString
  , assertEqual "innerRewrite positions" [[0], [1]]
      ((Rules.innerRewrite trs1 (f [a, a])).map (·.pos)) toString
  , assertBool "Rules.isValid" (Rules.isValid trs1)
  , assertBool "Rules.restrictFuns"
      (Rules.restrictFuns (fun c => c != 'h') trs1 == [f [x, x] ⟶ g [a, x], a ⟶ b])
  , assertBool "Rule.isDuplicating" (Rule.isDuplicating (f [x] ⟶ g [x, x]))
  , assertBool "Rule.not isDuplicating" (!Rule.isDuplicating (f [x, x] ⟶ g [x]))
  , assertEqual "Rules.listContexts indices" [0, 1, 2]
      ((Rules.listContexts [a, b, c]).map (·.1)) toString
  , assertEqual "Rules.listContexts elements" [a, b, c]
      ((Rules.listContexts [a, b, c]).map (·.2.2)) (fun ts => toString (ts.map showTerm))
  , assertEqual "Rules.listContexts replacement" [[x, b, c], [a, x, c], [a, b, x]]
      ((Rules.listContexts [a, b, c]).map (fun ctx => ctx.2.1 x))
      (fun l => toString (l.map (fun ts => ts.map showTerm)))
  , assertEqual "Rules.nested" [[0], [1]]
      ((Rules.nested (Rules.rootRewrite trs1) (g [a, a])).map (·.pos)) toString ]

end Tests.RuleTests
