import TermRewritingLean.Substitution
import TermRewritingLean.Rule.Type
import TermRewritingLean.Pos

/-!
# Critical pairs

Port of the Haskell module `Data.Rewriting.CriticalPair.Type`.
-/

namespace TermRewriting

/--
A critical pair.  Critical pairs (should) have the following properties:

```
top   = Ctxt.ofTerm top pos (Term.map id Sum.inl leftRule.lhs)
left  = Ctxt.ofTerm top pos (Term.map id Sum.inl leftRule.rhs)
top   = Subst.apply subst (Term.map id Sum.inr rightRule.lhs)
right = Subst.apply subst (Term.map id Sum.inr rightRule.rhs)
```

Furthermore, `leftPos` is a non-variable position of `rightRule.lhs` and
`subst` is a most general substitution with these properties.
-/
structure CP (f v v' : Type) [Ord v] [Ord v'] where
  /-- Left reduct. -/
  left : Term f (v ⊕ v')
  /-- Source. -/
  top : Term f (v ⊕ v')
  /-- Right reduct. -/
  right : Term f (v ⊕ v')
  /-- Rule applied on the left side. -/
  leftRule : Rule f v
  /-- Position of the left rule application. -/
  leftPos : Pos
  /-- Rule applied on the right side. -/
  rightRule : Rule f v'
  /-- Common substitution of the rewrite steps. -/
  subst : Subst f (v ⊕ v')

instance {f v v' : Type} [Ord v] [Ord v'] [Repr f] [Repr v] [Repr v'] : Repr (CP f v v') where
  reprPrec cp _ :=
    Std.Format.text "CP " ++ repr (cp.left, cp.top, cp.right) ++ Std.Format.line
      ++ repr (cp.leftRule, cp.leftPos, cp.rightRule)

end TermRewriting
