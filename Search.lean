import Lean
import TermRewritingLean

/-!
# A Loogle-like index for this library

A tiny declaration browser for the `TermRewriting` namespace, built on the Lean
environment.  It needs no dependencies beyond Lean core, so it does not affect
`lake build`; run it on demand with

```
lake env lean Search.lean
```

and edit the queries at the bottom of the file.  Four commands are provided:

* `#index` — every declaration, with its type.
* `#index TermRewriting.Subst` — only declarations under the given prefix.
* `#uses Term Subst` — declarations whose *type* mentions all of the given
  constants.  This is the useful part of a Loogle query: `#uses Rule Pos` finds
  everything relating rules and positions.
* `#named "unify"` — declarations whose name contains the given substring.
-/

open Lean Elab Command Meta

namespace TermRewriting.Search

/-- Final components of declarations the compiler generates. -/
private def generated : List String :=
  ["rec", "recOn", "casesOn", "below", "brecOn", "ibelow", "binductionOn", "ndrec",
   "noConfusion", "noConfusionType", "injEq", "inj", "sizeOf_spec", "sizeOf_eq",
   "eq_def", "ctorIdx", "toCtorIdx", "ctorElim", "ctorElimType", "elim", "ofNat", "mk"]

/-- Prefixes of numbered components the elaborator introduces (`match_1`, …). -/
private def numbered : List String := ["match_", "proof_", "eq_", "_cstage", "_unsafe"]

/-- Is `n` a declaration a human wrote? -/
private def interesting (n : Name) : Bool :=
  !n.isInternal && !n.isAnonymous
    && !generated.contains n.getString!
    && !n.components.any fun c => numbered.any (·.isPrefixOf c.toString)

/--
Collect `name : type` lines for every declaration under `pre` that satisfies
`keep`, sorted by name.
-/
def entries (pre : Name) (keep : Name → ConstantInfo → Bool) :
    CommandElabM (Array String) :=
  liftTermElabM do
    let env ← getEnv
    let mut out := #[]
    for (n, ci) in env.constants.toList do
      if pre.isPrefixOf n && interesting n && !ci.isUnsafe && keep n ci then
        out := out.push s!"{n} : {(← ppExpr ci.type).pretty 100}"
    return out.qsort (· < ·)

/-- Report a query's results, or say that it matched nothing. -/
def report (what : String) (es : Array String) : CommandElabM Unit :=
  if es.isEmpty then logInfo s!"{what}: no matches"
  else logInfo (s!"{what} — {es.size} matches\n\n" ++ String.intercalate "\n" es.toList)

/-- `#index` lists the whole library; `#index Ns` restricts to a prefix. -/
elab "#index" pre:(ident)? : command => do
  let n := match pre with | some i => i.getId | none => `TermRewriting
  report s!"#index {n}" (← entries n fun _ _ => true)

/-- `#uses c₁ … cₙ` lists declarations whose type mentions all of `c₁ … cₙ`. -/
elab "#uses" ids:ident+ : command => do
  let cs ← ids.mapM fun i => liftCoreM <| realizeGlobalConstNoOverload i
  report s!"#uses {cs.toList}" <|
    ← entries `TermRewriting fun _ ci =>
        let used := ci.type.getUsedConstants
        cs.all fun c => used.contains c

/-- `#named "s"` lists declarations whose name contains `s`. -/
elab "#named" s:str : command => do
  let needle := s.getString
  report s!"#named {needle.quote}" <|
    ← entries `TermRewriting fun n _ => (n.toString.splitOn needle).length > 1

end TermRewriting.Search

-- Edit the queries below and re-run `lake env lean Search.lean`.

#index TermRewriting.Subst

#uses TermRewriting.Rule TermRewriting.Pos

#named "unif"
