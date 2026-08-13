import TermRewritingLean.Problem.Type
import TermRewritingLean.Rule.Pretty

/-!
# Pretty-printing termination problems

Port of the Haskell module `Data.Rewriting.Problem.Pretty`.

`ansi-wl-pprint`'s `align` (which sets the indentation to the current column)
has no counterpart in `Std.Format`; it is the identity here.  `underline`
emits ANSI escapes in Haskell and is likewise plain text here.
-/

namespace TermRewriting

open Pretty

namespace Problem

variable {f v : Type}

private def block (n : String) (pp : Doc) : Doc :=
  text "(" ++ hang 3 (text n ++ line ++ pp) ++ line ++ text ")" ++ line

private def maybeBlock {α : Type} (n : String) (o : Option α) (fpp : α → Doc) : Doc :=
  match o with
  | some e => block n (fpp e)
  | none => empty

/-- Pretty-print a problem in the WST format. -/
def prettyWST (fn : f → Doc) (var : v → Doc) (prob : Problem f v) : Doc :=
  let ppStrat : Strategy → Doc
    | .Innermost => text "INNERMOST"
    | .Outermost => text "OUTERMOST"
    | .Full => empty
  let ppVars (vs : List v) : Doc := fillSep (vs.map var)
  let ppRule (sep : String) (r : Rule f v) : Doc := Rule.prettyRule (text sep) fn var r
  let ppTheory : Theory f v → Doc
    | .SymbolProperty p fs => block p (fillSep (fs.map fn))
    | .Equations rs => block "EQUATIONS" (vcat (rs.map (ppRule "==")))
  let ppTheories (thys : List (Theory f v)) : Doc := vcat (thys.map ppTheory)
  let ppSignature (sigs : List (f × Nat)) : Doc :=
    fillSep (sigs.map fun (g, i) => parens (fn g <+> int i))
  let ppRules (rp : RulesPair f v) : Doc :=
    vcat (rp.strictRules.map (ppRule "->") ++ rp.weakRules.map (ppRule "->="))
  printWhen (prob.startTerms != .AllTerms) (block "STARTTERM" (text "CONSTRUCTOR-BASED"))
    ++ printWhen (prob.strategy != .Full) (block "STRATEGY" (ppStrat prob.strategy))
    ++ maybeBlock "THEORY" prob.theory ppTheories
    ++ block "VAR" (ppVars prob.variables)
    ++ maybeBlock "SIG" prob.signature ppSignature
    ++ block "RULES" (ppRules prob.rules)
    ++ maybeBlock "COMMENT" prob.comment text

/-- Pretty-print a problem in the WST format, using the default printers. -/
def prettyWST' [Pretty f] [Pretty v] (prob : Problem f v) : Doc :=
  prettyWST pretty pretty prob

/-- Pretty-print a problem in a human-readable form. -/
def prettyProblem [BEq f] [BEq v] (fn : f → Doc) (var : v → Doc) (prob : Problem f v) : Doc :=
  let commalist (ds : List Doc) : Doc := fillSep (punctuate (text ",") ds)
  let blk (n : String) (pp : Doc) : Doc := hang 3 (underline (text (n ++ ":")) <+> pp)
  let ppST : StartTerms → Doc
    | .AllTerms => text "all"
    | .BasicTerms => text "basic terms"
  let ppStrat : Strategy → Doc
    | .Innermost => text "innermost"
    | .Outermost => text "outermost"
    | .Full => text "full rewriting"
  let ppRule (sep : String) (r : Rule f v) : Doc := Rule.prettyRule (text sep) fn var r
  let ppTheory : Theory f v → Doc
    | .SymbolProperty p fs => text (p ++ ":") <+> commalist (fs.map fn)
    | .Equations rs => vcat (rs.map (ppRule "=="))
  let ppTheories (ths : List (Theory f v)) : Doc := vcat (ths.map ppTheory)
  let ppRules (rp : RulesPair f v) : Doc :=
    vcat (rp.strictRules.map (ppRule "->") ++ rp.weakRules.map (ppRule "->="))
  let maybeBlk {α : Type} (n : String) (pp : α → Doc) (o : Option α) : Doc :=
    match o with
    | some e => blk n (pp e) ++ line
    | none => empty
  blk "Start-Terms" (ppST prob.startTerms) ++ line
    ++ blk "Strategy" (ppStrat prob.strategy) ++ line
    ++ blk "Variables" (commalist (prob.variables.eraseDups.map var)) ++ line
    ++ blk "Function Symbols" (commalist (prob.symbols.eraseDups.map fn)) ++ line
    ++ maybeBlk "Theory" ppTheories prob.theory
    ++ blk "Rules" (ppRules prob.rules)
    ++ (match prob.comment with
        | some c => line ++ blk "Comment" (text c)
        | none => empty)

end Problem

instance {f v : Type} [BEq f] [BEq v] [Pretty f] [Pretty v] : Pretty (Problem f v) where
  pretty := Problem.prettyProblem pretty pretty

end TermRewriting
