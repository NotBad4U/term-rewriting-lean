import TermRewritingLean.Rule

/-!
# Termination problems

Port of the Haskell module `Data.Rewriting.Problem.Type`.
-/

namespace TermRewriting

namespace Problem

/-- Which terms a termination problem starts from. -/
inductive StartTerms where
  /-- All terms. -/
  | AllTerms
  /-- Constructor-based (basic) terms. -/
  | BasicTerms
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The rewrite strategy of a termination problem. -/
inductive Strategy where
  /-- Innermost rewriting. -/
  | Innermost
  /-- Full rewriting. -/
  | Full
  /-- Outermost rewriting. -/
  | Outermost
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Strict and weak rules of a termination problem. -/
structure RulesPair (f v : Type) where
  /-- Rules oriented with `->`. -/
  strictRules : List (Rule f v) := []
  /-- Rules oriented with `->=`. -/
  weakRules : List (Rule f v) := []
  deriving Repr, BEq, Inhabited

/-- An equational theory declaration. -/
inductive Theory (f v : Type) where
  /-- A property (e.g. `AC`) of a list of symbols. -/
  | SymbolProperty : String → List f → Theory f v
  /-- A list of equations. -/
  | Equations : List (Rule f v) → Theory f v
  deriving Repr, BEq, Inhabited

end Problem

/-- A termination problem, based on the WST format. -/
structure Problem (f v : Type) where
  /-- The start terms. -/
  startTerms : Problem.StartTerms := .AllTerms
  /-- The rewrite strategy. -/
  strategy : Problem.Strategy := .Full
  /-- The equational theory, if any. -/
  theory : Option (List (Problem.Theory f v)) := none
  /-- The strict and weak rules. -/
  rules : Problem.RulesPair f v := {}
  /-- The declared variables. -/
  variables : List v := []
  /-- The function symbols occurring in the rules. -/
  symbols : List f := []
  /-- The declared signature, if any. -/
  signature : Option (List (f × Nat)) := none
  /-- The comment, if any. -/
  comment : Option String := none
  deriving Repr, BEq, Inhabited

namespace Problem

variable {f f' v v' : Type}

/-- Strict and weak rules together. -/
def RulesPair.allRules (rp : RulesPair f v) : List (Rule f v) :=
  rp.strictRules ++ rp.weakRules

/-- Strict and weak rules together (Haskell's `allRules`). -/
def allRules (rp : RulesPair f v) : List (Rule f v) := rp.allRules

/-- Rename function symbols and variables in a theory declaration. -/
def mapTheory (fn : f → f') (var : v → v') : Theory f v → Theory f' v'
  | .SymbolProperty p fs => .SymbolProperty p (fs.map fn)
  | .Equations rs => .Equations (rs.map (Rule.map fn var))

/-- Rename function symbols and variables in a pair of rule sets. -/
def mapRulesPair (fn : f → f') (var : v → v') (rp : RulesPair f v) : RulesPair f' v' :=
  { strictRules := rp.strictRules.map (Rule.map fn var)
  , weakRules := rp.weakRules.map (Rule.map fn var) }

/-- Rename function symbols and variables throughout a problem. -/
def map (fn : f → f') (var : v → v') (prob : Problem f v) : Problem f' v' :=
  { startTerms := prob.startTerms
  , strategy := prob.strategy
  , theory := prob.theory.map (fun ts => ts.map (mapTheory fn var))
  , rules := mapRulesPair fn var prob.rules
  , variables := prob.variables.map var
  , symbols := prob.symbols.map fn
  , signature := prob.signature.map (fun sig => sig.map fun (g, a) => (fn g, a))
  , comment := prob.comment }

end Problem

end TermRewriting
