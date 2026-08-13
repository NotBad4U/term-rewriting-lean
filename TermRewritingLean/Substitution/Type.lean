import Std.Data.TreeMap
import TermRewritingLean.Term.Type

/-!
# Substitutions

Port of the Haskell module `Data.Rewriting.Substitution.Type`.

Haskell represents a substitution by a `Data.Map` from variables to terms.
The Lean port uses `Std.TreeMap`, which is the closest counterpart: it is an
ordered map, so iteration order (and hence pretty-printing) matches.
-/

namespace TermRewriting

open Std

/--
A generalised substitution: a finite, partial map from variables to terms
with a possibly different variable type.
-/
structure GSubst (v f v' : Type) [Ord v] where
  /-- The underlying finite map. -/
  toMap : TreeMap v (Term f v') compare

/--
A substitution, mapping variables to terms.  Substitutions are equal to the
identity almost everywhere.
-/
abbrev Subst (f v : Type) [Ord v] := GSubst v f v

namespace Subst

variable {f v v' : Type} [Ord v]

/-- Build a substitution from a finite map. -/
def fromMap (m : TreeMap v (Term f v') compare) : GSubst v f v' := ⟨m⟩

/-- The empty (identity) substitution. -/
def empty : GSubst v f v' := ⟨TreeMap.empty⟩

instance : Inhabited (GSubst v f v') := ⟨⟨TreeMap.empty⟩⟩

/-- Build a substitution from a list of bindings. -/
def fromList (l : List (v × Term f v')) : GSubst v f v' :=
  ⟨l.foldl (fun m (x, t) => m.insert x t) TreeMap.empty⟩

/-- The bindings of a substitution, in ascending order of the variables. -/
def toList (s : GSubst v f v') : List (v × Term f v') := s.toMap.toList

/-- The variables in the domain of a substitution, in ascending order. -/
def domain (s : GSubst v f v') : List v := s.toMap.keys

/-- Look up the binding of a variable. -/
def get? (s : GSubst v f v') (x : v) : Option (Term f v') := s.toMap.get? x

/--
Structural equality of the underlying maps.

The Haskell library deliberately provides no `Eq` instance for substitutions,
because whether `x ↦ Var x` should be ignored depends on the interpretation.
This function makes the *structural* comparison available where it is wanted.
-/
def mapEq [BEq f] [BEq v] [BEq v'] (s s' : GSubst v f v') : Bool :=
  s.toMap.toList == s'.toMap.toList

instance [Repr v] [Repr f] [Repr v'] : Repr (GSubst v f v') where
  reprPrec s p := Repr.addAppParen ("fromList " ++ repr s.toMap.toList) p

end Subst

end TermRewriting
