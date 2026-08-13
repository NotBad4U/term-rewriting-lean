import TermRewritingLean.Pos
import TermRewritingLean.Term.Type
import TermRewritingLean.Context.Type

/-!
# Operations on contexts

Port of the Haskell module `Data.Rewriting.Context.Ops`.
-/

namespace TermRewriting.Ctxt

variable {f v : Type}

/--
Apply a context to a term, i.e. replace the hole in the context by the term.
-/
def apply : Ctxt f v → Term f v → Term f v
  | .Hole, t => t
  | .Fun g ts1 c ts2, t => .Fun g (ts1 ++ apply c t :: ts2)

/--
Compose two contexts, i.e. replace the hole in the left context by the right
context.
-/
def compose : Ctxt f v → Ctxt f v → Ctxt f v
  | .Hole, c2 => c2
  | .Fun g ts1 c1 ts2, c2 => .Fun g ts1 (compose c1 c2) ts2

/-- Create a context from a term by placing the hole at a specific position. -/
def ofTerm : Term f v → Pos → Option (Ctxt f v)
  | _, [] => some .Hole
  | .Fun g ts, i :: p =>
    match ts[i]? with
    | some t => (ofTerm t p).map fun c => .Fun g (ts.take i) c (ts.drop (i + 1))
    | none => none
  | .Var _, _ :: _ => none

end TermRewriting.Ctxt
