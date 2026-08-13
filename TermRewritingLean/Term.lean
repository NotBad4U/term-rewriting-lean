import TermRewritingLean.Term.Type
import TermRewritingLean.Term.Ops
import TermRewritingLean.Term.Pretty
import TermRewritingLean.Term.Parse

/-!
# Terms

Port of the Haskell module `Data.Rewriting.Term`, which simply re-exports the
term submodules.  In Lean the corresponding "re-export" is this import list.

Important operations: `Term.fold`, `Term.map`, `Term.vars`, `Term.funs`.
-/
