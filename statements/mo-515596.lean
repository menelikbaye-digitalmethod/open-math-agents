import Mathlib

/-!
The question asks about a Turing machine that halts exactly when ZFC is inconsistent, and what this
says about the Busy Beaver function. The classical theorem behind that link is the undecidability of
the halting problem, stated here: for each input n, the set of programs that halt on n is not
computable.

Source: https://mathoverflow.net/questions/515596
-/

namespace OMA.S_mo_515596

/-- The halting problem is undecidable. -/
theorem main : ∀ n : ℕ, ¬ComputablePred (fun c : Nat.Partrec.Code => (c.eval n).Dom) := by
  sorry

end OMA.S_mo_515596
