import Mathlib

/-!
The question asks when equality of two computable functions ℕ → ℕ is decidable. The classical
obstruction is Rice's theorem, stated here: if it is decidable whether a program computes a partial
function in a set C, then C contains every partial computable function or none of them.

Source: https://mathoverflow.net/questions/388726
-/

namespace OMA.S_mo_388726

/-- Rice's theorem. -/
theorem main : ∀ (C : Set (ℕ →. ℕ)), ComputablePred (fun c : Nat.Partrec.Code => c.eval ∈ C) →
    ∀ f g : ℕ →. ℕ, Nat.Partrec f → Nat.Partrec g → f ∈ C → g ∈ C := by
  sorry

end OMA.S_mo_388726
