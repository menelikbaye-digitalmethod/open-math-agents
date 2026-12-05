import Mathlib

/-!
The question asks how rearranging a power series changes it on the boundary of its disk of
convergence, and notes that inside the disk nothing changes because the series converges absolutely
there. This file states that classical fact: an absolutely convergent complex series stays summable,
with the same sum, under every rearrangement.

Source: https://mathoverflow.net/questions/157564
-/

namespace OMA.S_mo_157564

/-- Rearranging an absolutely convergent series keeps its sum. -/
theorem main : ∀ (a : ℕ → ℂ) (σ : ℕ ≃ ℕ), Summable (fun n => ‖a n‖) →
    Summable (fun n => a (σ n)) ∧ ∑' n, a (σ n) = ∑' n, a n := by
  sorry

end OMA.S_mo_157564
