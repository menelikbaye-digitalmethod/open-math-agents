import Mathlib

/-!
# 4-tuples with close sums

Source: https://mathoverflow.net/questions/315041

Credit: @max-otc

Claim: for any finite family of n 4-tuples of positive reals, all coordinates at most 1, there is a partition of the index set into X and Y (Y the complement of X) such that at least 3 of the 4 coordinate-wise inequalities |sum_X - sum_Y| ≤ 1 hold.
Conventions: the tuple (a_i,b_i,c_i,d_i) is encoded as v i : Fin 4 → ℝ, and n is arbitrary (including 0). X or Y may be empty. The question is stated in the affirmative direction ('always possible').
-/

namespace OMA.S_mo_315041

/-- The discrepancy condition for coordinate j and the subset X: the absolute difference of the sums over X and over its complement is at most 1. -/
def Close {n : ℕ} (v : Fin n → Fin 4 → ℝ) (X : Finset (Fin n)) (j : Fin 4) : Prop :=
  |(∑ i ∈ X, v i j) - (∑ i ∈ Xᶜ, v i j)| ≤ 1

open Classical in
theorem main : ∀ (n : ℕ) (v : Fin n → Fin 4 → ℝ),
    (∀ i j, 0 < v i j ∧ v i j ≤ 1) →
    ∃ X : Finset (Fin n), 3 ≤ (Finset.univ.filter (fun j : Fin 4 => Close v X j)).card := by
  sorry

end OMA.S_mo_315041
