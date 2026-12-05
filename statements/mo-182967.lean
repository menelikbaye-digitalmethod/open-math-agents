import Mathlib

namespace OMA.S_mo_182967

/-- Coefficient of degree k, a multiple Hurwitz zeta value on the strictly
increasing k-tuples, represented by their sets of zero-based indices. -/
noncomputable def coefficient (b c : ℝ) (k : ℕ) : ℝ :=
  ∑' s : {s : Finset ℕ // s.card = k}, ∏ n ∈ s.val, ((n : ℝ) + (c + 1)) ^ b

theorem main : ∀ a b c : ℝ, 0 < a → b < -1 → 0 ≤ c →
    ∃ P : ℝ, HasProd (fun n : ℕ => 1 + a * ((n : ℝ) + (c + 1)) ^ b) P ∧
      HasSum (fun k : ℕ => a^k * coefficient b c k) P := by sorry

end OMA.S_mo_182967
