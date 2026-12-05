import Mathlib

/-!
# Lack of a uniform count of Roth approximations in a fixed quadratic field

Source: https://mathoverflow.net/questions/135626
Credit: @romechenko

The targets belong to the fixed ring of integers ℤ[√2]. The bound on
the denominators can be chosen before the target, while the target's
conjugate can be arbitrarily large. This places the approximations
below any logarithmic height cutoff growing with the target's height
while its chosen embedding stays in (0,1).
-/

namespace OMA.S_mo_135626

def IsRothApproximation (κ α : ℝ) (r : ℚ) : Prop :=
  |α - (r : ℝ)| < (r.den : ℝ) ^ (-κ)

theorem main :
    ∀ κ : ℝ, 2 < κ → ∀ N : ℕ, ∃ Q : ℕ, 0 < Q ∧
      ∀ conjugateThreshold : ℝ, ∃ a b : ℤ, b ≠ 0 ∧
        let α : ℝ := a + b * Real.sqrt 2
        0 < α ∧ α < 1 ∧ IsIntegral ℤ α ∧ (minpoly ℚ α).natDegree = 2 ∧
          conjugateThreshold < |(a : ℝ) - b * Real.sqrt 2| ∧
          ∃ r : Fin N → ℚ, Function.Injective r ∧
            ∀ i : Fin N, (r i).den ≤ Q ∧ IsRothApproximation κ α (r i) := by
  sorry

end OMA.S_mo_135626
