import Mathlib

namespace OMA.S_mo_481108

theorem main :
    ∀ C : ℝ, 0 < C →
      ∃ d : ℕ, 2 ≤ d ∧ C < Real.sqrt (d : ℝ) ∧
        (∀ (N : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d - 1)))
           (φ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d)),
          ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 ∧ 1 ≤ ‖x - φ (N x)‖) ∧
        (∃ (N : Fin d → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d - 1)))
           (φ : Fin d → EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d)),
          ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 →
            (1 / (d : ℝ)) * ∑ i : Fin d, ‖x - φ i (N i x)‖ ≤ 1 / Real.sqrt (d : ℝ)) := by
  sorry

end OMA.S_mo_481108
