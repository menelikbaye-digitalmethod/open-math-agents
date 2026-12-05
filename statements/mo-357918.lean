import Mathlib

namespace OMA.S_mo_357918

/-- Every closed additive subgroup invariant under the stated action of
(mathrm{SL}_2(mathbb Z)) is the square of a closed additive subgroup of
(mathbb R^n), and every such square is invariant. -/
theorem main :
    ∀ (n : ℕ) (H : AddSubgroup ((Fin n → ℝ) × (Fin n → ℝ))),
      IsClosed (H : Set ((Fin n → ℝ) × (Fin n → ℝ))) →
      ((∀ (a b c d : ℤ), a * d - b * c = 1 →
        ∀ v w : Fin n → ℝ, (v, w) ∈ H →
          (d • v - c • w, a • w - b • v) ∈ H) ↔
      ∃ K : AddSubgroup (Fin n → ℝ), IsClosed (K : Set (Fin n → ℝ)) ∧ H = K.prod K) := by
  sorry

end OMA.S_mo_357918
