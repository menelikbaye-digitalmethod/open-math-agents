import Mathlib

namespace OMA.S_mo_296883

def IsUniformlySmooth (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, 0 < t → t ≤ δ →
    ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 → (‖u + t • v‖ + ‖u - t • v‖) / 2 - 1 ≤ ε * t

def IsConvexOfPowerType (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∃ (C p : ℝ), 0 < C ∧ 0 < p ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 2 →
    ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 → ε ≤ ‖u - v‖ → C * ε ^ p ≤ 1 - ‖(2 : ℝ)⁻¹ • (u + v)‖

theorem main :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
      CompleteSpace E ∧ UniformConvexSpace E ∧ IsUniformlySmooth E ∧ ¬ IsConvexOfPowerType E := by
  sorry

end OMA.S_mo_296883
