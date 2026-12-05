import Mathlib

namespace OMA.S_mo_342160

open MeasureTheory
open scoped BigOperators

def cost {n : ℕ} (c : Fin n → ℝ) (s : Finset (Fin n)) : ℝ := ∑ e ∈ s, c e

def optimal {n : ℕ} (F : Finset (Finset (Fin n))) (s : Finset (Fin n))
    (c : Fin n → ℝ) : Prop :=
  s ∈ F ∧ ∀ t ∈ F, cost c s ≤ cost c t

theorem main : ∀ (n : ℕ) (F : Finset (Finset (Fin n))) (s : Finset (Fin n))
    (c : Fin n → ℝ) (μ : Measure (Fin n → ℝ)), IsProbabilityMeasure μ →
    optimal F s c →
    μ {z | ¬ optimal F s (c + z)} =
      1 - μ (⋂ t ∈ F, {z | cost z s - cost z t ≤ cost c t - cost c s}) ∧
    μ {z | ∃ t ∈ F, t ≠ s ∧ optimal F t (c + z)} =
      1 - μ (⋂ t ∈ F.erase s, {z | cost z s - cost z t < cost c t - cost c s}) := by
  sorry

end OMA.S_mo_342160
