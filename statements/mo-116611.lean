import Mathlib

open Set MeasureTheory

namespace OMA.S_mo_116611

noncomputable def loss (r₁ r₂ s : ℝ → ℝ) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1, (s x - r₁ x)^2 + (deriv s x - r₂ x)^2

def IsMinimizer (r₁ r₂ s : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 s ∧ ∀ u : ℝ → ℝ, ContDiff ℝ 1 u → loss r₁ r₂ s ≤ loss r₁ r₂ u

-- Source https://mathoverflow.net/questions/116611.
-- Take the identity and first derivative as the two constant-coefficient
-- operators. Their common kernel is zero. The L² loss is over one period.
theorem main : ∃ r₁ r₂ : ℝ → ℝ, Function.Periodic r₁ 1 ∧ Function.Periodic r₂ 1 ∧
    MemLp r₁ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
    MemLp r₂ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
    ∃ s t : ℝ → ℝ, s ≠ t ∧ IsMinimizer r₁ r₂ s ∧ IsMinimizer r₁ r₂ t ∧
      (∀ T : ℝ, 0 < T → ¬ Function.Periodic s T) ∧
      (∀ u, IsMinimizer r₁ r₂ u → ¬ Function.Periodic u 1) := by sorry

end OMA.S_mo_116611
