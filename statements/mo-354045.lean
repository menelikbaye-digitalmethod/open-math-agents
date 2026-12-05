import Mathlib

/-! Source: https://mathoverflow.net/questions/354045 -/

open scoped ContDiff

namespace OMA.S_mo_354045

/-- Kernel on the smooth sections of the trivial real line bundle over ℝ. -/
def sectionKernel (a : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {u | ContDiff ℝ ∞ u ∧ ∀ x, a x * u x = 0}

/-- The proposed openness at the multiplier a, tested on trivial line bundles.
Perturbations are supported in one fixed compact interval, so uniform control
of the derivatives there tests the strong as well as the compact-open Cᵖ topology. -/
theorem main : ∀ a : ℝ → ℝ, ContDiff ℝ ∞ a →
    ∃ p : ℕ, ∃ ε > (0 : ℝ), ∀ b : ℝ → ℝ, ContDiff ℝ ∞ b →
      Set.EqOn b a (Set.Icc (-2 : ℝ) 2)ᶜ →
      (∀ j ≤ p, ∀ x ∈ Set.Icc (-2 : ℝ) 2,
        |iteratedDeriv j b x - iteratedDeriv j a x| < ε) →
      sectionKernel a ⊆ sectionKernel b → sectionKernel a = sectionKernel b := by sorry

end OMA.S_mo_354045
