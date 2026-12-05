import Mathlib

/-!
# Recovery in a truncated convolution equation

Source: https://mathoverflow.net/questions/41792

The given probability-density and moment assumptions do not ensure uniqueness.
Compact supports can make two different densities produce the same zero output.
For an exponential input kernel, a rescaling and one derivative recover a
continuous unknown function at positive arguments.
-/

open MeasureTheory Set

namespace OMA.S_mo_41792

def Density (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ (∀ x < 0, f x = 0) ∧
  Integrable f ∧ (∫ x, f x) = 1 ∧
  Integrable (fun x => x * f x) ∧ Integrable (fun x => x ^ 2 * f x)

noncomputable def transform (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in 0..t, f (2 * t - x) * g x

noncomputable def exponentialKernel (x : ℝ) : ℝ :=
  if 0 ≤ x then Real.exp (-x) else 0

theorem main :
    (∃ f g₁ g₂ : ℝ → ℝ, Density f ∧ Density g₁ ∧ Density g₂ ∧
      (∀ x ∈ Icc (2 : ℝ) 3, g₁ x ≠ g₂ x) ∧
      ∀ t ≥ 0, transform f g₁ t = 0 ∧ transform f g₂ t = 0) ∧
    (∀ g : ℝ → ℝ, Continuous g → ∀ t > 0,
      HasDerivAt (fun s => Real.exp (2 * s) * transform exponentialKernel g s)
        (Real.exp t * g t) t) := by
  sorry

end OMA.S_mo_41792
