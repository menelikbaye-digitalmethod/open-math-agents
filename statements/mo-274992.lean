import Mathlib

/-!
# Simplicity of the fixed space of a half-line integral operator
Source: https://mathoverflow.net/questions/274992

A sufficient condition is that a separable kernel approximates the
given kernel with uniform row L¹ error less than one. This condition
allows fixed points, for example for a separable kernel normalized to
have eigenvalue one, and applies to perturbations of such kernels.
-/

namespace OMA.S_mo_274992

open Set MeasureTheory
open scoped ZeroAtInfty

def fixed (K : ℝ → ℝ → ℝ) (f : C₀(ℝ, ℝ)) : Prop :=
  ∀ q : ℝ, (∫ p in Ioi (0 : ℝ), K q p * f p) = f q

theorem main : ∀ (K : ℝ → ℝ → ℝ) (a b : ℝ → ℝ) (r : ℝ),
    0 ≤ r → r < 1 →
    IntegrableOn b (Ioi (0 : ℝ)) →
    (∀ q, IntegrableOn (K q) (Ioi (0 : ℝ))) →
    (∀ q, (∫ p in Ioi (0 : ℝ), |K q p - a q * b p|) ≤ r) →
    ∀ f g : C₀(ℝ, ℝ), fixed K f → fixed K g → f ≠ 0 →
      ∃ c : ℝ, g = c • f := by
  sorry

end OMA.S_mo_274992
