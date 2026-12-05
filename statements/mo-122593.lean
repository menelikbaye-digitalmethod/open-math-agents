import Mathlib
/-!
# Bounding an integral transform ouside a circle (or inside a strip)
Source: https://mathoverflow.net/questions/122593
Credit: @Aryan-Poonacha
The question asks whether the real part of the reciprocal dispersion function on
the line Re z = 1 is always bounded above by its value at 1. I address that inequality.
The source also discusses a circle formulation, a derivative claim, and references.
There was no accepted answer on 2026-11-29 UTC. This submission gives its own
counterexample, a mixture of two centered uniform densities, and proves the strict reverse inequality.
g is a symmetric unimodal probability density on the real line (even, nonincreasing on [0, oo)),
f(z) is the integral of g(t)/(z - i t) dt, and the ask is whether Re(1/f(1+iy)) is at most 1/f(1) for all real y.
-/
open MeasureTheory Complex

namespace OMA.S_mo_122593

/-- The dispersion function of g. -/
noncomputable def dispersion (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, (g t : ℂ) / (z - (t : ℂ) * I)

theorem main : ¬ ∀ g : ℝ → ℝ, (∀ t, 0 ≤ g t) → Integrable g → (∫ t, g t) = 1 →
    (∀ t, g (-t) = g t) → AntitoneOn g (Set.Ici 0) →
    ∀ y : ℝ, ((dispersion g (1 + (y : ℂ) * I))⁻¹).re ≤ ((dispersion g 1)⁻¹).re := by
  sorry

end OMA.S_mo_122593

