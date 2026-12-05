import Mathlib

/-!
# Does vanishing of positive moments force a Jordan curve to be a circle?

This statement formalizes Question 4 only of https://mathoverflow.net/questions/229107/
The first three questions in the post are separate negative-moment problems.

The arclength measure is the pushforward of Lebesgue measure weighted by
the speed of the regular parametrization. The parametrization is the restriction
of a real smooth map to the unit circle, with no holomorphicity assumption.
-/

namespace OMA.S_mo_229107

open Complex MeasureTheory Metric Real Set

/-- The arclength measure of a regular injective parametrization of the circle. -/
noncomputable def curveArcLength (f : ℂ → ℂ) : Measure ℂ :=
  let g := fun t ↦ f (circleMap 0 1 t)
  Measure.map g ((volume.restrict (Ioc 0 (2 * π))).withDensity
    (fun t ↦ ENNReal.ofReal ‖deriv g t‖))

theorem main :
    ∀ (f : ℂ → ℂ) (μ : Measure ℂ) (ρ : ℂ → ℝ),
      ContDiff ℝ ⊤ f →
      InjOn f (sphere 0 1) →
      (∀ t : ℝ, deriv (fun θ ↦ f (circleMap 0 1 θ)) t ≠ 0) →
      ContinuousOn ρ (f '' sphere (0 : ℂ) 1) →
      μ = (curveArcLength f).withDensity (fun z ↦ ENNReal.ofReal (ρ z)) →
      μ ≠ 0 →
      (∀ n : ℕ, 0 < n → (∫ z, z ^ n ∂μ) = 0) →
      ∃ c r, f '' sphere (0 : ℂ) 1 = sphere c r := by
  sorry

end OMA.S_mo_229107
