import Mathlib

/-!
# Triple arclength convolution on the unit circle

Source: MathOverflow 100739, https://mathoverflow.net/questions/100739
Credit: @NicholasWierenga

The question asks for regularity of the triple convolution on a smooth convex
curve and explicitly asks for partial results and counterexamples. The unit
circle provides an interior obstruction, together with smoothness from inside
at the outer edge of the support.

Borwein, Straub, Wan and Zudilin, Densities of short uniform random walks,
https://arxiv.org/abs/1103.2995, Section 3, compute the three-step radial
probability density. Equation (16) gives a logarithmic divergence at radius
one. Dividing the radial density by the polar Jacobian and undoing arclength
normalization yields the planar density. Equation (20) gives a smooth
extension from inside across the circle of radius three.
-/

namespace OMA.S_mo_100739

open MeasureTheory
open scoped ENNReal NNReal

/-- Unit-speed parametrization of the unit circle in the complex plane. -/
noncomputable def circlePoint (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * Complex.I)

/-- Arclength measure on one turn of the unit circle. -/
noncomputable def circleArclength : Measure ℂ :=
  Measure.map circlePoint (volume.restrict (Set.Ioc 0 (2 * Real.pi)))

/-- The convolution of three copies of circle arclength. -/
noncomputable def circleTriple : Measure ℂ :=
  circleArclength.conv (circleArclength.conv circleArclength)

/--
The density is smooth away from the unit circle, with a smooth extension from
the closed support across its outer boundary. At every point of the unit circle
in the interior, each ball fails to admit a finite upper bound for the density.
-/
theorem main :
    circleTriple.support = Metric.closedBall (0 : ℂ) 3 ∧
    (∃ ρ : ℂ → ℝ, Measurable ρ ∧ ContDiffOn ℝ ⊤ ρ {z : ℂ | ‖z‖ ≠ 1} ∧
      circleTriple = ((volume : Measure ℂ).withDensity
        (fun z => ENNReal.ofReal (ρ z))).restrict (Metric.closedBall 0 3)) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ∀ ε : ℝ, 0 < ε → ∀ C : ℝ≥0,
      ¬ (circleTriple.restrict (Metric.ball z ε) ≤
        (C : ℝ≥0∞) • (volume : Measure ℂ)) := by
  sorry

end OMA.S_mo_100739
