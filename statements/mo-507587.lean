import Mathlib

/-!
# A square-symmetric Bernstein inequality in the plane

Source: https://mathoverflow.net/questions/507587
Credit: @ordinarybob

The question proposes a constant for first-order partial derivatives. We take its full
square symmetry (D₄); quarter-turn symmetry alone is proposed as a possible weakening.
Fourier support is distributional, so the source's bounded trigonometric examples are
included. The Fourier transform of a bounded function acts on a smooth compactly supported
test function by integrating against the test function's Fourier transform. Mathlib uses
the source's negative sign and factor of 2π. Quantifying over all uniform bounds is
equivalent to the supremum-norm formulation for bounded smooth functions.
-/

namespace OMA.S_mo_507587

open MeasureTheory
open scoped FourierTransform ContDiff

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def squareSymmetric (f : Plane → ℝ) : Prop :=
  (∀ x y : ℝ, f !₂[-x, y] = f !₂[x, y]) ∧ (∀ x y : ℝ, f !₂[y, x] = f !₂[x, y])

def frequencyBall (f : Plane → ℝ) (radius : ℝ) : Prop :=
  ∀ test : SchwartzMap Plane ℂ, HasCompactSupport (test : Plane → ℂ) →
    Disjoint (tsupport (test : Plane → ℂ)) (Metric.closedBall (0 : Plane) radius) →
    (∫ point : Plane, (f point : ℂ) * (𝓕 test) point) = 0

theorem main : ∀ (radius bound : ℝ) (f : Plane → ℝ), 0 ≤ radius → 0 ≤ bound →
    ContDiff ℝ ∞ f → squareSymmetric f → frequencyBall f radius →
    (∀ point, |f point| ≤ bound) → ∀ (point : Plane) (axis : Fin 2),
    |fderiv ℝ f point (EuclideanSpace.single axis 1)| ≤ Real.sqrt 2 * Real.pi * radius * bound := by
  sorry

end OMA.S_mo_507587
