import Mathlib
/-! # Best Poincare constants on the surface of a ball
Source: https://mathoverflow.net/questions/77875
The inverse surface gradient in the proposed inequality need not exist at all:
in each of the two requested dimensions there is a continuous sphere-valued,
mean-zero field that is not a surface gradient. Here surface gradient is the
orthogonal projection of the ambient scalar gradient onto the tangent plane.
-/
open MeasureTheory
namespace OMA.S_mo_77875
noncomputable def surfaceGradient {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  gradient u x - (inner ℝ (gradient u x) x) • x
 theorem main : ∀ n : ℕ, n = 2 ∨ n = 3 →
    ∃ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Continuous ξ ∧
      (∫ x, (ξ x : EuclideanSpace ℝ (Fin n))
        ∂(Measure.hausdorffMeasure ((n : ℝ) - 1))) = 0 ∧
      ¬ ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          surfaceGradient u x = (ξ x : EuclideanSpace ℝ (Fin n))) := by sorry
end OMA.S_mo_77875
