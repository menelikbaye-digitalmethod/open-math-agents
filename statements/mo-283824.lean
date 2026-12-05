import Mathlib

/-!
Formalization of MathOverflow question 283824:
Concentration of norm of orthogonal projection onto a k-dimensional subspace
for a vector uniformly distributed on the unit sphere in R^n.
-/

namespace OMA.S_mo_283824

open MeasureTheory

/-- Normalized uniform probability measure on the unit sphere in `EuclideanSpace ℝ (Fin n)`,
obtained by normalizing `Measure.toSphere volume`. -/
noncomputable def sphereUniformMeasure (n : ℕ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  let sμ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  (sμ Set.univ)⁻¹ • sμ

theorem main :
    ∀ (n : ℕ) (_hn : 0 < n) (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
      (ε : ℝ) (_hε : 0 ≤ ε),
      1 - 2 * Real.exp (- (n : ℝ) * ε ^ 2 / 2) ≤
        (sphereUniformMeasure n).real
          {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            |‖V.orthogonalProjectionOnto x.1‖ -
              √((Module.finrank ℝ V : ℝ) / n)| ≤ ε} := by
  sorry

end OMA.S_mo_283824
