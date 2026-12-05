import Mathlib

/-!
# Surface-area normalization of a spherical harmonic diagonal sum

Source: https://mathoverflow.net/questions/257963

A rotation changes a surface-orthonormal harmonic basis by an orthogonal
matrix. The diagonal sum is therefore constant on the unit sphere, and
its integral is the dimension. The formula uses the reciprocal of the
surface area and twice the harmonic degree as the radial exponent.
The two rescalings record the probability-measure convention and the
basis scaling that would give a multiplying surface-area factor.
-/

namespace OMA.S_mo_257963

open MeasureTheory
open scoped Matrix

abbrev UnitSphere (d : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

theorem main : ∀ (d N m : ℕ) (μ : Measure (UnitSphere d)) [IsFiniteMeasure μ]
    (Y : Fin N → UnitSphere d → ℝ)
    (_ : 0 < μ.real Set.univ)
    (_ : ∀ i j, Integrable (fun x => Y i x * Y j x) μ ∧
      (∫ x, Y i x * Y j x ∂μ) = if i = j then 1 else 0)
    (_ : ∀ x y, ∃ U : Matrix (Fin N) (Fin N) ℝ, Uᵀ * U = 1 ∧
      U *ᵥ (fun i => Y i x) = fun i => Y i y)
    (x : UnitSphere d) (r : ℝ),
    (∑ i, (r ^ m * Y i x) ^ 2) = r ^ (2 * m) * N / μ.real Set.univ ∧
    (∑ i, (r ^ m * Real.sqrt (μ.real Set.univ) * Y i x) ^ 2) = r ^ (2 * m) * N ∧
    (∑ i, (r ^ m * μ.real Set.univ * Y i x) ^ 2) = r ^ (2 * m) * N * μ.real Set.univ ∧
    ((∑ i, (Y i x) ^ 2) = N * μ.real Set.univ ↔ N = 0 ∨ μ.real Set.univ = 1) := by
  sorry

end OMA.S_mo_257963
