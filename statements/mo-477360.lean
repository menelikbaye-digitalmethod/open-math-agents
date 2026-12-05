import Mathlib

/-!
# Gaussian potential of a finite signed measure on a Euclidean ball

Boby asks whether a solution of the convolution equation must be spherically
symmetric and decompose into an absolutely continuous part and a uniform
boundary term. The closed ball includes its boundary, as in the source.
The Gaussian normalization is absorbed into the signed measure. A real
coefficient permits a signed boundary mass, including zero.

Source: https://mathoverflow.net/questions/477360
Credit: @manolosake (formalization)
-/

namespace OMA.S_mo_477360

open MeasureTheory

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The exponential kernel integrated against the two parts of a signed measure. -/
noncomputable def potential {n : ℕ} (ν : SignedMeasure (Space n)) (rate : ℝ)
    (x : Space n) : ℝ :=
  (∫ y, Real.exp (-rate * dist x y) ∂ν.toJordanDecomposition.posPart) -
    (∫ y, Real.exp (-rate * dist x y) ∂ν.toJordanDecomposition.negPart)

/-- Uniform measure on the radius-R sphere, up to a constant absorbed by the coefficient. -/
noncomputable def shell (n : ℕ) (R : ℝ) : SignedMeasure (Space n) :=
  (volume : Measure (Space n)).toSphere.toSignedMeasure.map
    (fun y : Metric.sphere (0 : Space n) 1 => R • (y : Space n))

theorem main : ∀ (n : ℕ), 0 < n → ∀ (R rate : ℝ), 0 < R → 0 < rate →
    ∀ (ν : SignedMeasure (Space n)),
    ν.totalVariation (Metric.closedBall (0 : Space n) R)ᶜ = 0 →
    (∀ x ∈ Metric.closedBall (0 : Space n) R,
      potential ν rate x = Real.exp (-(‖x‖ ^ 2) / 2)) →
    (∀ T : Space n ≃ₗᵢ[ℝ] Space n, ν.map T = ν) ∧
      ∃ (ac : SignedMeasure (Space n)) (c : ℝ),
        ac.totalVariation ≪ (volume : Measure (Space n)) ∧
          ν = ac + c • shell n R := by
  sorry

end OMA.S_mo_477360

