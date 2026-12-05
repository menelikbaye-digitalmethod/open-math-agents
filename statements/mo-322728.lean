import Mathlib

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace OMA.S_mo_322728

/-- A family of bounds with exponent 1-1/p on the mass of the weight.
For p>2 this improves the mass exponent of Cauchy--Schwarz, provided
pδ<1/2. The ratio of square roots is the one-coordinate Gaussian moment. -/
theorem main : ∀ (d : ℕ) (δ p q : ℝ), 0 < δ → p.HolderConjugate q →
    p * δ < 1 / 2 →
    let μ : Measure (Fin d → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
    ∀ a : (Fin d → ℝ) → ℝ, AEStronglyMeasurable a μ →
      (∀ᵐ x ∂μ, a x ∈ Set.Icc (0 : ℝ) 1) →
      (∫ x, Real.exp (δ * ∑ i, (x i)^2) * a x ∂μ) ≤
        ((Real.sqrt (Real.pi / (1 / 2 - p * δ)) / Real.sqrt (2 * Real.pi)) ^ d) ^ (1 / p) *
        (∫ x, a x ∂μ) ^ (1 / q) := by
  sorry

end OMA.S_mo_322728
