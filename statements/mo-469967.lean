import Mathlib

/-! # Rankin-Selberg convolutions with mixed integral and half-integral weights
https://mathoverflow.net/questions/469967

A level-lowering criterion: if the theta product descends to a larger automorphy group, and the trace of the test form to that group vanishes, then the Petersson pairing vanishes. The integral is expressed on a larger-group fundamental domain using the finite coset decomposition of a smaller-group fundamental domain. The `translate` maps are the coset representatives, and `j` is the common unitary weight and multiplier factor. The functions are restricted to these domains, so no differential or Hecke eigenfunction hypotheses are needed.
-/
namespace OMA.S_mo_469967

open MeasureTheory Complex

noncomputable def jacobiTheta (z : ℂ) : ℂ :=
  ∑' n : ℤ, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ)^2 * z)

noncomputable def thetaProduct (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Real.rpow z.im (1 / 4) : ℂ) * f z * (starRingEnd ℂ) (jacobiTheta z)

/-- The zero lower-level trace criterion for the mixed-weight pairing. Here `μ` is
hyperbolic area restricted to the larger-group fundamental domain; the sum of
pushforwards gives the measure on the tiled smaller-group domain. -/
theorem main :
    ∀ (ι : Type) [Fintype ι] (μ : Measure ℂ) (translate : ι → ℂ → ℂ)
      (j : ι → ℂ → ℂ) (f g : ℂ → ℂ),
      (∀ i, Measurable (translate i)) →
      (∀ i, Integrable (fun z => thetaProduct f z * (starRingEnd ℂ) (g z))
        (Measure.map (translate i) μ)) →
      (∀ i, ∀ᵐ z ∂μ, j i z * (starRingEnd ℂ) (j i z) = 1) →
      (∀ i, ∀ᵐ z ∂μ, thetaProduct f (translate i z) = j i z * thetaProduct f z) →
      (∀ᵐ z ∂μ, ∑ i, (starRingEnd ℂ) (j i z) * g (translate i z) = 0) →
      (∫ z, thetaProduct f z * (starRingEnd ℂ) (g z) ∂(∑ i, Measure.map (translate i) μ)) = 0 := by sorry

end OMA.S_mo_469967
