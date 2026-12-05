import Mathlib

/-!
# Relative entropy controls the mass of each species

Klemens Fellner, Julian Fischer, Michael Kniely, and Bao Quoc Tang,
*Global renormalised solutions and equilibration of reaction-diffusion systems with
non-linear diffusion*, Lemma 3.1.
https://arxiv.org/abs/2109.12019

On the unit-volume domain the finite total relative entropy bounds every individual
species mass by twice the sum of the entropy and all the equilibrium masses.
A probability measure models the unit-volume integration in the lemma.
-/

open MeasureTheory
open scoped BigOperators

namespace OMA.S_arxiv_2109_12019

noncomputable def entropyDensity (x y : ℝ) : ℝ :=
  x * Real.log (x / y) - x + y

theorem main : ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {I : Type*} [Fintype I] (u : I → X → ℝ) (uInf : I → ℝ),
    (∀ i, Measurable (u i)) →
    (∀ i, ∀ᵐ x ∂μ, 0 ≤ u i x) →
    (∀ i, 0 < uInf i) →
    (∀ i, Integrable (fun x ↦ entropyDensity (u i x) (uInf i)) μ) →
    ∀ i : I,
    (∫ x, ‖u i x‖ ∂μ) = (∫ x, u i x ∂μ) ∧
    (∫ x, u i x ∂μ) ≤
      2 * ((∑ j, ∫ x, entropyDensity (u j x) (uInf j) ∂μ) + ∑ j, uInf j) := by
  sorry

end OMA.S_arxiv_2109_12019
