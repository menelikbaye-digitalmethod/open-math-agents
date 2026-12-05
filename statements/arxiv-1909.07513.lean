import Mathlib

/-!
# Bounds on rescaled reciprocal moments (spiked transport lower-bound priors)

Source: https://arxiv.org/abs/1909.07513 (Jonathan Niles-Weed, Philippe Rigollet,
Estimation of Wasserstein distances in the Spiked Transport Model, Lemma 8
(label rescaled-prior-bounds), Appendix B.1 Additional lemmas)

> Let ε ∈ [0, 1/6].
> If X, X' ≥ 1 almost surely and 𝔼 1/X − 𝔼 1/X' ≥ 1/2, then
> 𝔼 1/((ε^{−1} X − 1)(ε^{−1} X − 2)), 𝔼 1/((ε^{−1} X' − 1)(ε^{−1} X' − 2)) ∈ [0, (9/5) ε²]
> and
> 𝔼 1/(ε^{−1} X − 2) − 𝔼 1/(ε^{−1} X' − 1) ≥ (3/10) ε.

What is stated: the full lemma, for real random variables X, X' defined on a common
probability space (the two expectations in the last claim are taken separately, so only the
laws of X and X' matter). The value ε = 0 is excluded: the quantities ε^{−1} X are
undefined for ε = 0 (in the paper the lemma is applied with ε > 0), so the statement is
for 0 < ε ≤ 1/6.

Conventions: a random variable is a measurable function Ω → ℝ on a probability space
(Ω, P); 𝔼 is the Bochner integral ∫ ω, _ ∂P (all the integrands are bounded under the
hypotheses, hence integrable); almost surely is ∀ᵐ ω ∂P; ε^{−1} is ε⁻¹.
-/

open MeasureTheory

namespace OMA.S_arxiv_1909_07513

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X X' : Ω → ℝ) (ε : ℝ), 0 < ε → ε ≤ 1 / 6 → Measurable X → Measurable X' →
    (∀ᵐ ω ∂P, 1 ≤ X ω) → (∀ᵐ ω ∂P, 1 ≤ X' ω) →
    (∫ ω, 1 / X ω ∂P) - (∫ ω, 1 / X' ω ∂P) ≥ 1 / 2 →
    (0 ≤ ∫ ω, 1 / ((ε⁻¹ * X ω - 1) * (ε⁻¹ * X ω - 2)) ∂P ∧
      ∫ ω, 1 / ((ε⁻¹ * X ω - 1) * (ε⁻¹ * X ω - 2)) ∂P ≤ 9 / 5 * ε ^ 2) ∧
    (0 ≤ ∫ ω, 1 / ((ε⁻¹ * X' ω - 1) * (ε⁻¹ * X' ω - 2)) ∂P ∧
      ∫ ω, 1 / ((ε⁻¹ * X' ω - 1) * (ε⁻¹ * X' ω - 2)) ∂P ≤ 9 / 5 * ε ^ 2) ∧
    (∫ ω, 1 / (ε⁻¹ * X ω - 2) ∂P) - (∫ ω, 1 / (ε⁻¹ * X' ω - 1) ∂P) ≥ 3 / 10 * ε := by
  sorry

end OMA.S_arxiv_1909_07513
