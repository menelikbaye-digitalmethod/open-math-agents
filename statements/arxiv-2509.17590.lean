import Mathlib

/-!
# Squared overshoot bound for a sub-Gaussian random variable

Source: https://arxiv.org/abs/2509.17590 (Wojciech Cygan, Tomislav Kralj, Nikola Sandrić,
Stjepan Šebek, Andrew Wade, Mo Dick Wong, Fluctuations for diameter and perimeter of convex hulls
of multiple random walks, Appendix D, Lemma D.1)

> Let X be a random variable such that for some σ² > 0, 𝔼[e^{λX}] ≤ e^{λ²σ²/2} for all λ > 0.
> Then for every a > 0,
> 𝔼[((X−a)⁺)²] ≤ 2σ² exp(−a²/(2σ²)).

What is stated: exactly the lemma, for every probability space and every real random variable.

Conventions: `X : Ω → ℝ` measurable on a probability space `(Ω, P)`; `σ` is a real number with
`σ ^ 2 > 0`; `λ` is written `l`. Both expectations are of nonnegative quantities and are taken as
lower Lebesgue integrals in `ℝ≥0∞` (`∫⁻`, possibly `∞`), so the hypothesis includes the
finiteness of `𝔼[e^{λX}]` and no integrability side condition is added; `(X − a)⁺ = max (X − a) 0`.
-/

open MeasureTheory Set Filter Topology

namespace OMA.S_arxiv_2509_17590

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (σ : ℝ), Measurable X → 0 < σ ^ 2 →
    (∀ l : ℝ, 0 < l → ∫⁻ ω, ENNReal.ofReal (Real.exp (l * X ω)) ∂P ≤
        ENNReal.ofReal (Real.exp (l ^ 2 * σ ^ 2 / 2))) →
    ∀ a : ℝ, 0 < a →
      ∫⁻ ω, ENNReal.ofReal ((max (X ω - a) 0) ^ 2) ∂P ≤
        ENNReal.ofReal (2 * σ ^ 2 * Real.exp (-(a ^ 2 / (2 * σ ^ 2)))) := by
  sorry

end OMA.S_arxiv_2509_17590
