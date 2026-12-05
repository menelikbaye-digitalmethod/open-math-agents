import Mathlib

/-!
# MathOverflow #104900: Large deviations for sums of exponentially distributed random variables

Formalizes the optimal tail bounds and exponential decay rate for an infinite sum
`S = sum_{j >= R} X_j` of independent exponential random variables `X_j ~ Exp(j ^ (1 + alpha))`
(`alpha > 0`, `R >= 1`).

1. Finite expectation: `S` is integrable with mean `E[S] = sum_{k >= 0} (R + k) ^ (-(1 + alpha))`.
2. Sharp Chernoff upper bound (improving the `exp(-c * t * R^(1 + eps))` bound with `eps < alpha`
   all the way to `eps = alpha` and `C = 1`): for all `t > E[S]`,
   `P(S > t) <= exp(-R^(1 + alpha) * (sqrt t - sqrt E[S])^2)`, and hence for every
   `delta in (0, 1)` with `4 * E[S] <= delta^2 * t`,
   `P(S > t) <= exp(-(1 - delta) * R^(1 + alpha) * t)`.
3. Optimality via first-term lower bound: for all `t >= 0`,
   `exp(-R^(1 + alpha) * t) <= P(S > t)`.
4. Exact large-deviation logarithmic rate:
   `lim_{t -> infinity} (1 / t) * log P(S > t) = -R^(1 + alpha)`.
-/

namespace OMA.S_mo_104900

open MeasureTheory ProbabilityTheory Real

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (α : ℝ), 0 < α → ∀ (R : ℕ), 1 ≤ R →
      ∀ (X : ℕ → Ω → ℝ), (∀ j, Measurable (X j)) → iIndepFun X μ →
      (∀ j : ℕ, R ≤ j → HasLaw (X j) (expMeasure ((j : ℝ) ^ (1 + α))) μ) →
    let S : Ω → ℝ := fun ω => ∑' k : ℕ, X (R + k) ω
    Integrable S μ ∧
    (∫ ω, S ω ∂μ = ∑' k : ℕ, (1 : ℝ) / ((R + k : ℕ) : ℝ) ^ (1 + α)) ∧
    (0 < ∫ ω, S ω ∂μ) ∧
    (∀ t : ℝ, ∫ ω, S ω ∂μ < t →
      μ.real {ω | t < S ω} ≤
        Real.exp (-((R : ℝ) ^ (1 + α)) * (Real.sqrt t - Real.sqrt (∫ ω, S ω ∂μ)) ^ 2)) ∧
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ, 4 * (∫ ω, S ω ∂μ) ≤ δ ^ 2 * t →
      μ.real {ω | t < S ω} ≤ Real.exp (-(1 - δ) * ((R : ℝ) ^ (1 + α)) * t)) ∧
    (∀ t : ℝ, 0 ≤ t → Real.exp (-((R : ℝ) ^ (1 + α)) * t) ≤ μ.real {ω | t < S ω}) ∧
    Filter.Tendsto (fun t : ℝ => (1 / t) * Real.log (μ.real {ω | t < S ω}))
      Filter.atTop (nhds (-((R : ℝ) ^ (1 + α)))) := by
  sorry

end OMA.S_mo_104900
