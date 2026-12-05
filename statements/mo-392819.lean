import Mathlib

/-!
# Convergence of random operators

Source: https://mathoverflow.net/questions/392819
Credit: @pankajarm

What is stated: question Q2, answered yes. Let `H` be a Hilbert space, `A` and `S` bounded
operators on `H` with operator norm of `A` less than 1 (`S` plays the role of the variance
operator `Σ_f`). Let `Ah T` and `St T` be random bounded operators (the estimators `Â` and
`Σ~_f` for sample size `T`). If `‖Ah T - A‖ → 0` in probability and
`‖S - St T + A S A* - (Ah T) (St T) (Ah T)*‖ → 0` in probability, then `‖S - St T‖ → 0` in
probability.
Reading choices: operators are continuous linear maps `H →L[𝕜] H` over a real or complex Hilbert
space, `*` is composition and `ContinuousLinearMap.adjoint` is the Hilbert adjoint; the norm is
the operator norm. The estimators are arbitrary functions of the sample point `ω` in a probability
space `(Ω, μ)`; convergence in probability of a sequence of nonnegative quantities `X T` to 0 is
written out as: for every `ε > 0`, `μ {ω | ε ≤ X T ω} → 0` as `T → ∞` (the Mathlib convention of
`TendstoInMeasure`; for a non-measurable set `μ` is the outer measure, so no measurability is
assumed). The further standing assumptions of the question (separability, `A` Hilbert-Schmidt,
`Σ_f` a self-adjoint trace-class variance operator, the estimators of finite rank) are not needed
and are dropped, which only makes the statement stronger.
Asks left out: Q1 (convergence or boundedness in probability of the product with the inverse
square root of the estimated variance operator) and Q3 (references).
How it is settled: proved in the proof file. With `D = S - St T` the quantity in the hypothesis
equals `D + Ah D Ah* + (A S A* - Ah S Ah*)`, so `(1 - ‖Ah‖^2) ‖D‖` is at most its norm plus
`2 ‖S‖ ‖Ah - A‖`, and `‖Ah‖` stays below a constant less than 1 with probability tending to 1.
-/

namespace OMA.S_mo_392819

open Filter Topology MeasureTheory

theorem main : ∀ (𝕜 : Type) [RCLike 𝕜] (H : Type) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A S : H →L[𝕜] H) (Ah St : ℕ → Ω → (H →L[𝕜] H)),
    ‖A‖ < 1 →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun T => μ {ω | ε ≤ ‖Ah T ω - A‖}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun T => μ {ω | ε ≤
        ‖S - St T ω + A * S * ContinuousLinearMap.adjoint A
          - Ah T ω * St T ω * ContinuousLinearMap.adjoint (Ah T ω)‖}) atTop (𝓝 0)) →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun T => μ {ω | ε ≤ ‖S - St T ω‖}) atTop (𝓝 0) := by sorry

end OMA.S_mo_392819
