import Mathlib

/-!
# Concentration bound on additive functions with constraints

Source: https://mathoverflow.net/questions/419856
Credit: @Andyi955

Given a nonempty family of subsets `F` of `{1, ..., n}`, define
`f_F(x_1, ..., x_n) = max_{S in F} sum_{j in S} x_j` on `[0, 1]^n`.
For independent random variables `X_1, ..., X_n` taking values in `[0, 1]` such that
`E[f_F(X_1, ..., X_n)] >= c_1`, does there exist universal constants `c_2, c_3 > 0`,
independent of the distributions, `c_1`, `n`, and `F`, such that

`Pr[|f_F(X_1, ..., X_n) - E[f_F(X_1, ..., X_n)]| > E[f_F(X_1, ..., X_n)] / 2] <= c_2 * exp(-c_1 / c_3)`?

## Encoding

* The ground set `{1, ..., n}` is `Fin n`, and a nonempty family of subsets is
  `F : Finset (Finset (Fin n))` with `hF : F.Nonempty`.
* `maxSubsetSum F hF x` computes `F.sup' hF (fun S => ∑ j ∈ S, x j)`.
* Independent `[0, 1]`-valued random variables are modeled on an arbitrary probability space
  `(Ω, μ)` (`IsProbabilityMeasure μ`) as measurable functions `X : Fin n → Ω → ℝ` satisfying
  `ProbabilityTheory.iIndepFun X μ` and `∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1`.
* Expectation is the Bochner integral `∫ ω, maxSubsetSum F hF (fun i => X i ω) ∂μ`, and
  probability is `(μ s).toReal`.
-/

namespace OMA.S_mo_419856

open MeasureTheory ProbabilityTheory

/-- For a nonempty family `F` of subsets of `Fin n` and `x : Fin n → ℝ`, the maximum over
`S ∈ F` of the sum `∑ j ∈ S, x j`. -/
noncomputable def maxSubsetSum {n : ℕ} (F : Finset (Finset (Fin n))) (hF : F.Nonempty)
    (x : Fin n → ℝ) : ℝ :=
  F.sup' hF (fun S => ∑ j ∈ S, x j)

/-- **MathOverflow 419856**: There exist universal constants `c₂, c₃ > 0` such that for every
`n`, every nonempty family `F` of subsets of `Fin n`, every family of independent `[0, 1]`-valued
random variables `X : Fin n → Ω → ℝ` on a probability space `(Ω, μ)`, and every `c₁ ≤ E[f_F(X)]`,
the probability that `|f_F(X) - E[f_F(X)]| > E[f_F(X)] / 2` is at most `c₂ * exp (-c₁ / c₃)`. -/
theorem main :
    ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ),
      ∀ (n : ℕ) (F : Finset (Finset (Fin n))) (hF : F.Nonempty)
        {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → ℝ),
        (∀ i, Measurable (X i)) →
        iIndepFun X μ →
        (∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) →
        ∀ c₁ : ℝ,
          c₁ ≤ ∫ ω, maxSubsetSum F hF (fun i => X i ω) ∂μ →
          (μ {ω | |maxSubsetSum F hF (fun i => X i ω) -
              ∫ ω', maxSubsetSum F hF (fun i => X i ω') ∂μ| >
            (∫ ω', maxSubsetSum F hF (fun i => X i ω') ∂μ) / 2}).toReal ≤
            c₂ * Real.exp (-c₁ / c₃) := by
  sorry

end OMA.S_mo_419856
