import Mathlib

/-!
# Probability of ruin in the Sparre Andersen renewal risk model

Source: https://mathoverflow.net/questions/291820
Credit: @xor2k

The question (MathOverflow 291820) reads:
  Let X denote a r. v. such that E X = -ε, where ε > 0 and lim_{ε→0} E X^2 > 0.
  Can you show that
  - P(X > 0) > 0?
  Or in general
  - P(sum_{i=1}^{n} X_i > 0) > 0 for all n in ℕ, where X_i are independent copies of X.
  It is natural to expect that both statements may hold only as ε approximates zero.

What is stated: the first bullet, in its weakest reading. The second bullet implies the first
(take n = 1), so it is a stronger claim and is not stated. The ruin model of the first part of the
post is background and is not stated.

Conventions and reading choices:
* Since the hypothesis takes a limit as ε → 0, X is a family X_ε of real random variables, one for
  each ε > 0. Only the laws of the X_ε enter the claim, so the family is given by its laws
  `μ ε`, probability measures on ℝ with finite second moment and mean `-ε`.
* lim_{ε→0} E X^2 > 0 is read with ε → 0 from above (ε > 0) and as: the limit exists and equals
  some `L > 0` (the strongest form of the hypothesis).
* Following the last sentence of the quote, the conclusion P(X_ε > 0) > 0 is only asked for all
  sufficiently small ε > 0 (eventually along ε → 0+), the weakest form of the conclusion.
-/

namespace OMA.S_mo_291820

open MeasureTheory Filter Topology

/-- If the laws `μ ε` have mean `-ε` and second moments converging to `L > 0` as `ε → 0+`, then
`μ ε (0, ∞) > 0` for all small `ε > 0`. -/
theorem main : ∀ (μ : ℝ → Measure ℝ) (L : ℝ),
    (∀ ε > 0, IsProbabilityMeasure (μ ε) ∧ Integrable (fun x : ℝ => x) (μ ε) ∧
      Integrable (fun x : ℝ => x ^ 2) (μ ε) ∧ ∫ x, x ∂(μ ε) = -ε) →
    Tendsto (fun ε => ∫ x, x ^ 2 ∂(μ ε)) (𝓝[>] 0) (𝓝 L) → 0 < L →
    ∀ᶠ ε in 𝓝[>] 0, 0 < μ ε (Set.Ioi 0) := by
  sorry

end OMA.S_mo_291820
