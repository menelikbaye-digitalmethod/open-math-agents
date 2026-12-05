import Mathlib

/-!
# A seemingly trivial property of continuous functions differentiable at the origin (PART 2)

Source: https://mathoverflow.net/questions/429595
Credit: @StanislavHronek94
Problem by No-one (MathOverflow; CC BY-SA 4.0).

The question: *Let F : ℝⁿ → ℝⁿ be a continuous function such that F(0) = 0, F is differentiable
at 0 and DF(0) is invertible. Is there an elementary way to show that for all ε > 0 there is
δ > 0 such that DF(0)(B_{(1-ε)δ}) ⊂ F(B_δ) ⊂ DF(0)(B_{(1+ε)δ}), where B_r is the ball of radius r
centered in 0?* The author adds that the second inclusion is obvious and that *the first
inclusion is also true*, with a proof via Brouwer's fixed point theorem, and that *for continuous
functions however the result is true*. The request for an elementary proof is not a mathematical
statement; this file states the result itself.

Conventions: ℝⁿ is `EuclideanSpace ℝ (Fin n)` with the Euclidean norm, for every `n : ℕ`;
`B_r` is the open ball `Metric.ball 0 r = {x | ‖x‖ < r}`; DF(0) is the Fréchet derivative
`fderiv ℝ F 0`, and *invertible* means it is bijective (for a linear map of ℝⁿ this is the
same as having a linear inverse); `L(S)` is the image `L '' S` and `⊂` is `⊆`.
-/

namespace OMA.S_mo_429595

theorem main : ∀ (n : ℕ) (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    Continuous F → F 0 = 0 → DifferentiableAt ℝ F 0 → Function.Bijective (fderiv ℝ F 0) →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      fderiv ℝ F 0 '' Metric.ball 0 ((1 - ε) * δ) ⊆ F '' Metric.ball 0 δ ∧
      F '' Metric.ball 0 δ ⊆ fderiv ℝ F 0 '' Metric.ball 0 ((1 + ε) * δ) := by
  sorry

end OMA.S_mo_429595
