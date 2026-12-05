import Mathlib

namespace OMA.S_arxiv_2012_00610

open Filter

/-- Main result of arXiv:2012.00610 (Estimates of the bounds of `π(x)` and
`π((x+1)^2) - π(x^2)`): the prime counting function satisfies
`2 log 2 ≥ limsup_{x → ∞} π(x) / (x / log x) ≥ liminf_{x → ∞} π(x) / (x / log x) ≥ log 2`.
Stated in the equivalent eventual form: for every `ε > 0` and every sufficiently large real `x`,
`(log 2 - ε) · x / log x ≤ π(x) ≤ (2 log 2 + ε) · x / log x`, where `π(x)` is the number of
primes `p ≤ x`. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      (Real.log 2 - ε) * (x / Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (2 * Real.log 2 + ε) * (x / Real.log x) := by
  sorry

end OMA.S_arxiv_2012_00610
