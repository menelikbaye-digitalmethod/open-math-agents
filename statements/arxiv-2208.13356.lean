import Mathlib

/-!
# Flint-Hills series

Source: https://arxiv.org/abs/2208.13356
Credit: @max-otc

The claim is that the Flint-Hills series sum_{n ≥ 1} 1/(n^3 sin^2 n) converges. This is an open problem; the source only says it is unknown.
Conventions: the summand is a real function on ℕ. The n = 0 term evaluates to 0 under Lean's convention 1/0 = 0, so it does not affect summability.
Not stated here: the conditional results in terms of the irrationality measure of π (μ(π) > 5/2 implies divergence, μ(π) < 5/2 implies convergence).
-/

namespace OMA.S_arxiv_2208_13356

/-- The Flint-Hills series converges: the terms `1/(n^3 sin^2 n)` are summable. -/
theorem main : Summable (fun n : ℕ => 1 / (((n : ℝ) ^ 3) * (Real.sin (n : ℝ)) ^ 2)) := by
  sorry

end OMA.S_arxiv_2208_13356
