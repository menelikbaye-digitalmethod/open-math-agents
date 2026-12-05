import Mathlib

/-!
# One-dimensional covariance estimator

Source: https://mathoverflow.net/questions/247468

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For the one-dimensional optimization in the question, if the first sample
covariance s is positive and 0 ≤ μ ≤ 1, the minimizer of |w| subject to
|w s - 1| ≤ μ is (1-μ)/s. This deterministic special case does not address
the requested high-probability bound for a second sample.
-/
namespace OMA.S_mo_247468

theorem main : ∀ (s μ : ℝ), 0 < s → 0 ≤ μ → μ ≤ 1 →
    |((1-μ)/s)*s-1| ≤ μ ∧
    ∀ w : ℝ, |w*s-1| ≤ μ → |(1-μ)/s| ≤ |w| := by
  sorry
end OMA.S_mo_247468