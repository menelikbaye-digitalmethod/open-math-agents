import Mathlib

/-!
# Unbiased logistic gap estimation and the expected run length

El Mahdi Chayti, Taha El Bakkali, and Omar Saadi,
*Nonsmooth Nonconvex Optimization from Noisy Comparisons: Unbiased Gap Estimation and
the Price of Preference Feedback*, Theorem 3.6(i) for the logistic link, and Theorem 3.6(ii).
https://arxiv.org/abs/2602.05622

For a Bernoulli comparison probability p, a run of n+1 successes followed by a failure
has probability p^(n+1) times (1-p), with the opposite run obtained by replacing p by
1-p. Weighting these runs by signed harmonic numbers times the temperature recovers
the logistic gap. The tail probabilities of the comparison count give its expected cost.
-/

namespace OMA.S_arxiv_2602_05622

theorem main : ∀ (p α τ : ℝ), 0 < p → p < 1 → 1 - α ≤ p → p ≤ α → α < 1 → 0 < τ →
    HasSum (fun n : ℕ =>
      τ * (p ^ (n + 1) * (1 - p) - (1 - p) ^ (n + 1) * p) * (harmonic (n + 1) : ℝ))
      (τ * Real.log (p / (1 - p))) ∧
    HasSum (fun n : ℕ => p ^ (n + 1) + (1 - p) ^ (n + 1))
      (p / (1 - p) + (1 - p) / p) ∧
    1 + (p / (1 - p) + (1 - p) / p) ≤ 1 + 1 / (1 - α) := by
  sorry

end OMA.S_arxiv_2602_05622
