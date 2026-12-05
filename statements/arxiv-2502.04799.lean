import Mathlib

/-!
# A telescoping bound for a sum of double logarithms

Yuhao Zhou, Jintao Xu, Bingrui Li, Chenglong Bao, and Chao Ding,
*A Regularized Newton Method for Nonconvex Optimization with Global and Local
Complexity Guarantees*, Lemma D.6.
https://arxiv.org/abs/2502.04799

For positive sequence entries with each adjacent scaled ratio at least two,
the sum of the double logarithms is bounded by the double logarithm of
the scale times the number of terms and a correction depending only on
the two endpoints. The first sequence entry has index zero.
-/

namespace OMA.S_arxiv_2502_04799

open scoped BigOperators

theorem main : ∀ (a : ℝ) (b : ℕ → ℝ) (k : ℕ),
    3 ≤ a → (∀ j, 0 < b j) → (∀ j, 2 * b (j + 1) ≤ a * b j) → 0 < k →
    (∑ j ∈ Finset.range k, Real.log (Real.log (a * b j / b (j + 1)))) ≤
      (Real.log (b 0 / b k)) / Real.log a + (k : ℝ) * Real.log (Real.log a) := by
  sorry

end OMA.S_arxiv_2502_04799
