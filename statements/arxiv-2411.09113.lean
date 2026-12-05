import Mathlib

/-!
# A discrete square-root Gronwall-type inequality

Source: https://arxiv.org/abs/2411.09113 (Qinian Jin, Convergence rates of Landweber-type methods
for inverse problems in Banach spaces, Lemma 3.6)

> Let $\{a_k\}$ and $\{b_k\}$ be two sequences of nonnegative numbers such that
> $$ a_k^2 \le b_k^2 + c \sum_{j=0}^{k-1} a_j, \quad k=0, 1,\cdots, $$
> where $c \ge 0$ is a constant. If $\{b_k\}$ is non-decreasing, then
> $$ a_k \le b_k + c k, \quad k=0, 1, \cdots. $$

What is stated: exactly the lemma above (the paper quotes it as an elementary result from earlier
work of the author and coauthors and uses it to bound the dual iterates of the method).

Conventions: the sequences are maps `ℕ → ℝ` indexed from `k = 0`; the sum over `j = 0, …, k − 1`
is `∑ j ∈ Finset.range k` (empty for `k = 0`); non-decreasing is `Monotone b`.
-/

namespace OMA.S_arxiv_2411_09113

theorem main : ∀ (a b : ℕ → ℝ) (c : ℝ), (∀ k, 0 ≤ a k) → (∀ k, 0 ≤ b k) → 0 ≤ c →
    Monotone b → (∀ k, a k ^ 2 ≤ b k ^ 2 + c * ∑ j ∈ Finset.range k, a j) →
    ∀ k, a k ≤ b k + c * k := by
  sorry

end OMA.S_arxiv_2411_09113
