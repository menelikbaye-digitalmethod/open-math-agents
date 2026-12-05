import Mathlib

/-!
# The b = 4 sum-to-sum identity (Huang–Lau–Ono–Paule)

Source: https://arxiv.org/abs/2608.15219 (Yifeng Huang, Kenny Lau, Ken Ono, Peter Paule,
Algebraic geometric framework of Rogers–Ramanujan identities, Section 5, Lemma 12
(label lem:sum-reduction-34): the b = 4 special case of the Sum-to-sum Conjecture 5)

> The b = 4 special case of Conjecture 5 reads:
> Lemma. For any n₅ = r₁ ≥ 0, we have
> ∑_{n₁,n₂} q^{Q(𝐧)} [r₁ choose n₁]_q [r₁ choose n₂]_q = ∑_{m₁} q^{r₁² − r₁m₁ + m₁²} [2r₁ choose m₁]_q,
> where Q(𝐧) = n₁² + n₂² + n₅² + n₁n₂ − n₁n₅.

with the paper's conventions (Section 2): |q| < 1, (q)_n = ∏_{j=0}^{n−1} (1 − q^{j+1}), and for
integers N ≥ 0, k the Gaussian binomial is [N choose k]_q = (q)_N / ((q)_k (q)_{N−k}) if 0 ≤ k ≤ N
and 0 otherwise.

What is stated: the lemma exactly, for every complex q with |q| < 1 and every r₁ = r ≥ 0. The
sums over integers n₁, n₂ (resp. m₁) are written as sums over 0 ≤ n₁, n₂ ≤ r (resp.
0 ≤ m₁ ≤ 2r): by the convention above all other terms vanish.

Conventions: `qPoch q n` is (q)_n, `qbinom q N k` is [N choose k]_q for natural N, k (it is 0
when k > N, as in the paper); exponents are integers (`zpow`), n₅ = r.
-/

namespace OMA.S_arxiv_2608_15219

/-- The `q`-Pochhammer symbol `(q)_n = ∏_{j=0}^{n-1} (1 - q^{j+1})`. -/
noncomputable def qPoch (q : ℂ) (n : ℕ) : ℂ := ∏ j ∈ Finset.range n, (1 - q ^ (j + 1))

/-- The Gaussian binomial `(q)_N / ((q)_k (q)_{N-k})` for `k ≤ N`, and `0` for `k > N`. -/
noncomputable def qbinom (q : ℂ) (N k : ℕ) : ℂ :=
  if k ≤ N then qPoch q N / (qPoch q k * qPoch q (N - k)) else 0

theorem main : ∀ q : ℂ, ‖q‖ < 1 → ∀ r : ℕ,
    ∑ n1 ∈ Finset.range (r + 1), ∑ n2 ∈ Finset.range (r + 1),
      q ^ ((n1 : ℤ) ^ 2 + (n2 : ℤ) ^ 2 + (r : ℤ) ^ 2 + n1 * n2 - n1 * r) *
        qbinom q r n1 * qbinom q r n2 =
    ∑ m ∈ Finset.range (2 * r + 1),
      q ^ ((r : ℤ) ^ 2 - r * m + (m : ℤ) ^ 2) * qbinom q (2 * r) m := by
  sorry

end OMA.S_arxiv_2608_15219
