import Mathlib

/-!
# Properties and conjectures regarding discrete renewal sequences

Source: https://arxiv.org/abs/2307.00545 (Nikolai Nikolov, Mladen Savov), Proposition 3.1.

Abstract of the source: In this work we review and derive some elementary properties of the
discrete renewal sequences based on a positive, finite and integer-valued random variable. Our
results consider these sequences as dependent on the probability masses of the underlying random
variable. In particular we study the minima and the maxima of these sequences and prove that
they are attained for indices of the sequences smaller or equal than the support of the
underlying random variable. Noting that the minimum itself is a minimum of multi-variate
polynomials we conjecture that one universal polynomial envelopes the minimum from below and
that it is maximal in some sense and largest in another. We prove this conjecture in a special
case.

Formalization notes:
* Section 2 of the source: $P(X_1 = l) = p_l \ge 0$ for $1 \le l \le k$ with
  $\sum_{l=1}^k p_l = 1$, and $p_l = 0$ for $l > k$. The renewal masses
  $u_n = P(n \in \{S_0, S_1, \ldots\})$ satisfy $u_0 = 1$ and the renewal equation (2.2)
  $u_n = \sum_{l=1}^n p_l u_{n-l}$ for $n \ge 1$, which determines them; here `u` is any
  sequence satisfying these two conditions. The value `p 0` plays no role.
* `main` is Proposition 3.1 of the source, except its final claims on strict inequalities and
  monotone envelopes: with $M_k = \max_{l \ge 1} u_l$ and $m_k = \min_{l \ge 1} u_l$, all
  $u_n$ ($n \ge 1$) lie in $[0, 1]$; the maximum is attained among $u_1, \ldots, u_k$; for
  $k \ge 2$ the minimum is attained among $u_1, \ldots, u_{k-1}$; $M_k = 1$ exactly when some
  $p_j = 1$; and $m_k = 0$ exactly when $p_1 = 0$. The conjectures of the source on polynomial
  envelopes of $m_k$ are not asserted here.
-/

namespace OMA.S_arxiv_2307_00545

theorem main :
    ∀ (k : ℕ), 1 ≤ k → ∀ (p : ℕ → ℝ), (∀ l, 0 ≤ p l) → ∑ l ∈ Finset.Icc 1 k, p l = 1 →
      (∀ l, k < l → p l = 0) → ∀ (u : ℕ → ℝ), u 0 = 1 →
      (∀ n, 1 ≤ n → u n = ∑ l ∈ Finset.Icc 1 n, p l * u (n - l)) →
      (∀ n, 1 ≤ n → 0 ≤ u n ∧ u n ≤ 1) ∧
        (∃ l ∈ Finset.Icc 1 k, ∀ n, 1 ≤ n → u n ≤ u l) ∧
        (2 ≤ k → ∃ l ∈ Finset.Icc 1 (k - 1), ∀ n, 1 ≤ n → u l ≤ u n) ∧
        ((∃ n, 1 ≤ n ∧ u n = 1) ↔ ∃ j ∈ Finset.Icc 1 k, p j = 1) ∧
        ((∃ n, 1 ≤ n ∧ u n = 0) ↔ p 1 = 0) := by
  sorry

end OMA.S_arxiv_2307_00545
