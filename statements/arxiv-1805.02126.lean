import Mathlib

/-!
# The binomial matrix M in the proof of Theorem 4.6 is column diagonally dominant and invertible

Source: https://arxiv.org/abs/1805.02126 (Zhongyu Jin, Jiangtao Li, Motivic multiple zeta values
relative to μ_2, proof of Theorem 4.6 (label 5.2), Section 4.2, and Lemma 4.7 (label dy))

> Given an even integer N ≥ 6 [...] The matrix M = (a_{i,j})_{1 ≤ i,j ≤ N/2−2},
> a_{i,j} = binom(2j, 2i) − binom(2j, N−2−2i) + δ binom(2i, 2j) (1 − 2^{2j+1}).
> The theorem holds if M is invertible [...]. M can be written as the form D + A, where
> t = N/2 − 1, D = diag(d_1, …, d_{t−1}), A = (b_{i,j})_{1 ≤ i,j ≤ t−1}, and
> d_i = 1 − 2^{2i+1}, b_{i,j} = binom(2j, 2i) − binom(2j, 2t−2i). [...]
> So clearly for j = 1, …, t−1, we have
> ∑_{i=1, i≠j}^{t−1} |b_{i,j}| = ∑_{i=1}^{t−1} |b_{i,j}| − |b_{j,j}| < |d_j + b_{j,j}|.
> By the following lemma, the matrix M [...] [is] invertible.

Here δ binom(m, n) is the Kronecker delta (= 1 if m = n, 0 otherwise), as defined in the
paper before Lemma 4.4.

What is stated: for every even N ≥ 6, the strict column diagonal dominance displayed above
(for i ≠ j one has a_{i,j} = b_{i,j}, and a_{j,j} = d_j + b_{j,j}) and the invertibility of M
(det M ≠ 0), i.e. the two claims about M made in the proof of Theorem 4.6. Theorem 4.6 itself
(linear independence of motivic double zeta values) is not stated here.

Conventions: indices are 0-based: the Lean entry `M N i j` with `i j : Fin (N / 2 − 2)` is the
paper's a_{i+1, j+1}; binom is `Nat.choose` (no truncation occurs: N − 2 − 2(i+1) ≥ 2 for
i + 1 ≤ N/2 − 2); the entries are taken in ℝ (the paper's Lemma used for invertibility is
stated for real matrices); |·| is the absolute value.
-/

namespace OMA.S_arxiv_1805_02126

/-- The matrix `M = (a_{i,j})_{1 ≤ i,j ≤ N/2 − 2}` of the proof of Theorem 4.6, 0-indexed. -/
noncomputable def M (N : ℕ) : Matrix (Fin (N / 2 - 2)) (Fin (N / 2 - 2)) ℝ :=
  Matrix.of fun i j =>
    ((2 * (j.val + 1)).choose (2 * (i.val + 1)) : ℝ)
      - ((2 * (j.val + 1)).choose (N - 2 - 2 * (i.val + 1)) : ℝ)
      + if 2 * (i.val + 1) = 2 * (j.val + 1) then 1 - (2 : ℝ) ^ (2 * (j.val + 1) + 1) else 0

theorem main : ∀ N : ℕ, Even N → 6 ≤ N →
    (∀ j : Fin (N / 2 - 2), ∑ i ∈ Finset.univ.erase j, |M N i j| < |M N j j|) ∧
      (M N).det ≠ 0 := by
  sorry

end OMA.S_arxiv_1805_02126
