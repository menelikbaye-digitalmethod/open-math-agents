import Mathlib

/-!
# Integral Evaluation of Odd Euler Sums, Multiple $t$-Value $t\left(3,2,\ldots,2\right)$ and Multiple Zeta Value $ζ(3,2,\ldots,2)$

Source: https://arxiv.org/abs/2111.07097
Credit: @faddat

Conjecture 4.5 of the paper (Chavan, Kobayashi, Layja): for every positive integer N,

  t({2}^N, 1) = 2^(-2N) * ( sum_{j=0}^{N-1} (-1)^j pi^(2N-2j) / (2N-2j)! * eta(2j+1)
                            + (-1)^N * 2 * (1 - 2^(-2N-1)) * zeta(2N+1) ),

where {2}^N means N consecutive entries equal to 2, eta is the Dirichlet eta function
(so eta(1) = log 2 and eta(s) = (1 - 2^(1-s)) zeta(s) for s > 1), and the multiple t-value
is Hoffman's (equation (1.3) of the paper)

  t(i_1, ..., i_k) = sum over n_1 > n_2 > ... > n_k >= 1 of prod_j (2 n_j - 1)^(-i_j).

Formalisation choices.

* `partialT k m` is the truncation of t({2}^k, 1) to indices n_1 < m (zero-based: the odd
  number 2 n_j - 1 with n_j >= 1 is written 2 n + 1 with n >= 0). For k = 0 it is
  sum_{n < m} 1/(2n+1); for k + 1 the outermost index n < m carries the exponent 2 and the
  remaining indices are smaller than n, which is exactly the nested sum.
  All terms are positive, so the multiple series converges iff these partial sums converge,
  and its value is their limit; the statement is that `partialT N m` tends to the closed
  form as m tends to infinity (for N >= 1; for N = 0 the series is the divergent t(1)).
* `zetaOdd j` is zeta(2j+1) as a real series (used only for j >= 1, where it converges).
* `eta j` is eta(2j+1): log 2 for j = 0 and (1 - 2^(-2j)) zeta(2j+1) for j >= 1.
* In `closedForm N` the natural subtraction 2N - 2j is exact since j < N.

Sanity check: the closed form reproduces the three evaluations listed in the paper for
N = 1, 2, 3 (obtained from Hoffman's tables), e.g. t(2,1) = (pi^2/4 * log 2 - 7/8 zeta(3))/2,
and direct summation of `partialT N m` up to m = 4 * 10^6 agrees with `closedForm N` to
within the expected truncation error (about 6e-7, 2e-8, 2e-9 for N = 1, 2, 3).
-/

namespace OMA.S_arxiv_2111_07097

/-- Truncated multiple t-value t(2, ..., 2, 1) with `k` twos and all indices below `m`. -/
noncomputable def partialT : ℕ → ℕ → ℝ
  | 0, m => ∑ n ∈ Finset.range m, 1 / (2 * (n : ℝ) + 1)
  | k + 1, m => ∑ n ∈ Finset.range m, partialT k n / (2 * (n : ℝ) + 1) ^ 2

/-- The value zeta(2j+1) of the Riemann zeta function (for j >= 1). -/
noncomputable def zetaOdd (j : ℕ) : ℝ :=
  ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (2 * j + 1)

/-- The value eta(2j+1) of the Dirichlet eta function. -/
noncomputable def eta (j : ℕ) : ℝ :=
  if j = 0 then Real.log 2 else (1 - 1 / 2 ^ (2 * j)) * zetaOdd j

/-- The conjectured closed form for t({2}^N, 1). -/
noncomputable def closedForm (N : ℕ) : ℝ :=
  (1 / 2 ^ (2 * N)) *
    (∑ j ∈ Finset.range N,
        (-1 : ℝ) ^ j * Real.pi ^ (2 * N - 2 * j) / ((2 * N - 2 * j).factorial : ℝ) * eta j
      + (-1 : ℝ) ^ N * 2 * (1 - 1 / 2 ^ (2 * N + 1)) * zetaOdd N)

/-- The multiple t-value t(2, ..., 2, 1) with N >= 1 twos equals the conjectured closed form. -/
theorem main :
    ∀ (N : ℕ) (hN : 1 ≤ N),
   
    Filter.Tendsto (fun m => partialT N m) Filter.atTop (nhds (closedForm N)) := by
  sorry

end OMA.S_arxiv_2111_07097
