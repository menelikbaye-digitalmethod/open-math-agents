import Mathlib

/-!
# Parity in degrees of determinantal varieties

Source: https://mathoverflow.net/questions/270052
Credit: @xor2k

The question (MathOverflow 270052) defines, after Harris and Tu, the degree of the
projectivized variety of `m x n` complex matrices of rank at most `k <= min(m,n)` by
  $$\gamma_{k,m,n}:=\deg\Bbb{P}U_{k,m,n}(\Bbb{C})=\prod_{j=0}^{n-k-1}
    \frac{\binom{m+j}{m-k}}{\binom{m-k+j}{m-k}}.$$
and asks:
  Question 1. Can you prove that if
  $$\text{either $\,\,\,\,n\equiv k \mod 2^{\lceil{\log_2m}\rceil}\,\,\,\,\,\,$ or
  $\,\,\,\,\,\,n+m\equiv k \mod 2^{\lceil{\log_2m}\rceil}$}$$
  then $\gamma_{k,m,n}$ is an odd integer?
(An update in the post says the earlier 'iff' was replaced by 'if' after a remark of
Gjergji Zaimi; only the 'if' direction is asked and stated here.)

What is stated: for all naturals `k, m, n` with `m >= 1`, `n >= 1` and `k <= min m n`,
if `n = k` or `n + m = k` modulo `2 ^ ceil(log2 m)`, then the rational number
`gamma k m n` given by the product formula above is an odd integer.

Reading choices:
* `gamma k m n` is defined exactly by the displayed formula, as a product in `ℚ` of
  quotients of binomial coefficients over `j = 0, ..., n - k - 1` (empty product `1` when
  `n = k`). Integrality is part of the claim (it is not assumed).
* `ceil(log2 m)` is `Nat.clog 2 m`, the least `L` with `m <= 2 ^ L` (so `0` for `m = 1`).
* The congruences are congruences of naturals (`Nat.ModEq`).
* `k` ranges over all naturals with `k <= min m n`, including `k = 0` (where the formula
  gives `1`); the post puts no lower bound on `k`. Matrices are nonempty: `m, n >= 1`.

Numeric check of this definition (exact rational arithmetic, python): `gamma 1 2 2 = 2`
(quadric of singular `2 x 2` matrices), `gamma 2 3 3 = 3` (determinant cubic),
`gamma 1 m n = binom(m+n-2, m-1)` (Segre degree) for `m, n <= 3`, `gamma 2 4 4 = 20`,
agreeing with MacMahon's box formula and a brute-force count of plane partitions in an
`(n-k) x (m-k) x k` box for small cases; for all `m <= 32`, `n <= 69` every value is an
integer, and all 3417 triples meeting the hypothesis give an odd integer.

Disclosure: the offline copy of the page (dump ending April 2024) contains no answers; later
answers were not available.
-/

namespace OMA.S_mo_270052

/-- The Harris-Tu degree formula `prod_{j=0}^{n-k-1} binom(m+j, m-k) / binom(m-k+j, m-k)`. -/
def gamma (k m n : ℕ) : ℚ :=
  ∏ j ∈ Finset.range (n - k), (((m + j).choose (m - k) : ℕ) : ℚ) / (((m - k + j).choose (m - k) : ℕ) : ℚ)

/-- If `n = k` or `n + m = k` modulo `2 ^ ceil(log2 m)`, then `gamma k m n` is an odd integer. -/
theorem main :
    ∀ k m n : ℕ, 1 ≤ m → 1 ≤ n → k ≤ min m n →
      (n ≡ k [MOD 2 ^ Nat.clog 2 m] ∨ n + m ≡ k [MOD 2 ^ Nat.clog 2 m]) →
        ∃ z : ℤ, gamma k m n = (z : ℚ) ∧ Odd z := by
  sorry

end OMA.S_mo_270052
