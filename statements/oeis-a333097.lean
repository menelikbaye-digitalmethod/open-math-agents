import Mathlib

/-!
# OEIS A333097: n-th order Taylor polynomial of c(x)^(5*n) evaluated at x = 1

Source: https://oeis.org/A333097
Credit: Sudharsan Rajendiran

A333097(n) is the n-th order Taylor polynomial (centered at 0) of `c(x)^(5 n)` evaluated at `x = 1`,
where `c(x) = (1 - sqrt(1 - 4x))/(2x)` is the g.f. of the Catalan numbers (offset 0; data
1, 6, 76, 1101, 16876, 266881, ...). The entry conjectures the supercongruences `a(n p^k) = a(n p^(k-1)) (mod p^(3k))`
for all primes `p >= 5` and positive integers `n` and `k`. (The entry also conjectures the same
for the analogous sequences with `c(x)^(m n)` for every integer `m`; only the case `m = 5` of this
sequence is stated here.)

Conventions: the coefficient of `x^j` in `c(x)^r` for `r >= 1` is `CATALAN(r,j) = r C(r+2j-1,j)/(r+j)`,
so `a(n) = Sum_{j=0..n} CATALAN(5 n, j)` for `n >= 1`, and `a(0) = 1`; we define `a` over `ℚ`
by exactly this formula (its values are integers; this reproduces the listed data). The congruence
is stated as divisibility of the difference by `p^(3k)` in the integers:
`∃ z : ℤ, a(n p^k) - a(n p^(k-1)) = p^(3k) z`.
-/

namespace OMA.S_oeis_a333097

/-- `CATALAN(r,j) = r C(r+2j-1,j)/(r+j)`, the coefficient of `x^j` in `c(x)^r` (for `r >= 1`). -/
def catalanPow (r j : ℕ) : ℚ :=
  (r : ℚ) * ((r + 2 * j - 1).choose j : ℚ) / ((r : ℚ) + j)

/-- A333097(n). -/
def a (n : ℕ) : ℚ :=
  if n = 0 then 1 else ∑ j ∈ Finset.range (n + 1), catalanPow (5 * n) j

theorem main :
    ∀ p n k : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ k →
      ∃ z : ℤ, a (n * p ^ k) - a (n * p ^ (k - 1)) = ((p : ℚ) ^ (3 * k)) * (z : ℚ) := by
  sorry

end OMA.S_oeis_a333097
