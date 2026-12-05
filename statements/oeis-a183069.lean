import Mathlib

/-!
# OEIS A183069: logarithmic g.f. from squared coefficients of powers of the Catalan g.f.

Source: https://oeis.org/A183069
Credit: Sudharsan Rajendiran

A183069 is defined by the logarithmic generating function
`Sum_{n>=1,k>=0} CATALAN(n,k)^2 x^(n+k)/n = Sum_{n>=1} a(n) x^n/n`, where
`CATALAN(n,k) = n C(n+2k-1,k)/(n+k)` is the coefficient of `x^k` in `C(x)^n` and `C(x)` is the
g.f. of the Catalan numbers. Peter Bala conjectured (Mar 20 2023) the supercongruences
`a(n p^k) = a(n p^(k-1)) (mod p^(3k))` for all primes `p >= 5` and positive integers `n` and `k`.

Conventions: comparing coefficients of `x^n` in the definition gives
`a(n) = n * Sum_{m=1..n} CATALAN(m, n-m)^2 / m` for `n >= 1` (offset 1); we define `a` over `ℚ`
by exactly this formula (its values are integers). The congruence is stated as divisibility of the
difference by `p^(3k)` in the integers: `∃ z : ℤ, a(n p^k) - a(n p^(k-1)) = p^(3k) z`.
-/

namespace OMA.S_oeis_a183069

/-- `CATALAN(m,k) = m C(m+2k-1,k)/(m+k)`, the coefficient of `x^k` in `C(x)^m`. -/
def catalanPow (m k : ℕ) : ℚ :=
  (m : ℚ) * ((m + 2 * k - 1).choose k : ℚ) / ((m : ℚ) + k)

/-- A183069(n) for `n >= 1`: `n` times the coefficient of `x^n` in
`Sum_{m>=1,k>=0} CATALAN(m,k)^2 x^(m+k)/m`. -/
def a (n : ℕ) : ℚ :=
  (n : ℚ) * ∑ m ∈ Finset.Icc 1 n, catalanPow m (n - m) ^ 2 / (m : ℚ)

theorem main :
    ∀ p n k : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ k →
      ∃ z : ℤ, a (n * p ^ k) - a (n * p ^ (k - 1)) = ((p : ℚ) ^ (3 * k)) * (z : ℚ) := by
  sorry

end OMA.S_oeis_a183069
