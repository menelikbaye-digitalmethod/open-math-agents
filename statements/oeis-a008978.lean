import Mathlib

/-!
# OEIS A008978: a(n) = (5n)!/(n!)^5 and Bala's series E(x), F(x)

Source: https://oeis.org/A008978
Credit: Sudharsan Rajendiran

A008978(n) = `(5n)!/(n!)^5` (offset 0). Peter Bala observed (Jul 12 2016) that
`a(n) = [x^n] F(x)^(120 n)`, where `F(x) = 1 + x + 353x^2 + 318986x^3 + ...` appears to have integer
coefficients, and (Sep 19 2025) that `E(x) = exp(Sum_{n≥1} (1/120) a(n) x^n/n) = 1 + x + 473x^2 + ...`
appears to have integer coefficients. For a positive integer `r` he defines
`u(n) = [x^n] E(x)^(r n)` and `v(n) = [x^n] F(x)^(r n)` and conjectures the supercongruences
`u(m p^k) ≡ u(m p^(k-1))` and `v(m p^k) ≡ v(m p^(k-1)) (mod p^(3k))` for all primes `p ≥ 5` and
positive integers `m` and `k`. We state all four claims (integrality of `E`, integrality of `F`,
and both supercongruences) as one conjunction.

Conventions: `E` and `F` are formal power series over `ℚ` given by characterizing hypotheses.
`E` is the unique series with constant coefficient `1` and `x E' = E * Sum_{n≥1} (a(n)/120) x^n`
(logarithmic derivative of the exponential). `F` is the unique series with constant coefficient
`1` and `[x^n] F^(120 n) = a(n)` for all `n` (for `n ≥ 1` this coefficient is `120 n f_n` plus a
polynomial in `f_1, ..., f_(n-1)`, so `F` is determined). Integer coefficients are stated as
`∃ z : ℤ, coeff n = z`; a congruence as: the difference is `p^(3k)` times an integer.
-/

namespace OMA.S_oeis_a008978

/-- A008978(n) = (5n)!/(n!)^5, as a rational number. -/
def a (n : ℕ) : ℚ := ((5 * n).factorial : ℚ) / ((n.factorial : ℚ) ^ 5)

open PowerSeries in
theorem main : ∀ E F : PowerSeries ℚ, constantCoeff E = 1 →
    X * derivative ℚ E = E * (PowerSeries.mk fun n => if n = 0 then 0 else a n / 120) →
    constantCoeff F = 1 → (∀ n : ℕ, coeff n (F ^ (120 * n)) = a n) →
    (∀ n : ℕ, ∃ z : ℤ, coeff n E = z) ∧
    (∀ n : ℕ, ∃ z : ℤ, coeff n F = z) ∧
    (∀ r : ℕ, 0 < r → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ m : ℕ, 0 < m → ∀ k : ℕ, 0 < k →
      (∃ z : ℤ, coeff (m * p ^ k) (E ^ (r * (m * p ^ k))) -
        coeff (m * p ^ (k - 1)) (E ^ (r * (m * p ^ (k - 1)))) = (p : ℚ) ^ (3 * k) * z) ∧
      (∃ z : ℤ, coeff (m * p ^ k) (F ^ (r * (m * p ^ k))) -
        coeff (m * p ^ (k - 1)) (F ^ (r * (m * p ^ (k - 1)))) = (p : ℚ) ^ (3 * k) * z)) := by
  sorry

end OMA.S_oeis_a008978
