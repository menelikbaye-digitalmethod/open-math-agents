import Mathlib

/-!
# A079489: a(n) = (2*4^n*binomial(2*n,n) - binomial(4*n+1,2*n))/(n+1)

Source: https://oeis.org/A079489
Credit: @jsnider3

Peter Bala, Oct 23 2024:
For integer r and positive integer s, define a sequence {u(n) : n >= 0} by setting
u(n) = [x^(s*n)] A(x)^(r*n). We conjecture that the supercongruence
u(n*p^k) == u(n*p^(k-1)) (mod p^(3*k)) holds for all primes p >= 5 and for
all positive integers n and k.
Let B(x) = 1/x * series_reversion(x*A(x)). Define a sequence {v(n) : n >= 0}
by setting v(n) = [x^(s*n)] B(x)^(r*n). We conjecture that the supercongruence
v(n*p^k) == v(n*p^(k-1)) (mod p^(3*k)) holds for all primes p >= 5 and for
all positive integers n and k.

## Conventions

* A is the ordinary generating series over the integers with offset 0.
  Its coefficients use the exact integer quotient in the sequence name.
* Reversion means compositional inversion of X*A. Its linear coefficient
  is 1, so shifting the reverted coefficients down one degree gives B
  with constant term 1. Both A and B therefore have integral reciprocals.
* Negative exponents use the multiplicative reciprocal. For either series F,
  `powerCoeff F r s n` extracts degree s*n after raising F to r*n.
  The modulus and both coefficients are compared in the integers.
-/

namespace OMA.S_oeis_a079489

open PowerSeries

def a (n : ℕ) : ℤ :=
  (2 * 4 ^ n * ((2 * n).choose n : ℤ) - ((4 * n + 1).choose (2 * n) : ℤ)) / (n + 1 : ℕ)

noncomputable def A : PowerSeries ℤ := PowerSeries.mk a

noncomputable def B : PowerSeries ℤ :=
  let rev := (X * A).substInvOfIsUnit (by
    rw [show (1 : ℕ) = 0 + 1 by rfl, coeff_succ_X_mul, A, coeff_mk]
    exact (show IsUnit (1 : ℤ) from isUnit_one))
  PowerSeries.mk fun j => coeff (j + 1) rev

noncomputable def powerCoeff (F : PowerSeries ℤ) (r : ℤ) (s n : ℕ) : ℤ :=
  coeff (s * n) (match r * (n : ℤ) with
    | .ofNat e => F ^ e
    | .negSucc e => (F.invOfUnit 1) ^ (e + 1))

theorem main : ∀ (r : ℤ) (s p n k : ℕ), 0 < s → p.Prime → 5 ≤ p → 0 < n → 0 < k →
    (powerCoeff A r s (n * p ^ k) ≡ powerCoeff A r s (n * p ^ (k - 1))
      [ZMOD (p : ℤ) ^ (3 * k)]) ∧
    (powerCoeff B r s (n * p ^ k) ≡ powerCoeff B r s (n * p ^ (k - 1))
      [ZMOD (p : ℤ) ^ (3 * k)]) := by
  sorry

end OMA.S_oeis_a079489
