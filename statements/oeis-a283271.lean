import Mathlib

/-!
# OEIS A283271: exp(Sum_{n>=1} -sigma_5(n) x^n/n), supercongruences

Source: https://oeis.org/A283271
Credit: Sudharsan Rajendiran

A283271 is the expansion of `A(x) = exp(Sum_{n>=1} -sigma_5(n) x^n/n)` in powers of `x`, where
`sigma_5(n)` is the sum of the fifth powers of the divisors of `n`. The entry (Peter Bala) states:
let `m` be an integer and define `u(n) = [x^n] A(x)^(m*n)`; we conjecture that the supercongruence
`u(n p^r) ≡ u(n p^(r-1)) (mod p^(3r))` holds for all positive integers `n` and `r` and all primes
`p ≥ 7`. We state this for every integer `m`.

Conventions: `A` is a formal power series over `ℚ`, characterized (as the unique such series) by
constant coefficient `1` and the logarithmic-derivative equation `x A' = A * Sum_{k>=1} -sigma_5(k) x^k`;
we state the claim for any `A` with these properties. Integer powers use `A⁻¹` (the inverse in
`ℚ⟦X⟧`, which exists as the constant coefficient is `1`) for negative exponents. The congruence is
stated in `ℚ` as: the difference is `p^(3r)` times an integer.
-/

namespace OMA.S_oeis_a283271

/-- The sum of fifth powers of the divisors of `k`. -/
def sigma5 (k : ℕ) : ℕ := ∑ d ∈ Nat.divisors k, d ^ 5

/-- Integer powers of a power series over `ℚ`. -/
noncomputable def zpow (A : PowerSeries ℚ) (e : ℤ) : PowerSeries ℚ :=
  if 0 ≤ e then A ^ e.toNat else A⁻¹ ^ (-e).toNat

/-- `u(n) = [x^n] A^(m n)`. -/
noncomputable def u (A : PowerSeries ℚ) (m : ℤ) (n : ℕ) : ℚ :=
  PowerSeries.coeff n (zpow A (m * n))

open PowerSeries in
theorem main : ∀ A : PowerSeries ℚ, constantCoeff A = 1 →
    X * derivative ℚ A = A * (PowerSeries.mk fun k => -(sigma5 k : ℚ)) →
    ∀ m : ℤ, ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ n : ℕ, 0 < n → ∀ r : ℕ, 0 < r →
      ∃ z : ℤ, u A m (n * p ^ r) - u A m (n * p ^ (r - 1)) = (p : ℚ) ^ (3 * r) * z := by
  sorry

end OMA.S_oeis_a283271
