import Mathlib

/-!
# OEIS A061401: Bala's supercongruences for the sixth root of A(x)/x

Source: https://oeis.org/A061401
Credit: Sudharsan Rajendiran

By Peter Bala (Oct 2024), the g.f. `A(x) = x + 6x^2 + 9x^3 + 56x^4 - 300x^5 + ...` of A061401 is
the series reversion of `x B(x)`, where `B(x) = exp( Sum_{n >= 1} (-1)^n (3n)!/n!^3 x^n/n )`
(see A229451: `B(x)` is the g.f. of A229451 at `-x`). Bala observes that `F(x) = (A(x)/x)^(1/6) =
1 + x - x^2 + 11x^3 - 100x^4 + ...` appears to have integer coefficients, and conjectures: for
every integer `r` and positive integer `s`, the sequence `u(n) = [x^(s n)] F(x)^(r n)` satisfies
`u(n p^k) = u(n p^(k-1)) (mod p^(3k))` for all primes `p >= 5` and positive integers `n`, `k`.
(The entry writes the exponent of `p` with the same letter `r` as the power of `F`; we use a
separate letter `k`, the standard form of these Bala conjectures.) We state both the integrality
of `F` and the supercongruences.

Conventions: over `ℚ`, `A` is characterized by `constantCoeff A = 0` and `(x B)(A(x)) = x`
(i.e. `PowerSeries.subst A (X * B) = X`), and `F` by `constantCoeff F = 1` and `x F^6 = A`; both
are unique. Negative powers of `F` use the inverse series. A congruence between rationals modulo
`p^e` is stated as: the difference is `p^e` times an integer.
-/

namespace OMA.S_oeis_a061401

/-- `B(x) = exp( Sum_{n >= 1} (-1)^n (3n)!/n!^3 x^n/n )`. -/
noncomputable def B : PowerSeries ℚ :=
  PowerSeries.subst
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else
      (-1) ^ n * (Nat.factorial (3 * n) : ℚ) / ((Nat.factorial n : ℚ) ^ 3 * n))
    (PowerSeries.exp ℚ)

/-- `u(n) = [x^(s n)] G^(r n)` for an integer `r` (negative powers via the inverse series). -/
noncomputable def powCoeff (G : PowerSeries ℚ) (r : ℤ) (s n : ℕ) : ℚ :=
  if 0 ≤ r then PowerSeries.coeff (s * n) (G ^ (r.toNat * n))
  else PowerSeries.coeff (s * n) (G⁻¹ ^ ((-r).toNat * n))

/-- The supercongruences `u(n p^k) = u(n p^(k-1)) (mod p^(3k))` for primes `p >= 5`. -/
def SuperCong (u : ℕ → ℚ) : Prop :=
  ∀ p n k : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ k →
    ∃ z : ℤ, u (n * p ^ k) - u (n * p ^ (k - 1)) = ((p : ℚ) ^ (3 * k)) * (z : ℚ)

open PowerSeries in
theorem main :
    ∀ A F : PowerSeries ℚ, constantCoeff A = 0 → PowerSeries.subst A (X * B) = X →
      constantCoeff F = 1 → X * F ^ 6 = A →
    (∀ n : ℕ, ∃ z : ℤ, coeff n F = (z : ℚ)) ∧
      (∀ r : ℤ, ∀ s : ℕ, 1 ≤ s → SuperCong (powCoeff F r s)) := by
  sorry

end OMA.S_oeis_a061401
