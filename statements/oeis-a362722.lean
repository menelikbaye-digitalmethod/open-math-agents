import Mathlib

/-!
# OEIS A362722: a(n) = [x^n] (E(x)/E(-x))^n with E(x) = exp(Sum_{k>=1} A005258(k) x^k/k)

Source: https://oeis.org/A362722
Credit: Sudharsan Rajendiran

A362722(n) is the coefficient of `x^n` in `(E(x)/E(-x))^n`, where
`E(x) = exp(Sum_{k>=1} A005258(k) x^k / k)` and `A005258(k) = Sum_{j=0..k} C(k,j)^2 C(k+j,j)` are the
Apery numbers; offset 0. The OEIS entry (Peter Bala, 2023) conjectures:
1. `a(p^r) == a(p^(r-1)) (mod p^(2r+1))` for all primes `p >= 5` (and all `r >= 1`);
2. `a(n p) == a(n) (mod p^2)` for all `n >= 2` and all primes `p >= 3`;
3. `a(n p^r) == a(n p^(r-1)) (mod p^(2r))` for all `r >= 2`, `n >= 1` and primes `p >= 3`.

Conventions: all series are formal power series over `ℚ`. `E` is obtained by substituting
`L = Sum_{k>=1} A005258(k) x^k / k` (constant coefficient `0`) into `PowerSeries.exp ℚ`, and `E(-x)`
by substituting `L(-x)`; `E(-x)` has constant coefficient `1`, so it is invertible in `ℚ⟦X⟧`.
The values `a n` are taken in `ℚ` (they are known to be integers); a congruence `u == v (mod m)` is
stated as `u - v = m * z` for some integer `z`.
-/

namespace OMA.S_oeis_a362722

/-- The Apery numbers A005258: `apery k = Sum_{j=0..k} C(k,j)^2 C(k+j,j)`. -/
def apery (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), k.choose j ^ 2 * (k + j).choose j

/-- The series `L(x) = Sum_{k>=1} A005258(k) x^k / k` over `ℚ`. -/
noncomputable def L : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k = 0 then 0 else (apery k : ℚ) / k

/-- The series `L(-x)`. -/
noncomputable def Lneg : PowerSeries ℚ :=
  PowerSeries.mk fun k => (-1 : ℚ) ^ k * PowerSeries.coeff k L

/-- `E(x) = exp(L(x))`. -/
noncomputable def E : PowerSeries ℚ := PowerSeries.subst L (PowerSeries.exp ℚ)

/-- `E(-x) = exp(L(-x))`. -/
noncomputable def Eneg : PowerSeries ℚ := PowerSeries.subst Lneg (PowerSeries.exp ℚ)

/-- A362722(n): the coefficient of `x^n` in `(E(x)/E(-x))^n`. -/
noncomputable def a (n : ℕ) : ℚ :=
  PowerSeries.coeff n ((E * Eneg⁻¹) ^ n)

theorem main :
    (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ r : ℕ, 1 ≤ r →
      ∃ z : ℤ, a (p ^ r) - a (p ^ (r - 1)) = (p : ℚ) ^ (2 * r + 1) * z) ∧
    (∀ p : ℕ, p.Prime → 3 ≤ p → ∀ n : ℕ, 2 ≤ n →
      ∃ z : ℤ, a (n * p) - a n = (p : ℚ) ^ 2 * z) ∧
    (∀ p : ℕ, p.Prime → 3 ≤ p → ∀ n : ℕ, 1 ≤ n → ∀ r : ℕ, 2 ≤ r →
      ∃ z : ℤ, a (n * p ^ r) - a (n * p ^ (r - 1)) = (p : ℚ) ^ (2 * r) * z) := by
  sorry

end OMA.S_oeis_a362722
