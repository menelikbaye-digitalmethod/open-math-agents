import Mathlib

/-!
# OEIS A184423: a(n) = (2n)! (3n)! / n!^5

Source: https://oeis.org/A184423
Credit: Sudharsan Rajendiran

A184423(n) = `(2n)! (3n)! / n!^5 = C(3n,n) C(2n,n)^2`; it satisfies the supercongruences
`a(n p^r) ≡ a(n p^(r-1)) (mod p^(3r))` for primes `p ≥ 5`. Peter Bala (Jun 28 2023) inductively
defines a family `a(i, n)`: `a(1, n) = a(n)` and, for `i ≥ 2`,
`a(i, n) = [x^n] (exp(Sum_{k ≥ 1} a(i-1, k) x^k / k))^n`, and conjectures that for every `i ≥ 2`
the sequence `a(i, ·)` also satisfies `u(n p^r) ≡ u(n p^(r-1)) (mod p^(3r))` for all primes `p ≥ 5`
and positive integers `n`, `r`. We state this conjecture.

Conventions: everything is computed over `ℚ`; `A i n = a(i+1, n)`. The exponential of a power series
`L` with zero constant term is `PowerSeries.subst L (PowerSeries.exp ℚ)`. A congruence of rationals
modulo `p^e` means equality or `p`-adic valuation of the difference at least `e` (for integers this
is the usual congruence).
-/

namespace OMA.S_oeis_a184423

/-- A184423(n) = `(2n)! (3n)! / n!^5`, in `ℚ`. -/
def a (n : ℕ) : ℚ :=
  ((2 * n).factorial * (3 * n).factorial : ℚ) / (n.factorial : ℚ) ^ 5

/-- `A i n = a(i+1, n)`: `A 0 = a`, and `A (i+1) n = [x^n] (exp(Sum_{k≥1} A i k x^k / k))^n`. -/
noncomputable def A : ℕ → ℕ → ℚ
  | 0, n => a n
  | i + 1, n =>
    PowerSeries.coeff n
      ((PowerSeries.subst (PowerSeries.mk fun k => if k = 0 then 0 else A i k / k)
        (PowerSeries.exp ℚ)) ^ n)

/-- Congruence of rationals modulo `p^e`. -/
def RatCong (p e : ℕ) (x y : ℚ) : Prop := x = y ∨ (e : ℤ) ≤ padicValRat p (x - y)

theorem main :
    ∀ i : ℕ, 1 ≤ i → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
      RatCong p (3 * r) (A i (n * p ^ r)) (A i (n * p ^ (r - 1))) := by
  sorry

end OMA.S_oeis_a184423
