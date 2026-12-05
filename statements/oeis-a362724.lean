import Mathlib

/-!
# OEIS A362724: a(n) = [x^n] E(x)^n, E(x) = exp(Sum_{k>=1} A005258(k) x^k/k)

Source: https://oeis.org/A362724
Credit: Sudharsan Rajendiran

A362724(n) (offset 0) is the coefficient of `x^n` in `E(x)^n`, where
`E(x) = exp(Sum_{k>=1} A005258(k) x^k/k)` and `A005258(k) = Sum_{j=0..k} C(k,j)^2 C(k+j,j)` are the Apéry
numbers. Peter Bala conjectured (May 2023) the supercongruence `a(n p^r) ≡ a(n p^(r-1)) (mod p^(2r))` for all
primes `p ≥ 3` and positive integers `n` and `r`. (The other, family-wide conjecture in the entry,
about the iterated sequences `a(i, n)`, is not stated here.)

Conventions: `E` is a formal power series over `ℚ`. A series `exp(Σ_{k≥1} c(k) x^k/k)` is
characterized as the unique power series with constant coefficient `1` satisfying
`x G' = G * Σ_{k≥1} c(k) x^k` (logarithmic derivative), so we state the claim for any `E` with
these properties. The values are integers (as the entry notes), so the
congruence is stated in `ℚ` as: the difference is `p^(2r)` times an integer.
-/

namespace OMA.S_oeis_a362724

/-- A005258(k) = Sum_{j=0..k} C(k,j)^2 C(k+j,j) (Apéry numbers). -/
def A005258 (k : ℕ) : ℚ := ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℚ) ^ 2 * ((k + j).choose j : ℚ))

/-- The diagonal coefficients `[x^n] G^n` of a power series `G`. -/
noncomputable def diag (G : PowerSeries ℚ) (n : ℕ) : ℚ := PowerSeries.coeff n (G ^ n)

open PowerSeries in
theorem main : ∀ E : PowerSeries ℚ, constantCoeff E = 1 →
    X * derivative ℚ E = E * (PowerSeries.mk fun k => if k = 0 then 0 else A005258 k) →
    ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ n : ℕ, 0 < n → ∀ r : ℕ, 0 < r →
      ∃ m : ℤ, diag E (n * p ^ r) - diag E (n * p ^ (r - 1)) = (p : ℚ) ^ (2 * r) * m := by
  sorry

end OMA.S_oeis_a362724
