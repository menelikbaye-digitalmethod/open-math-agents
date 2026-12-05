import Mathlib

/-!
# OEIS A362733: a(n) = [x^n] F(x)^n, F(x) = exp(Sum_{k>=1} A362732(k) x^k/k)

Source: https://oeis.org/A362733
Credit: Sudharsan Rajendiran

A362733(n) (offset 0) is the coefficient of `x^n` in `F(x)^n`, where
`F(x) = exp(Sum_{k>=1} A362732(k) x^k/k)`; here A362732(k) is the coefficient of `x^k` in `E(x)^k`
with `E(x) = exp(Sum_{k>=1} A006480(k) x^k/k)` and `A006480(k) = (3k)!/(k!)^3`. The entry
conjectures the supercongruence `a(n p^r) ≡ a(n p^(r-1)) (mod p^(3r))` for all primes `p ≥ 3` and
positive integers `n` and `r`.

Conventions: `E` and `F` are formal power series over `ℚ`. A series `exp(Σ_{k≥1} c(k) x^k/k)` is
characterized as the unique power series with constant coefficient `1` satisfying
`x G' = G * Σ_{k≥1} c(k) x^k` (logarithmic derivative), so we state the claim for any `E` and `F`
with these properties. The values are integers (Gauss congruences, as the entry notes), so the
congruence is stated in `ℚ` as: the difference is `p^(3r)` times an integer.
-/

namespace OMA.S_oeis_a362733

/-- A006480(k) = (3k)!/(k!)^3. -/
def A006480 (k : ℕ) : ℚ := ((3 * k).factorial : ℚ) / ((k.factorial : ℚ) ^ 3)

/-- The diagonal coefficients `[x^n] G^n` of a power series `G`. -/
noncomputable def diag (G : PowerSeries ℚ) (n : ℕ) : ℚ := PowerSeries.coeff n (G ^ n)

open PowerSeries in
theorem main : ∀ E F : PowerSeries ℚ, constantCoeff E = 1 →
    X * derivative ℚ E = E * (PowerSeries.mk fun k => if k = 0 then 0 else A006480 k) →
    constantCoeff F = 1 →
    X * derivative ℚ F = F * (PowerSeries.mk fun k => if k = 0 then 0 else diag E k) →
    ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ n : ℕ, 0 < n → ∀ r : ℕ, 0 < r →
      ∃ m : ℤ, diag F (n * p ^ r) - diag F (n * p ^ (r - 1)) = (p : ℚ) ^ (3 * r) * m := by
  sorry

end OMA.S_oeis_a362733
