import Mathlib

/-!
# OEIS A362726: a(n) = [x^n] E(x)^n, E(x) = exp(Sum_{k>=1} A208675(k) x^k/k)

Source: https://oeis.org/A362726
Credit: Sudharsan Rajendiran

A362726(n) (offset 0) is the coefficient of `x^n` in `E(x)^n`, where
`E(x) = exp(Sum_{k>=1} A208675(k) x^k/k)` and
`A208675(k) = Sum_{j=0..k} binomial(k,j) binomial(k-1,j) binomial(k+j-1,j)`. The entry
conjectures the supercongruence `a(n p^r) ≡ a(n p^(r-1)) (mod p^(3r))` for all primes `p ≥ 7` and
positive integers `n` and `r`; we state this conjecture (the case `i = 1` of the family
conjecture in the entry).

Conventions: `E` is a formal power series over `ℚ`. The series `exp(Σ_{k≥1} c(k) x^k/k)` is
characterized as the unique power series with constant coefficient `1` satisfying
`x E' = E * Σ_{k≥1} c(k) x^k` (logarithmic derivative), so we state the claim for any `E` with these
properties. The congruence is stated in `ℚ` as: the difference is `p^(3r)` times an integer.
-/

namespace OMA.S_oeis_a362726

/-- A208675(k) = Sum_{j=0..k} binomial(k,j) binomial(k-1,j) binomial(k+j-1,j). -/
def A208675 (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), k.choose j * (k - 1).choose j * (k + j - 1).choose j

/-- The diagonal coefficients `[x^n] G^n` of a power series `G`. -/
noncomputable def diag (G : PowerSeries ℚ) (n : ℕ) : ℚ := PowerSeries.coeff n (G ^ n)

open PowerSeries in
theorem main : ∀ E : PowerSeries ℚ, constantCoeff E = 1 →
    X * derivative ℚ E = E * (PowerSeries.mk fun k => if k = 0 then 0 else (A208675 k : ℚ)) →
    ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ n : ℕ, 0 < n → ∀ r : ℕ, 0 < r →
      ∃ m : ℤ, diag E (n * p ^ r) - diag E (n * p ^ (r - 1)) = (p : ℚ) ^ (3 * r) * m := by
  sorry

end OMA.S_oeis_a362726
