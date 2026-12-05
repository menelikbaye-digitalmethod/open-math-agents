import Mathlib

/-!
# OEIS A362728: a(n) = [x^n] E(x)^n, E(x) = exp(Sum_{k>=1} A108628(k-1) x^k/k)

Source: https://oeis.org/A362728
Credit: Sudharsan Rajendiran

A362728(n) (offset 0) is the coefficient of `x^n` in `E(x)^n`, where
`E(x) = exp(Sum_{k>=1} A108628(k-1) x^k/k)` and
`A108628(m) = Sum_{j=0..m} binomial(m,j) binomial(m+1,j) binomial(m+j+1,j)`. The entry (Peter Bala)
conjectures the supercongruence `a(n p^r) ≡ a(n p^(r-1)) (mod p^(3r))` for all primes `p ≥ 7` and
positive integers `n` and `r`; we state this conjecture (the case `i = 1` of the family
conjecture in the entry).

Conventions: `E` is a formal power series over `ℚ`. The series `exp(Σ_{k≥1} c(k) x^k/k)` is
characterized as the unique power series with constant coefficient `1` satisfying
`x E' = E * Σ_{k≥1} c(k) x^k` (logarithmic derivative), so we state the claim for any `E` with these
properties, where `c(k) = A108628(k-1)`. The congruence is stated in `ℚ` as: the difference is
`p^(3r)` times an integer.
-/

namespace OMA.S_oeis_a362728

/-- A108628(m) = Sum_{j=0..m} binomial(m,j) binomial(m+1,j) binomial(m+j+1,j). -/
def A108628 (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (m + 1), m.choose j * (m + 1).choose j * (m + j + 1).choose j

/-- The diagonal coefficients `[x^n] G^n` of a power series `G`. -/
noncomputable def diag (G : PowerSeries ℚ) (n : ℕ) : ℚ := PowerSeries.coeff n (G ^ n)

open PowerSeries in
theorem main : ∀ E : PowerSeries ℚ, constantCoeff E = 1 →
    X * derivative ℚ E = E * (PowerSeries.mk fun k => if k = 0 then 0 else (A108628 (k - 1) : ℚ)) →
    ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ n : ℕ, 0 < n → ∀ r : ℕ, 0 < r →
      ∃ m : ℤ, diag E (n * p ^ r) - diag E (n * p ^ (r - 1)) = (p : ℚ) ^ (3 * r) * m := by
  sorry

end OMA.S_oeis_a362728
