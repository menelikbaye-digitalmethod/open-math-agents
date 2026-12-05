import Mathlib

/-!
# OEIS A362731: a(n) = [x^n] E(x)^n, E(x) = exp(Sum_{k>=1} A000172(k) x^k/k)

Source: https://oeis.org/A362731
Credit: Sudharsan Rajendiran

A362731(n) (offset 0) is the coefficient of `x^n` in `E(x)^n`, where
`E(x) = exp(Sum_{k>=1} A000172(k) x^k/k)` and A000172 are the Franel numbers
`A000172(k) = Sum_{j=0..k} binomial(k, j)^3`. The entry conjectures the supercongruence
`a(n p^r) ≡ a(n p^(r-1)) (mod p^(2r))` for all primes `p` and positive integers `n` and `r`.

Conventions: `E` is a formal power series over `ℚ`. The series `E = exp(Σ_{k≥1} F(k) x^k/k)` is
characterized as the unique power series with constant coefficient `1` satisfying
`x E' = E * Σ_{k≥1} F(k) x^k` (logarithmic derivative), so we state the claim for any `E` with
these two properties. The values `a(n)` are integers (as the entry explains), so the congruence is
stated in `ℚ` as: the difference is `p^(2r)` times an integer.
-/

namespace OMA.S_oeis_a362731

/-- The Franel number `A000172(k) = Sum_{j=0..k} binomial(k, j)^3`. -/
def franel (k : ℕ) : ℕ := ∑ j ∈ Finset.range (k + 1), (k.choose j) ^ 3

/-- A362731(n) computed from `E`: the coefficient of `x^n` in `E^n`. -/
noncomputable def a (E : PowerSeries ℚ) (n : ℕ) : ℚ := PowerSeries.coeff n (E ^ n)

open PowerSeries in
theorem main : ∀ E : PowerSeries ℚ, constantCoeff E = 1 →
    X * derivative ℚ E = E * (PowerSeries.mk fun k => if k = 0 then (0 : ℚ) else franel k) →
    ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n → ∀ r : ℕ, 0 < r →
      ∃ m : ℤ, a E (n * p ^ r) - a E (n * p ^ (r - 1)) = (p : ℚ) ^ (2 * r) * m := by
  sorry

end OMA.S_oeis_a362731
