import Mathlib

/-!
# OEIS A381161: a(n) = (10n)!/((n!)^3 (2n)! (5n)!) and Bala's series E(x), F(x)

Source: https://oeis.org/A381161
Credit: Sudharsan Rajendiran

A381161(n) = `(10n)!/((n!)^3 (2n)! (5n)!)` (offset 0). Peter Bala observed (Sep 17 2025) that
`a(n) = [x^n] F(x)^(15120 n)` (here `15120 = 10*9*8*7*6/2`), where
`F(x) = 1 + x + 100353x^2 + 23859381486x^3 + ...` appears to have integer coefficients, and that
`E(x) = exp(Sum_{n≥1} (a(n)/15120) x^n/n) = 1 + x + 115473x^2 + ...` appears to have integer
coefficients. Conjecture 1: for an integer `m`, `u(n) = [x^n] F(x)^(m n)` satisfies
`u(n p^r) ≡ u(n p^(r-1)) (mod p^(3r))` for all primes `p ≥ 5` and positive integers `n` and `r`.
Conjecture 2: the same for `v(n) = [x^n] E(x)^(m n)`. We state all four claims (integrality of `E`,
integrality of `F`, and both supercongruences) as one conjunction.

Conventions: `E` and `F` are formal power series over `ℚ` given by characterizing hypotheses.
`E` is the unique series with constant coefficient `1` and `x E' = E * Sum_{n≥1} (a(n)/15120) x^n`
(logarithmic derivative of the exponential). `F` is the unique series with constant coefficient
`1` and `[x^n] F^(15120 n) = a(n)` for all `n` (for `n ≥ 1` this coefficient is `15120 n f_n` plus
a polynomial in `f_1, ..., f_(n-1)`, so `F` is determined). For a negative integer `m`, the power
`G^(m j)` means `(G⁻¹)^(|m| j)` (the series have constant coefficient `1`, hence are invertible).
Integer coefficients are stated as `∃ z : ℤ, coeff n = z`; a congruence as: the difference is
`p^(3r)` times an integer.
-/

namespace OMA.S_oeis_a381161

/-- A381161(n) = (10n)!/((n!)^3 (2n)! (5n)!), as a rational number. -/
def a (n : ℕ) : ℚ :=
  ((10 * n).factorial : ℚ) / ((n.factorial : ℚ) ^ 3 * (2 * n).factorial * (5 * n).factorial)

/-- The integer power `G^(m j)` of a power series, using `G⁻¹` for negative `m`. -/
noncomputable def zpw (G : PowerSeries ℚ) (m : ℤ) (j : ℕ) : PowerSeries ℚ :=
  if 0 ≤ m then G ^ (m.toNat * j) else G⁻¹ ^ (m.natAbs * j)

open PowerSeries in
theorem main : ∀ E F : PowerSeries ℚ, constantCoeff E = 1 →
    X * derivative ℚ E = E * (PowerSeries.mk fun n => if n = 0 then 0 else a n / 15120) →
    constantCoeff F = 1 → (∀ n : ℕ, coeff n (F ^ (15120 * n)) = a n) →
    (∀ n : ℕ, ∃ z : ℤ, coeff n E = z) ∧
    (∀ n : ℕ, ∃ z : ℤ, coeff n F = z) ∧
    (∀ m : ℤ, ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n : ℕ, 0 < n → ∀ r : ℕ, 0 < r →
      (∃ z : ℤ, coeff (n * p ^ r) (zpw F m (n * p ^ r)) -
        coeff (n * p ^ (r - 1)) (zpw F m (n * p ^ (r - 1))) = (p : ℚ) ^ (3 * r) * z) ∧
      (∃ z : ℤ, coeff (n * p ^ r) (zpw E m (n * p ^ r)) -
        coeff (n * p ^ (r - 1)) (zpw E m (n * p ^ (r - 1))) = (p : ℚ) ^ (3 * r) * z)) := by
  sorry

end OMA.S_oeis_a381161
