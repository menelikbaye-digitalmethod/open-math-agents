import Mathlib

/-!
# OEIS A380290: [x^n] G(x)^n for G(x) = Product_{k >= 1} 1/(1 - x^k)^(k^2)

Source: https://oeis.org/A380290
Credit: Sudharsan Rajendiran

A380290: `a(n) = [x^n] G(x)^n`, where `G(x) = Product_{k >= 1} 1/(1 - x^k)^(k^2)` is the g.f. of A023871
(offset 0). Peter Bala (Jan 2025) conjectures that `a(p) = 1 (mod p^3)` for all primes `p >= 7`,
and more generally that the supercongruence `a(n p^r) = a(n p^(r-1)) (mod p^(3r))` holds for all
primes `p >= 7` and positive integers `n` and `r`. We state both claims as a conjunction.

Conventions: we work in `PowerSeries ℚ`. Since every factor `1/(1 - x^k)^(k^2)` with `k > n` is
`1 + O(x^(n+1))`, the coefficient of `x^n` in `G(x)^n` equals that of `Gt(n)^n`, where `Gt(n)` is
the finite product over `1 <= k <= n`; we define `a` this way. The values are integers, and the
congruences are stated as `∃ z : ℤ, difference = p^e z` in `ℚ`.
-/

namespace OMA.S_oeis_a380290

open PowerSeries in
/-- The finite product `Prod_{k=1..n} 1/(1 - x^k)^(k^2)`, which agrees with `G` up to `x^n`. -/
noncomputable def Gt (n : ℕ) : PowerSeries ℚ :=
  ∏ k ∈ Finset.Icc 1 n, ((1 - X ^ k)⁻¹) ^ (k ^ 2)

/-- A380290(n) = `[x^n] G(x)^n`. -/
noncomputable def a (n : ℕ) : ℚ := PowerSeries.coeff n (Gt n ^ n)

theorem main :
    (∀ p : ℕ, p.Prime → 7 ≤ p → ∃ z : ℤ, a p - 1 = ((p : ℚ) ^ 3) * (z : ℚ)) ∧
    (∀ p n r : ℕ, p.Prime → 7 ≤ p → 1 ≤ n → 1 ≤ r →
      ∃ z : ℤ, a (n * p ^ r) - a (n * p ^ (r - 1)) = ((p : ℚ) ^ (3 * r)) * (z : ℚ)) := by
  sorry

end OMA.S_oeis_a380290
