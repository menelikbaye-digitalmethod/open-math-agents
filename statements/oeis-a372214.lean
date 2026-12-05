import Mathlib

/-!
# OEIS A372214: n-th Taylor polynomial of G(x)^n at x = 1, supercongruences

Source: https://oeis.org/A372214
Credit: Sudharsan Rajendiran

A372214(n) is the n-th order Taylor polynomial (centered at 0) of `G(x)^n` evaluated at `x = 1`,
where `G(x) = (1 - 2x - sqrt(1 - 8x + 4x^2))/(2x)`; `x G(x)` is the o.g.f. of A047891 (data 1, 4, 40, 487, 6376, ...) (offset 0). The entry (Peter Bala)
conjectures the supercongruences `a(n p^k) ≡ a(n p^(k-1)) (mod p^(3k))` for all primes `p ≥ 5`
and positive integers `n`, `k`. (The more general conjecture for `G(x)^(m n)` concerns other
sequences and is not stated here.)

Conventions: `x G` is the root of `y^2 - (1 - 2x) y + x = 0` with `y(0) = 0`, so `G` is the unique
power series over `ℤ` with `G = 1 + 2x G + x G^2` (each coefficient of `G` is determined by the
lower ones). The theorem quantifies over any such `G`. `A G n = Σ_{j ≤ n} [x^j] G^n`; the
congruence is stated as divisibility in `ℤ`.
-/

namespace OMA.S_oeis_a372214

/-- The sum of the coefficients of `x^0, ..., x^n` in `G^n`. -/
noncomputable def A (G : PowerSeries ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j (G ^ n)

open PowerSeries in
theorem main : ∀ G : PowerSeries ℤ, G = 1 + 2 * X * G + X * G ^ 2 →
    ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      (p : ℤ) ^ (3 * k) ∣ A G (n * p ^ k) - A G (n * p ^ (k - 1)) := by
  sorry

end OMA.S_oeis_a372214
