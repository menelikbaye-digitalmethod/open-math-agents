import Mathlib

/-!
# OEIS A333093: n-th Taylor polynomial of c(x)^n at x = 1, supercongruences

Source: https://oeis.org/A333093
Credit: Sudharsan Rajendiran

A333093(n) is the n-th order Taylor polynomial (centered at 0) of `c(x)^n` evaluated at `x = 1`,
where `c(x) = (1 - sqrt(1 - 4x))/(2x)` is the o.g.f. of the Catalan numbers (offset 0; data 1, 2,
8, 41, 232, 1377, ...). The entry (Peter Bala) conjectures the supercongruences
`a(n p^k) ≡ a(n p^(k-1)) (mod p^(3k))` for every prime `p ≥ 5` and all positive integers `n`, `k`.
(The more general conjecture for `c(x)^(m n)` concerns other sequences and is not stated here.)

Conventions: `c` is the power series with coefficients `catalan j` over `ℤ`, and
`a n = Σ_{j ≤ n} [x^j] c^n`. The congruence is stated as divisibility in `ℤ`.
-/

namespace OMA.S_oeis_a333093

/-- The o.g.f. of the Catalan numbers. -/
noncomputable def c : PowerSeries ℤ := PowerSeries.mk fun j => (catalan j : ℤ)

/-- A333093(n): the sum of the coefficients of `x^0, ..., x^n` in `c(x)^n`. -/
noncomputable def a (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j (c ^ n)

theorem main : ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    (p : ℤ) ^ (3 * k) ∣ a (n * p ^ k) - a (n * p ^ (k - 1)) := by
  sorry

end OMA.S_oeis_a333093
