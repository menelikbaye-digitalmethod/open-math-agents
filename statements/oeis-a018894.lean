import Mathlib

/-!
# OEIS A018894: Numbers k such that sigma(k)/phi(k) sets a new record

Source: https://oeis.org/A018894
Credit: Sudharsan Rajendiran

A018894 lists the positive integers `k` such that `sigma(k)/phi(k) > sigma(j)/phi(j)` for every
`1 ≤ j < k` (so `1` is the first term). David A. Corneth (Sep 10 2020) observed that for all
terms `1 < t ≤ 10^40` there is a prime `p ∣ t` such that `t/p` is again a term, and conjectured
that this holds for all terms `t > 1`. That conjecture is stated here.

Conventions: the ratio is computed in `ℚ` as `(σ₁ k : ℚ) / (φ k : ℚ)`; a record is strict.
-/

namespace OMA.S_oeis_a018894

/-- The ratio `sigma(k)/phi(k)` as a rational number. -/
def ratio (k : ℕ) : ℚ := (ArithmeticFunction.sigma 1 k : ℚ) / (Nat.totient k : ℚ)

/-- `k` is a term of A018894: `k ≥ 1` and `sigma(k)/phi(k)` exceeds `sigma(j)/phi(j)` for all
`1 ≤ j < k`. -/
def IsRecord (k : ℕ) : Prop := 1 ≤ k ∧ ∀ j, 1 ≤ j → j < k → ratio j < ratio k

/-- Corneth's conjecture: every term `t > 1` has a prime divisor `p` with `t / p` a term. -/
theorem main : ∀ t : ℕ, IsRecord t → 1 < t → ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ IsRecord (t / p) := by
  sorry

end OMA.S_oeis_a018894
