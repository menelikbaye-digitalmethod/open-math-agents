import Mathlib

/-!
# Irrationality of the values of the prime zeta function

Source: https://mathoverflow.net/questions/313122
Credit: @petepp2

Apéry proved that `ζ(3)` is irrational, and infinitely many odd zeta values are irrational. What is
known about the irrationality of the prime zeta function `P(s) = ∑_p p^{-s}` at integers
`s ≥ 2`? Nothing appears to be known even for `P(2)`.

We state the natural conjecture: `P(k)` is irrational for every integer `k ≥ 2`.
-/

namespace OMA.S_mo_313122

/-- The prime zeta function at a natural number `s`. -/
noncomputable def primeZeta (s : ℕ) : ℝ := ∑' p : Nat.Primes, (1 : ℝ) / (p : ℝ) ^ s

/-- MathOverflow 313122: `P(k)` is irrational for every integer `k ≥ 2`. -/
theorem main : ∀ k : ℕ, 2 ≤ k → Irrational (primeZeta k) := by
  sorry

end OMA.S_mo_313122
