import Mathlib

/-!
# Positive Fermat near misses (OEIS A173515)

Source: https://oeis.org/A173515
Formalization: AI-generated with Devin (model SWE-2.1 XHigh), submitted by @Ciphore.

The sequence concerns positive integer solutions of `x^3 + y^3 = z^3 - n`, equivalently
`x^3 + y^3 + n = z^3`. We call such an `n` a positive cubic near-miss deficit.
The identity `6^3 + 8^3 + 1^3 = 9^3`, scaled by an arbitrary positive integer, shows that positive
near-miss deficits occur arbitrarily far out: every positive cube is such a deficit.

Formalized: unboundedness of the set of positive deficits represented by positive integer
solutions. NOT formalized: the ordering of all known solutions by increasing `n`, the sequence's
offsets, or the author's claim that no general formula or recurrence is known.
-/

namespace OMA.S_oeis_a173515

/-- `n` is a positive cubic near-miss deficit when positive cubes `x^3` and `y^3` are exactly `n`
below the positive cube `z^3`. -/
def NearMiss (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 3 + y ^ 3 + n = z ^ 3

/-- Positive cubic near-miss deficits occur arbitrarily far out. -/
theorem main : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ NearMiss n := by
  sorry

end OMA.S_oeis_a173515
