import Mathlib

/-!
# A088018: twin-prime pairs in `[n, 2n]`

Source: https://oeis.org/A088018

The sequence counts twin-prime pairs whose two members both lie in the
closed interval `[n, 2n]`.  The OEIS entry conjectures that this count
is positive for every `n > 6`, not merely for infinitely many `n`.
-/

namespace OMA.S_oeis_a088018

/-- There is a twin-prime pair with both members in `[n, 2n]`. -/
theorem main : ∀ n : ℕ, 6 < n →
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  sorry

end OMA.S_oeis_a088018
