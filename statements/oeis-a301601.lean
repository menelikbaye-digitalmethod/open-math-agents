import Mathlib

/-!
# OEIS A301601: `k^6` as a sum of `11` positive sixth powers

Source: https://oeis.org/A301601
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The sequence lists the numbers `k` such that `k^6` can be written as a sum of `11` positive
sixth powers (offset 1: `18, 19, 30, 31, 32, 33, 34, 36, 37, …`; e.g.
`18^6 = 2^6 + 5^6 + 5^6 + 5^6 + 7^6 + 7^6 + 9^6 + 9^6 + 10^6 + 14^6 + 17^6`). The entry states the
conjecture (J. E. Schoenfield, 2018): `35` is the largest integer not in the sequence.

Conventions:
* The `11` summands are sixth powers of positive integers, not necessarily distinct.
* `35` is the largest integer not in the sequence: `35` is not a term, and every `k > 35` is.
-/

namespace OMA.S_oeis_a301601

/-- `k^6` is a sum of `11` sixth powers of positive integers. -/
def IsTerm (k : ℕ) : Prop :=
  ∃ x : Fin 11 → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i ^ 6 = k ^ 6

/-- The conjecture stated in the entry: `35` is the largest integer not in the sequence. -/
theorem main : ¬ IsTerm 35 ∧ ∀ k : ℕ, 35 < k → IsTerm k := by
  sorry

end OMA.S_oeis_a301601
