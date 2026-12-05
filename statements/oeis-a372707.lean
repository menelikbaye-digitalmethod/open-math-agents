import Mathlib

/-!
# A372707: iterating x -> 2^x mod x down to 0

Source: https://oeis.org/A372707
Credit: @jarrettbranch

A372707 is the smallest natural number requiring `n` applications of the map
`x -> 2^x mod x = A015910(x)` to reach `0`. The entry records: *A015910 is conjectured to contain
every natural number except for 1, which would imply that this sequence has infinitely many
terms.*

Conventions:
* A015910 is `x ↦ 2^x mod x` for `x ≥ 1`. `main` states the conjecture quoted: every natural number
  `m ≠ 1` is `2^x mod x` for some `x ≥ 1`. (The value `1` never occurs.)
-/

namespace OMA.S_oeis_a372707

/-- The conjecture recorded in OEIS A372707: every natural number other than `1` is a value of
`x ↦ 2^x mod x` (A015910). -/
theorem main : ∀ m : ℕ, m ≠ 1 → ∃ x : ℕ, 1 ≤ x ∧ 2 ^ x % x = m := by
  sorry

end OMA.S_oeis_a372707
