import Mathlib

/-!
# OEIS A332018: the `5x+1` map with factors `2` and `3` removed

Source: https://oeis.org/A332018
Credit: @stoyanov-x

For `n` divisible by `2` or `3`, the sequence applies the `2,3`-coprime part map
directly. Otherwise it first sends `n` to `5n+1`, then applies the same map. The
entry conjectures that every positive starting value eventually reaches `1` or
enters one of finitely many periodic cycles.

For a deterministic orbit these alternatives are exactly eventual periodicity.
Reaching `1` is included because the map fixes `1`, so `main` states that some
positive period repeats after a finite initial segment.
-/

namespace OMA.S_oeis_a332018

/-- Remove all factors `2` and `3` from `n`. -/
def removeTwoThree (n : ℕ) : ℕ :=
  n / (2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n)

/-- The `5x+1` map after the successive dividing steps have been removed. -/
def a (n : ℕ) : ℕ :=
  if n % 2 = 0 ∨ n % 3 = 0 then
    removeTwoThree n
  else
    removeTwoThree (5 * n + 1)

theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ k m : ℕ, 0 < m ∧ a^[k + m] n = a^[k] n := by
  sorry

end OMA.S_oeis_a332018
