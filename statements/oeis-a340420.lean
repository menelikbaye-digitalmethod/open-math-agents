import Mathlib

/-!
# OEIS A340420: every n reaches 1

Source: https://oeis.org/A340420
Credit: @max-otc

The map is m -> m/2 if m is even, m -> 3m+1 if m is an odd prime, and m -> m-1 otherwise.
a(n) is the number of steps for n to reach 1, and a(n) = -1 if 1 is never reached.
Conjecture: a(n) is never -1, i.e. for every n ≥ 1 some iterate of the map equals 1.
Offset 1, so n ranges over n ≥ 1. The step count a itself is not defined here; the
claim is stated as reachability of 1.
-/

namespace OMA.S_oeis_a340420

/-- One step of the map: halve if even, 3m+1 if odd prime, otherwise subtract 1. -/
def step (m : ℕ) : ℕ :=
  if m % 2 = 0 then m / 2
  else if Nat.Prime m then 3 * m + 1
  else m - 1

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, step^[k] n = 1 := by
  sorry

end OMA.S_oeis_a340420
