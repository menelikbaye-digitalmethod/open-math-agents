import Mathlib

/-!
# OEIS A306384: double and delete runs of identical digits until reaching 0, 1 or 5

Source: https://oeis.org/A306384
Credit: Sudharsan Rajendiran

Start with `n` and repeatedly double it and apply the operation A321801 (delete all runs of two or
more consecutive identical decimal digits; leading zeros are dropped and the empty string gives
`0`). A306384(n) is the number of steps needed to reach one of `0`, `1` or `5` (or `-1` if none is
ever reached). The entry conjectures that every number eventually reaches one of `0`, `1`, `5`; we
state this conjecture.

Conventions: digits are handled as the little-endian list `Nat.digits 10 m` (deleting maximal runs
of length at least `2` does not depend on the reading direction) and reassembled with
`Nat.ofDigits 10`, which drops leading zeros and sends the empty list to `0`. `delRuns` scans the
list keeping the current run as a pair (digit, length) and keeps a digit exactly when its maximal
run has length `1`.
-/

namespace OMA.S_oeis_a306384

/-- Deletes all maximal runs of length at least `2`; the state is the current run
(digit, length), if any. -/
def delRuns : Option (ℕ × ℕ) → List ℕ → List ℕ
  | none, [] => []
  | some (d, c), [] => if c = 1 then [d] else []
  | none, x :: l => delRuns (some (x, 1)) l
  | some (d, c), x :: l =>
      if x = d then delRuns (some (d, c + 1)) l
      else (if c = 1 then [d] else []) ++ delRuns (some (x, 1)) l

/-- A321801(m): delete all runs of consecutive identical decimal digits of `m`. -/
def A321801 (m : ℕ) : ℕ := Nat.ofDigits 10 (delRuns none (Nat.digits 10 m))

/-- One step: double, then apply A321801. -/
def f (m : ℕ) : ℕ := A321801 (2 * m)

theorem main : ∀ n : ℕ, ∃ k : ℕ, f^[k] n = 0 ∨ f^[k] n = 1 ∨ f^[k] n = 5 := by
  sorry

end OMA.S_oeis_a306384
