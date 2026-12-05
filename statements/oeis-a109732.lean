import Mathlib

/-!
# A109732: reachability under the inverse Collatz maps

Source: https://oeis.org/A109732

The OEIS entry asks whether every odd number occurs in A109732.  The entry
records the following equivalent question: starting from any natural number,
may one use the maps `n ↦ n / 2` (only when `n` is even) and `n ↦ 3 * n - 1`,
in any order, to reach `1`?

The sequence has offset 1, and the substitution from the original odd number
`m` is `n = (m + 1) / 2`, so the natural-number conjecture starts at `n ≥ 1`.
-/

namespace OMA.S_oeis_a109732

/-- One application of either permitted inverse Collatz map. -/
def Step (n m : ℕ) : Prop :=
  (Even n ∧ m = n / 2) ∨ m = 3 * n - 1

/-- A positive integer reaches `1` after finitely many permitted inverse maps. -/
def ReachesOne (n : ℕ) : Prop :=
  Relation.ReflTransGen Step n 1

/-- Every positive integer reaches `1` using the two permitted inverse maps. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ReachesOne n := by
  sorry

end OMA.S_oeis_a109732
