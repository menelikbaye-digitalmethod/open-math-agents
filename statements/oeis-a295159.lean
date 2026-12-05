import Mathlib

/-!
# OEIS A295159: no number has exactly 448 representations as a sum of five squares

Source: https://oeis.org/A295159
Credit: Sudharsan Rajendiran

A295159(n) is the smallest number with exactly `n` representations as a sum of five nonnegative
squares, i.e. the least `m` with A000174(m) = n, where A000174(m) is the number of partitions of `m`
into 5 squares (order of summands irrelevant, `0` allowed). Robert Israel conjectured (Nov 15 2017)
that `a(448)` does not exist, i.e. no number has exactly 448 such representations.

Conventions: a representation of `m` is a nondecreasing tuple `v : Fin 5 → ℕ` (`v 0 ≤ v 1 ≤ ... ≤ v 4`)
with `∑ i, (v i)^2 = m`; all entries are then at most `m`, so we count within `{0, ..., m}^5`. This
matches the OEIS data (e.g. `0 = 0+0+0+0+0` is the unique representation of `0`, so `a(1) = 0`).
-/

namespace OMA.S_oeis_a295159

/-- A000174(m): the number of ways to write `m` as a sum of five nonnegative squares, up to order. -/
def reps (m : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin 5 => Finset.range (m + 1)).filter
    (fun v => (∀ i : Fin 4, v i.castSucc ≤ v i.succ) ∧ ∑ i, v i ^ 2 = m)).card

theorem main : ∀ m : ℕ, reps m ≠ 448 := by
  sorry

end OMA.S_oeis_a295159
