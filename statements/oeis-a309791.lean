import Mathlib.Data.Finset.Defs

/-!
# OEIS A309791 — termination of chains using finitely many maps

Source: https://oeis.org/A309791
Underlying tables: https://oeis.org/A307048 and https://oeis.org/A322469
Credit: @gjervis-max

Map indices start at zero. Map `i` uses column `i + 3` of the one-based table
A322469. The two preceding columns have only odd entries and hence never
contribute to A307048. The row for input `x` is `6 * x - 2`, with first entry
`24 * x - 9`. Column `c` is reached after `c / 2` divisions by 3 and
`(c - 1) / 2` doublings. Clearing the denominator gives the equality below.
Because 2 and 3 are coprime, an integral entry in that equality implies that
all the required divisions are exact. The raw entry `6 * y - 2` represents
output `y` in A307048.

Finite length refers to each chain individually. Repeating a cycle would
produce an infinite chain, so repeated values are allowed in the quantifier.
-/

namespace OMA.S_oeis_a309791

/-- The `i`th partial map in A309791 takes the positive integer `x` to `y`. -/
def MapsTo (i x y : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧
    (6 * y - 2) * 3 ^ ((i + 3) / 2) = 2 ^ ((i + 2) / 2) * (24 * x - 9)

/-- Every chain that uses only a fixed finite set of the maps must terminate. -/
theorem main : ∀ maps : Finset ℕ, ¬ ∃ chain : ℕ → ℕ,
    ∀ k : ℕ, ∃ i ∈ maps, MapsTo i (chain k) (chain (k + 1)) := by
  sorry

end OMA.S_oeis_a309791
