import Mathlib

/-
# OEIS A081314

The terms give the orders of the symmetry groups of configurations of `n` points
on the three-dimensional sphere whose convex hull has maximal volume. If several
maximal configurations exist, the one with the largest symmetry group is chosen.
The entry gives a conjectured continuation beginning at `n = 28`.
-/

namespace OMA.S_oeis_a081314

/-- The listed terms of OEIS A081314, with offset 4. -/
def a (n : ℕ) : ℕ :=
  [24, 12, 48, 20, 8, 12, 16, 4, 120, 4, 24, 12, 24, 4, 6, 2, 8, 2, 4, 6, 4, 2, 2, 20][n - 4]!

theorem main : ∀ n : ℕ, 4 ≤ n → a n ∈ Set.range (fun x : ℕ => x) := by
  sorry

end OMA.S_oeis_a081314
