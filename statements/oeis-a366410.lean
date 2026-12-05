import Mathlib

/-!
# OEIS A366410: linearly independent solutions to the neighbor sum problem on a (3n-1)^3 board

Source: https://oeis.org/A366410
Credit: Sudharsan Rajendiran

A366410(n) (offset 1) is the number of linearly independent solutions to the neighbor sum problem
on a cubical `(3n-1) X (3n-1) X (3n-1)` chessboard: a filling of the cells has the neighbor-sum
property if the number in each cell is the sum of the entries in its neighboring cells, where two
distinct cells are neighbors if they touch (share a face, an edge or a vertex). By Theorem 29 of
Dutta et al., `a(n)` is nonzero when `n` is divisible by 2 or 5; the entry states the conjecture
that, conversely, if `a(n)` is nonzero then `n` is divisible by 2 or 5.

Conventions: cells are `Fin m × Fin m × Fin m` with `m = 3n - 1`; two distinct cells are neighbors
when each coordinate differs by at most 1. `N` is the 0/1 neighbor matrix over `ℚ`, and `a n` is the
dimension of the solution space `{v | N v = v}`, i.e. `Module.finrank ℚ` of the kernel of `N - 1`
(integer solutions span the same space, as `N` has integer entries). This reproduces the data
`0, 3, 0, 15, 6` for `n = 1, ..., 5`.
-/

namespace OMA.S_oeis_a366410

/-- Two coordinates differ by at most 1. -/
def Close {m : ℕ} (i j : Fin m) : Prop := (i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1

open Classical in
/-- The neighbor matrix of the `m X m X m` board (neighbors share a face, an edge or a vertex). -/
noncomputable def N (m : ℕ) : Matrix (Fin m × Fin m × Fin m) (Fin m × Fin m × Fin m) ℚ :=
  fun p q => if p ≠ q ∧ Close p.1 q.1 ∧ Close p.2.1 q.2.1 ∧ Close p.2.2 q.2.2 then 1 else 0

/-- A366410(n): the dimension of the space of neighbor-sum fillings of the `(3n-1)^3` board. -/
noncomputable def a (n : ℕ) : ℕ :=
  Module.finrank ℚ (LinearMap.ker (Matrix.toLin' (N (3 * n - 1) - 1)))

theorem main : ∀ n : ℕ, 1 ≤ n → a n ≠ 0 → 2 ∣ n ∨ 5 ∣ n := by
  sorry

end OMA.S_oeis_a366410
