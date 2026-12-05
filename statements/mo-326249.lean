import Mathlib

/-!
# Counting non-negative integer 4x4 matrices with two balance conditions

For `N : ℕ` let `X_N` be the set of `4 × 4` matrices `(c_ij)` with entries in `ℤ≥0` such that the
first two rows have equal sums, the first two columns have equal sums, and the total of all
entries is `N`. Let `f(N) = |X_N|`. The question asks for a formula for `f(N)` (expected to be a
polynomial in `N`). The question's displayed condition `∑_j c_1j = ∑_i c_2j` is read as its prose
description says: the sum of the first row equals the sum of the second row.

This statement formalizes only the finite computation of `f(N)` for `N = 0, 1, 2, 3`
(the values are 1, 4, 20, 76); the general formula is not formalized. A matrix is
encoded as the 16-tuple of its entries in row-major order (entry `(i, j)` is index `4 i + j`),
and the tuples of total sum `N` are enumerated by `Finset.Nat.antidiagonalTuple`.

Source: https://mathoverflow.net/questions/326249

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_326249

/-- Entry `(i, j)` of the matrix whose row-major entries are `t`. -/
def entry (t : Fin 16 → ℕ) (i j : Fin 4) : ℕ := t ⟨4 * i.1 + j.1, by omega⟩

/-- `f N`: the number of `4 × 4` matrices over `ℕ` with total sum `N`, equal sums of the first two
rows and equal sums of the first two columns. -/
def f (N : ℕ) : ℕ :=
  ((Finset.Nat.antidiagonalTuple 16 N).filter (fun t =>
    (∑ j : Fin 4, entry t 0 j = ∑ j : Fin 4, entry t 1 j) ∧
    (∑ i : Fin 4, entry t i 0 = ∑ i : Fin 4, entry t i 1))).card

theorem main : (List.range 4).map f = [1, 4, 20, 76] := by sorry

end OMA.S_mo_326249
