import Mathlib

/-!
# The calculation of permanent of a matrix

Source: https://mathoverflow.net/questions/405409
Credit: @yhay81

The question asks for a method to decide whether the permanent of a large square
`(1, -1, 0)`-matrix `A` (every entry is `1`, `-1` or `0`) is zero or nonzero, without computing
it. Two comments give such tests:

1. the permanent and the determinant are congruent modulo `2`, so if the determinant of `A` is
   odd, the permanent of `A` is nonzero;
2. if the permanent of the `0-1` matrix of absolute values `|a_ij|` is zero, then the permanent
   of `A` is zero as well.

Both tests are stated here for integer `(1, -1, 0)`-matrices of any size `n`, with Mathlib's
`Matrix.permanent` (the sum over permutations `σ` of `∏ i, A (σ i) i`, which equals the
source's `∑ σ, ∏ i, a_{i, σ(i)}` by reindexing `σ ↦ σ⁻¹`).

Not stated here: a complete decision method, which the source does not give (computing the
permanent of a `0-1` matrix is #P-complete).
-/

namespace OMA.S_mo_405409

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
      (∀ i j, A i j = 1 ∨ A i j = -1 ∨ A i j = 0) →
        (Odd A.det → A.permanent ≠ 0) ∧
        ((Matrix.of fun i j => |A i j|).permanent = 0 → A.permanent = 0) := by
  sorry

end OMA.S_mo_405409
