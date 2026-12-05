import Mathlib.Data.Matrix.Block

/-!
# Fast computation of matrix product A X Aᵀ with fixed A?

Source: https://mathoverflow.net/questions/302718 (2018).
Credit: @yhay81

The question asks whether `A X Aᵀ`, for a fixed `n × n` matrix `A` and varying `X`, can be
computed faster than by two matrix products. A comment on the question remarks that an
`O(n^α)` algorithm for `X ↦ A X Aᵀ` also gives `O(n^α)` algorithms for `X ↦ A X` and
`X ↦ X Aᵀ`, because of the block identity
`[[0, I], [A, 0]] · [[0, X], [X, 0]] · [[0, Aᵀ], [I, 0]] = [[0, X Aᵀ], [A X, 0]]`,
where the third factor is the transpose of the first.

Stated here: that identity over any commutative ring, with `B = [[0, I], [A, 0]]` written as
`Matrix.fromBlocks 0 1 A 0`: `B · [[0, X], [X, 0]] · Bᵀ = [[0, X Aᵀ], [A X, 0]]`. So one
evaluation of the map `Y ↦ B Y Bᵀ` for the `2n × 2n` matrix `B` gives both `A X` and `X Aᵀ`.

Not stated here: the complexity statements, and the question itself (whether `A X Aᵀ` can be
computed faster than two products).
-/

namespace OMA.S_mo_302718

/-- `B [[0, X], [X, 0]] Bᵀ = [[0, X Aᵀ], [A X, 0]]` for `B = [[0, I], [A, 0]]`. -/
theorem main :
    ∀ (R : Type) [CommRing R] (n : ℕ) (A X : Matrix (Fin n) (Fin n) R),
      Matrix.fromBlocks 0 1 A 0 * Matrix.fromBlocks 0 X X 0 *
          (Matrix.fromBlocks 0 1 A 0).transpose =
        Matrix.fromBlocks 0 (X * A.transpose) (A * X) 0 := by
  sorry

end OMA.S_mo_302718
