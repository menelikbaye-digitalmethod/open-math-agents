import Mathlib

/-!
# An "almost" true correlation inequality for diagonals of matrix powers

Source: https://mathoverflow.net/questions/473105

For an `N × N` Hermitian matrix `A` and `p + q` even, consider
`(1/N) ∑ᵢ (Aᵖ)ᵢᵢ (A^q)ᵢᵢ ≥ ((1/N) ∑ᵢ (Aᵖ)ᵢᵢ) ((1/N) ∑ᵢ (A^q)ᵢᵢ)`.
The asker found numerically, for `p = 1` and `q = 3`, that it mostly holds but not always.

This records that the inequality is indeed false in general for `p = 1`, `q = 3`, already for
real symmetric `3 × 3` matrices: `A = [[-2, 0, -2], [0, -2, -2], [-2, -2, -1]]` gives
`3 ∑ᵢ Aᵢᵢ (A³)ᵢᵢ = 435 < 445 = tr A · tr A³`.
-/

namespace OMA.S_mo_473105

theorem main :
    ¬ ∀ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ), A.transpose = A →
      (1 / (N : ℝ)) * (∑ i, (A ^ 1) i i * (A ^ 3) i i) ≥
        ((1 / (N : ℝ)) * ∑ i, (A ^ 1) i i) * ((1 / (N : ℝ)) * ∑ i, (A ^ 3) i i) := by
  sorry

end OMA.S_mo_473105
