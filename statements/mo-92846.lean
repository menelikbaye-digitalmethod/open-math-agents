import Mathlib

/-!
# Normal form of real skew-symmetric matrices under special orthogonal conjugation

Source: https://mathoverflow.net/questions/92846

The question recalls the well-known fact that every real antisymmetric `n × n` matrix `A` can be
brought by `A ↦ O A Oᵀ`, with `O` in `SO(n)`, to block-diagonal form made of `2 × 2`
antisymmetric blocks, and then asks for the analogue for pseudo-orthogonal groups. We state the
recalled classical theorem: for every real `A` with `Aᵀ = -A` there are `O` in the special
orthogonal group and reals `a 0, a 1, …` such that `O * A * Oᵀ` is the block-diagonal matrix
whose `k`-th diagonal block, on the indices `2k, 2k+1`, is `[[0, a k], [-a k, 0]]`, with a final
`1 × 1` zero block when `n` is odd.
-/

namespace OMA.S_mo_92846

/-- The `n × n` block-diagonal matrix with `2 × 2` blocks `[[0, a k], [-a k, 0]]` on the index
pairs `2k, 2k+1` (and a single zero diagonal entry at the end when `n` is odd): the entry at
`(2k, 2k+1)` is `a k`, the entry at `(2k+1, 2k)` is `-a k`, and every other entry is `0`. -/
def skewBlockDiagonal (n : ℕ) (a : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if (i : ℕ) + 1 = (j : ℕ) ∧ Even (i : ℕ) then a ((i : ℕ) / 2)
    else if (j : ℕ) + 1 = (i : ℕ) ∧ Even (j : ℕ) then -a ((j : ℕ) / 2)
    else 0

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.transpose = -A →
    ∃ O ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∃ a : ℕ → ℝ,
      O * A * O.transpose = skewBlockDiagonal n a := by
  sorry

end OMA.S_mo_92846
