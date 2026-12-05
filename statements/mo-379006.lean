import Mathlib

/-!
# A 3 x 3 matrix with no decomposition P A P^T = L D U

Source: https://mathoverflow.net/questions/379006
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question asks for an `O(n^3)` algorithm deciding whether a real square matrix `A` admits
`P A Pᵀ = L D U` with `P` a permutation matrix, `L` unit lower triangular, `U` unit upper
triangular and `D` block diagonal with `1 × 1` and `2 × 2` blocks. As motivation it states that the
non-singular matrix `[[0,1,0],[0,0,1],[1,0,0]]` admits no such decomposition.
Formalized: this explicit example. For `3 × 3` matrices the block shapes of `D` are `1+1+1`, `1+2`
and `2+1`; they are encoded as `D 0 2 = D 2 0 = 0` together with
(`D 0 1 = D 1 0 = 0` or `D 1 2 = D 2 1 = 0`), which covers all three shapes.
NOT formalized: the algorithmic question, and the claim that almost all matrices decompose.
-/

namespace OMA.S_mo_379006

/-- The non-singular matrix from the question. -/
def A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]

theorem main :
    A.det ≠ 0 ∧
    ¬ ∃ (σ : Equiv.Perm (Fin 3)) (L D U : Matrix (Fin 3) (Fin 3) ℝ),
      (∀ i, L i i = 1) ∧ (∀ i j, i < j → L i j = 0) ∧
      (∀ i, U i i = 1) ∧ (∀ i j, j < i → U i j = 0) ∧
      (D 0 2 = 0 ∧ D 2 0 = 0 ∧ ((D 0 1 = 0 ∧ D 1 0 = 0) ∨ (D 1 2 = 0 ∧ D 2 1 = 0))) ∧
      (σ.permMatrix ℝ) * A * (σ.permMatrix ℝ).transpose = L * D * U := by
  sorry

end OMA.S_mo_379006
