import Mathlib

/-! Source: https://mathoverflow.net/questions/472989 -/

namespace OMA.S_mo_472989

open Matrix

/-- A symmetric invariant coordinate hyperplane supplies n orthonormal
eigenvectors of an (n+1)-dimensional matrix, even with a nonzero
off-diagonal column as in the question. -/
theorem main : ∀ (n : ℕ) (a : Matrix Unit Unit ℝ) (c : Matrix (Fin n) Unit ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ), B.IsHermitian →
    let A := fromBlocks a (0 : Matrix Unit (Fin n) ℝ) c B
    ∃ eigenvalue : Fin n → ℝ, ∃ v : Fin n → (Unit ⊕ Fin n → ℝ),
      (∀ i, A *ᵥ v i = eigenvalue i • v i) ∧
      (∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0) := by sorry

end OMA.S_mo_472989
