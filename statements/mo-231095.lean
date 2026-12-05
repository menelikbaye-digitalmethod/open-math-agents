import Mathlib

/-!
For every real c, the determinant-scaling map M↦|det M|^c M from the
question respects matrix multiplication and carries nonsingular matrices to
nonsingular matrices. This verifies the endomorphism part of the proposed
family; invertibility as a map for c≠−1/n is not asserted here.

Source: https://mathoverflow.net/questions/231095
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_231095

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (c : ℝ),
    Matrix.det A ≠ 0 → Matrix.det B ≠ 0 →
    |Matrix.det (A*B)| ^ c • (A*B) = (|Matrix.det A| ^ c • A) * (|Matrix.det B| ^ c • B) ∧
    Matrix.det (|Matrix.det A| ^ c • A) ≠ 0 := by sorry

end OMA.S_mo_231095