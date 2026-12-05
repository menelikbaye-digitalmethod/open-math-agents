import Mathlib

/-!
# Positive matrices whose Lyapunov expression is not positive

The question asks about positivity of A² + AB + BA for positive definite
matrices A,B. Here are two real symmetric positive definite 2×2 matrices
for which that expression has a negative quadratic form at (1,10).
Positive definiteness is stated directly through the quadratic forms.

Source: https://mathoverflow.net/questions/243756
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_243756

noncomputable def A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1 / 100]
noncomputable def B : Matrix (Fin 2) (Fin 2) ℝ := !![1, -(9 / 10); -(9 / 10), 1]

theorem main : A.transpose = A ∧ B.transpose = B ∧
    (∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) →
      0 < dotProduct ![x, y] (A.mulVec ![x, y]) ∧
      0 < dotProduct ![x, y] (B.mulVec ![x, y])) ∧
    dotProduct ![1, 10] ((A * A + A * B + B * A).mulVec ![1, 10]) < 0 := by sorry

end OMA.S_mo_243756