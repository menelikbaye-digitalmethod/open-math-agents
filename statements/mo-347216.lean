import Mathlib

/-!
The question asks about the inverse of a matrix with random entries. This file states the classical
formula the inverse comes from, Cramer's rule in adjugate form: A · adj(A) = det(A) · I, so
A⁻¹ = adj(A) / det(A) whenever det A ≠ 0.

Source: https://mathoverflow.net/questions/347216
-/

namespace OMA.S_mo_347216

/-- A times its adjugate is det(A) times the identity. -/
theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    A * A.adjugate = A.det • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  sorry

end OMA.S_mo_347216
