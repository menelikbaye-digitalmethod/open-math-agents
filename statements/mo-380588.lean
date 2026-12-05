import Mathlib

/-!
# Determinant of a complex Gram matrix

For a square complex matrix, the determinant in the Wishart question equals
its determinant times its complex conjugate. This algebraic identity does not
compute the requested probability distribution.

Source: https://mathoverflow.net/questions/380588
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_380588

open Matrix

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    (A * A.conjTranspose).det = A.det * star A.det := by sorry

end OMA.S_mo_380588