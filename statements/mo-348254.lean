import Mathlib

/-!
# The determinant of a Hermitian matrix through its eigenvalues

The question asks a basic question about the spectral theorem for self-adjoint operators. Formalized here:
a finite-dimensional consequence of that theorem: the determinant of a Hermitian complex matrix is the
product of its (real) eigenvalues.

Source: https://mathoverflow.net/questions/348254
-/

namespace OMA.S_mo_348254

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian),
    A.det = ∏ i, (hA.eigenvalues i : ℂ) := by
  sorry

end OMA.S_mo_348254
