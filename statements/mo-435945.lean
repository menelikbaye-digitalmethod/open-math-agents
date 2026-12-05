import Mathlib

/-!
# Bounds on the Bures-Wasserstein distance

Source: https://mathoverflow.net/questions/435945

Formalisation notes.
* A and H are complex n-by-n positive semidefinite matrices (`Matrix.PosSemidef`:
  Hermitian with nonnegative quadratic form).
* Matrix square roots are the positive semidefinite square roots `CFC.sqrt` of the
  continuous functional calculus (with the Loewner order from `MatrixOrder`).
* The squared Bures-Wasserstein distance d^2(A, H) is
  tr A + tr H - 2 tr (A^(1/2) H A^(1/2))^(1/2). This trace is real for positive
  semidefinite A and H, and we take its real part to view it as a real number.
* The squared Frobenius norm of A - H is the sum of the squared moduli of its entries.
* lambda_max(A) is the largest eigenvalue of the Hermitian matrix A, written as the
  supremum of `Matrix.IsHermitian.eigenvalues`.
* The right-hand side of (2) is only meaningful when min(lambda_max(A), lambda_max(H)) > 0,
  that is, when A and H are both nonzero; we assume this.
* The question asks whether (2) holds for some constant C(n) depending only on n. We
  state this as: for every n there is a real C such that (2) holds for all such A, H.
-/

namespace OMA.S_mo_435945

open scoped ComplexOrder MatrixOrder

theorem main : ∀ n : ℕ, ∃ C : ℝ, ∀ (A H : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosSemidef) (hH : H.PosSemidef), A ≠ 0 → H ≠ 0 →
    (A.trace + H.trace - 2 * (CFC.sqrt (CFC.sqrt A * H * CFC.sqrt A)).trace).re ≤
      C * (∑ i, ∑ j, ‖(A - H) i j‖ ^ 2) /
        min (⨆ i, hA.isHermitian.eigenvalues i) (⨆ i, hH.isHermitian.eigenvalues i) := by
  sorry

end OMA.S_mo_435945
