import Mathlib

/-!
# Recovering an invertible matrix from C(y) = A diag(Aᵀ y) A⁻¹

Source: https://mathoverflow.net/questions/76701 (CC BY-SA 4.0).

For an invertible real `m × m` matrix `A` (`IsUnit A.det`), define
`C(A, y) = A * Matrix.diagonal (Aᵀ *ᵥ y) * A⁻¹` for `y : Fin m → ℝ`.
The question asks how to identify `A` (and the full set of solutions `B` with `C B = C A`)
from the map `y ↦ C(A, y)`, and notes a connection to scaled eigenvectors of `C(A, y)`.
1. Exact characterization of the solution set: for invertible `A, B`, `C(A, y) = C(B, y)` for
   all `y` if and only if `B` is obtained from `A` by permuting its columns.
2. Explicit eigenvector reconstruction: for any `y` such that `C(A, y)` has `m` distinct
   nonzero eigenvalues `λ j` with nonzero eigenvectors `q j`, the normalized eigenvectors
   `(λ j / (q j ⬝ᵥ y)) • q j` recover the columns of `A` up to permutation.
-/

namespace OMA.S_mo_76701

open Matrix

/-- The matrix-valued map `C_A(y) = A * diag(Aᵀ *ᵥ y) * A⁻¹`. -/
noncomputable def evalC {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  A * Matrix.diagonal (Aᵀ *ᵥ y) * A⁻¹

/-- Exact uniqueness up to column permutation and explicit eigenvector column reconstruction
for `C_A(y) = A * diag(Aᵀ *ᵥ y) * A⁻¹`. -/
theorem main :
    (∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℝ),
      IsUnit A.det → IsUnit B.det →
      ((∀ y : Fin m → ℝ, evalC A y = evalC B y) ↔
        ∃ σ : Equiv.Perm (Fin m), ∀ i j : Fin m, B i j = A i (σ j))) ∧
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ), IsUnit A.det →
      ∀ (y : Fin m → ℝ) (lam : Fin m → ℝ) (q : Fin m → Fin m → ℝ),
        Function.Injective lam → (∀ j, lam j ≠ 0) →
        (∀ j, q j ≠ 0) → (∀ j, evalC A y *ᵥ q j = lam j • q j) →
        ∃ σ : Equiv.Perm (Fin m), ∀ j i : Fin m, (lam j / (q j ⬝ᵥ y)) * q j i = A i (σ j)) := by
  sorry

end OMA.S_mo_76701
