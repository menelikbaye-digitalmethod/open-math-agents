import Mathlib

/-!
# Matrices whose principal minors agree with those of their inverse

Question: for an invertible real n x n matrix A, characterize those A with
det A(alpha) = det A^{-1}(alpha) for every index set alpha, where A(alpha) is the principal
submatrix on the rows and columns in alpha. The question notes that involutory matrices
(A^{-1} = A) and orthogonal matrices (A^{-1} = A^T) are sufficient.

Source: https://mathoverflow.net/questions/130562
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Formalization notes: this formalizes only the sufficient conditions stated in the question (the
involutory case and the orthogonal case), not the open characterization. The principal submatrix
for alpha : Finset (Fin n) is `A.submatrix` along the inclusion of alpha into `Fin n`.
-/

namespace OMA.S_mo_130562

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsUnit A.det →
    (A⁻¹ = A ∨ A⁻¹ = A.transpose) →
    ∀ α : Finset (Fin n),
      (A.submatrix (fun i : α => (i : Fin n)) (fun i : α => (i : Fin n))).det =
        (A⁻¹.submatrix (fun i : α => (i : Fin n)) (fun i : α => (i : Fin n))).det := by sorry

end OMA.S_mo_130562
