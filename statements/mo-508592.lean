import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# A centralizer coset and distinct eigenvalues

Jacques asks whether, for two invertible complex matrices that cannot be
triangularized in a common basis, the left coset of the first matrix's
centralizer through the second contains a diagonalizable matrix with all
eigenvalues distinct. Both changes of basis below are genuine invertible
matrices. Injectivity of the diagonal entries expresses distinct eigenvalues.

Source: https://mathoverflow.net/questions/508592/product-of-a-matrix-with-the-centralizer-of-another-one
-/

namespace OMA.S_mo_508592

def SimultaneouslyTriangularizable {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ P : (Matrix (Fin n) (Fin n) ℂ)ˣ,
    (P.val * A * (P⁻¹).val).IsUpperTriangular ∧
    (P.val * B * (P⁻¹).val).IsUpperTriangular

def DistinctDiagonalizable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (d : Fin n → ℂ),
    Function.Injective d ∧
      P.val * M * (P⁻¹).val = Matrix.diagonal d

theorem main :
    ∀ n : ℕ, 0 < n → ∀ A B : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      ¬ SimultaneouslyTriangularizable A.val B.val →
      ∃ C : (Matrix (Fin n) (Fin n) ℂ)ˣ,
        Commute C.val A.val ∧
        DistinctDiagonalizable (C.val * B.val) := by
  sorry

end OMA.S_mo_508592
