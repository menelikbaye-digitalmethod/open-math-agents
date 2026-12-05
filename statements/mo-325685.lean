import Mathlib

/-!
Source: https://mathoverflow.net/questions/325685

Invertibility of both real coefficient matrices in A(x²) + Bx + c = 0
does not guarantee a real solution. When A is invertible and A⁻¹B is
diagonal, the real solvability criterion is the nonnegativity of each
of the resulting scalar discriminants.
-/

namespace OMA.S_mo_325685

noncomputable def quadraticResidual {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (c x : Fin n → ℝ) : Fin n → ℝ :=
  A.mulVec (fun i => x i ^ 2) + B.mulVec x + c

theorem main :
    (∀ n : ℕ, 0 < n →
      ∃ (A B : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ),
        IsUnit A ∧ IsUnit B ∧ ¬ ∃ x, quadraticResidual A B c x = 0) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b d : Fin n → ℝ),
      IsUnit A →
        ((∃ x, quadraticResidual A (A * Matrix.diagonal b) (A.mulVec d) x = 0) ↔
          ∀ i, 0 ≤ b i ^ 2 - 4 * d i)) := by sorry

end OMA.S_mo_325685
