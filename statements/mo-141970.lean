import Mathlib

/-!
# Symmetric Z-matrices with unit column sums are M-matrices

Source: https://mathoverflow.net/questions/141970
Credit: @t1c1

The question optimizes over real symmetric n x n Z-matrices A with (1,...,1) A = (1,...,1) and
fixed trace. Its closing remark asserts that every such A is an M-matrix and so has a positive
inverse; `main` states that remark. Positive inverse is read in the M-matrix sense
(inverse-positive): A is invertible and every entry of its inverse is nonnegative. A Z-matrix
has all off-diagonal entries at most zero; the row vector of ones is `fun _ => 1` and the
product (1,...,1) A is `vecMul`.
-/

namespace OMA.S_mo_141970

open Matrix

/-- A real square matrix is a Z-matrix when every off-diagonal entry is at most zero. -/
def IsZMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, i ≠ j → A i j ≤ 0

/-- A nonsingular M-matrix in the inverse-positive form: a Z-matrix that is invertible and
whose inverse has every entry nonnegative. -/
def IsNonsingularMMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsZMatrix A ∧ IsUnit A ∧ ∀ i j, 0 ≤ A⁻¹ i j

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm → IsZMatrix A →
    (fun _ => (1 : ℝ)) ᵥ* A = (fun _ => 1) → IsNonsingularMMatrix A := by
  sorry

end OMA.S_mo_141970
