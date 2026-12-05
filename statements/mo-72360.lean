import Mathlib
/-! # Pseudoinverse of a column submatrix
https://mathoverflow.net/questions/72360

Label the column being deleted by the right summand, leaving the other column labels unchanged. Iterating this single-column update deletes any complement of a desired subset.
-/
namespace OMA.S_mo_72360
open Matrix
variable {m n : Type} [Fintype m] [Fintype n]
def Penrose (A : Matrix m n ℝ) (D : Matrix n m ℝ) : Prop := A*D*A=A ∧ D*A*D=D ∧ (A*D).transpose=A*D ∧ (D*A).transpose=D*A

theorem main : ∀ (B : Matrix m n ℝ) (a : Matrix m (Fin 1) ℝ) (C : Matrix n m ℝ) (r : Matrix (Fin 1) m ℝ), Penrose (fromCols B a) (fromRows C r) →
 let t := (r*a) 0 0
 Penrose B (if t = 1 then C - ((r*r.transpose) 0 0)⁻¹ • ((C*r.transpose)*r) else C + (1-t)⁻¹ • ((C*a)*r)) := by sorry
end OMA.S_mo_72360
