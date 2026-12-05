import OMAStatements.S_arxiv_2610_40235
import Mathlib

open OMA.S_arxiv_2610_40235 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_40235.main := by
  intro p _ _
  have hx : monomial p 1 0 * monomial p (-1) 0 = 1 := by
    simp [monomial, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def, Prod.mk_zero_zero]
  have hy : monomial p 0 1 * monomial p 0 (-1) = 1 := by
    simp [monomial, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def, Prod.mk_zero_zero]
  simp only [chiral, chiralAdjugate]
  generalize monomial p 1 0 = x at hx ⊢
  generalize monomial p (-1) 0 = X at hx ⊢
  generalize monomial p 0 1 = y at hy ⊢
  generalize monomial p 0 (-1) = Y at hy ⊢
  constructor <;> refine Matrix.ext fun i j => ?_ <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, nsmul_eq_mul] <;>
    first | ring1 | linear_combination (Y*y + Y + y + (1 : Laurent p)) * hx + (X + x + 2) * hy
