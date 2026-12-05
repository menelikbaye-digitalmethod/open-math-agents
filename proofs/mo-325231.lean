import OMAStatements.S_mo_325231
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_325231.main := by
  intro x y z
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

