import OMAStatements.S_mo_283193
import Mathlib

/-! The `(i, j)` entry of the standard polynomial `S₄` is a sum over the eight paths `i → k → l → m → j` in
`Fin 2`, and for a fixed path the alternating sum over `σ` is the determinant of the `4 × 4` matrix whose
column `t` lists the entries of `x 0, …, x 3` at the `t`-th edge of the path. Expanding the eight determinants
along the first row leaves a polynomial identity. -/

set_option maxHeartbeats 4000000 in
open Equiv.Perm in
theorem OMA.solution : type_of% @OMA.S_mo_283193.main := by
  intro R _ x
  have h : ∀ i k l m j, ∑ σ : Equiv.Perm (Fin 4),
      (sign σ : ℤ) • (x (σ 0) i k * x (σ 1) k l * x (σ 2) l m * x (σ 3) m j) =
      (Matrix.of fun a t => x a (![i, k, l, m] t) (![k, l, m, j] t)).det := by
    intros
    simp [Matrix.det_apply', Fin.prod_univ_four]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, add_mul,
    smul_add, Finset.sum_add_distrib, h]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] <;> ring
