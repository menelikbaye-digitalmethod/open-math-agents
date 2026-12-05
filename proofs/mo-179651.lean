import OMAStatements.S_mo_179651
import Mathlib

open OMA.S_mo_179651
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator BigOperators

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179651.main) := by
  intro h
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]
  have hM : 0 ≤ M := by
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 0]
    rw [show M = A.conjTranspose * A by ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, A, Matrix.mul_apply, Fin.sum_univ_two]]
    exact (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  have hv (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) : sqrtTrace ![a, 1 - a] = 2 * Real.sqrt (a * (1 - a) / 2) := by
    let r := Real.sqrt (a * (1 - a) / 2)
    have hr : r ^ 2 = a * (1 - a) / 2 := Real.sq_sqrt (div_nonneg (mul_nonneg ha (sub_nonneg.2 ha1)) (by norm_num))
    have hB : 0 ≤ r • M := Matrix.nonneg_iff_posSemidef.2 ((Matrix.nonneg_iff_posSemidef.1 hM).smul (by positivity))
    have he : r • M * (r • M) = covariance ![a, 1 - a] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [M, Matrix.mul_apply, Fin.sum_univ_two, covariance, Matrix.diagonal_apply, Matrix.vecMulVec_apply] <;> nlinarith
    rw [sqrtTrace, CFC.sqrt_unique he hB]
    change (r • M).trace = 2 * r
    simp [M, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring
  let x : Fin 2 → ℝ := ![1 / 4, 1 - 1 / 4]
  let y : Fin 2 → ℝ := ![3 / 4, 1 - 3 / 4]
  have hh := h 2 x y (1 / 2)
    ⟨fun i => by fin_cases i <;> norm_num [x], by norm_num [x, Fin.sum_univ_two]⟩
    ⟨fun i => by fin_cases i <;> norm_num [y], by norm_num [y, Fin.sum_univ_two]⟩
    (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y = ![1 / 2, 1 - 1 / 2] by funext i; fin_cases i <;> norm_num [x, y],
    hv (1 / 4) (by norm_num) (by norm_num), hv (3 / 4) (by norm_num) (by norm_num),
    hv (1 / 2) (by norm_num) (by norm_num), show (∑ i, (x i - y i) ^ 2) = 1 / 2 by norm_num [x, y, Fin.sum_univ_two]] at hh
  have : (3 / 10 : ℝ) < Real.sqrt (1 / 4 * (1 - 1 / 4) / 2) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have : (3 / 10 : ℝ) < Real.sqrt (3 / 4 * (1 - 3 / 4) / 2) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have : Real.sqrt (1 / 2 * (1 - 1 / 2) / 2) < 9 / 25 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith
