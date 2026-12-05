import OMAStatements.S_mo_311744
import Mathlib

open Matrix OMA.S_mo_311744
open scoped Matrix

private noncomputable def A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 1; 0, 1, 1; -(1/16), -(1/8), 0]
private def P : Matrix (Fin 3) (Fin 3) ℝ := !![-2, -4, -4; 1, -4, -4; 0, 3, 1]
private noncomputable def e : Fin 3 → ℝ := ![1, 1/4, 3/4]

private theorem diagA : PositiveDiagonalizable A := by
  refine ⟨P, e, ?_, ?_, ?_⟩
  · norm_num [P, Matrix.det_fin_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · intro i; fin_cases i <;> norm_num [e]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, P, e, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal]

private theorem blockA : BlockForm 2 A := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; fin_cases i <;> norm_num [A] at *
  · intro i hi; fin_cases i <;> norm_num [A] at *
  · intro i j hi hj hij; fin_cases i <;> fin_cases j <;> norm_num [A] at *

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_311744.main) := by
  intro h
  obtain ⟨δ, d, hδ, hd, hd0, hpsd⟩ := h 3 2 (by norm_num) (by norm_num) A diagA blockA
  have h0 : d 0 = δ := hd 0 (by decide)
  have h1 : d 1 = δ := hd 1 (by decide)
  let c0 := d 2 - δ / 16
  let c1 := d 2 - δ / 8
  have t0 := hpsd.dotProduct_mulVec_nonneg ![-c0, 0, 2*δ]
  have t1 := hpsd.dotProduct_mulVec_nonneg ![0, -c1, 2*δ]
  norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, A, Matrix.mul_apply,
    Matrix.diagonal, Matrix.vecHead, Matrix.vecTail, h0, h1, c0, c1] at t0 t1
  simp only [Fin.isValue, Fin.reduceEq, if_false, if_true, add_zero, zero_add, neg_zero] at t0 t1
  have z0 : d 2 - δ / 16 = 0 := by
    by_contra hn
    have hp := mul_pos hδ (sq_pos_of_ne_zero hn)
    nlinarith
  have z1 : d 2 - δ / 8 = 0 := by
    by_contra hn
    have hp := mul_pos hδ (sq_pos_of_ne_zero hn)
    nlinarith
  linarith