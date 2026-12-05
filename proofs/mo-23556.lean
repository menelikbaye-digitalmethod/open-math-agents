import OMAStatements.S_mo_23556
import Mathlib

namespace OMA.P_mo_23556

open OMA.S_mo_23556

private def X : Fin 2 → Fin 2 → ℝ
  | 0 => ![10, 1]
  | 1 => ![10, -1]

private def y : Fin 2 → ℝ := ![10, 0]

private noncomputable def b : Fin 2 → ℝ := ![50 / 101, 0]

private noncomputable def c : Fin 2 → ℝ := ![0, 50 / 101]

private lemma X_linIndep : LinearIndependent ℝ X := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 : (∑ j : Fin 2, g j • X j) 0 = 0 := by rw [hg]; rfl
  have h1 : (∑ j : Fin 2, g j • X j) 1 = 0 := by rw [hg]; rfl
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, X,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  fin_cases i
  · change g 0 = 0; linarith
  · change g 1 = 0; linarith

private lemma rpow_quarter_half : ((1 / 4 : ℝ)) ^ ((1 / 2 : ℝ)) = 1 / 2 := by
  have h1 : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

private lemma erase_zero_fin2 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
private lemma erase_one_fin2 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide

private lemma coeff_b (i : Fin 2) : coefficient X y 75 (1 / 2) b i = b i := by
  fin_cases i
  · change coefficient X y 75 (1 / 2) b 0 = b 0
    unfold coefficient
    rw [erase_zero_fin2]
    simp only [Finset.sum_singleton, Fin.sum_univ_two, X, y, b,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs : (10 - 0 * 10) * 10 + (0 - 0 * -1) * 1 = (100 : ℝ) := by norm_num
    have hnorm : (10 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 101 := by norm_num
    rw [hs, hnorm]
    have habs : |(100 : ℝ)| = 100 := by norm_num
    rw [habs]
    have hmax : max ((100 : ℝ) - 75) 0 = 25 := by norm_num
    rw [hmax]
    have hdiv : (25 : ℝ) / 100 = 1 / 4 := by norm_num
    rw [hdiv, rpow_quarter_half]
    norm_num
  · change coefficient X y 75 (1 / 2) b 1 = b 1
    unfold coefficient
    rw [erase_one_fin2]
    simp only [Finset.sum_singleton, Fin.sum_univ_two, X, y, b,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs : (10 - 50 / 101 * 10) * 10 + (0 - 50 / 101 * 1) * -1 = (5150 / 101 : ℝ) := by
      norm_num
    rw [hs]
    have hmax : max (|(5150 / 101 : ℝ)| - 75) 0 = 0 := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 5150 / 101)]
      exact max_eq_right (by norm_num)
    rw [hmax, zero_div, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero]

private lemma coeff_c (i : Fin 2) : coefficient X y 75 (1 / 2) c i = c i := by
  fin_cases i
  · change coefficient X y 75 (1 / 2) c 0 = c 0
    unfold coefficient
    rw [erase_zero_fin2]
    simp only [Finset.sum_singleton, Fin.sum_univ_two, X, y, c,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs : (10 - 50 / 101 * 10) * 10 + (0 - 50 / 101 * -1) * 1 = (5150 / 101 : ℝ) := by
      norm_num
    rw [hs]
    have hmax : max (|(5150 / 101 : ℝ)| - 75) 0 = 0 := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 5150 / 101)]
      exact max_eq_right (by norm_num)
    rw [hmax, zero_div, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero]
  · change coefficient X y 75 (1 / 2) c 1 = c 1
    unfold coefficient
    rw [erase_one_fin2]
    simp only [Finset.sum_singleton, Fin.sum_univ_two, X, y, c,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs : (10 - 0 * 10) * 10 + (0 - 0 * 1) * -1 = (100 : ℝ) := by norm_num
    have hnorm : (10 : ℝ) ^ 2 + (-1 : ℝ) ^ 2 = 101 := by norm_num
    rw [hs, hnorm]
    have habs : |(100 : ℝ)| = 100 := by norm_num
    rw [habs]
    have hmax : max ((100 : ℝ) - 75) 0 = 25 := by norm_num
    rw [hmax]
    have hdiv : (25 : ℝ) / 100 = 1 / 4 := by norm_num
    rw [hdiv, rpow_quarter_half]
    norm_num

end OMA.P_mo_23556

/-- Complete disproof of MathOverflow 23556: for non-convex thresholding (`γ = 1/2`),
correlated linearly independent columns admit two distinct coordinate-wise fixed points. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_23556.main) := by
  intro h
  have hspec := (h 2 1 OMA.P_mo_23556.X OMA.P_mo_23556.y 75 (1 / 2)
    OMA.P_mo_23556.X_linIndep (by norm_num) (by norm_num)).2
  have hbc : OMA.P_mo_23556.b = OMA.P_mo_23556.c :=
    hspec OMA.P_mo_23556.b OMA.P_mo_23556.c OMA.P_mo_23556.coeff_b OMA.P_mo_23556.coeff_c
  have h0 : OMA.P_mo_23556.b 0 = OMA.P_mo_23556.c 0 := congrFun hbc 0
  simp [OMA.P_mo_23556.b, OMA.P_mo_23556.c] at h0
