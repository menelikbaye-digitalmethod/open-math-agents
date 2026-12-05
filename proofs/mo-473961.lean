import OMAStatements.S_mo_473961
import Mathlib

open OMA.S_mo_473961

private theorem balance {S : Type*} [Fintype S] (w : S → ℝ) (q a : S → S → ℝ)
    (h : ∀ x y, w x * q x y * a x y = w y * q y x * a y x) (y : S) :
    step w q a y = w y := by
  unfold step
  simp_rw [h _ y, mul_assoc]
  rw [← Finset.mul_sum]
  ring

private theorem factor (f b : ℝ) (hf : 0 < f) :
    f * min 1 (b / f) = min f b := by
  rw [mul_min_of_nonneg _ _ hf.le, mul_one]
  congr 1
  field_simp

private theorem clip (f b : ℝ) (hf : 0 ≤ f) (hb : 0 ≤ b) :
    f * accept f b = min f b := by
  rcases hf.eq_or_lt with h | h
  · simp [← h, min_eq_left hb]
  · rw [accept, if_neg h.ne', factor _ _ h]

theorem OMA.solution : type_of% @OMA.S_mo_473961.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S _ E q hq _ y
    have ratio (x z : S) :
        Real.exp (E x - E z) * q z x / q x z =
        (Real.exp (-E z) * q z x) / (Real.exp (-E x) * q x z) := by
      rw [show E x - E z = -E z - (-E x) by ring, Real.exp_sub]
      ring
    simp_rw [ratio]
    apply balance
    intro x z
    rw [factor _ _ (mul_pos (Real.exp_pos _) (hq x z)),
      factor _ _ (mul_pos (Real.exp_pos _) (hq z x)), min_comm]
  · intro D _ batch hb
    obtain ⟨j, _, hj⟩ := Finset.exists_of_ssubset hb
    refine ⟨fun _ => 1, fun i => if i = j then 1/2 else 1, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      split_ifs <;> norm_num
    · intro i hi
      simp [show i ≠ j by rintro rfl; exact hj hi]
    · norm_num
  · intro S D _ _ l hl q hq _ w y
    apply balance
    intro x z
    have hw (x : S) : 0 ≤ w x := Finset.prod_nonneg fun i _ => (hl i x).le
    rw [clip _ _ (mul_nonneg (hw x) (hq x z)) (mul_nonneg (hw z) (hq z x)),
      clip _ _ (mul_nonneg (hw z) (hq z x)) (mul_nonneg (hw x) (hq x z)), min_comm]
  · let r : Fin 3 → ℝ := ![2, 2, 1/4]
    refine ⟨fun i x => if x then r i else 1, ?_, ?_, ?_⟩
    · intro i x
      cases x <;> fin_cases i <;> norm_num [r, Matrix.cons_val_succ]
    · norm_num [Fin.prod_univ_succ, r, Matrix.cons_val_succ]
    · dsimp only
      norm_num [step, Fintype.sum_bool, Fin.prod_univ_succ, Fin.sum_univ_succ, r,
        Matrix.cons_val_succ]
  · intro S D _ _ l hl q _ _ hq w y
    apply balance
    intro x z
    rw [mul_right_comm (w x), mul_right_comm (w z), hq x z]
    congr 1
    dsimp [w]
    simp_rw [← Finset.prod_mul_distrib, factor _ _ (hl _ _), min_comm (l _ x) (l _ z)]
