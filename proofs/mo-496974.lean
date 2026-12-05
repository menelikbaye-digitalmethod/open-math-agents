import OMAStatements.S_mo_496974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_496974.main := by
  intro A hA h2
  have hdet : A.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp hA).2
  rw [Matrix.det_fin_two] at hdet
  have e00 := congrFun (congrFun h2 0) 0
  have e01 := congrFun (congrFun h2 0) 1
  have e10 := congrFun (congrFun h2 1) 0
  have e11 := congrFun (congrFun h2 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  have hs : A 0 0 * (A 0 0 + A 1 1) = 2 := by linear_combination e00 + hdet
  have hs' : A 0 0 + A 1 1 ≠ 0 := by
    intro h; rw [h] at hs; simp at hs
  have hb : A 0 1 = 0 := by
    have : A 0 1 * (A 0 0 + A 1 1) = 0 := by linear_combination e01
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hs'
  have hc : A 1 0 = 0 := by
    have : A 1 0 * (A 0 0 + A 1 1) = 0 := by linear_combination e10
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hs'
  have hd : A 1 1 = A 0 0 := by
    have h1 : A 0 0 * A 1 1 = 1 := by rw [hb] at hdet; simpa using hdet
    have h2 : A 0 0 * A 0 0 = 1 := by rw [hb] at e00; simpa using e00
    have ha0 : A 0 0 ≠ 0 := by intro h; rw [h] at h2; simp at h2
    apply mul_left_cancel₀ ha0
    rw [h1, h2]
  have ha : (A 0 0 - 1) * (A 0 0 + 1) = 0 := by
    linear_combination e00 - A 0 1 * hc
  rcases mul_eq_zero.mp ha with h | h
  · left
    have h' : A 0 0 = 1 := by linear_combination h
    ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, hd, h']
  · right
    have h' : A 0 0 = -1 := by linear_combination h
    ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, hd, h']

