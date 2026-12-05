import OMAStatements.S_mo_286042
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286042.main := by
  intro h
  obtain ⟨F, hF⟩ := h 2 (by norm_num) (1/2) ⟨by norm_num, by norm_num⟩
  have h1 := hF !![3/4, 1/4; 1/2, 1/2] ![2/3, 1/3]
    (by intro i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num)
    (by intro i; fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num)
    (by intro i j; exact ⟨1, by fin_cases i <;> fin_cases j <;> simp <;> norm_num⟩)
    (by intro i; fin_cases i <;> simp <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num)
    (by ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num)
  have h2 := hF !![2/3, 1/3; 2/3, 1/3] ![2/3, 1/3]
    (by intro i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num)
    (by intro i; fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num)
    (by intro i j; exact ⟨1, by fin_cases i <;> fin_cases j <;> simp <;> norm_num⟩)
    (by intro i; fin_cases i <;> simp <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num)
    (by ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num)
  simp only [] at h1 h2
  obtain ⟨-, hs1, hv1⟩ := h1
  obtain ⟨-, hs2, hv2⟩ := h2
  have e1 := congrFun hv1 0
  have e2 := congrFun hv2 0
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at e1 e2 hs1
  linarith
