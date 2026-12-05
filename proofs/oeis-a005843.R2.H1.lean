import OMAReductions.R_oeis_a005843_R2
import Mathlib

theorem OMA.solution : OMA.R_oeis_a005843_R2.H1 := by
  intro n h3 h51
  interval_cases n
  · exact ⟨3, by simp, 3, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by simp, 5, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by simp, 7, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by simp, 7, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by simp, 11, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by simp, 13, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by simp, 13, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by simp, 17, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by simp, 19, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by simp, 19, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by simp, 23, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by simp, 23, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by simp, 23, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by simp, 29, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by simp, 31, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by simp, 31, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by simp, 31, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by simp, 37, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by simp, 37, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by simp, 41, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by simp, 43, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by simp, 43, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by simp, 47, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by simp, 47, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by simp, 47, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by simp, 53, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by simp, 53, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by simp, 53, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by simp, 59, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by simp, 61, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by simp, 61, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by simp, 61, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by simp, 67, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by simp, 67, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by simp, 71, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by simp, 73, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by simp, 73, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by simp, 73, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by simp, 79, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by simp, 79, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by simp, 83, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by simp, 83, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by simp, 83, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by simp, 89, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by simp, 89, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by simp, 89, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, by simp, 79, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by simp, 97, by simp, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by simp, 97, by simp, by norm_num, by norm_num, by norm_num⟩
