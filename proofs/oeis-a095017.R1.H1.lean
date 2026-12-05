import OMAReductions.R_oeis_a095017_R1
import Mathlib.Tactic.NormNum.Prime

theorem OMA.solution : OMA.R_oeis_a095017_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨269, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1031, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2081, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4127, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8219, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16451, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32801, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨65537, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨262151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨524351, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1048889, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2097257, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4194581, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8388617, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16777289, by norm_num, by norm_num, by norm_num, by norm_num⟩
