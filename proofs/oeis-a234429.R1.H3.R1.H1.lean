import OMAReductions.R_oeis_a234429_R1_H3_R1
import Mathlib

open OMA.S_oeis_a234429
/-! Each `m ≤ 115` with `m % 9 = 7` is settled by an explicit witness; primality is checked by
`norm_num`. The other residues are closed by `omega`. -/

theorem OMA.solution : OMA.R_oeis_a234429_R1_H3_R1.H1 := by
  intro m h0 h1 hN
  interval_cases m <;> try omega
  · exact ⟨13, by norm_num, by simp [digitSum]⟩
  · exact ⟨67, by norm_num, by simp [digitSum]⟩
  · exact ⟨167, by norm_num, by simp [digitSum]⟩
  · exact ⟨887, by norm_num, by simp [digitSum]⟩
  · exact ⟨5477, by norm_num, by simp [digitSum]⟩
  · exact ⟨8167, by norm_num, by simp [digitSum]⟩
  · exact ⟨70583, by norm_num, by simp [digitSum]⟩
  · exact ⟨160583, by norm_num, by simp [digitSum]⟩
  · exact ⟨298327, by norm_num, by simp [digitSum]⟩
  · exact ⟨2447437, by norm_num, by simp [digitSum]⟩
  · exact ⟨4468333, by norm_num, by simp [digitSum]⟩
  · exact ⟨26457133, by norm_num, by simp [digitSum]⟩
