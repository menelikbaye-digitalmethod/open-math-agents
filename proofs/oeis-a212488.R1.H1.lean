import OMAReductions.R_oeis_a212488_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a212488_R1.H1 := by
  intro n hn hgt
  interval_cases n
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨101, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨583, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3083, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15607, ?_, ?_, ?_⟩ <;> norm_num
