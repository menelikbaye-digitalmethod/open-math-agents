import OMAReductions.R_oeis_a185455_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a185455_R1.H1 := by
  intro M hM
  refine ⟨160, ?_⟩
  have h : 1000000000000 < OMA.S_oeis_a185455.f^[160] 7 := by decide +kernel
  omega
