import OMAReductions.R_oeis_a254576_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a254576_R1_H1_R1.H1 := by
  intro p hp _ h3 heq
  have h2 := hp.two_le
  obtain ⟨m, hm⟩ := h3
  omega
