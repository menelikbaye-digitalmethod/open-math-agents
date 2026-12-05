import OMAReductions.R_oeis_a037059_R1
import Mathlib

-- Step oeis-a037059.R1.H2: hypothesis H2 of reduction oeis-a037059.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_oeis_a037059_R1.H2 := by
  intro n p q hp hq
  obtain ⟨hpP, hpc, hpm⟩ := hp
  obtain ⟨hqP, hqc, hqm⟩ := hq
  rcases lt_trichotomy p q with h | h | h
  · exact absurd hpc (hqm p h hpP)
  · exact h
  · exact absurd hqc (hpm q h hqP)
