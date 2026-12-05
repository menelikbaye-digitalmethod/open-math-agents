import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R1.H1.R1.H1
-- Credit: @weed1231

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R1_H1_R1.H1 := by
  intro S n hn hS
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hpS, hpd⟩ := Finset.mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hS p hpS, hpd, hn.ne'⟩
