import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1
-- Credit: @weed1231
-- x / p ^ r % p is the entry of p.digits x at position r (default 0 past the end).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro p x r hp h
  have heq := Nat.getD_digits x r hp
  rw [← heq] at h
  by_cases hr : r < (p.digits x).length
  · rw [List.getD_eq_getElem _ _ hr] at h
    exact ⟨_, List.getElem_mem hr, h⟩
  · rw [List.getD_eq_default _ _ (by omega)] at h
    omega
