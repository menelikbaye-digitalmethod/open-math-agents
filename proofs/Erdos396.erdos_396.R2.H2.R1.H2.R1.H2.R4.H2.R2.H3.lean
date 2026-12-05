import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2
import Mathlib

/-! # Proof of `Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R4.H2.R2.H3` -/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2.H3 := by
  intro T m E hET hbound
  have hsum := Finset.card_sdiff_add_card_eq_card hET
  rw [Finset.card_range] at hsum
  omega
