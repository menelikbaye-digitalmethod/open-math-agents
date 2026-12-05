import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @dogaozden

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n p i hi hin hd
  obtain ⟨c, hc⟩ := hd
  have h : n = i + p * c := by omega
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
