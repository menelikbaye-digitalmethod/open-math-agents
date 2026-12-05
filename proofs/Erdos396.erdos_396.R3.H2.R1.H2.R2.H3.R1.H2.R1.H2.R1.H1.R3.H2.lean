import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3.H2 := by
  intro n p i hip hin hdvd
  rcases hdvd with ⟨q, hq⟩
  have hn : n = p * q + i := by omega
  rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt hip]
