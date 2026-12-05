import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R1

-- Original proof: @weed1231; shortened by @P46V using Codex.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R1.H1 := by
  intro n p i hip hin ⟨c, hc⟩
  rw [← Nat.sub_add_cancel hin, hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hip]
