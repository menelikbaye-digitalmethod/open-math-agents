import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1_H1_R1.H3 := by
  intro c hc σ hσ
  refine ⟨2 * c, ?_⟩
  intro p r hrle hrd
  have hσpos : 0 < σ := Finset.prod_pos (fun _ _ => by positivity)
  have hr := Nat.le_of_dvd hσpos hrd
  have hf := Nat.factorization_lt 2 (show 1 + p ≠ 0 by omega)
  omega
