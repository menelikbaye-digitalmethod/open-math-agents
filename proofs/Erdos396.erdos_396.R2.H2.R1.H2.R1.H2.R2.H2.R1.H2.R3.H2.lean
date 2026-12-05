import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R3.H2 := by
  intro B M q _ hsm hq hBq
  have hnd : ¬ q ∣ M := fun h => by have := hsm q hq h; omega
  exact ⟨hq.coprime_iff_not_dvd.mpr hnd, Nat.factorization_eq_zero_of_not_dvd hnd⟩
