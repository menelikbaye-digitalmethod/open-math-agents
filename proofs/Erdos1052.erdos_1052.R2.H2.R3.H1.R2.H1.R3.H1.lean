import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3

-- Shorter proof: @br4ndyc0ke; first-solve credit is preserved.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm hodd
  constructor
  · intro h
    exact lt_of_not_ge fun hd => h _ (Nat.minFac_prime hm.ne')
      (fun h2 => hodd (h2 ▸ Nat.minFac_dvd m)) hd (Nat.minFac_dvd m)
  · exact fun h r hr _ hrD hd => (not_le_of_gt h)
      ((Nat.minFac_le_of_dvd hr.two_le hd).trans hrD)
