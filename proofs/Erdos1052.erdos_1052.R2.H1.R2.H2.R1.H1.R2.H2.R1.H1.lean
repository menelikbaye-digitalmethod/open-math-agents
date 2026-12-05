import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R1
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R1.H1 := fun p q r hp h2 d => by
  rcases r with _ | r
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by simpa using d)) h2
  exact ⟨r.succ_pos, Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 fun h => hp.not_dvd_one ((Nat.dvd_add_left (dvd_pow h r.succ_ne_zero)).1 d))⟩
