import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5_H2_R1.H1 := by
  intro s d T hs f q hq
  obtain ⟨prime, hdiv, _⟩ := Nat.mem_primeFactors.mp hq
  have hf : q ∣ f := hdiv.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d f))
  rcases prime.dvd_mul.mp hf with h | h
  · exact Or.inl (Nat.mem_primeFactors.mpr
      ⟨prime, h.trans (Nat.ordCompl_dvd s 2), hs.ne'⟩)
  · obtain ⟨p, hp, hqp⟩ := (prime.prime.dvd_finsetProd_iff _).mp h
    exact Or.inr ⟨p, hp, hqp.trans (Nat.ordCompl_dvd (1 + p) 2)⟩
