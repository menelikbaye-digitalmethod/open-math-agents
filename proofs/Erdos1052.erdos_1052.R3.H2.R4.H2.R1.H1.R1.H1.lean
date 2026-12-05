import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H1_R1.H1 := by
  intro n hn p hp
  obtain ⟨hpn, hout⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hpn
  have hprod : p ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [OMA.R_Erdos1052_erdos_1052_R3_H2_R4.unitary_perfect_balance hn]
    exact dvd_mul_of_dvd_right hdvd 2
  obtain ⟨q, hq, hd⟩ := (Prime.dvd_finsetProd_iff hprime.prime _).mp hprod
  refine ⟨q, hq, ?_, hd⟩
  rintro rfl
  apply hout
  exact Nat.mem_primeFactors.mpr ⟨hprime, by
    simpa only [Nat.factorization_def n Nat.prime_two] using hd, by positivity⟩
