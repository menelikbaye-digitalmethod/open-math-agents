import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R12_H2_R2

/-- The bound on the divisor count makes each possible number a divisor of one factorial power. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H2_R2.H1 := by
  intro P D
  let B := P.factorial ^ (D - 1)
  have hB : B ≠ 0 := pow_ne_zero _ (Nat.factorial_ne_zero _)
  apply B.divisors.finite_toSet.subset
  rintro a ⟨ha, hD, hP⟩
  refine Nat.mem_divisors.mpr ⟨(Nat.factorization_prime_le_iff_dvd ha.ne' hB).mp ?_, hB⟩
  intro p hp
  by_cases h : a.factorization p = 0
  · simp [h]
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_of_factorization_pos h, ha.ne'⟩
  have hcount := (Finset.card_le_card
    (Nat.divisors_subset_of_dvd ha.ne' (Nat.ordProj_dvd a p))).trans hD
  simp only [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range] at hcount
  rw [← hp.pow_dvd_iff_le_factorization hB]
  have hExp : a.factorization p ≤ D - 1 := by omega
  exact dvd_trans (pow_dvd_pow p hExp)
    (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos (hP p hmem)) (D - 1))
