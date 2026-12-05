import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2.H2 := by
  intro c a S hc ha hS hEq
  have hA : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have hB : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hP : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).1.ne_zero)
  have hodd : ∀ p ∈ S, p % 2 = 1 := by
    intro p hp
    rcases (hS p hp).1.eq_two_or_odd with h | h
    · exfalso
      apply (hS p hp).2
      rw [h]
      exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c
    · exact h
  have hP2 : (∏ p ∈ S, p).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    obtain ⟨p, hp, h2p⟩ := (Nat.prime_two.prime.dvd_finset_prod_iff _).mp h
    have := hodd p hp
    omega
  have hc2 : c.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by have := Nat.odd_iff.mp hc; omega)
  have hsum : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)).factorization 2 +
      (∏ p ∈ S, (1 + p)).factorization 2 = a + 1 := by
    rw [← Finsupp.add_apply, ← Nat.factorization_mul hA hB, hEq,
      Nat.factorization_mul (by positivity) hP, Finsupp.add_apply, hP2,
      Nat.factorization_mul two_ne_zero (by positivity), Finsupp.add_apply,
      Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply, hc2,
      Nat.Prime.factorization_self Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_two]
    simp
    omega
  have hBsum : (∏ p ∈ S, (1 + p)).factorization 2 = ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finset_sum_apply]
  have key : ∀ p ∈ S, 1 + 2 * (if p % 8 = 7 then 1 else 0) ≤ (1 + p).factorization 2 := by
    intro p hp
    have h1 := hodd p hp
    split_ifs with h7
    · have : 2 ^ 3 ∣ 1 + p := by omega
      have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp this
      omega
    · have : 2 ^ 1 ∣ 1 + p := by omega
      have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp this
      omega
  have hle := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at hle
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.cast_id] at hle
  omega
