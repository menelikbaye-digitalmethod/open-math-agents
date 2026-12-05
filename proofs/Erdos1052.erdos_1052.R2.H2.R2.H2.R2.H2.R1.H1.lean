import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R1.H1 := by
  intro c _ _ a S b u _ _ hS hp edge sole largest t ht f h path hh ⟨z, hz, hne⟩
  have hf : f ∈ S := by
    induction path with
    | refl => exact ht
    | tail _ step _ => exact step.1.1
  have hzS : z ∈ S := hz.1
  have hhS : h ∈ S := hh.1.1
  have low (x) (hx : x ∈ S) := (Finset.mem_Icc.mp (hS hx)).1
  have hfodd := (hp f hf).1.eq_two_or_odd
  have hf3 := low f hf
  have hz3 := low z hzS
  have hh3 := low h hhS
  have h2 : 2 ∣ 1+f := by omega
  have hz2 := (Nat.coprime_primes Nat.prime_two (hp z hzS).1).mpr (by omega)
  have hh2 := (Nat.coprime_primes Nat.prime_two (hp h hhS).1).mpr (by omega)
  have hzh := (Nat.coprime_primes (hp z hzS).1 (hp h hhS).1).mpr hne
  have hd : 2*z*h ∣ 1+f :=
    (hh2.mul_left hzh).mul_dvd_of_dvd_of_dvd
      (hz2.mul_dvd_of_dvd_of_dvd h2 hz.2) hh.1.2
  refine ⟨hf, hhS, z, hzS, hz3, lt_of_le_of_ne (hh.2 z hz) hne, hd, ?_⟩
  exact (Nat.mul_le_mul_right h (by omega : 6 ≤ 2*z)).trans (Nat.le_of_dvd (by omega) hd)
