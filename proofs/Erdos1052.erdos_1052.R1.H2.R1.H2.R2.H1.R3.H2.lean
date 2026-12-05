import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1.R3
-- Credit: @defvs
-- H2 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →     4 ≤ padicValNat 2 n →     ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →     S.Nonempty ∧     (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 ∧     ∀ p ∈ ((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2),       2 ≤ (p + 1).factorization 2 ∧ p % 4 = 3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R3.H2 := by
  intro n hn hsq ha S hS
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hpd : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2a : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2a.trans hpd, hn0⟩
  have hodd : ¬ 2 ∣ 2 ^ padicValNat 2 n + 1 := by
    intro h
    omega
  have hF : 2 ^ padicValNat 2 n + 1 ∣ n := by
    have E := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    have hd : 1 + 2 ^ n.factorization 2 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
      Finset.dvd_prod_of_mem _ h2mem
    rw [E, hfac2, add_comm] at hd
    have hc : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd)
    exact hc.dvd_of_dvd_mul_left hd
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push_neg at hsq
    obtain ⟨p, hp, hpp⟩ := hsq
    have hp' : p.Prime := hp
    have hdn : n / 2 ^ padicValNat 2 n ∣ n := Nat.div_dvd_of_dvd hpd
    refine ⟨p, (hS p).mpr ⟨hp', ?_, ?_⟩⟩
    · rintro rfl
      have h4 : 2 ^ padicValNat 2 n * (2 * 2) ∣ 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) :=
        Nat.mul_dvd_mul_left _ hpp
      rw [Nat.mul_div_cancel' hpd] at h4
      have h1 : 2 ^ (padicValNat 2 n + 1) ∣ n :=
        (Dvd.intro 2 (by ring) : 2 ^ (padicValNat 2 n + 1) ∣ 2 ^ padicValNat 2 n * (2 * 2)).trans h4
      exact (@pow_succ_padicValNat_not_dvd 2 n ⟨Nat.prime_two⟩ hn0) h1
    · rw [pow_two]
      exact hpp.trans hdn
  · intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    refine Finset.mem_erase.mpr ⟨?_, Nat.mem_primeFactors.mpr ⟨hqp, hqd.trans hF, hn0⟩⟩
    rintro rfl
    exact hodd hqd
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase] at hp
    obtain ⟨⟨⟨hp2, hpn⟩, -⟩, hpk⟩ := hp
    have hpp := Nat.prime_of_mem_primeFactors hpn
    have hp3 : 3 ≤ p := by
      have := hpp.two_le
      omega
    generalize hk : (p + 1).factorization 2 = k at hpk ⊢
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have : 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    refine ⟨hk2, ?_⟩
    have h4 : 4 ∣ p + 1 := by
      rw [hpk]
      have := pow_dvd_pow 2 hk2
      norm_num at this
      exact this
    omega
