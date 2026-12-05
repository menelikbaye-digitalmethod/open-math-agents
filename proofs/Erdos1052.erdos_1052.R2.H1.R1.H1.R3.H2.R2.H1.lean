import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R2
-- Credit: @mfmiami

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R2.H1 := by
  intro n h hcard
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0]
    exact (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect h).2
  have hodd_ge1 : ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    have hp_mem : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
    have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hodd : Odd (p ^ n.factorization p) := (hp_prime.odd_of_ne_two hp_ne2).pow
    obtain ⟨k, hk⟩ := hodd
    have h2dvd : 2 ∣ 1 + p ^ n.factorization p := ⟨k + 1, by omega⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp h2dvd
  have hsub : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hpm, hp2, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_erase.mpr ⟨hp2, hpm⟩
  have hcard_erase : 4 ≤ (n.primeFactors.erase 2).card := hcard.trans (Finset.card_le_card hsub)
  have hsum_ge : 4 ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    have h1 : (n.primeFactors.erase 2).card ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
      simpa using Finset.sum_le_sum hodd_ge1
    omega
  have hfact_eq :
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 = n.factorization 2 + 1 := by
    have h1 := congrArg (fun m : ℕ => m.factorization 2) hprod
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply] at h1
    rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply, Nat.prime_two.factorization_self] at h1
    omega
  have h2mem : 2 ∈ n.primeFactors := by
    by_contra h2not
    have heq : n.primeFactors.erase 2 = n.primeFactors := Finset.erase_eq_of_notMem h2not
    have hf2 : n.factorization 2 = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [heq] at hsum_ge
    omega
  have hf2_pos : 1 ≤ n.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors h2mem)
  have h2term : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have h2pow : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_left h2pow).mp hd
    omega
  have hsum_eq :
      n.factorization 2 + 1 = ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    have hsplit := Finset.add_sum_erase n.primeFactors (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem
    omega
  exact ⟨by omega, hsum_eq, hodd_ge1⟩
