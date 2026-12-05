import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R1.H2.R1.H2.R1.H1: each such terminal prime has a prime of c dividing 1 + p; q-adic valuations bound the count by the number of prime factors of c

namespace OMA.P_Erdos1052_coreterminal

open ArithmeticFunction
open Finset
open scoped BigOperators Classical

theorem step : ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let d := fun p : ℕ => (S.filter (fun r => r ∣ 1 + p)).card
      (S.filter (fun p => d p = 0 ∧ ordCompl[2] (1 + p) ≠ 1)).card ≤ cardFactors c := by
  intro c hc hsq a S b u ha hS4 hSu hS heq d
  have hb : b = 2 ^ a * c := rfl
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hc
    omega
  have hdiv : ∏ p ∈ S, (1 + p) ∣ 2 * b * ∏ p ∈ S, p := ⟨u, by rw [← heq]; ring⟩
  have hA : ∀ p ∈ S.filter (fun p => d p = 0 ∧ ordCompl[2] (1 + p) ≠ 1),
      ∃ q ∈ c.primeFactors, q ∣ 1 + p := by
    intro p hp
    obtain ⟨hpS, hd0, hord⟩ := Finset.mem_filter.mp hp
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hord
    have hq1 : q ∣ 1 + p := hqd.trans (Nat.ordCompl_dvd (1 + p) 2)
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) hqd
    have hqS : q ∉ S := by
      intro hqS
      have hmem : q ∈ S.filter (fun r => r ∣ 1 + p) := Finset.mem_filter.mpr ⟨hqS, hq1⟩
      have h0 : (S.filter (fun r => r ∣ 1 + p)).card = 0 := hd0
      rw [Finset.card_eq_zero] at h0
      rw [h0] at hmem
      exact absurd hmem (Finset.notMem_empty q)
    have hq3 : q ∣ 2 * b * ∏ p ∈ S, p :=
      (hq1.trans (Finset.dvd_prod_of_mem (fun p => 1 + p) hpS)).trans hdiv
    rcases (Nat.Prime.dvd_mul hq).mp hq3 with h | h
    · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h) hq2
      · rw [hb] at h
        rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)) hq2
        · exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq, h, hc0⟩, hq1⟩
    · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finset_prod_iff hq.prime _).mp h
      have hqr' := (Nat.prime_dvd_prime_iff_eq hq (hS r hr).1).mp hqr
      rw [hqr'] at hqS
      exact absurd hr hqS
  have hB : (S.filter (fun p => d p = 0 ∧ ordCompl[2] (1 + p) ≠ 1)).card ≤
      ∑ q ∈ c.primeFactors, (S.filter (fun p => q ∣ 1 + p)).card := by
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro p hp
    obtain ⟨q, hq, hqd⟩ := hA p hp
    exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, hqd⟩⟩
  have hC : ∀ q ∈ c.primeFactors, (S.filter (fun p => q ∣ 1 + p)).card ≤ c.factorization q := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqc := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hc
      omega
    have h1 : q ^ (S.filter (fun p => q ∣ 1 + p)).card ∣
        ∏ p ∈ S.filter (fun p => q ∣ 1 + p), (1 + p) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => (Finset.mem_filter.mp hp).2)
    have h2 : ∏ p ∈ S.filter (fun p => q ∣ 1 + p), (1 + p) ∣ ∏ p ∈ S, (1 + p) :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    have h3 := (h1.trans h2).trans hdiv
    have hcop1 : Nat.Coprime q (∏ p ∈ S, p) :=
      Nat.Coprime.prod_right (fun p hp => (Nat.coprime_primes hqp (hS p hp).1).2 (by
        rintro rfl
        exact (hS q hp).2 (Dvd.dvd.mul_left hqc _)))
    have hcop2 : Nat.Coprime q 2 := (Nat.coprime_primes hqp Nat.prime_two).2 hq2
    have h4 : q ^ (S.filter (fun p => q ∣ 1 + p)).card ∣ 2 * b :=
      (Nat.Coprime.pow_left _ hcop1).dvd_of_dvd_mul_right h3
    have h5 : q ^ (S.filter (fun p => q ∣ 1 + p)).card ∣ b :=
      (Nat.Coprime.pow_left _ hcop2).dvd_of_dvd_mul_left h4
    rw [hb] at h5
    have h6 : q ^ (S.filter (fun p => q ∣ 1 + p)).card ∣ c :=
      (Nat.Coprime.pow_left _ (Nat.Coprime.pow_right a hcop2)).dvd_of_dvd_mul_left h5
    exact (hqp.pow_dvd_iff_le_factorization hc0).mp h6
  calc (S.filter (fun p => d p = 0 ∧ ordCompl[2] (1 + p) ≠ 1)).card
      ≤ ∑ q ∈ c.primeFactors, (S.filter (fun p => q ∣ 1 + p)).card := hB
    _ ≤ ∑ q ∈ c.primeFactors, c.factorization q := Finset.sum_le_sum hC
    _ = cardFactors c := by
        rw [cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

end OMA.P_Erdos1052_coreterminal

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Erdos1052_coreterminal.step
