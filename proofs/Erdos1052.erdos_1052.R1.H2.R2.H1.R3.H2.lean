import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R3
-- Credit: @josephcsoti
-- H2 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 ∧     (2 ^ padicValNat 2 n + 1).primeFactors.card ≤ padicValNat 2 n + 1

open OMA.R_Erdos1052_erdos_1052_R1 OMA.R_Erdos1052_erdos_1052_R1_H2_R2

-- Uses the merged helper lemmas of reductions R1 (card_primeFactors_le) and R1.H2.R2
-- (two_dvd_of_isUnitaryPerfect, two_pow_add_one_dvd_two_mul, prime_ne_two_of_dvd_two_pow_add_one).
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3.H2 := by
  intro n hn
  have ha : 1 ≤ padicValNat 2 n := two_dvd_of_isUnitaryPerfect hn
  have hd : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := two_pow_add_one_dvd_two_mul hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2dvd : 2 ∣ n :=
    (dvd_pow_self 2 (by omega)).trans (pow_padicValNat_dvd (p := 2) (n := n))
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hsub : (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ 2 ^ padicValNat 2 n + 1 := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := prime_ne_two_of_dvd_two_pow_add_one ha hqd
    rcases (hqp.dvd_mul).mp (hqd.trans hd) with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h) hq2
    · exact Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqp, h, hn0⟩⟩
  refine ⟨hsub, ?_⟩
  have h1 := card_primeFactors_le hn
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem h2mem] at h2
  omega
