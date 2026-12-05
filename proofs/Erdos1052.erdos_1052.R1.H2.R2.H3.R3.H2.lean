import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3

-- Step Erdos1052.erdos_1052.R1.H2.R2.H3.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R2.H3.R3
-- Credit: @Tedodor423
-- H2 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ padicValNat 2 n →     (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 ∧     (2 ^ padicValNat 2 n + 1).primeFactors.Nonempty ∧     (2 ^ padicValNat 2 n + 1).primeFactors.card ≤ padicValNat 2 n + 1

-- Uses two lemmas of the merged reduction Erdos1052.erdos_1052.R1.H2.R2:
-- two_pow_add_one_dvd_two_mul (2^a + 1 divides 2n) and prime_ne_two_of_dvd_two_pow_add_one.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3.H2
  intro n hn ha
  have hn0 : n ≠ 0 := hn.2.ne'
  have hdvd : 2 ^ padicValNat 2 n + 1 ∣ 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_pow_add_one_dvd_two_mul hn
  have hpow : 2 ≤ 2 ^ padicValNat 2 n :=
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ padicValNat 2 n := Nat.pow_le_pow_right (by norm_num) ha
  have hm1 : 1 < 2 ^ padicValNat 2 n + 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · -- every prime factor of 2^a + 1 is an odd prime factor of n
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ 2 ^ padicValNat 2 n + 1 := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R2.prime_ne_two_of_dvd_two_pow_add_one ha hqd
    have hq2n : q ∣ 2 * n := hqd.trans hdvd
    have hqn : q ∣ n := by
      rcases (Nat.Prime.dvd_mul hqp).mp hq2n with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h) hq2
      · exact h
    exact Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqp, hqn, hn0⟩⟩
  · exact Nat.nonempty_primeFactors.mpr hm1
  · -- 2 ^ card ≤ product of the prime factors ≤ 2^a + 1 < 2^(a+1)
    have h1 : ∏ _p ∈ (2 ^ padicValNat 2 n + 1).primeFactors, (2 : ℕ)
        ≤ ∏ p ∈ (2 ^ padicValNat 2 n + 1).primeFactors, p :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    rw [Finset.prod_const] at h1
    have h2 : ∏ p ∈ (2 ^ padicValNat 2 n + 1).primeFactors, p ≤ 2 ^ padicValNat 2 n + 1 :=
      Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _)
    have h3 : 2 ^ (2 ^ padicValNat 2 n + 1).primeFactors.card < 2 ^ (padicValNat 2 n + 1) := by
      have hs : 2 ^ (padicValNat 2 n + 1) = 2 * 2 ^ padicValNat 2 n := by ring
      omega
    have h4 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3
    omega
