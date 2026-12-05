import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2

private lemma pow_mod_four_eq_one {z : ℕ} (hz : z % 4 = 1) (k : ℕ) : z ^ k % 4 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih, hz]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2.H2 := by
  intro n z hn ha4 h3 hz24 hferm
  refine ⟨?_, ?_, ?_⟩
  · have hz4 : z % 4 = 1 := by omega
    have hpow : z ^ n.factorization z % 4 = 1 := pow_mod_four_eq_one hz4 (n.factorization z)
    have hmod : (1 + z ^ n.factorization z) % 4 = 2 := by omega
    have hne : 1 + z ^ n.factorization z ≠ 0 := by omega
    have h2 : 2 ^ 1 ∣ 1 + z ^ n.factorization z := by omega
    have h4 : ¬ 2 ^ 2 ∣ 1 + z ^ n.factorization z := by omega
    have hlo : 1 ≤ (1 + z ^ n.factorization z).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h2
    have hhi : ¬ 2 ≤ (1 + z ^ n.factorization z).factorization 2 :=
      fun h => h4 ((Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr h)
    omega
  · rw [h3]
    have h4eq : (1 + 3 ^ 1 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4eq, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  · set a := padicValNat 2 n
    have hpos : 0 < n := hn.2
    have hfac2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
    have h2pow_dvd : 2 ^ a ∣ n := by
      rw [← hfac2]
      exact Nat.ordProj_dvd n 2
    have h2mem : 2 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac2]
      omega
    have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
      obtain ⟨_, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.sum_udiv_of_isUnitaryPerfect hn
      rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.sum_udiv_eq_prod hpos.ne']
      exact hsum
    have h1dvd : 1 + 2 ^ a ∣ 2 * n := by
      rw [← hbal, ← hfac2]
      exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
    have h2ad : 2 ^ a + 1 ∣ 2 ^ (a + 1) * (n / 2 ^ a) := by
      have hmul : 2 * n = 2 ^ (a + 1) * (n / 2 ^ a) := by
        rw [pow_succ', mul_assoc, Nat.mul_div_cancel' h2pow_dvd]
      rw [← hmul, add_comm]
      exact h1dvd
    have hodd : Odd (2 ^ a + 1) :=
      Even.add_one ((Nat.even_pow' (by omega)).mpr even_two)
    have hcop : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) :=
      (Nat.coprime_two_right.mpr hodd).pow_right (a + 1)
    exact hferm.trans (hcop.dvd_of_dvd_mul_left h2ad)
