import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3_H3_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3_H3_R1_H2_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn _ _ _ S hS hbig _ _ _ _ _ hf3 _ _ _ _ hsub h8
  exfalso
  have hn0 : n ≠ 0 := hn.2.ne'
  have hm0 : padicValNat 2 n ≠ 0 := by omega
  have hm_ge : 2 ≤ (padicValNat 2 n).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hm0).mp (by omega : 2 ^ 2 ∣ padicValNat 2 n)
  have hm_lt : ¬ 3 ≤ (padicValNat 2 n).factorization 2 := fun h3 =>
    (by omega : ¬ 2 ^ 3 ∣ padicValNat 2 n)
      ((Nat.prime_two.pow_dvd_iff_le_factorization hm0).mpr h3)
  have hm2 : (padicValNat 2 n).factorization 2 = 2 := by omega
  rw [hm2] at hsub
  have h17mem : 17 ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (hsub (Nat.mem_primeFactors.mpr ⟨by norm_num, by decide, by decide⟩))
  have hp17 : Nat.Prime 17 := by norm_num
  have h17notS : 17 ∉ S := fun h => by have := (hbig 17 h).1; omega
  have h17nsq : ¬ 17 ^ 2 ∣ n := fun hsq17 => h17notS ((hS 17).mpr ⟨hp17, by decide, hsq17⟩)
  have hf17_ge : 1 ≤ n.factorization 17 :=
    (hp17.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors h17mem)
  have hf17_lt : ¬ 2 ≤ n.factorization 17 := fun h2 =>
    h17nsq ((hp17.pow_dvd_iff_le_factorization hn0).mpr h2)
  have hf17 : n.factorization 17 = 1 := by omega
  have h18 : 1 + 17 ^ n.factorization 17 ∣ 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn ▸
      Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h17mem
  rw [hf17] at h18
  have h9 : 3 ^ 2 ∣ n := by omega
  have hf3_ge : 2 ≤ n.factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h9
  omega
