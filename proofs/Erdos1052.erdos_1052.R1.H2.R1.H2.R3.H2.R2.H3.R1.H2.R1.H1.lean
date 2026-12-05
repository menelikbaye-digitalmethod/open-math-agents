import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1_H2_R1.H1 := by
  intro K
  refine ⟨0, ?_⟩
  intro n hn _ S _ _ _ _ _ _ _ h3 h17 _ _ _
  have n0 : n ≠ 0 := hn.2.ne'
  have mem : 17 ∈ n.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (by simp [h17])
  have shift : 1 + 17 ^ n.factorization 17 ∣
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) mem
  rw [h17, pow_one, OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn] at shift
  have square : 3 ^ 2 ∣ n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) shift
  have h := (Nat.prime_three.pow_dvd_iff_le_factorization n0).mp square
  rw [h3] at h
  exact ((by decide : ¬ (2 : ℕ) ≤ 1) h).elim

