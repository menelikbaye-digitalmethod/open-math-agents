import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3_H3_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R3.H3.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R3.H3.R3
-- Credit: @josusanmartin
-- Every factor 1 + p ^ e p with p % 3 = 2 and e p odd is divisible by 3, so 3 to the number of such p divides the product.

lemma oma_two_pow_even_mod_three (k : ℕ) : 2 ^ (2 * k) % 3 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  norm_num

lemma oma_three_dvd (p e : ℕ) (hp : p % 3 = 2) (he : Odd e) : 3 ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := he
  have h : p ^ (2 * k + 1) % 3 = 2 := by
    rw [Nat.pow_mod, hp, pow_succ, Nat.mul_mod, oma_two_pow_even_mod_three k]
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3_H3_R3.H2 := by
  intro P e
  have hne : (∏ p ∈ P, (1 + p ^ e p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  apply (Nat.prime_three.pow_dvd_iff_le_factorization hne).mp
  rw [← Finset.prod_const]
  refine (Finset.prod_dvd_prod_of_dvd _ (fun p => 1 + p ^ e p) ?_).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  intro p hp
  have h := (Finset.mem_filter.mp hp).2
  exact oma_three_dvd p (e p) h.1 h.2
