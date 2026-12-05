import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R3

theorem dz_g0 : ∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  intro P e
  rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply, Finset.card_filter]
  apply Finset.sum_le_sum
  intro p _
  split_ifs with h
  · obtain ⟨hp, k, hk⟩ := h
    have h3 : 3 ∣ 1 + p ^ e p := by
      apply Nat.dvd_of_mod_eq_zero
      rw [hk, Nat.add_mod, Nat.pow_mod, hp, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by positivity) h3
  · exact Nat.zero_le _

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R3.H2 := dz_g0
