import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R2_H3_R3

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R2.H3.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R2.H3.R3
-- Credit: @mburv
-- H2 := ∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R2_H3_R3.H2 := by
  intro P e
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.factorization_mul (by positivity)
      (Finset.prod_ne_zero_iff.mpr fun p _ => by positivity), Finsupp.add_apply,
      Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (fun hm => ha (Finset.mem_filter.mp hm).1)]
      have h3 : 3 ∣ 1 + a ^ e a := by
        obtain ⟨m, hm⟩ := h.2
        rw [hm, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h.1, pow_succ, pow_mul,
          Nat.mul_mod, Nat.pow_mod]
        norm_num
      have := (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp h3
      omega
    · omega

