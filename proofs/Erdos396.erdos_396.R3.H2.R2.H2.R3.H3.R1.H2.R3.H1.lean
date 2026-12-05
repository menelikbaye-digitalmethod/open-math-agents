import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R3
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3.H1 := by
  intro p L n hp hn hdvd
  have hp1 : 1 < p := hp.one_lt
  have hsub : Finset.Icc 1 L ⊆
      (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hdj : p ^ j ∣ n + 1 := dvd_trans (pow_dvd_pow p hj.2) hdvd
    have hq : 2 ≤ p ^ j := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
    have hle : p ^ j ≤ n + 1 := Nat.le_of_dvd (by omega) hdj
    obtain ⟨c, hc⟩ := hdj
    have hmod : n % p ^ j = p ^ j - 1 := by
      rcases c with _ | d
      · simp at hc
      · rw [mul_add, mul_one] at hc
        have e : n = (p ^ j - 1) + p ^ j * d := by omega
        rw [e, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hj.1, Nat.le_log_of_pow_le hp1 (by omega)⟩, ?_⟩
    rw [hmod]
    omega
  calc L = (Finset.Icc 1 L).card := by simp
    _ ≤ _ := Finset.card_le_card hsub

