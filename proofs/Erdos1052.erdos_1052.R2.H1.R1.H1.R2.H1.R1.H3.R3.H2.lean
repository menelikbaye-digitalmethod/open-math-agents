import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R3.H2 := by
  intro P e
  have key : ∀ k : ℕ, 2 ^ (2 * k + 1) % 3 = 2 := by
    intro k
    induction k with
    | zero => norm_num
    | succ n ih =>
      have h4 : 2 ^ (2 * (n + 1) + 1) = 2 ^ (2 * n + 1) * 4 := by ring
      omega
  have hne : ∀ x ∈ P, 1 + x ^ e x ≠ 0 := fun x _ => by positivity
  rw [Nat.factorization_prod hne, Finsupp.finset_sum_apply, Finset.card_filter]
  apply Finset.sum_le_sum
  intro x _
  split_ifs with h
  · obtain ⟨h3, ⟨k, hk⟩⟩ := h
    have hmod : x ^ e x % 3 = 2 := by
      rw [hk, Nat.pow_mod, h3, key]
    have hdvd : 3 ^ 1 ∣ 1 + x ^ e x := by
      rw [pow_one]
      omega
    exact (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mp hdvd
  · exact Nat.zero_le _
