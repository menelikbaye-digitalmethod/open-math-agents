import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R1_H2_R1.H1 := by
  have hfin : {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ 16}.Finite := by
    have hsub : {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ 16} ⊆
        ⋃ k ∈ Finset.range 17, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k} := by
      intro n ⟨hn, hc⟩
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq]
      exact ⟨n.primeFactors.card, by omega, hn, rfl⟩
    exact (Set.Finite.biUnion (Finset.finite_toSet _) fun k _ =>
      OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k).subset hsub
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M, fun n hn hcard => ?_⟩
  intros
  have hle : n ≤ M := hM ⟨hn, hcard⟩
  have hlt : padicValNat 2 n < 2 ^ padicValNat 2 n := Nat.lt_pow_self (by norm_num : 1 < 2)
  have hd : 2 ^ padicValNat 2 n ≤ n := Nat.le_of_dvd hn.2 pow_padicValNat_dvd
  change padicValNat 2 n ≤ M
  omega
