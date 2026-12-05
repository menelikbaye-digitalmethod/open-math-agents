import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H2_R2.H1 := by
  have hfin : ∀ K, {n | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ K}.Finite := by
    intro K
    induction K with
    | zero =>
      refine (OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors 0).subset ?_
      rintro n ⟨h, hk⟩
      exact ⟨h, by omega⟩
    | succ K ih =>
      refine (ih.union (OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors (K + 1))).subset ?_
      rintro n ⟨h, hk⟩
      by_cases h1 : n.primeFactors.card ≤ K
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, by omega⟩
  obtain ⟨M, hM⟩ := (hfin 200).bddAbove
  refine ⟨M, ?_⟩
  intro n hn _ S _ _ _ _ hk
  have hc := OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn
  have hmem : n ∈ {n | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ 200} :=
    ⟨hn, by omega⟩
  exact (Nat.div_le_self _ _).trans (hM hmem)
