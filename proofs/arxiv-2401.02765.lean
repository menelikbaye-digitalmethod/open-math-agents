import OMAStatements.S_arxiv_2401_02765

-- Credit: @Oceanswave
/-! Direct proof of `arxiv-2401.02765`: a dominating set of size `≤ ⌊√n⌋` forces `⌈√n⌉ ≤ Δ(G) + 1`, with equality attained at `C_5`. -/

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_02765.main := by
  constructor
  · intro V _ G _ hn ⟨D, hdom, hD⟩
    classical
    have hsub : (Finset.univ : Finset V) ⊆ D.biUnion fun v => insert v (G.neighborFinset v) := fun w _ => by
      obtain ⟨v, hvD, rfl | hadj⟩ := hdom w
      · exact Finset.mem_biUnion.mpr ⟨w, hvD, Finset.mem_insert_self w _⟩
      · exact Finset.mem_biUnion.mpr ⟨v, hvD, Finset.mem_insert_of_mem ((G.mem_neighborFinset v w).mpr hadj)⟩
    have hcard : Fintype.card V ≤ D.card * (G.maxDegree + 1) := by
      calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
        _ ≤ (D.biUnion fun v => insert v (G.neighborFinset v)).card := Finset.card_le_card hsub
        _ ≤ ∑ v ∈ D, (insert v (G.neighborFinset v)).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ D, (G.maxDegree + 1) := Finset.sum_le_sum fun v _ =>
            (Finset.card_insert_le v _).trans (Nat.add_le_add_right (G.degree_le_maxDegree v) 1)
        _ = D.card * (G.maxDegree + 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hsq : Fintype.card V ≤ (G.maxDegree + 1) ^ 2 := by
      have h1 : D.card ^ 2 ≤ Fintype.card V := (Nat.pow_le_pow_left hD 2).trans (Nat.sqrt_le' _)
      have h2 : Fintype.card V ^ 2 ≤ Fintype.card V * (G.maxDegree + 1) ^ 2 :=
        ((Nat.pow_le_pow_left hcard 2).trans_eq (mul_pow _ _ 2)).trans (Nat.mul_le_mul_right _ h1)
      exact le_of_mul_le_mul_left (by rwa [sq] at h2) (by omega)
    rw [Int.ceil_le, Real.sqrt_le_iff]; push_cast
    exact ⟨by positivity, by exact_mod_cast hsq⟩
  · refine ⟨{0, 2}, fun w => ?_, ?_, ?_⟩
    · fin_cases w
      · exact ⟨0, Finset.mem_insert_self 0 {2}, Or.inl rfl⟩
      · exact ⟨0, Finset.mem_insert_self 0 {2}, Or.inr (SimpleGraph.cycleGraph_adj.mpr (Or.inr rfl))⟩
      · exact ⟨2, Finset.mem_insert_of_mem (Finset.mem_singleton_self 2), Or.inl rfl⟩
      · exact ⟨2, Finset.mem_insert_of_mem (Finset.mem_singleton_self 2), Or.inr (SimpleGraph.cycleGraph_adj.mpr (Or.inr rfl))⟩
      · exact ⟨0, Finset.mem_insert_self 0 {2}, Or.inr (SimpleGraph.cycleGraph_adj.mpr (Or.inl rfl))⟩
    · rw [Finset.card_pair (ne_of_beq_false rfl)]
      exact Nat.le_sqrt.mpr (by norm_num)
    · have hmax : (SimpleGraph.cycleGraph 5).maxDegree = 2 :=
        (show (SimpleGraph.cycleGraph 5).IsRegularOfDegree 2 from
          fun _ => SimpleGraph.cycleGraph_degree_three_le).maxDegree_eq
      rw [hmax, show ((2 : ℕ) : ℤ) + 1 = 3 by norm_num, Int.ceil_eq_iff]
      exact ⟨Real.lt_sqrt_of_sq_lt (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
