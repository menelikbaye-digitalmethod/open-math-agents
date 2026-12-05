import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1_H2_R2.H1 := by
  intro V I _ _ U edges bad hne hcard hpack
  classical
  let good : Finset I → Prop := fun P => (∀ i ∈ P, edges i ⊆ U ∧ bad i) ∧
      (P : Set I).Pairwise (fun i j => Disjoint (edges i) (edges j))
  let S := (Finset.univ : Finset (Finset I)).filter good
  have hS : S.Nonempty := ⟨∅, by simp [S, good]⟩
  obtain ⟨P, hPS, hmax⟩ := S.exists_max_image Finset.card hS
  have hP : good P := (Finset.mem_filter.mp hPS).2
  let D := P.biUnion edges
  have hD : D.card ≤ 3 * P.card := by
    calc D.card ≤ ∑ i ∈ P, (edges i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ P, 3 := Finset.sum_le_sum (fun i _ => hcard i)
      _ = 3 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h6 := hpack P hP.1 hP.2
  refine ⟨U \ D, Finset.sdiff_subset, ?_, ?_⟩
  · have := Finset.le_card_sdiff D U
    omega
  · intro i hi hbad
    have hiP : i ∉ P := by
      intro hiP
      obtain ⟨x, hx⟩ := hne i
      have := hi hx
      rw [Finset.mem_sdiff] at this
      exact this.2 (Finset.mem_biUnion.mpr ⟨i, hiP, hx⟩)
    have hgood : good (insert i P) := by
      refine ⟨?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨hi.trans Finset.sdiff_subset, hbad⟩
        · exact hP.1 j hj
      · rw [Finset.coe_insert]
        refine hP.2.insert ?_
        intro j hj _
        have hdis : Disjoint (edges i) (edges j) := by
          rw [Finset.disjoint_left]
          intro x hx hx'
          have := hi hx
          rw [Finset.mem_sdiff] at this
          exact this.2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_coe.mp hj, hx'⟩)
        exact ⟨hdis, hdis.symm⟩
    have := hmax (insert i P) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩)
    rw [Finset.card_insert_of_notMem hiP] at this
    omega
