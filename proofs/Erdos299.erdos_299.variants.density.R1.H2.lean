import OMAReductions.R_Erdos299_erdos_299_variants_density_R1

theorem OMA.solution : OMA.R_Erdos299_erdos_299_variants_density_R1.H2 := by
  intro A w r hf k
  induction k with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨T, hT, hs⟩ := ih
    obtain ⟨N, hN, S, hS, hr⟩ := Filter.frequently_atTop.mp hf (T.sup id + 1)
    refine ⟨T ∪ S, by rw [Finset.coe_union]; exact Set.union_subset hT fun x hx => (hS hx).1, ?_⟩
    rw [Finset.sum_union (Finset.disjoint_left.2 fun x hx h => by
      have : x ≤ T.sup id := Finset.le_sup (f := id) hx
      have : N ≤ x := (hS h).2
      omega), hs, hr]
    push_cast; ring
