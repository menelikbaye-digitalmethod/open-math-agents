import OMAReductions.R_Erdos101_erdos_101_R5_H2_R6

/-! Step Erdos101.erdos_101.R5.H2.R6.H1: greedy strong induction. Pick p ∈ W, recurse on the points
sharing no f1/f2/f3 value with p, then add p back. The removed points lie in three fibers through
p of size ≤ 3 that pairwise meet in p, so at most 7 are removed. -/

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R6.H1 := by
  intro V f1 f2 f3 h
  suffices ∀ W ⊆ V, ∃ X ⊆ W, W.card ≤ 7 * X.card ∧ Set.InjOn f1 X ∧ Set.InjOn f2 X ∧ Set.InjOn f3 X from this V subset_rfl
  intro W
  induction W using strongInduction with | H W ih =>
  intro hW
  obtain rfl | ⟨p, hp⟩ := W.eq_empty_or_nonempty
  · exact ⟨∅, by simp⟩
  obtain ⟨X, hX, hc, i⟩ := ih (W.filter fun q => ¬(f1 q = f1 p ∨ f2 q = f2 p ∨ f3 q = f3 p)) (filter_ssubset.2 ⟨p, hp, by simp⟩) ((filter_subset _ _).trans hW)
  have hpX : p ∉ X := fun h => by simpa using (mem_filter.1 (hX h)).2
  have := card_filter_add_card_filter_not (s := W) fun q => f1 q = f1 p ∨ f2 q = f2 p ∨ f3 q = f3 p
  have := h p (hW hp)
  have e (g : _ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : (W.filter fun q => g q = g p).card ≤ (V.filter fun q => g q = g p).card := card_le_card (filter_subset_filter _ hW)
  have := e f1; have := e f2; have := e f3
  have := card_union_add_card_inter (W.filter fun q => f1 q = f1 p) (W.filter fun q => f2 q = f2 p)
  have := card_union_add_card_inter ((W.filter fun q => f1 q = f1 p) ∪ W.filter fun q => f2 q = f2 p) (W.filter fun q => f3 q = f3 p)
  have : 0 < ((W.filter fun q => f1 q = f1 p) ∩ W.filter fun q => f2 q = f2 p).card := card_pos.2 ⟨p, by simp [hp]⟩
  have : 0 < (((W.filter fun q => f1 q = f1 p) ∪ W.filter fun q => f2 q = f2 p) ∩ W.filter fun q => f3 q = f3 p).card := card_pos.2 ⟨p, by simp [hp]⟩
  rw [filter_or, filter_or, ← union_assoc] at *
  refine ⟨insert p X, insert_subset hp (hX.trans (filter_subset _ _)), by rw [card_insert_of_notMem hpX]; omega, ?_⟩
  simp only [coe_insert, Set.injOn_insert hpX]
  refine ⟨⟨i.1, ?_⟩, ⟨i.2.1, ?_⟩, i.2.2, ?_⟩ <;> rintro ⟨x, hx, e⟩ <;> exact (mem_filter.1 (hX hx)).2 (by simp [e])
