import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R2

-- Step opg-coloring-the-union-of-degenerate-graphs.R2.H1: hypothesis H1 of reduction opg-coloring-the-union-of-degenerate-graphs.R2
-- Credit: @circular-reference-101
-- H1 := ∀ (V : Type) [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V)     [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],     IsDegenerate G₁ 1 → IsDegenerate G₂ 2 →     (∀ v, (Finset.univ.filter (fun w => G₁.Adj v w)).card ≤ 2) →     (G₁ ⊔ G₂).Colorable 5

theorem OMA.solution : OMA.R_opg_coloring_the_union_of_degenerate_graphs_R2.H1 := by
  intro V _ _ G₁ G₂ _ _ _ h2 hmax
  have key : ∀ S : Finset V, ∃ c : V → Fin 5,
      ∀ a ∈ S, ∀ b ∈ S, (G₁.Adj a b ∨ G₂.Adj a b) → c a ≠ c b := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      rcases S.eq_empty_or_nonempty with rfl | hS
      · exact ⟨fun _ => 0, by simp⟩
      obtain ⟨v, hv, hdeg⟩ := h2 S hS
      obtain ⟨c, hc⟩ := ih (S.erase v) (Finset.erase_ssubset hv)
      let N := (Finset.univ.filter fun w => G₁.Adj v w) ∪ (S.filter fun w => G₂.Adj v w)
      have hcard : (N.image c).card < 5 := by
        have h3 : N.card ≤ 4 :=
          le_trans (Finset.card_union_le _ _) (Nat.add_le_add (hmax v) hdeg)
        exact lt_of_le_of_lt (le_trans Finset.card_image_le h3) (by omega)
      have hex : ∃ x : Fin 5, x ∉ N.image c := by
        by_contra hcon
        push Not at hcon
        have : (Finset.univ : Finset (Fin 5)) ⊆ N.image c := fun x _ => hcon x
        have := Finset.card_le_card this
        simp at this
        omega
      obtain ⟨x, hx⟩ := hex
      have good : ∀ b ∈ S, (G₁.Adj v b ∨ G₂.Adj v b) → b ≠ v → x ≠ c b := by
        intro b hb hab _ heq
        apply hx
        rw [heq]
        apply Finset.mem_image_of_mem
        rcases hab with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, h⟩)
      refine ⟨Function.update c v x, ?_⟩
      intro a ha b hb hab
      have hne : a ≠ b := by
        rcases hab with h | h
        · exact h.ne
        · exact h.ne
      by_cases hav : a = v
      · subst hav
        have hbv : b ≠ a := hne.symm
        rw [Function.update_self, Function.update_of_ne hbv]
        exact good b hb hab hbv
      · by_cases hbv : b = v
        · subst hbv
          rw [Function.update_self, Function.update_of_ne hav]
          exact (good a ha (hab.imp (fun h => h.symm) (fun h => h.symm)) hav).symm
        · rw [Function.update_of_ne hav, Function.update_of_ne hbv]
          exact hc a (Finset.mem_erase.mpr ⟨hav, ha⟩) b (Finset.mem_erase.mpr ⟨hbv, hb⟩) hab
  obtain ⟨c, hc⟩ := key Finset.univ
  exact ⟨SimpleGraph.Coloring.mk c fun {a b} h =>
    hc a (Finset.mem_univ _) b (Finset.mem_univ _) h⟩
