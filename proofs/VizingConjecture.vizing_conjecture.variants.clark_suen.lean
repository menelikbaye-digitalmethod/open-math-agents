import FormalConjectures.Wikipedia.VizingConjecture

/-! Clark–Suen inequality `γ(G) γ(H) ≤ 2 γ(G □ H)` by double counting over cells of a minimum dominating set of `G`. -/

open SimpleGraph Finset

theorem OMA.solution : type_of% @VizingConjecture.vizing_conjecture.variants.clark_suen := by
  intro α β _ _ _ _ G H
  classical
  obtain ⟨D, hD, hDc⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  obtain ⟨U, hU, hUc⟩ := exists_isNDominatingSet_dominationNumber G
  have hc : ∀ x, ∃ u, u ∈ U ∧ (x = u ∨ G.Adj x u) := fun x =>
    (hU x).elim (fun h => ⟨x, mem_coe.1 h, .inl rfl⟩) fun ⟨w, hw, h⟩ => ⟨w, mem_coe.1 hw, .inr h⟩
  choose c hcU hcA using hc
  let P (u : α) : Finset β := (D.filter (c ·.1 = u)).image Prod.snd
  let Q (u : α) : Finset β := univ.filter fun y => y ∉ P u ∧ ∀ z ∈ P u, ¬ H.Adj y z
  have s1 (u : α) : H.dominationNumber ≤ (P u).card + (Q u).card :=
    (dominationNumber_le_of_isDominating H (P u ∪ Q u) fun y => by
      by_cases h1 : y ∈ P u
      · exact .inl (by simp [h1])
      · by_cases h2 : ∃ z ∈ P u, H.Adj y z
        · obtain ⟨z, hz, h⟩ := h2; exact .inr ⟨z, by simp [hz], h⟩
        · exact .inl (by simp [Q, h1]; exact fun z hz h => h2 ⟨z, hz, h⟩)).trans (card_union_le _ _)
  have s2 : ∑ u ∈ U, (P u).card ≤ D.card :=
    (sum_le_sum fun _ _ => card_image_le).trans (card_eq_sum_card_fiberwise fun p _ => hcU p.1).ge
  have s3 (y : β) : (U.filter (y ∈ Q ·)).card ≤ (D.filter (·.2 = y)).card := by
    set F := D.filter (·.2 = y)
    set T := U.filter (y ∈ Q ·)
    have hdom : G.IsDominating (↑(F.image Prod.fst ∪ (U \ T)) : Set α) := fun x => by
      by_cases hx : c x ∈ T
      · obtain ⟨hyP, hyA⟩ := (mem_filter.1 (mem_filter.1 hx).2).2
        rcases hD (x, y) with h | ⟨⟨w, z⟩, hw, hadj⟩
        · exact (hyP (mem_image.2 ⟨(x, y), mem_filter.2 ⟨mem_coe.1 h, rfl⟩, rfl⟩)).elim
        · rcases boxProd_adj.1 hadj with ⟨hxw, hyz⟩ | ⟨hyz, hxw⟩
          · exact .inr ⟨w, mem_coe.2 (mem_union_left _ (mem_image.2
              ⟨(w, z), mem_filter.2 ⟨mem_coe.1 hw, hyz.symm⟩, rfl⟩)), hxw⟩
          · exact (hyA z (mem_image.2 ⟨(w, z), mem_filter.2 ⟨mem_coe.1 hw, congrArg c hxw.symm⟩, rfl⟩) hyz).elim
      · rcases hcA x with h | h
        · exact .inl (by rw [h]; exact mem_coe.2 (mem_union_right _ (mem_sdiff.2 ⟨hcU x, hx⟩)))
        · exact .inr ⟨c x, by simp [hcU x, hx], h⟩
    have := dominationNumber_le_of_isDominating G _ hdom
    have := card_union_le (F.image Prod.fst) (U \ T)
    have : (U \ T).card + T.card = U.card := card_sdiff_add_card_eq_card (filter_subset _ U)
    have : (F.image Prod.fst).card ≤ F.card := card_image_le
    omega
  have s4 : ∑ u ∈ U, (Q u).card ≤ D.card := by
    calc ∑ u ∈ U, (Q u).card
        = ∑ u ∈ U, (univ.filter (· ∈ Q u)).card := sum_congr rfl fun u _ => by simp
      _ = ∑ y : β, (U.filter (y ∈ Q ·)).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
      _ ≤ ∑ y : β, (D.filter (·.2 = y)).card := sum_le_sum fun y _ => s3 y
      _ = D.card := (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm
  have h1 := sum_le_sum (s := U) fun u _ => s1 u
  rw [sum_const, smul_eq_mul, sum_add_distrib, hUc] at h1
  rw [← hDc]; omega
