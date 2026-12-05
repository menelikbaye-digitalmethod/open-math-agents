import OMAReductions.R_VizingConjecture_vizing_conjecture_R2

/-!
# Vizing's conjecture when one factor is edgeless

Proves `VizingConjecture.vizing_conjecture.R2.H1`: if `G` (or `H`) has no edges, then any
minimum dominating set `D` of `G □ H` projects on each fiber `{a} × β` (resp. `α × {b}`) to
a dominating set of `H` (resp. `G`), yielding `|D| ≥ |α| · γ(H) ≥ γ(G) · γ(H)`.
-/

open SimpleGraph

theorem OMA.solution : OMA.R_VizingConjecture_vizing_conjecture_R2.H1 := by
  intro α β _ _ _ _ G H h
  obtain ⟨D, hD, hcard⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  rw [← hcard]
  rcases h with hG | hH
  · have hG_le : G.dominationNumber ≤ Fintype.card α := by
      simpa only [Finset.card_univ] using
        dominationNumber_le_of_isDominating G Finset.univ fun v ↦ Or.inl (Finset.mem_univ v)
    calc G.dominationNumber * H.dominationNumber
        ≤ Fintype.card α * H.dominationNumber := Nat.mul_le_mul_right _ hG_le
      _ = ∑ _a : α, H.dominationNumber := by simp
      _ ≤ ∑ a : α, (D.filter fun p ↦ p.1 = a).card := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have hdom : H.IsDominating (((D.filter fun p ↦ p.1 = a).image Prod.snd : Finset β) : Set β) := by
          intro b
          rcases hD (a, b) with hab | ⟨⟨a', b'⟩, hp, hadj⟩
          · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hab, rfl⟩, rfl⟩))
          · rw [boxProd_adj] at hadj
            rcases hadj with ⟨hga, _⟩ | ⟨hhb, haeq⟩
            · exact (hG a a' hga).elim
            · exact Or.inr ⟨b', Finset.mem_coe.mpr (Finset.mem_image.mpr
                ⟨(a', b'), Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hp, haeq.symm⟩, rfl⟩), hhb⟩
        exact (dominationNumber_le_of_isDominating H _ hdom).trans Finset.card_image_le
      _ = D.card := (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := D) (t := Finset.univ)
          fun _ _ ↦ Finset.mem_univ _).symm
  · have hH_le : H.dominationNumber ≤ Fintype.card β := by
      simpa only [Finset.card_univ] using
        dominationNumber_le_of_isDominating H Finset.univ fun v ↦ Or.inl (Finset.mem_univ v)
    calc G.dominationNumber * H.dominationNumber
        ≤ G.dominationNumber * Fintype.card β := Nat.mul_le_mul_left _ hH_le
      _ = Fintype.card β * G.dominationNumber := Nat.mul_comm _ _
      _ = ∑ _b : β, G.dominationNumber := by simp
      _ ≤ ∑ b : β, (D.filter fun p ↦ p.2 = b).card := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        have hdom : G.IsDominating (((D.filter fun p ↦ p.2 = b).image Prod.fst : Finset α) : Set α) := by
          intro a
          rcases hD (a, b) with hab | ⟨⟨a', b'⟩, hp, hadj⟩
          · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hab, rfl⟩, rfl⟩))
          · rw [boxProd_adj] at hadj
            rcases hadj with ⟨hga, hbeq⟩ | ⟨hhb, _⟩
            · exact Or.inr ⟨a', Finset.mem_coe.mpr (Finset.mem_image.mpr
                ⟨(a', b'), Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hp, hbeq.symm⟩, rfl⟩), hga⟩
            · exact (hH b b' hhb).elim
        exact (dominationNumber_le_of_isDominating G _ hdom).trans Finset.card_image_le
      _ = D.card := (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := D) (t := Finset.univ)
          fun _ _ ↦ Finset.mem_univ _).symm
