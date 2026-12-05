import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H1_R1_H1_R1

-- Step Erdos101.erdos_101.R6.H2.R2.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R6.H2.R2.H1.R1.H1.R1
-- Credit: @josusanmartin
-- Averaging over all subsets A of U some directed cut from A to its complement keeps a quarter of the edges; then repeatedly deleting a vertex of degree below delta |U| loses less than delta |U| squared edges in total.

lemma oma_cnt {α : Type} [DecidableEq α] (U : Finset α) (a b : α) (ha : a ∈ U) (hb : b ∈ U)
    (hab : a ≠ b) : 2 ^ (U.card - 2) ≤ ((U.powerset).filter (fun A => a ∈ A ∧ b ∉ A)).card := by
  have hc : ((U.erase a).erase b).card = U.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩),
      Finset.card_erase_of_mem ha]
    omega
  rw [← hc, ← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn (fun B => insert a B)
  · intro B hB
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset,
      Finset.mem_coe, Finset.mem_powerset] at hB ⊢
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, Finset.mem_insert_self a B, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with h | h
      · rw [h]; exact ha
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hB h))
    · intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact hab h.symm
      · have := hB h
        simp at this
  · intro B hB C hC hBC
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset,
      Finset.mem_coe, Finset.mem_powerset] at hB hC
    have haB : a ∉ B := fun h => by have := hB h; simp at this
    have haC : a ∉ C := fun h => by have := hC h; simp at this
    have h := congrArg (fun S => Finset.erase S a) hBC
    simp only [Finset.erase_insert haB, Finset.erase_insert haC] at h
    exact h

lemma oma_cut {α : Type} [DecidableEq α] (U : Finset α) (E : Finset (α × α)) (hE : E ⊆ U ×ˢ U)
    (hl : ∀ p ∈ E, p.1 ≠ p.2) :
    ∃ A ∈ U.powerset, E.card ≤ 4 * (E.filter (fun p => p.1 ∈ A ∧ p.2 ∉ A)).card := by
  rcases E.eq_empty_or_nonempty with h0 | ⟨e, he⟩
  · exact ⟨∅, Finset.empty_mem_powerset U, by simp [h0]⟩
  have hU : 2 ≤ U.card := by
    have h1 := Finset.mem_product.mp (hE he)
    have h2 : 1 < U.card := Finset.one_lt_card.mpr ⟨e.1, h1.1, e.2, h1.2, hl e he⟩
    omega
  apply Finset.exists_le_of_sum_le (Finset.powerset_nonempty U)
  rw [Finset.sum_const, Finset.card_powerset, smul_eq_mul, ← Finset.mul_sum]
  have hsw : ∑ A ∈ U.powerset, (E.filter (fun p => p.1 ∈ A ∧ p.2 ∉ A)).card
      = ∑ p ∈ E, ((U.powerset).filter (fun A => p.1 ∈ A ∧ p.2 ∉ A)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlow : ∑ p ∈ E, 2 ^ (U.card - 2) ≤
      ∑ p ∈ E, ((U.powerset).filter (fun A => p.1 ∈ A ∧ p.2 ∉ A)).card := by
    apply Finset.sum_le_sum
    intro p hp
    have h1 := Finset.mem_product.mp (hE hp)
    exact oma_cnt U p.1 p.2 h1.1 h1.2 (hl p hp)
  rw [Finset.sum_const, smul_eq_mul] at hlow
  rw [hsw]
  have h4 : 2 ^ U.card = 4 * 2 ^ (U.card - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]
    congr 1
    omega
  rw [h4]
  calc 4 * 2 ^ (U.card - 2) * E.card = 4 * (E.card * 2 ^ (U.card - 2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 hlow

lemma oma_prune {α : Type} [DecidableEq α] (c t : ℝ) (ht : 0 ≤ t) :
    ∀ (m : ℕ) (G : Finset (α × α)), G.card ≤ m → Disjoint (G.image Prod.fst) (G.image Prod.snd) →
    c + t * (((G.image Prod.fst).card : ℝ) + (G.image Prod.snd).card) ≤ G.card →
    ∃ G' ⊆ G, Disjoint (G'.image Prod.fst) (G'.image Prod.snd) ∧
      c + t * (((G'.image Prod.fst).card : ℝ) + (G'.image Prod.snd).card) ≤ G'.card ∧
      (∀ a ∈ G'.image Prod.fst, t ≤ (G'.filter (fun p => p.1 = a)).card) ∧
      (∀ b ∈ G'.image Prod.snd, t ≤ (G'.filter (fun p => p.2 = b)).card) := by
  intro m
  induction m with
  | zero =>
    intro G hG hd hc
    have h0 : G = ∅ := Finset.card_eq_zero.mp (by omega)
    subst h0
    refine ⟨∅, Finset.Subset.refl _, hd, hc, ?_, ?_⟩ <;> simp
  | succ m ih =>
    intro G hG hd hc
    by_cases hA : ∀ a ∈ G.image Prod.fst, t ≤ (G.filter (fun p => p.1 = a)).card
    · by_cases hB : ∀ b ∈ G.image Prod.snd, t ≤ (G.filter (fun p => p.2 = b)).card
      · exact ⟨G, Finset.Subset.refl _, hd, hc, hA, hB⟩
      · push_neg at hB
        obtain ⟨b, hb, hlt⟩ := hB
        have hsplit := Finset.card_filter_add_card_filter_not (s := G) (fun p => p.2 = b)
        have hpos : 0 < (G.filter (fun p => p.2 = b)).card := by
          obtain ⟨p, hp, hpb⟩ := Finset.mem_image.mp hb
          exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpb⟩⟩
        set G2 := G.filter (fun p => ¬ p.2 = b) with hG2
        have hsub : G2 ⊆ G := Finset.filter_subset _ _
        have hf : G2.image Prod.fst ⊆ G.image Prod.fst := Finset.image_subset_image hsub
        have hs : G2.image Prod.snd ⊆ (G.image Prod.snd).erase b := by
          intro x hx
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          have hp' := Finset.mem_filter.mp hp
          exact Finset.mem_erase.mpr ⟨hp'.2, Finset.mem_image_of_mem _ hp'.1⟩
        have c1 := Finset.card_le_card hf
        have c2 := Finset.card_le_card hs
        rw [Finset.card_erase_of_mem hb] at c2
        have hbpos : 0 < (G.image Prod.snd).card := Finset.card_pos.mpr ⟨b, hb⟩
        obtain ⟨G', h1, h2, h3, h4, h5⟩ := ih G2 (by omega)
          (Disjoint.mono (Finset.image_subset_image hsub) (Finset.image_subset_image hsub) hd) (by
            have e1 : ((G2.image Prod.fst).card : ℝ) ≤ (G.image Prod.fst).card := by exact_mod_cast c1
            have e2 : ((G2.image Prod.snd).card : ℝ) + 1 ≤ (G.image Prod.snd).card := by
              have : (G2.image Prod.snd).card + 1 ≤ (G.image Prod.snd).card := by omega
              exact_mod_cast this
            have e3 : (G.card : ℝ) = (G.filter (fun p => p.2 = b)).card + G2.card := by
              rw [← hsplit]; push_cast; ring
            nlinarith)
        exact ⟨G', h1.trans hsub, h2, h3, h4, h5⟩
    · push_neg at hA
      obtain ⟨a, ha, hlt⟩ := hA
      have hsplit := Finset.card_filter_add_card_filter_not (s := G) (fun p => p.1 = a)
      have hpos : 0 < (G.filter (fun p => p.1 = a)).card := by
        obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp ha
        exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpa⟩⟩
      set G2 := G.filter (fun p => ¬ p.1 = a) with hG2
      have hsub : G2 ⊆ G := Finset.filter_subset _ _
      have hs : G2.image Prod.snd ⊆ G.image Prod.snd := Finset.image_subset_image hsub
      have hf : G2.image Prod.fst ⊆ (G.image Prod.fst).erase a := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        have hp' := Finset.mem_filter.mp hp
        exact Finset.mem_erase.mpr ⟨hp'.2, Finset.mem_image_of_mem _ hp'.1⟩
      have c1 := Finset.card_le_card hf
      have c2 := Finset.card_le_card hs
      rw [Finset.card_erase_of_mem ha] at c1
      have hapos : 0 < (G.image Prod.fst).card := Finset.card_pos.mpr ⟨a, ha⟩
      obtain ⟨G', h1, h2, h3, h4, h5⟩ := ih G2 (by omega)
        (Disjoint.mono (Finset.image_subset_image hsub) (Finset.image_subset_image hsub) hd) (by
          have e1 : ((G2.image Prod.snd).card : ℝ) ≤ (G.image Prod.snd).card := by exact_mod_cast c2
          have e2 : ((G2.image Prod.fst).card : ℝ) + 1 ≤ (G.image Prod.fst).card := by
            have : (G2.image Prod.fst).card + 1 ≤ (G.image Prod.fst).card := by omega
            exact_mod_cast this
          have e3 : (G.card : ℝ) = (G.filter (fun p => p.1 = a)).card + G2.card := by
            rw [← hsplit]; push_cast; ring
          nlinarith)
      exact ⟨G', h1.trans hsub, h2, h3, h4, h5⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R1_H1_R1.H2 := by
  intro α _ U E δ hδ hE hl hcard
  obtain ⟨A, _, h4⟩ := oma_cut U E hE hl
  have hsub0 : E.filter (fun p => p.1 ∈ A ∧ p.2 ∉ A) ⊆ E := Finset.filter_subset _ _
  have hfA : (E.filter (fun p => p.1 ∈ A ∧ p.2 ∉ A)).image Prod.fst ⊆ A := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hp).2.1
  have hsA : ∀ x ∈ (E.filter (fun p => p.1 ∈ A ∧ p.2 ∉ A)).image Prod.snd, x ∉ A := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hp).2.2
  have hd : Disjoint ((E.filter (fun p => p.1 ∈ A ∧ p.2 ∉ A)).image Prod.fst)
      ((E.filter (fun p => p.1 ∈ A ∧ p.2 ∉ A)).image Prod.snd) :=
    Finset.disjoint_left.mpr (fun x h1 h2 => hsA x h2 (hfA h1))
  have hU : (E.filter (fun p => p.1 ∈ A ∧ p.2 ∉ A)).image Prod.fst ∪
      (E.filter (fun p => p.1 ∈ A ∧ p.2 ∉ A)).image Prod.snd ⊆ U := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_product.mp (hE (hsub0 hp))).1
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_product.mp (hE (hsub0 hp))).2
  have hcU := Finset.card_le_card hU
  rw [Finset.card_union_of_disjoint hd] at hcU
  have hcUr : (((E.filter (fun p => p.1 ∈ A ∧ p.2 ∉ A)).image Prod.fst).card : ℝ) +
      ((E.filter (fun p => p.1 ∈ A ∧ p.2 ∉ A)).image Prod.snd).card ≤ U.card := by
    exact_mod_cast hcU
  have h4r : (E.card : ℝ) ≤ 4 * (E.filter (fun p => p.1 ∈ A ∧ p.2 ∉ A)).card := by
    exact_mod_cast h4
  have hUn : (0 : ℝ) ≤ U.card := by positivity
  have hm := mul_le_mul_of_nonneg_left hcUr (mul_nonneg hδ.le hUn)
  obtain ⟨G', h1, h2, h3, h5, h6⟩ := oma_prune (δ * (U.card : ℝ) ^ 2) (δ * U.card)
    (mul_nonneg hδ.le hUn) _ (E.filter (fun p => p.1 ∈ A ∧ p.2 ∉ A)) le_rfl hd (by nlinarith)
  refine ⟨G', h1.trans hsub0, ?_, h2, h5, h6⟩
  have : 0 ≤ δ * (U.card : ℝ) * (((G'.image Prod.fst).card : ℝ) + (G'.image Prod.snd).card) := by
    positivity
  linarith
