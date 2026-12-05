import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3_H3_R2_H2_R1

open scoped Classical in
theorem OMAsup_main (η : ℝ) (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (α β : Type) [Fintype α] [Fintype β] (E : Finset α)
      (a b h : β → α), N ≤ Fintype.card α →
      (∀ e, a e ∈ E) →
      Function.Injective (fun e => (a e, b e)) →
      Function.Injective (fun e => (a e, h e)) →
      Function.Injective (fun e => (b e, h e)) →
      η * (Fintype.card α : ℝ)^2 ≤ Fintype.card β →
      ∃ D : Finset β, c * (Fintype.card α : ℝ)^2 ≤ D.card ∧
        ∀ e ∈ D, c * Fintype.card α ≤
          ((Finset.univ.filter (fun p : ↥E =>
            (∃ j, a j = p.val ∧ b j = b e) ∧
            (∃ j, a j = p.val ∧ h j = h e))).card : ℝ) := by
  have hτ := SimpleGraph.triangleRemovalBound_pos (show (0 : ℝ) < η / 9 by positivity)
  generalize hτe : SimpleGraph.triangleRemovalBound (η / 9) = τ at hτ
  refine ⟨τ, hτ, 0, ?_⟩
  intro α β _ _ E a b h _ haE hab hah hbh hbig
  obtain ⟨s, hs0, hs1, hs2⟩ : ∃ s : β → Fin 3 → α,
      (∀ e, s e 0 = a e) ∧ (∀ e, s e 1 = b e) ∧ (∀ e, s e 2 = h e) :=
    ⟨fun e i => if i = 0 then a e else if i = 1 then b e else h e,
      fun e => by simp, fun e => by simp, fun e => by simp⟩
  have key : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by
    intro k
    fin_cases k <;> simp
  have n01 : (0 : Fin 3) ≠ 1 := by decide
  have n02 : (0 : Fin 3) ≠ 2 := by decide
  have n12 : (1 : Fin 3) ≠ 2 := by decide
  have hsel : ∀ (e e' : β) (i i' : Fin 3), i ≠ i' → s e i = s e' i → s e i' = s e' i' →
      e = e' := by
    intro e e' i i' hne h1 h2
    rcases key i with rfl | rfl | rfl <;> rcases key i' with rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [hs0, hs0] at h1; rw [hs1, hs1] at h2
      exact hab (show (a e, b e) = (a e', b e') by rw [h1, h2])
    · rw [hs0, hs0] at h1; rw [hs2, hs2] at h2
      exact hah (show (a e, h e) = (a e', h e') by rw [h1, h2])
    · rw [hs1, hs1] at h1; rw [hs0, hs0] at h2
      exact hab (show (a e, b e) = (a e', b e') by rw [h1, h2])
    · exact absurd rfl hne
    · rw [hs1, hs1] at h1; rw [hs2, hs2] at h2
      exact hbh (show (b e, h e) = (b e', h e') by rw [h1, h2])
    · rw [hs2, hs2] at h1; rw [hs0, hs0] at h2
      exact hah (show (a e, h e) = (a e', h e') by rw [h1, h2])
    · rw [hs2, hs2] at h1; rw [hs1, hs1] at h2
      exact hbh (show (b e, h e) = (b e', h e') by rw [h1, h2])
    · exact absurd rfl hne
  let G : SimpleGraph (α × Fin 3) :=
    SimpleGraph.fromRel (fun u v : α × Fin 3 => ∃ e, u.1 = s e u.2 ∧ v.1 = s e v.2)
  have hadj : ∀ u v : α × Fin 3,
      G.Adj u v ↔ u ≠ v ∧ ∃ e, u.1 = s e u.2 ∧ v.1 = s e v.2 := by
    intro u v
    simp only [G, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hne, ⟨e, hu, hv⟩ | ⟨e, hv, hu⟩⟩ <;> exact ⟨hne, e, hu, hv⟩
    · rintro ⟨hne, e, hu, hv⟩
      exact ⟨hne, Or.inl ⟨e, hu, hv⟩⟩
  have hadj2 : ∀ u v : α × Fin 3, G.Adj u v → u.2 ≠ v.2 := by
    intro u v huv h2
    obtain ⟨hne, e, hu, hv⟩ := (hadj u v).1 huv
    exact hne (Prod.ext (by rw [hu, hv, h2]) h2)
  let tri : β → Finset (α × Fin 3) :=
    fun e => Finset.univ.image (fun i : Fin 3 => (s e i, i))
  have hmem : ∀ e (u : α × Fin 3), u ∈ tri e ↔ u.1 = s e u.2 := by
    intro e u
    simp only [tri, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      rfl
    · intro hu
      exact ⟨u.2, Prod.ext hu.symm rfl⟩
  have htri_inj : Function.Injective tri := by
    intro e e' hee
    have h0 : ((s e 0, 0) : α × Fin 3) ∈ tri e' := by
      rw [← hee]; exact (hmem e _).2 rfl
    have h1 : ((s e 1, 1) : α × Fin 3) ∈ tri e' := by
      rw [← hee]; exact (hmem e _).2 rfl
    exact hsel e e' 0 1 n01 ((hmem e' _).1 h0) ((hmem e' _).1 h1)
  have hfar : G.FarFromTriangleFree (η / 9) := by
    apply SimpleGraph.farFromTriangleFree_of_disjoint_triangles (Finset.univ.image tri)
    · intro S hS
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hS
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
      constructor
      · intro x hx y hy hxy
        rw [Finset.mem_coe] at hx hy
        exact (hadj x y).2 ⟨hxy, e, (hmem e x).1 hx, (hmem e y).1 hy⟩
      · show (Finset.univ.image (fun i : Fin 3 => (s e i, i))).card = 3
        rw [Finset.card_image_of_injective _ (fun i j hij => (Prod.ext_iff.1 hij).2),
          Finset.card_univ, Fintype.card_fin]
    · intro S hS S' hS' hne
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hS)
      obtain ⟨e', _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hS')
      intro x hx y hy
      by_contra hxy
      simp only [Set.mem_inter_iff, Finset.mem_coe] at hx hy
      have hx1 := (hmem e x).1 hx.1
      have hx2 := (hmem e' x).1 hx.2
      have hy1 := (hmem e y).1 hy.1
      have hy2 := (hmem e' y).1 hy.2
      have h2 : x.2 ≠ y.2 := by
        intro h2
        exact hxy (Prod.ext (by rw [hx1, hy1, h2]) h2)
      have hee : e = e' := hsel e e' x.2 y.2 h2 (hx1.symm.trans hx2) (hy1.symm.trans hy2)
      exact hne (by rw [hee])
    · rw [Finset.card_image_of_injective _ htri_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
      have e9 : η / 9 * (((Fintype.card α * 3) ^ 2 : ℕ) : ℝ) =
          η * (Fintype.card α : ℝ) ^ 2 := by
        push_cast; ring
      rw [e9]; exact hbig
  have hB : τ * ((Fintype.card α : ℝ) * 3) ^ 3 ≤ ((G.cliqueFinset 3).card : ℝ) := by
    have hh := hfar.le_card_cliqueFinset
    rw [hτe, Fintype.card_prod, Fintype.card_fin] at hh
    push_cast at hh
    exact hh
  obtain ⟨F, hF⟩ : ∃ F : β → Finset ↥E, ∀ e, F e = Finset.univ.filter (fun p : ↥E =>
      (∃ j, a j = p.val ∧ b j = b e) ∧ (∃ j, a j = p.val ∧ h j = h e)) :=
    ⟨_, fun _ => rfl⟩
  have hFmem : ∀ e (p : ↥E), p ∈ F e ↔
      (∃ j, a j = p.val ∧ b j = b e) ∧ (∃ j, a j = p.val ∧ h j = h e) := by
    intro e p
    rw [hF e, Finset.mem_filter]
    exact ⟨fun hh => hh.2, fun hh => ⟨Finset.mem_univ _, hh⟩⟩
  let g : (Σ _ : β, ↥E) → Finset (α × Fin 3) :=
    fun z => {((z.2 : α), 0), (b z.1, 1), (h z.1, 2)}
  have hsub : G.cliqueFinset 3 ⊆ ((Finset.univ : Finset β).sigma F).image g := by
    intro S hS
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hS
    obtain ⟨hclq, hcard⟩ := hS
    have htag : Set.InjOn Prod.snd (S : Set (α × Fin 3)) := by
      intro u hu v hv huv
      by_contra hne
      exact hadj2 u v (hclq hu hv hne) huv
    have himg : S.image Prod.snd = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn htag, hcard, Fintype.card_fin]
    have hex : ∀ i : Fin 3, ∃ u ∈ S, u.2 = i := by
      intro i
      have hi : i ∈ S.image Prod.snd := by rw [himg]; exact Finset.mem_univ _
      obtain ⟨u, hu, hui⟩ := Finset.mem_image.1 hi
      exact ⟨u, hu, hui⟩
    obtain ⟨⟨x1, x2⟩, hx, hx2⟩ := hex 0
    obtain ⟨⟨y1, y2⟩, hy, hy2⟩ := hex 1
    obtain ⟨⟨z1, z2⟩, hz, hz2⟩ := hex 2
    have hx2' : x2 = 0 := hx2
    have hy2' : y2 = 1 := hy2
    have hz2' : z2 = 2 := hz2
    subst hx2' hy2' hz2'
    obtain ⟨_, e1, h1x, h1y⟩ :=
      (hadj _ _).1 (hclq hx hy (fun hh => n01 (Prod.ext_iff.1 hh).2))
    obtain ⟨_, e2, h2x, h2z⟩ :=
      (hadj _ _).1 (hclq hx hz (fun hh => n02 (Prod.ext_iff.1 hh).2))
    obtain ⟨_, e3, h3y, h3z⟩ :=
      (hadj _ _).1 (hclq hy hz (fun hh => n12 (Prod.ext_iff.1 hh).2))
    have hx1 : x1 = a e1 := h1x.trans (hs0 e1)
    have hy1 : y1 = b e1 := h1y.trans (hs1 e1)
    have hx1' : x1 = a e2 := h2x.trans (hs0 e2)
    have hz1 : z1 = h e2 := h2z.trans (hs2 e2)
    have hy3 : y1 = b e3 := h3y.trans (hs1 e3)
    have hz3 : z1 = h e3 := h3z.trans (hs2 e3)
    have hS3 : S = {(x1, 0), (y1, 1), (z1, 2)} := by
      apply Finset.Subset.antisymm
      · intro u hu
        rcases key u.2 with k0 | k1 | k2
        · have hux : u = (x1, 0) := htag hu hx k0
          rw [hux]; simp
        · have huy : u = (y1, 1) := htag hu hy k1
          rw [huy]; simp
        · have huz : u = (z1, 2) := htag hu hz k2
          rw [huz]; simp
      · intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact hx
        · exact hy
        · exact hz
    have hxE : x1 ∈ E := by rw [hx1]; exact haE e1
    refine Finset.mem_image.2 ⟨⟨e3, ⟨x1, hxE⟩⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _,
      (hFmem e3 ⟨x1, hxE⟩).2 ⟨⟨e1, hx1.symm, hy1.symm.trans hy3⟩,
        ⟨e2, hx1'.symm, hz1.symm.trans hz3⟩⟩⟩, ?_⟩
    show ({(x1, 0), (b e3, 1), (h e3, 2)} : Finset (α × Fin 3)) = S
    rw [← hy3, ← hz3]
    exact hS3.symm
  have hcount : ((G.cliqueFinset 3).card : ℝ) ≤ ∑ e : β, ((F e).card : ℝ) := by
    have h1 : (G.cliqueFinset 3).card ≤ ∑ e : β, (F e).card :=
      (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (Finset.card_sigma _ _).le)
    exact_mod_cast h1
  have hFle : ∀ e, ((F e).card : ℝ) ≤ (Fintype.card α : ℝ) := by
    intro e
    have h1 : (F e).card ≤ Fintype.card ↥E := Finset.card_le_univ _
    have h2 : Fintype.card ↥E ≤ Fintype.card α := by
      rw [Fintype.card_coe]; exact Finset.card_le_univ _
    exact_mod_cast h1.trans h2
  have hβ : (Fintype.card β : ℝ) ≤ (Fintype.card α : ℝ) * (Fintype.card α : ℝ) := by
    have h1 := Fintype.card_le_of_injective _ hab
    rw [Fintype.card_prod] at h1
    exact_mod_cast h1
  obtain ⟨D, hD⟩ : ∃ D : Finset β, D = Finset.univ.filter
      (fun e => τ * (Fintype.card α : ℝ) ≤ ((F e).card : ℝ)) := ⟨_, rfl⟩
  have hsum : ∑ e : β, ((F e).card : ℝ) ≤
      (D.card : ℝ) * (Fintype.card α : ℝ) +
        (Fintype.card β : ℝ) * (τ * (Fintype.card α : ℝ)) := by
    rw [hD]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun e => τ * (Fintype.card α : ℝ) ≤ ((F e).card : ℝ))]
    have h1 := Finset.sum_le_card_nsmul
      (Finset.univ.filter (fun e => τ * (Fintype.card α : ℝ) ≤ ((F e).card : ℝ)))
      (fun e => ((F e).card : ℝ)) (Fintype.card α : ℝ) (fun e _ => hFle e)
    have h2 := Finset.sum_le_card_nsmul
      (Finset.univ.filter (fun e => ¬ τ * (Fintype.card α : ℝ) ≤ ((F e).card : ℝ)))
      (fun e => ((F e).card : ℝ)) (τ * (Fintype.card α : ℝ))
      (fun e he => le_of_lt (not_le.1 (Finset.mem_filter.1 he).2))
    rw [nsmul_eq_mul] at h1 h2
    have h3 : ((Finset.univ.filter
        (fun e => ¬ τ * (Fintype.card α : ℝ) ≤ ((F e).card : ℝ))).card : ℝ) ≤
        (Fintype.card β : ℝ) := by
      exact_mod_cast Finset.card_le_univ _
    have h4 : (0 : ℝ) ≤ τ * (Fintype.card α : ℝ) := by positivity
    have h5 := mul_le_mul_of_nonneg_right h3 h4
    linarith
  refine ⟨D, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
    · rw [h0]; simp
    · by_contra hlt
      rw [not_le] at hlt
      have hn : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hpos
      have hX : 0 < τ * (Fintype.card α : ℝ) ^ 3 := mul_pos hτ (pow_pos hn 3)
      have k1 := mul_lt_mul_of_pos_right hlt hn
      have k2 : τ * ((Fintype.card α : ℝ) * 3) ^ 3 =
          27 * (τ * (Fintype.card α : ℝ) ^ 3) := by ring
      have k3 : (Fintype.card β : ℝ) * (τ * (Fintype.card α : ℝ)) ≤
          (Fintype.card α : ℝ) * (Fintype.card α : ℝ) * (τ * (Fintype.card α : ℝ)) :=
        mul_le_mul_of_nonneg_right hβ (by positivity)
      have k4 : (Fintype.card α : ℝ) * (Fintype.card α : ℝ) * (τ * (Fintype.card α : ℝ)) =
          τ * (Fintype.card α : ℝ) ^ 3 := by ring
      have k5 : τ * (Fintype.card α : ℝ) ^ 2 * (Fintype.card α : ℝ) =
          τ * (Fintype.card α : ℝ) ^ 3 := by ring
      rw [k2] at hB
      rw [k4] at k3
      rw [k5] at k1
      linarith
  · intro e he
    rw [hD] at he
    rw [← hF e]
    exact (Finset.mem_filter.1 he).2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3_H3_R2_H2_R1.H1 := by
  intro η hη
  exact OMAsup_main η hη
