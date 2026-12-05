import OMAReductions.R_Erdos101_erdos_101_R7_H2_R3_H2_R1_H3_R1

open scoped Classical in
theorem OMAtr_main (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ,
    ∀ (α β : Type) (W : Finset α) (T : Finset β) (e : β → Finset α), M ≤ W.card →
      (∀ a ∈ T, e a ⊆ W ∧ (e a).card = 4) →
      (∀ a ∈ T, ∀ b ∈ T, ∀ p ∈ e a, ∀ q ∈ e a, p ≠ q → p ∈ e b → q ∈ e b → a = b) →
      ε * (W.card : ℝ) ^ 2 ≤ T.card →
      ∃ S : Finset (α × α × α), δ * (W.card : ℝ) ^ 3 ≤ S.card ∧
        ∀ v ∈ S,
          ∃ a ∈ T, ∃ b ∈ T, ∃ d ∈ T, a ≠ b ∧ b ≠ d ∧ d ≠ a ∧
            v.1 ≠ v.2.1 ∧ v.2.1 ≠ v.2.2 ∧ v.2.2 ≠ v.1 ∧
            v.1 ∈ e a ∧ v.2.1 ∈ e a ∧ v.2.1 ∈ e b ∧ v.2.2 ∈ e b ∧
            v.2.2 ∈ e d ∧ v.1 ∈ e d := by
  have hτ := SimpleGraph.triangleRemovalBound_pos hε
  generalize hτe : SimpleGraph.triangleRemovalBound ε = τ at hτ
  refine ⟨τ / 2, by positivity, ⌈128 / τ⌉₊, ?_⟩
  intro α β W T e hM h4 hlin hbig
  let G : SimpleGraph W :=
    SimpleGraph.fromRel (fun u v : W => ∃ a ∈ T, (u : α) ∈ e a ∧ (v : α) ∈ e a)
  have hadj : ∀ u v : W, G.Adj u v ↔ u ≠ v ∧ ∃ a ∈ T, (u : α) ∈ e a ∧ (v : α) ∈ e a := by
    intro u v
    simp only [G, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨h, ⟨a, ha, hu, hv⟩ | ⟨a, ha, hv, hu⟩⟩ <;> exact ⟨h, a, ha, hu, hv⟩
    · rintro ⟨h, a, ha, hu, hv⟩
      exact ⟨h, Or.inl ⟨a, ha, hu, hv⟩⟩
  -- a chosen triangle inside every block
  have hc : ∀ a : β, ∃ t : Finset α, a ∈ T → (t ⊆ e a ∧ t.card = 3) := by
    intro a
    by_cases ha : a ∈ T
    · obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq (s := e a) (n := 3)
        (by rw [(h4 a ha).2]; norm_num)
      exact ⟨t, fun _ => ⟨ht, htc⟩⟩
    · exact ⟨∅, fun h => absurd h ha⟩
  choose c hc using hc
  have hinj : Set.InjOn (fun a => (c a).subtype (· ∈ W)) (T : Set β) := by
    intro a ha b hb hab
    have ha' : a ∈ T := Finset.mem_coe.1 ha
    have hb' : b ∈ T := Finset.mem_coe.1 hb
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1
      (by rw [(hc a ha').2]; norm_num : 1 < (c a).card)
    have hpW : p ∈ W := (h4 a ha').1 ((hc a ha').1 hp)
    have hqW : q ∈ W := (h4 a ha').1 ((hc a ha').1 hq)
    have hab' : (c a).subtype (· ∈ W) = (c b).subtype (· ∈ W) := hab
    have hp2 : (⟨p, hpW⟩ : W) ∈ (c b).subtype (· ∈ W) := by
      rw [← hab']; exact Finset.mem_subtype.2 hp
    have hq2 : (⟨q, hqW⟩ : W) ∈ (c b).subtype (· ∈ W) := by
      rw [← hab']; exact Finset.mem_subtype.2 hq
    exact hlin a ha' b hb' p ((hc a ha').1 hp) q ((hc a ha').1 hq) hpq
      ((hc b hb').1 (Finset.mem_subtype.1 hp2)) ((hc b hb').1 (Finset.mem_subtype.1 hq2))
  have hfar : G.FarFromTriangleFree ε := by
    apply SimpleGraph.farFromTriangleFree_of_disjoint_triangles
      (T.image (fun a => (c a).subtype (· ∈ W)))
    · intro s hs
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
      constructor
      · intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_subtype] at hx hy
        exact (hadj x y).2 ⟨hxy, a, ha, (hc a ha).1 hx, (hc a ha).1 hy⟩
      · rw [Finset.card_subtype, Finset.filter_true_of_mem, (hc a ha).2]
        intro x hx
        exact (h4 a ha).1 ((hc a ha).1 hx)
    · intro s hs s' hs' hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs')
      intro x hx y hy
      by_contra hxy
      simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_subtype] at hx hy
      have hab : a = b := hlin a ha b hb x ((hc a ha).1 hx.1) y ((hc a ha).1 hy.1)
        (fun h => hxy (Subtype.ext h)) ((hc b hb).1 hx.2) ((hc b hb).1 hy.2)
      exact hne (by rw [hab])
    · rw [Finset.card_image_of_injOn hinj, Fintype.card_coe]
      push_cast
      exact hbig
  have hB : τ * (W.card : ℝ) ^ 3 ≤ ((G.cliqueFinset 3).card : ℝ) := by
    have h := hfar.le_card_cliqueFinset
    rwa [hτe, Fintype.card_coe] at h
  -- ordered triangles
  let O : Finset (W × W × W) :=
    Finset.univ.filter (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2)
  have hC : (G.cliqueFinset 3).card ≤ O.card := by
    have hsub : G.cliqueFinset 3 ⊆ O.image (fun t => ({t.1, t.2.1, t.2.2} : Finset W)) := by
      intro s hs
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ :=
        SimpleGraph.is3Clique_iff.1 (SimpleGraph.mem_cliqueFinset_iff.1 hs)
      exact Finset.mem_image.2
        ⟨(x, y, z), Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy, hxz, hyz⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  let f : W × W × W → α × α × α := fun t => ((t.1 : α), (t.2.1 : α), (t.2.2 : α))
  have hf : Function.Injective f := by
    rintro ⟨x1, y1, z1⟩ ⟨x2, y2, z2⟩ h
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Prod.ext (Subtype.ext h.2.1) (Subtype.ext h.2.2))
  let P : α × α × α → Prop := fun v =>
    ∃ a ∈ T, ∃ b ∈ T, ∃ d ∈ T, a ≠ b ∧ b ≠ d ∧ d ≠ a ∧
      v.1 ≠ v.2.1 ∧ v.2.1 ≠ v.2.2 ∧ v.2.2 ≠ v.1 ∧
      v.1 ∈ e a ∧ v.2.1 ∈ e a ∧ v.2.1 ∈ e b ∧ v.2.2 ∈ e b ∧
      v.2.2 ∈ e d ∧ v.1 ∈ e d
  have hDsub : (O.image f).filter (fun v => ¬ P v) ⊆
      T.biUnion (fun a => e a ×ˢ e a ×ˢ e a) := by
    intro v hv
    obtain ⟨hvO, hnP⟩ := Finset.mem_filter.1 hv
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hvO
    obtain ⟨_, h12, h13, h23⟩ := Finset.mem_filter.1 ht
    obtain ⟨n12, a, ha, ha1, ha2⟩ := (hadj _ _).1 h12
    obtain ⟨n13, d, hd, hd1, hd3⟩ := (hadj _ _).1 h13
    obtain ⟨n23, b, hb, hb2, hb3⟩ := (hadj _ _).1 h23
    rw [Finset.mem_biUnion]
    by_cases hab : a = b
    · subst hab
      exact ⟨a, ha, Finset.mem_product.2 ⟨ha1, Finset.mem_product.2 ⟨ha2, hb3⟩⟩⟩
    by_cases hbd : b = d
    · subst hbd
      exact ⟨b, hb, Finset.mem_product.2 ⟨hd1, Finset.mem_product.2 ⟨hb2, hb3⟩⟩⟩
    by_cases hda : d = a
    · subst hda
      exact ⟨d, hd, Finset.mem_product.2 ⟨ha1, Finset.mem_product.2 ⟨ha2, hd3⟩⟩⟩
    exfalso
    apply hnP
    exact ⟨a, ha, b, hb, d, hd, hab, hbd, hda, fun h => n12 (Subtype.ext h),
      fun h => n23 (Subtype.ext h), fun h => n13 (Subtype.ext h.symm),
      ha1, ha2, hb2, hb3, hd3, hd1⟩
  have hD : ((O.image f).filter (fun v => ¬ P v)).card ≤ T.card * 64 := by
    refine (Finset.card_le_card hDsub).trans (Finset.card_biUnion_le_card_mul _ _ 64 ?_)
    intro a ha
    rw [Finset.card_product, Finset.card_product, (h4 a ha).2]
  have hE : T.card ≤ W.card * W.card := by
    have hpq : ∀ a : T, ∃ pq : α × α, pq.1 ∈ e a ∧ pq.2 ∈ e a ∧ pq.1 ≠ pq.2 := by
      intro a
      obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.1
        (by rw [(h4 a a.2).2]; norm_num : 1 < (e a).card)
      exact ⟨(p, q), hp, hq, hne⟩
    choose g hg using hpq
    rw [← Finset.card_attach, ← Finset.card_product]
    apply Finset.card_le_card_of_injOn g
    · intro a _
      exact Finset.mem_product.2 ⟨(h4 a a.2).1 (hg a).1, (h4 a a.2).1 (hg a).2.1⟩
    · intro a _ b _ hab
      apply Subtype.ext
      exact hlin a a.2 b b.2 _ (hg a).1 _ (hg a).2.1 (hg a).2.2
        (by rw [hab]; exact (hg b).1) (by rw [hab]; exact (hg b).2.1)
  refine ⟨(O.image f).filter P, ?_, ?_⟩
  · have hsplit : ((O.image f).filter P).card + ((O.image f).filter (fun v => ¬ P v)).card
        = (O.image f).card := Finset.card_filter_add_card_filter_not _
    have hOc : (O.image f).card = O.card := Finset.card_image_of_injective _ hf
    have hn : 128 / τ ≤ (W.card : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hM)
    have hn' : 128 ≤ (W.card : ℝ) * τ := by rwa [div_le_iff₀ hτ] at hn
    have e1 : ((G.cliqueFinset 3).card : ℝ) ≤ (O.card : ℝ) := by exact_mod_cast hC
    have e2 : (O.card : ℝ) = (((O.image f).filter P).card : ℝ) +
        (((O.image f).filter (fun v => ¬ P v)).card : ℝ) := by
      rw [← hOc]; exact_mod_cast hsplit.symm
    have e3 : (((O.image f).filter (fun v => ¬ P v)).card : ℝ) ≤ (T.card : ℝ) * 64 := by
      exact_mod_cast hD
    have e4 : (T.card : ℝ) ≤ (W.card : ℝ) * (W.card : ℝ) := by exact_mod_cast hE
    have h2 : 64 * ((W.card : ℝ) * (W.card : ℝ)) ≤ τ / 2 * (W.card : ℝ) ^ 3 := by
      have h0 : (0 : ℝ) ≤ (W.card : ℝ) * (W.card : ℝ) := by positivity
      nlinarith [mul_nonneg h0 (sub_nonneg.2 hn')]
    linarith
  · intro v hv
    exact (Finset.mem_filter.1 hv).2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R1_H3_R1.H1 := by
  intro ε hε
  exact OMAtr_main ε hε
