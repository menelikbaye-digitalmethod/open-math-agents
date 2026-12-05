import OMAStatements.S_mo_152058

open OMA.S_mo_152058

theorem OMA.solution : type_of% @OMA.S_mo_152058.main := by
  classical
  intro n G k
  constructor
  · rintro ⟨Q, hk, hQ, hv⟩
    let Y := Q.filter (fun R => hit R G)
    let N := Q.filter (fun R => ¬ hit R G)
    have hy (R) : R ∈ Y ↔ R ∈ Q ∧ hit R G := Finset.mem_filter
    have hn (R) : R ∈ N ↔ R ∈ Q ∧ ¬ hit R G := Finset.mem_filter
    have existsEdge (r : ↥Y) : ∃ e ∈ r.val, e ∈ G := ((hy _).1 r.property).2
    let w (r : ↥Y) := (existsEdge r).choose
    have hw (r : ↥Y) : w r ∈ r.val ∧ w r ∈ G := (existsEdge r).choose_spec
    let H := Finset.univ.image w
    have hh (e) : e ∈ H ↔ ∃ r, w r = e := by simp [H]
    have eqG : H = G := by
      apply hv
      intro R hr
      constructor
      · rintro ⟨e, her, he⟩
        obtain ⟨r, rfl⟩ := (hh _).1 he
        exact ⟨_, her, (hw r).2⟩
      · intro pos
        let r : ↥Y := ⟨R, (hy _).2 ⟨hr, pos⟩⟩
        exact ⟨w r, (hw r).1, (hh _).2 ⟨r, rfl⟩⟩
    have hcard : G.card ≤ Y.card := by
      rw [← eqG]
      simpa [H] using (Finset.card_image_le (s := (Finset.univ : Finset ↥Y)) (f := w))
    have hsum : Y.card + N.card = Q.card := Finset.card_filter_add_card_filter_not ..
    refine ⟨N, by omega, fun R hr => hQ R ((hn R).1 hr).1, ?_⟩
    intro e
    constructor
    · intro hne
      by_contra! missed
      have eq := hv (insert e G) (by
        intro R hr
        constructor
        · rintro ⟨x, hx, hxe⟩
          rcases Finset.mem_insert.1 hxe with rfl | hxG
          · by_contra neg
            exact missed R ((hn _).2 ⟨hr, neg⟩) hx
          · exact ⟨x, hx, hxG⟩
        · rintro ⟨x, hx, hxG⟩
          exact ⟨x, hx, Finset.mem_insert_of_mem hxG⟩)
      exact hne (eq ▸ Finset.mem_insert_self e G)
    · rintro ⟨R, hr, he⟩ heg
      exact ((hn _).1 hr).2 ⟨e, he, heg⟩
  · rintro ⟨C, hk, hC, cover⟩
    let S := G.image (fun e => ({e} : Finset (Edge n)))
    have single (e : Edge n) : biclique {e} := by
      refine ⟨{e.val.1}, {e.val.2}, by simpa using ne_of_lt e.property, ?_⟩
      intro f
      simp only [Finset.mem_singleton]
      constructor
      · rintro rfl
        exact Or.inl ⟨rfl, rfl⟩
      · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
        · exact Subtype.ext (Prod.ext ha hb)
        · have h₁ := f.property
          have h₂ := e.property
          rw [← ha, ← hb] at h₂
          exact False.elim (lt_asymm h₁ h₂)
    refine ⟨S ∪ C, ?_, ?_, ?_⟩
    · have hs : S.card ≤ G.card := Finset.card_image_le
      have hu := Finset.card_union_le S C
      omega
    · intro R hr
      rcases Finset.mem_union.1 hr with hs | hc
      · obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hs
        exact single e
      · exact hC R hc
    · intro H identical
      ext e
      constructor
      · intro he
        by_contra neg
        obtain ⟨R, hr, heR⟩ := (cover e).1 neg
        obtain ⟨x, hxR, hxG⟩ := (identical R (Finset.mem_union_right _ hr)).1 ⟨e, heR, he⟩
        exact (cover x).2 ⟨R, hr, hxR⟩ hxG
      · intro he
        have hs : {e} ∈ S := Finset.mem_image_of_mem _ he
        simpa [hit] using (identical {e} (Finset.mem_union_left _ hs)).2
          (show hit {e} G from ⟨e, by simp, he⟩)
