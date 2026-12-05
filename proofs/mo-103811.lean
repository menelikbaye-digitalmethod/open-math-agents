import OMAStatements.S_mo_103811

open OMA.S_mo_103811 Set Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_103811.main := by
  intro L M _ _ _ _ _
  let G := automorphisms L M
  let D := closure G \ G
  change Order.succ (#M) ≤ #D → _
  intro hsize
  let profile (x : D) : Set (Set G) :=
    {s | x.val ∈ closure (Subtype.val '' s : Set (M → M))}
  have hinj : Function.Injective profile := by
    intro x y h
    apply Subtype.ext
    by_contra hne
    obtain ⟨u, v, hu, hv, hxu, hyv, hd⟩ := t2_separation hne
    let s : Set G := Subtype.val ⁻¹' u
    have hsu : (Subtype.val '' s : Set (M → M)) = G ∩ u := by
      ext f
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact ⟨g.property, hg⟩
      · rintro ⟨hg, hfu⟩
        exact ⟨⟨f, hg⟩, hfu, rfl⟩
    have hs : s ∈ profile x := by
      change x.val ∈ closure (Subtype.val '' s)
      rw [hsu]
      exact hu.closure_inter ⟨x.property.1, hxu⟩
    rw [h] at hs
    change y.val ∈ closure (Subtype.val '' s) at hs
    rw [hsu] at hs
    obtain ⟨f, hfv, _, hfu⟩ := mem_closure_iff.mp hs v hv hyv
    exact Set.disjoint_left.mp hd hfu hfv
  have hb : Order.succ (#M) ≤ (2 : Cardinal) ^ ((2 : Cardinal) ^ #G) := by
    simpa only [mk_set] using hsize.trans (mk_le_of_injective hinj)
  refine ⟨hb, ?_⟩
  intro hstrong
  by_contra! hlt
  have hsmall := hstrong.two_power_lt (hstrong.two_power_lt hlt)
  exact (not_lt_of_ge ((Order.le_succ _).trans hb)) hsmall
