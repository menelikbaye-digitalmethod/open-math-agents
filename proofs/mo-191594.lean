import OMAStatements.S_mo_191594

theorem OMA.solution : type_of% @OMA.S_mo_191594.main := by
  intro G X _ _ _ _ _ _ _ _ _ _ _ _ _ hAH
  set π : X → Quotient (MulAction.orbitRel G X) := Quotient.mk (MulAction.orbitRel G X) with hπ
  have hopen : IsOpenMap π := (MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := X)).isOpenMap
  have hcont : Continuous π := continuous_quot_mk
  refine ⟨fun S _ hS => ?_⟩
  by_contra hns
  rw [← Set.not_nontrivial_iff, not_not] at hns
  obtain ⟨a, ha, b, hb, hab⟩ := hns
  set Z := closure S with hZ
  have hZc : IsPreconnected Z := hS.closure
  set A : Set X := π ⁻¹' Z with hA
  have hAc : IsClosed A := isClosed_closure.preimage hcont
  obtain ⟨a0, ha0⟩ := Quotient.mk_surjective (s := MulAction.orbitRel G X) a
  have hAne : A.Nonempty := ⟨a0, by
    show π a0 ∈ Z
    rw [hπ, ha0]
    exact subset_closure ha⟩
  obtain ⟨U, hU, ⟨x, hxU, hxA⟩, hT2⟩ := hAH A hAc hAne
  have := hT2
  have hz : ∃ z ∈ Z, z ≠ π x := by
    by_cases h : a = π x
    · exact ⟨b, subset_closure hb, fun h' => hab (h.trans h'.symm)⟩
    · exact ⟨a, subset_closure ha, h⟩
  obtain ⟨z, hzZ, hzx⟩ := hz
  have hLC : LocallyCompactSpace ↥(U ∩ A) :=
    (hU.isLocallyClosed.inter hAc.isLocallyClosed).locallyCompactSpace
  let x' : ↥(U ∩ A) := ⟨x, hxU, hxA⟩
  have hWo : IsOpen ((Subtype.val : ↥(U ∩ A) → X) ⁻¹' (π ⁻¹' {z}ᶜ)) :=
    (isOpen_compl_singleton.preimage hcont).preimage continuous_subtype_val
  have hx'W : x' ∈ (Subtype.val : ↥(U ∩ A) → X) ⁻¹' (π ⁻¹' {z}ᶜ) := by
    show π x ∈ ({z}ᶜ : Set _)
    exact fun h => hzx h.symm
  obtain ⟨N, hN, hNW, hNc⟩ := local_compact_nhds (hWo.mem_nhds hx'W)
  obtain ⟨C, hCcl, hxC, hCN⟩ :=
    (loc_compact_Haus_tot_disc_of_zero_dim (H := ↥(U ∩ A))).mem_nhds_iff.1 (interior_mem_nhds.2 hN)
  have hCc : IsCompact C := hNc.of_isClosed_subset hCcl.1 (hCN.trans interior_subset)
  obtain ⟨O, hO, hOC⟩ := isOpen_induced_iff.1 hCcl.2
  have hKc : IsCompact ((Subtype.val : ↥(U ∩ A) → X) '' C) := hCc.image continuous_subtype_val
  have hKcl : IsClosed (π '' ((Subtype.val : ↥(U ∩ A) → X) '' C)) := (hKc.image hcont).isClosed
  have key := hZc (π '' (O ∩ U)) (π '' ((Subtype.val : ↥(U ∩ A) → X) '' C))ᶜ
    (hopen _ (hO.inter hU)) hKcl.isOpen_compl ?_ ?_ ?_
  · obtain ⟨y, hyZ, ⟨m, ⟨hmO, hmU⟩, rfl⟩, hyK⟩ := key
    apply hyK
    refine ⟨m, ⟨⟨m, hmU, hyZ⟩, ?_, rfl⟩, rfl⟩
    rw [← hOC]
    exact hmO
  · intro y hy
    by_cases h : y ∈ π '' ((Subtype.val : ↥(U ∩ A) → X) '' C)
    · left
      obtain ⟨m, ⟨m', hm'C, rfl⟩, rfl⟩ := h
      have hm'O : m' ∈ (Subtype.val : ↥(U ∩ A) → X) ⁻¹' O := by
        rw [hOC]
        exact hm'C
      exact ⟨m', ⟨hm'O, m'.2.1⟩, rfl⟩
    · right
      exact h
  · have hxO : x' ∈ (Subtype.val : ↥(U ∩ A) → X) ⁻¹' O := by
      rw [hOC]
      exact hxC
    exact ⟨π x, hxA, x, ⟨hxO, hxU⟩, rfl⟩
  · refine ⟨z, hzZ, ?_⟩
    rintro ⟨m, ⟨m', hm'C, rfl⟩, hm⟩
    exact hNW (interior_subset (hCN hm'C)) hm
