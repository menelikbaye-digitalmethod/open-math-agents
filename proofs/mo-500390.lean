import OMAStatements.S_mo_500390

open Set TopologicalSpace PrimeSpectrum Topology

universe u

variable {R : Type u} [CommRing R]

private def compactBasic (g : R) : CompactOpens (PrimeSpectrum R) :=
  ⟨⟨basicOpen g, isCompact_basicOpen g⟩, isOpen_basicOpen⟩

@[simp] private theorem coe_compactBasic (g : R) :
    (compactBasic g : Set (PrimeSpectrum R)) = basicOpen g := rfl

private theorem finiteBasicCover (U : CompactOpens (PrimeSpectrum R)) :
    ∃ s : Finset R, s.sup compactBasic = U := by
  classical
  have hcover := PrimeSpectrum.eq_biUnion_of_isOpen U.isOpen
  obtain ⟨s, hsub, hfin, hU⟩ := U.isCompact.elim_finite_subcover_image
    (b := {g : R | (basicOpen g : Set (PrimeSpectrum R)) ⊆ U})
    (c := fun g => (basicOpen g : Set (PrimeSpectrum R)))
    (fun _ _ => isOpen_basicOpen) (le_of_eq hcover)
  refine ⟨hfin.toFinset, CompactOpens.ext ?_⟩
  simp only [CompactOpens.coe_finsetSup, coe_compactBasic, hfin.mem_toFinset]
  refine Subset.antisymm ?_ hU
  exact iUnion₂_subset fun g hg => hsub hg

private theorem supCompactBasic_eq_iff (s t : Finset R) :
    s.sup compactBasic = t.sup compactBasic ↔
      (Ideal.span (s : Set R)).radical = (Ideal.span (t : Set R)).radical := by
  have hcover (a : Finset R) :
      (↑(a.sup compactBasic) : Set (PrimeSpectrum R)) = (zeroLocus (Ideal.span (a : Set R) : Set R))ᶜ := by
    rw [CompactOpens.coe_finsetSup, zeroLocus_span]
    ext p
    simp only [coe_compactBasic, mem_iUnion, SetLike.mem_coe, mem_basicOpen, mem_compl_iff,
      mem_zeroLocus, Set.subset_def, not_forall]
  rw [SetLike.ext'_iff, hcover, hcover, compl_injective.eq_iff, zeroLocus_eq_iff]

private theorem basicCover_of_add_eq_one {a b : R} (hab : a + b = 1) :
    (compactBasic a : Set (PrimeSpectrum R)) ∪ compactBasic b = univ := by
  apply eq_univ_of_forall
  intro p
  simp only [mem_union, coe_compactBasic, SetLike.mem_coe, mem_basicOpen]
  by_contra! h
  exact p.2.ne_top (p.asIdeal.eq_top_iff_one.mpr (hab ▸ p.asIdeal.add_mem h.1 h.2))

-- An away localization identifies its spectrum with the basic open.
private theorem supIrred_compactBasic (g : R) :
    SupIrred (compactBasic g) ↔ IsLocalRing (Localization.Away g) := by
  classical
  let S := Localization.Away g
  let f := PrimeSpectrum.comap (algebraMap R S)
  have hf : IsOpenEmbedding f := localization_away_isOpenEmbedding S g
  have hrange : range f = (compactBasic g : Set (PrimeSpectrum R)) :=
    localization_away_comap_range S g
  constructor
  · intro h
    have hnonempty : Nonempty (PrimeSpectrum S) := by
      by_contra hn
      have hr : range f = ∅ := by
        ext p
        exact ⟨fun ⟨q, _⟩ => (hn ⟨q⟩).elim, False.elim⟩
      exact h.ne_bot (CompactOpens.ext (hrange.symm.trans hr))
    let : Nontrivial S := PrimeSpectrum.nonempty_iff_nontrivial.mp hnonempty
    constructor
    intro a b hab
    let push (x : S) := (compactBasic x).map f hf.continuous hf.isOpenMap
    have hsup : push a ⊔ push b = compactBasic g := by
      apply CompactOpens.ext
      change f '' (compactBasic a : Set (PrimeSpectrum S)) ∪
        f '' (compactBasic b : Set (PrimeSpectrum S)) = _
      rw [← image_union, basicCover_of_add_eq_one hab, image_univ, hrange]
    -- If the image of D(x) fills the basic open, every prime of S avoids x.
    have hunit (x : S) (hx : push x = compactBasic g) : IsUnit x := by
      by_contra hn
      obtain ⟨m, hm, hxm⟩ := exists_max_ideal_of_mem_nonunits hn
      let p : PrimeSpectrum S := ⟨m, hm.isPrime⟩
      have hp : f p ∈ (push x : Set (PrimeSpectrum R)) := by
        rw [hx, ← hrange]
        exact mem_range_self _
      obtain ⟨q, hq, hqp⟩ := hp
      have hq' : q = p := hf.injective hqp
      subst q
      exact (mem_basicOpen x p).mp hq hxm
    exact (h.2 hsup).imp (hunit a) (hunit b)
  · intro h
    let : IsLocalRing S := h
    -- The closed point forces either member of a two-open cover to fill the basic open.
    let m := IsLocalRing.closedPoint S
    have hm : f m ∈ (compactBasic g : Set (PrimeSpectrum R)) :=
      hrange ▸ mem_range_self m
    refine ⟨?_, ?_⟩
    · rw [isMin_iff_eq_bot]
      intro hbot
      simp [hbot] at hm
    · intro V W hvw
      have hfull (U : CompactOpens (PrimeSpectrum R)) (hle : U ≤ compactBasic g)
          (hU : f m ∈ (U : Set (PrimeSpectrum R))) : U = compactBasic g := by
        apply le_antisymm hle
        intro x hx
        obtain ⟨y, rfl⟩ : x ∈ range f := hrange.symm ▸ hx
        exact (IsLocalRing.specializes_closedPoint y).mem_open
          (U.isOpen.preimage hf.continuous) hU
      have hmem : f m ∈ (V : Set (PrimeSpectrum R)) ∪ W := by
        change f m ∈ (↑(V ⊔ W) : Set (PrimeSpectrum R))
        rwa [hvw]
      exact hmem.imp (hfull V (hvw ▸ le_sup_left)) (hfull W (hvw ▸ le_sup_right))

theorem OMA.solution : type_of% @OMA.S_mo_500390.main := by
  classical
  intro R _
  constructor
  · intro h I hI
    obtain ⟨s, rfl⟩ := hI
    obtain ⟨t, ht, hsup⟩ := h.2 (s.sup compactBasic)
    have hchoose (V : CompactOpens (PrimeSpectrum R)) :
        ∃ g : R, SupIrred V → compactBasic g = V := by
      by_cases hV : SupIrred V
      · obtain ⟨a, ha⟩ := finiteBasicCover V
        obtain ⟨g, _, hg⟩ := hV.finset_sup_eq ha
        exact ⟨g, fun _ => hg⟩
      · exact ⟨0, fun h => (hV h).elim⟩
    choose g hg using hchoose
    refine ⟨t.image g, ?_, (supCompactBasic_eq_iff _ _).mp ?_⟩
    · intro a ha
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp ha
      apply (supIrred_compactBasic _).mp
      rw [hg V (ht V hV)]
      exact ht V hV
    · rw [Finset.sup_image, ← hsup]
      exact Finset.sup_congr rfl (fun V hV => hg V (ht V hV))
  · intro h
    refine ⟨inferInstance, ?_⟩
    intro U
    obtain ⟨s, rfl⟩ := finiteBasicCover U
    obtain ⟨t, ht, hrad⟩ := h (Ideal.span (s : Set R)) ⟨s, rfl⟩
    refine ⟨t.image compactBasic, ?_, ?_⟩
    · intro V hV
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hV
      exact (supIrred_compactBasic g).mpr (ht g hg)
    · rw [Finset.sup_image]
      exact (supCompactBasic_eq_iff _ _).mpr hrad
