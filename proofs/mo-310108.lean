import OMAStatements.S_mo_310108

open Set Topology
open scoped MeasureTheory

private theorem finiteTransversal {G Q : Type*} [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [TopologicalSpace Q] {f : G → Q} (hf : Continuous f) (hopen : IsOpenMap f)
    (U : G → Set G) (hU : ∀ i, IsOpen (U i)) (hcenter : ∀ i, i ∈ U i)
    (hinj : ∀ i, InjOn f (U i)) (t : Finset G) :
    ∃ B : Set G, MeasurableSet B ∧ InjOn f B ∧ f '' B = (⋃ i ∈ t, f '' U i) ∧
      (t.Nonempty → (interior B).Nonempty) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨∅, MeasurableSet.empty, injOn_empty f, by simp, by simp⟩
  | @insert i t hi ih =>
    obtain ⟨B, hB, hBinj, hBimage, _⟩ := ih
    -- Give the new chart every coset it meets, keeping the other representatives.
    let saturation := f ⁻¹' (f '' U i)
    have hSatOpen : IsOpen saturation := (hopen _ (hU i)).preimage hf
    have hSubset : U i ⊆ saturation := fun _ hx => mem_image_of_mem f hx
    refine ⟨U i ∪ (B \ saturation), (hU i).measurableSet.union (hB.diff hSatOpen.measurableSet),
      ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hinj i hx hy hxy
      · exact (hy.2 (show f y ∈ f '' U i from hxy ▸ hSubset hx)).elim
      · exact (hx.2 (show f x ∈ f '' U i from hxy.symm ▸ hSubset hy)).elim
      · exact hBinj hx.1 hy.1 hxy
    · rw [image_union, image_sdiff_preimage, hBimage, Finset.set_biUnion_insert]
      exact union_sdiff_self
    · intro _
      exact ⟨i, interior_mono subset_union_left ((hU i).interior_eq.symm ▸ hcenter i)⟩

theorem OMA.solution : type_of% @OMA.S_mo_310108.main := by
  classical
  intro G _ _ _ _ _ Λ _ hΛ
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let π : G → G ⧸ Λ := QuotientGroup.mk
  have hπ : Continuous π := QuotientGroup.continuous_mk
  have hπopen : IsOpenMap π := QuotientGroup.isOpenMap_coe
  have hlocal : IsLocalHomeomorph π :=
    (Λ.isQuotientCoveringMap_of_comm hΛ).isCoveringMap.isLocalHomeomorph
  have hcharts (x : G) : ∃ U : Set G, IsOpen U ∧ x ∈ U ∧ InjOn π U := by
    obtain ⟨e, hx, he⟩ := hlocal x
    exact ⟨e.source, e.open_source, hx, fun _ hy _ hz heq => e.injOn hy hz
      (by simpa only [he] using heq)⟩
  choose U hU hcenter hinj using hcharts
  have hcover : (univ : Set (G ⧸ Λ)) ⊆ ⋃ i, π '' U i := by
    intro q _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact mem_iUnion.mpr ⟨x, mem_image_of_mem π (hcenter x)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ (fun i => hπopen _ (hU i)) hcover
  obtain ⟨B, hB, hBinj, hBimage, hInterior⟩ := finiteTransversal hπ hπopen U hU hcenter hinj t
  have hfull : (univ : Set (G ⧸ Λ)) ⊆ π '' B := hBimage ▸ ht
  have htNonempty : t.Nonempty := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht (mem_univ (π 1)))
    exact ⟨i, (mem_iUnion.mp hi).choose⟩
  refine ⟨B, hB, hInterior htNonempty, ?_⟩
  intro x
  obtain ⟨b, hb, hbx⟩ := hfull (mem_univ (π x))
  have hquotientMem : x / b ∈ Λ := QuotientGroup.eq_iff_div_mem.mp hbx.symm
  refine ⟨(⟨b, hb⟩, ⟨x / b, hquotientMem⟩), by simp [div_eq_mul_inv, mul_left_comm], ?_⟩
  rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ hcd
  have hcx : π c = π x := by
    change QuotientGroup.mk c = QuotientGroup.mk x
    rw [hcd, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff d).mpr hd, mul_one]
  have hcb : c = b := hBinj hc hb (hcx.trans hbx.symm)
  have hfactor : d = x / b := by
    rw [hcd, ← hcb]
    simp [div_eq_mul_inv]
  exact Prod.ext (Subtype.ext hcb) (Subtype.ext hfactor)
