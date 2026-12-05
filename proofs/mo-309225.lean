import OMAStatements.S_mo_309225

open Set

namespace OMA.S_mo_309225

private theorem closedCoinduced {I E : Type*} {A : I → Type*}
    [TopologicalSpace E] [∀ i, TopologicalSpace (A i)]
    {insert : (i : I) → A i → E} (final : finalMaps insert) (s : Set E) :
    IsClosed s ↔ ∀ i, IsClosed (insert i ⁻¹' s) := by
  simpa only [preimage_compl, isOpen_compl_iff] using final sᶜ

private theorem closedRestriction {I E : Type*} {A : I → Type*}
    [TopologicalSpace E] [∀ i, TopologicalSpace (A i)]
    {insert : (i : I) → A i → E} (final : finalMaps insert)
    {s : Set E} (hs : IsClosed s) :
    finalMaps (fun i ↦ s.restrictPreimage (insert i)) := by
  have cont (i : I) : Continuous (insert i) :=
    continuous_def.2 fun u hu ↦ (final u).1 hu i
  have hclosed (t : Set s) : IsClosed t ↔ ∀ i, IsClosed (s.restrictPreimage (insert i) ⁻¹' t) := by
    rw [hs.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed, closedCoinduced final]
    apply forall_congr' fun i ↦ ?_
    rw [(hs.preimage (cont i)).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
      image_val_preimage_restrictPreimage]
  intro t
  simpa only [preimage_compl, isClosed_compl_iff] using hclosed tᶜ

private theorem tailCoinduced {I E : Type*} {A : I → Type*} [Preorder I]
    [TopologicalSpace E] [∀ i, TopologicalSpace (A i)]
    {step : Transition I A} {insert : (i : I) → A i → E}
    (comm : compatible step insert) (final : finalMaps insert)
    (dir : ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k)
    (hstep : ∀ i j (h : i ≤ j), Continuous (step i j h)) (i : I) :
    finalMaps (fun j : Tail i ↦ insert j.val) := by
  intro u
  refine ⟨fun h j ↦ (final u).1 h j.val, fun h ↦ (final u).2 fun j ↦ ?_⟩
  obtain ⟨k, hik, hjk⟩ := dir i j
  have ho : IsOpen (insert k ⁻¹' u) := h ⟨k, hik⟩
  have he : step j k hjk ⁻¹' (insert k ⁻¹' u) = insert j ⁻¹' u := by
    ext x
    change insert k (step j k hjk x) ∈ u ↔ insert j x ∈ u
    rw [comm]
  rw [← he]
  exact ho.preimage (hstep j k hjk)

private theorem tailColimit {I E : Type*} {A : I → Type*} [Preorder I]
    [TopologicalSpace E] [∀ i, TopologicalSpace (A i)]
    {step : Transition I A} {insert : (i : I) → A i → E}
    (hcolim : isDirectedColimit step insert)
    (dir : ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k)
    (hstep : ∀ i j (h : i ≤ j), Continuous (step i j h))
    (i : I) {s : Set E} (hs : IsClosed s) :
    isDirectedColimit (tailStep hcolim.1 i s)
      (fun j : Tail i ↦ s.restrictPreimage (insert j.val)) := by
  refine ⟨?_, ?_, ?_, closedRestriction (tailCoinduced hcolim.1 hcolim.2.2.2 dir hstep i) hs⟩
  · intro j k hjk x
    exact Subtype.ext (hcolim.1 j.val k.val hjk x.val)
  · intro x
    obtain ⟨j, a, hja⟩ := hcolim.2.1 x.val
    obtain ⟨k, hik, hjk⟩ := dir i j
    have he := (hcolim.1 j k hjk a).trans hja
    have hx : insert k (step j k hjk a) ∈ s := by rw [he]; exact x.property
    exact ⟨⟨k, hik⟩, ⟨step j k hjk a, hx⟩, Subtype.ext he⟩
  · intro j k x y
    constructor
    · intro he
      have he' : insert j.val x.val = insert k.val y.val := congrArg Subtype.val he
      obtain ⟨l, hjl, hkl, hxy⟩ := (hcolim.2.2.1 j.val k.val x.val y.val).1 he'
      exact ⟨⟨l, le_trans j.property hjl⟩, hjl, hkl, Subtype.ext hxy⟩
    · rintro ⟨l, hjl, hkl, he⟩
      apply Subtype.ext
      exact (hcolim.2.2.1 j.val k.val x.val y.val).2
        ⟨l.val, hjl, hkl, congrArg Subtype.val he⟩

private abbrev finalFrom {I X : Type*} [TopologicalSpace X] (stages : I → Set X) :=
  finalMaps (fun i ↦ (Subtype.val : stages i → X))

private abbrev onStage {I X E : Type*} (stages : I → Set X) (p : E → X) (i : I) : Set E :=
  p ⁻¹' stages i

private theorem isOpen_image_of_stagewise_open {I X E : Type*}
    [TopologicalSpace X] [TopologicalSpace E] {stages : I → Set X}
    {p : E → X} (final : finalFrom stages) (ho : IsOpenMap p) {s : Set E}
    (hs : ∀ i, IsOpen ((Subtype.val : onStage stages p i → E) ⁻¹' s)) :
    IsOpen (p '' s) := by
  apply (final _).2
  intro i
  obtain ⟨v, hv, heq⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp (hs i)
  have he : (Subtype.val : stages i → X) ⁻¹' (p '' s) =
      (Subtype.val : stages i → X) ⁻¹' (p '' v) := by
    ext x
    change x.val ∈ p '' s ↔ x.val ∈ p '' v
    constructor
    · rintro ⟨y, hy, hxy⟩
      have hyi : y ∈ onStage stages p i := by
        change p y ∈ stages i
        rw [hxy]
        exact x.property
      have hy' : (⟨y, hyi⟩ : onStage stages p i) ∈
          (Subtype.val : onStage stages p i → E) ⁻¹' s := hy
      rw [← heq] at hy'
      exact ⟨y, hy', hxy⟩
    · rintro ⟨y, hy, hxy⟩
      have hyi : y ∈ onStage stages p i := by
        change p y ∈ stages i
        rw [hxy]
        exact x.property
      have hy' : (⟨y, hyi⟩ : onStage stages p i) ∈
          (Subtype.val : onStage stages p i → E) ⁻¹' v := hy
      rw [heq] at hy'
      exact ⟨y, hy', hxy⟩
  rw [he]
  exact (ho _ hv).preimage continuous_subtype_val

private theorem finalOnTotalSpace {I X E : Type*}
    [TopologicalSpace X] [TopologicalSpace E] {stages : I → Set X}
    {p : E → X} (final : finalFrom stages) (hp : IsLocalHomeomorph p) :
    finalFrom (onStage stages p) := by
  intro s
  refine ⟨fun h i ↦ h.preimage continuous_subtype_val, ?_⟩
  intro hs
  refine isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_
  obtain ⟨chart, hxchart, hchart⟩ := hp x
  have himage : IsOpen (p '' (chart.source ∩ s)) := by
    apply isOpen_image_of_stagewise_open final hp.isOpenMap
    intro i
    exact (chart.open_source.preimage continuous_subtype_val).inter (hs i)
  let t := chart.source ∩ p ⁻¹' (p '' (chart.source ∩ s))
  refine ⟨t, ?_, chart.open_source.inter (himage.preimage hp.continuous),
    hxchart, x, ⟨hxchart, hx⟩, rfl⟩
  rintro y ⟨hy, z, ⟨hz, hzs⟩, heq⟩
  have hp_inj : InjOn p chart.source := hchart.symm ▸ chart.injOn
  exact hp_inj hz hy heq ▸ hzs

end OMA.S_mo_309225

open OMA.S_mo_309225

theorem OMA.solution : type_of% @OMA.S_mo_309225.main := by
  classical
  intro I X E A preorder instX instE instA stages p step insert dir cover final closedStages hp
    hstep hcolim
  refine ⟨fun i ↦ tailColimit hcolim dir hstep i ((closedStages i).preimage hp), ?_⟩
  intro U hU maps hcont hbase hcomp
  have hf : finalFrom (sectionStage stages U) :=
    finalOnTotalSpace final hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  let index (x : U) := (cover x.val).choose
  have memStage (x : U) : x ∈ sectionStage stages U (index x) :=
    (cover x.val).choose_spec
  let f (x : U) := maps (index x) ⟨x, memStage x⟩
  have hfstage (i : I) (x : sectionStage stages U i) : f x.val = maps i x :=
    hcomp (index x.val) i x.val (memStage x.val) x.property
  refine ⟨f, ⟨?_, fun x ↦ hbase (index x) ⟨x, memStage x⟩, hfstage⟩, ?_⟩
  · apply continuous_def.2
    intro u hu
    apply (hf _).2
    intro i
    have he : (Subtype.val : sectionStage stages U i → U) ⁻¹' (f ⁻¹' u) = maps i ⁻¹' u := by
      ext x
      change f x.val ∈ u ↔ maps i x ∈ u
      rw [hfstage i x]
    rw [he]
    exact hu.preimage (hcont i)
  · intro g hg
    funext x
    exact (hg.2.2 (index x) ⟨x, memStage x⟩).trans (hfstage (index x) ⟨x, memStage x⟩).symm
