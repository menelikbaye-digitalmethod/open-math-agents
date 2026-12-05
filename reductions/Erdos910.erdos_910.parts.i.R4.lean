import FormalConjectures.ErdosProblems.«910»

-- Reduction Erdos910.erdos_910.parts.i.R4 of Erdős Problem 910 — i
-- Credit: @SaveEnergy
-- uses note #916577
-- uses note #916580
-- uses note #916591
-- uses note #916601

/-! Any nonempty relatively open patch covered by countably many compact subsets
in a nondegenerate connected metric space forces a nondegenerate continuum.
The separation argument adapts @tianqitang1's sigma-compact case: start with
the complement of the patch already on the opposite side from the chosen point.
Surviving spaces either have only countable compact subsets, or every
nondegenerate connected subspace contains an embedded Cantor space. -/

namespace OMA.R_Erdos910_erdos_910_parts_i_R4


open Set Topology

/-- All compact subsets of the candidate space are countable. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (∀ K : Set X, IsCompact K → K.Countable) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

/-- Every nondegenerate connected subspace contains a Cantor space, and none of
its sigma-compact subsets contains a nonempty relative open set. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (∀ Y ⊆ X, IsConnected Y → Y.Nontrivial →
      (∃ f : (ℕ → Bool) → Y, IsEmbedding f) ∧
      ∀ S : Set Y, IsSigmaCompact S → interior S = ∅) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

section Separation
variable {A : Type*} [TopologicalSpace A] [T4Space A]

private theorem enlarge {l r K : Set A} (hl : IsClosed l) (hr : IsClosed r)
    (apart : Disjoint l r) (hK : IsCompact K) [TotallyDisconnectedSpace K] :
    ∃ L R : Set A, IsClosed L ∧ IsClosed R ∧ Disjoint L R ∧
      l ⊆ interior L ∧ r ⊆ interior R ∧ K ⊆ interior L ∪ interior R := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨C, hC, hLC, hCR⟩ := exists_clopen_of_closed_subset_open
    (hl.preimage (continuous_subtype_val : Continuous ((↑) : K → A)))
    (hr.isOpen_compl.preimage (continuous_subtype_val : Continuous ((↑) : K → A)))
    (fun x hx ↦ Set.disjoint_left.mp apart hx)
  let L : Set A := l ∪ ((↑) : K → A) '' C
  let R : Set A := r ∪ ((↑) : K → A) '' Cᶜ
  have hL : IsClosed L := hl.union (hC.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hR : IsClosed R := hr.union (hC.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hd : Disjoint L R := by
    apply Set.disjoint_left.mpr
    rintro x (hxl | ⟨y, hy, rfl⟩) (hxr | ⟨z, hz, hz'⟩)
    · exact Set.disjoint_left.mp apart hxl hxr
    · subst x
      exact hz (hLC hxl)
    · exact hCR hy hxr
    · have he : z = y := Subtype.ext hz'
      exact hz (he ▸ hy)
  obtain ⟨U, V, hU, hV, hLU, hRV, hUV⟩ := normal_separation hL hR hd
  obtain ⟨u, hu, hLu, huU⟩ := normal_exists_closure_subset hL hU hLU
  obtain ⟨v, hv, hRv, hvV⟩ := normal_exists_closure_subset hR hV hRV
  have leL := hLu.trans hu.subset_interior_closure
  have leR := hRv.trans hv.subset_interior_closure
  refine ⟨closure u, closure v, isClosed_closure, isClosed_closure, hUV.mono huU hvV,
    (fun x hx ↦ leL (.inl hx)), (fun x hx ↦ leR (.inl hx)), ?_⟩
  intro x hx
  by_cases hc : (⟨x, hx⟩ : K) ∈ C
  · exact .inl (leL (.inr ⟨⟨x, hx⟩, hc, rfl⟩))
  · exact .inr (leR (.inr ⟨⟨x, hx⟩, hc, rfl⟩))


private theorem empty_interior_of_cover [PreconnectedSpace A] [Nontrivial A]
    (K : ℕ → Set A) (hK : ∀ i, IsCompact (K i)) (hd : ∀ i, TotallyDisconnectedSpace (K i)) :
    interior (⋃ i, K i) = ∅ := by
  classical
  by_contra hn
  obtain ⟨a,ha⟩ := Set.nonempty_iff_ne_empty.mpr hn
  obtain ⟨b,hba⟩ := exists_ne a
  let W := interior (⋃ i, K i) ∩ ({b}ᶜ : Set A)
  have haW : a ∈ W := ⟨ha,fun h => hba h.symm⟩
  have hbW : b ∈ Wᶜ := fun h => h.2 rfl
  have hW : IsOpen W := isOpen_interior.inter isOpen_compl_singleton
  let Sides := {v : Set A × Set A // IsClosed v.1 ∧ IsClosed v.2 ∧ Disjoint v.1 v.2}
  let init : Sides := ⟨({a}, Wᶜ),isClosed_singleton,hW.isClosed_compl,
    Set.disjoint_left.mpr (by rintro x rfl hx; exact hx haW)⟩
  have extend (i : ℕ) (s : Sides) : ∃ t : Sides,
      s.val.1 ⊆ interior t.val.1 ∧ s.val.2 ⊆ interior t.val.2 ∧
      K i ⊆ interior t.val.1 ∪ interior t.val.2 := by
    let _ := hd i
    obtain ⟨L,R,hL,hR,hlr,hl,hr,hc⟩ := enlarge s.prop.1 s.prop.2.1 s.prop.2.2 (hK i)
    exact ⟨⟨(L,R),hL,hR,hlr⟩,hl,hr,hc⟩
  choose grow stepL stepR cover using extend
  let v : ℕ → Sides := Nat.rec init grow
  have ml : Monotone (fun i => (v i).val.1) :=
    monotone_nat_of_le_succ (fun i => (stepL i (v i)).trans interior_subset)
  have mr : Monotone (fun i => (v i).val.2) :=
    monotone_nat_of_le_succ (fun i => (stepR i (v i)).trans interior_subset)
  let U := ⋃ i, interior (v i).val.1
  let V := ⋃ i, interior (v i).val.2
  have hu : IsOpen U := isOpen_iUnion fun _ => isOpen_interior
  have hv : IsOpen V := isOpen_iUnion fun _ => isOpen_interior
  have hud : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro x hU hV
    obtain ⟨i,hi⟩ := mem_iUnion.mp hU
    obtain ⟨j,hj⟩ := mem_iUnion.mp hV
    exact Set.disjoint_left.mp (v (max i j)).prop.2.2
      (ml (le_max_left i j) (interior_subset hi)) (mr (le_max_right i j) (interior_subset hj))
  have outside : Wᶜ ⊆ V := fun x hx => mem_iUnion.mpr ⟨1,stepR 0 init hx⟩
  have hc : univ ⊆ U ∪ V := by
    intro x _
    by_cases hw : x ∈ W
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (interior_subset hw.1)
      rcases cover i (v i) hi with h | h
      · exact Or.inl (mem_iUnion.mpr ⟨i+1,h⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨i+1,h⟩)
    · exact Or.inr (outside hw)
  have hau : a ∈ U := mem_iUnion.mpr ⟨1,stepL 0 init (by rfl)⟩
  have hall := (isClopen_of_disjoint_cover_open hc hu hv hud).eq_univ ⟨a,hau⟩
  exact Set.disjoint_left.mp hud (hall.symm ▸ mem_univ b) (outside hbW)

end Separation

private theorem clopen_neighborhood_of_component {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [T2Space A] (x : A) (U : Set A) (ho : IsOpen U) (h : connectedComponent x ⊆ U) :
    ∃ V : Set A, IsClopen V ∧ x ∈ V ∧ V ⊆ U := by
  let N := {V : Set A // IsClopen V ∧ x ∈ V}
  have : Nonempty N := ⟨⟨univ, isClopen_univ, mem_univ x⟩⟩
  have hd : Directed GE.ge (fun s : N ↦ s.val) := by
    rintro ⟨s, hs, hxs⟩ ⟨t, ht, hxt⟩
    exact ⟨⟨s ∩ t, hs.inter ht, ⟨hxs,hxt⟩⟩, inter_subset_left, inter_subset_right⟩
  rw [connectedComponent_eq_iInter_isClopen] at h
  obtain ⟨s, hs⟩ := exists_subset_nhds_of_compactSpace hd
    (fun s : N ↦ s.property.1.isClosed) (fun y hy ↦ ho.mem_nhds (h hy))
  exact ⟨s.val, s.property.1, s.property.2, hs⟩

private theorem noncompact_punctured_component {A : Type*} [TopologicalSpace A] [T4Space A]
    [CompactSpace A] [PreconnectedSpace A] {a b : A} (hba : b ≠ a) :
    ¬ IsCompact (connectedComponentIn ({a}ᶜ : Set A) b) := by
  intro hc
  let C := connectedComponentIn ({a}ᶜ : Set A) b
  have hb : b ∈ C := mem_connectedComponentIn hba
  obtain ⟨W, hW, hCW, hWa⟩ := normal_exists_closure_subset hc.isClosed
    (isOpen_compl_singleton (X := A)) (connectedComponentIn_subset _ _)
  let K := closure W
  have hK : IsClosed K := isClosed_closure
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have hWK : W ⊆ K := subset_closure
  let b' : K := ⟨b,hWK (hCW hb)⟩
  have hcomp : connectedComponent b' ⊆ ((↑) : K → A) ⁻¹' W := by
    intro y hy
    apply hCW
    apply connectedComponentIn_mono b hWa
    rw [connectedComponentIn_eq_image b'.property]
    exact ⟨y, hy, rfl⟩
  obtain ⟨V, hV, hbV, hVW⟩ := clopen_neighborhood_of_component b' _
    (hW.preimage continuous_subtype_val) hcomp
  let D := ((↑) : K → A) '' V
  have hdclosed : IsClosed D := (hV.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hdopen : IsOpen D := by
    obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.mp hV.isOpen
    have heq : D = W ∩ O := by
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨hVW hv, (hOV ▸ hv : v ∈ ((↑) : K → A) ⁻¹' O)⟩
      · rintro ⟨hw, ho⟩
        exact ⟨⟨x, hWK hw⟩, hOV ▸ ho, rfl⟩
    rw [heq]
    exact hW.inter hO
  have hdu : D = univ := IsClopen.eq_univ ⟨hdclosed, hdopen⟩ ⟨b, b', hbV, rfl⟩
  have ha : a ∈ D := hdu.symm ▸ mem_univ a
  obtain ⟨y, _, rfl⟩ := ha
  exact hWa y.property rfl

private theorem compact_case {Z : Type*} [MetricSpace Z] {S : Set Z}
    (hS : IsCompact S) (hc : IsConnected S) (hn : S.Nontrivial) :
    ∃ Y ⊆ S, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ S) := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let _ : ConnectedSpace S := isConnected_iff_connectedSpace.mp hc
  let _ : Nontrivial S := hn.coe_sort
  obtain ⟨b, a, hba⟩ := exists_pair_ne S
  let C := connectedComponentIn ({a}ᶜ : Set S) b
  have hC : ¬ IsCompact C := noncompact_punctured_component hba
  have hconn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hba
  let Y : Set Z := ((↑) : S → Z) '' C
  refine ⟨Y, (fun z ⟨x, _, e⟩ ↦ e ▸ x.property), hconn.image _ continuous_subtype_val.continuousOn, ?_, ?_⟩
  · have hnon : C.Nontrivial := Set.not_subsingleton_iff.mp (fun h ↦ hC h.isCompact)
    obtain ⟨u, hu, v, hv, huv⟩ := hnon
    exact ⟨u, ⟨u, hu, rfl⟩, v, ⟨v, hv, rfl⟩, fun e ↦ huv (Subtype.ext e)⟩
  · rintro ⟨e⟩
    apply hC
    apply Topology.IsInducing.subtypeVal.isCompact_iff.mpr
    change IsCompact Y
    rw [isCompact_iff_isCompact_univ]
    simpa using isCompact_univ.image e.symm.continuous

/-- One compact member of any countable cover of a nonempty open patch contains a
nondegenerate continuum. No connectedness assumption is needed on the patch. -/
theorem continuum_in_cover {A : Type*} [MetricSpace A] [PreconnectedSpace A] [Nontrivial A]
    (K : ℕ → Set A) (hK : ∀ i, IsCompact (K i)) (hpatch : (interior (⋃ i, K i)).Nonempty) :
    ∃ i, ∃ C ⊆ K i, IsCompact C ∧ IsConnected C ∧ C.Nontrivial := by
  classical
  by_contra hn
  suffices h : ∀ i, TotallyDisconnectedSpace (K i) from
    hpatch.ne_empty (empty_interior_of_cover K hK h)
  intro i
  apply totallyDisconnectedSpace_iff_connectedComponent_subsingleton.mpr
  intro k
  let _ : CompactSpace (K i) := isCompact_iff_compactSpace.mp (hK i)
  by_contra ht
  obtain ⟨a,ha,b,hb,hab⟩ := Set.not_subsingleton_iff.mp ht
  refine hn ⟨i,Subtype.val '' connectedComponent k,?_,
    isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,?_⟩
  · rintro x ⟨t,_,rfl⟩
    exact t.prop
  · exact ⟨a.val,⟨a,ha,rfl⟩,b.val,⟨b,hb,rfl⟩,fun h => hab (Subtype.ext h)⟩

theorem empty_interior_of_sigmaCompact {Z : Type*} [MetricSpace Z] {Y : Set Z}
    (hc : IsConnected Y) (hn : Y.Nontrivial)
    (same : ∀ W ⊆ Y, IsConnected W → W.Nontrivial → Nonempty (W ≃ₜ Y))
    (S : Set Y) (hS : IsSigmaCompact S) : interior S = ∅ := by
  classical
  have hnc : ¬ IsCompact Y := by
    intro hy
    obtain ⟨W,hw,hwc,hwn,hdiff⟩ := compact_case hy hc hn
    exact hdiff (same W hw hwc hwn)
  let _ : ConnectedSpace Y := isConnected_iff_connectedSpace.mp hc
  let _ : Nontrivial Y := hn.coe_sort
  obtain ⟨K,hK,rfl⟩ := hS
  by_contra hpatch
  obtain ⟨i,C,_,hCc,hCconn,a,ha,b,hb,hab⟩ :=
    continuum_in_cover K hK (Set.nonempty_iff_ne_empty.mpr hpatch)
  let W : Set Z := Subtype.val '' C
  have hwY : W ⊆ Y := by rintro x ⟨t,_,rfl⟩; exact t.prop
  have hwn : W.Nontrivial := ⟨a.val,⟨a,ha,rfl⟩,b.val,⟨b,hb,rfl⟩,fun h => hab (Subtype.ext h)⟩
  have hcompact : IsCompact W := hCc.image continuous_subtype_val
  obtain ⟨e⟩ := same W hwY (hCconn.image _ continuous_subtype_val.continuousOn) hwn
  apply hnc
  rw [isCompact_iff_isCompact_univ] at hcompact ⊢
  simpa using hcompact.image e.continuous

private theorem cantor_of_uncountable_compact {Z : Type} [MetricSpace Z] [PolishSpace Z]
    {X : Set Z} {K : Set X} (hK : IsCompact K) (hunc : ¬K.Countable) :
    ∃ f : (ℕ → Bool) → X, IsEmbedding f := by
  let L : Set Z := Subtype.val '' K
  have hL : IsCompact L := hK.image continuous_subtype_val
  have hcount : ¬L.Countable := by
    intro h
    apply hunc
    have sub : K ⊆ ((↑) : X → Z) ⁻¹' L := by
      intro x hx
      exact ⟨x,hx,rfl⟩
    exact (h.preimage (f := ((↑) : X → Z)) Subtype.val_injective).mono sub
  obtain ⟨f,hf,hcont,hinj⟩ := hL.isClosed.exists_nat_bool_injection_of_not_countable hcount
  have hX (t : ℕ → Bool) : f t ∈ X := by
    obtain ⟨x,_,he⟩ := hf (mem_range_self t)
    exact he ▸ x.prop
  let g : (ℕ → Bool) → X := fun t => ⟨f t,hX t⟩
  have hg : Continuous g := hcont.subtype_mk hX
  exact ⟨g,(hg.isClosedEmbedding (fun _ _ h => hinj (congrArg Subtype.val h))).isEmbedding⟩

theorem main : H1 → H2 → type_of% @Erdos910.erdos_910.parts.i := by
  classical
  intro h₁ h₂ n X hc hn
  by_contra hbad
  have same (Y) (hY : Y ⊆ X) (hYc : IsConnected Y) (hYn : Y.Nontrivial) :
      Nonempty (Y ≃ₜ X) := by
    by_contra h
    exact hbad ⟨Y,hY,hYc,hYn,h⟩
  by_cases countableCompacts : ∀ K : Set X, IsCompact K → K.Countable
  · exact hbad (h₁ n X hc hn countableCompacts)
  push Not at countableCompacts
  obtain ⟨K,hK,hunc⟩ := countableCompacts
  obtain ⟨f,hf⟩ := cantor_of_uncountable_compact hK hunc
  apply hbad (h₂ n X hc hn ?_)
  intro Y hY hYc hYn
  obtain ⟨e⟩ := same Y hY hYc hYn
  refine ⟨⟨e.symm ∘ f,e.symm.isEmbedding.comp hf⟩,?_⟩
  apply empty_interior_of_sigmaCompact hYc hYn
  intro W hw hwc hwn
  obtain ⟨eW⟩ := same W (hw.trans hY) hwc hwn
  exact ⟨eW.trans e.symm⟩

end OMA.R_Erdos910_erdos_910_parts_i_R4
