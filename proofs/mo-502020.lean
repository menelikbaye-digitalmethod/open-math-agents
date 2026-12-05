import OMAStatements.S_mo_502020
import Mathlib.Order.Zorn
import Mathlib.Topology.Separation.Profinite

open Set OMA.S_mo_502020

section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

private theorem isPreconnected_iInter_of_directed {ι : Type*} [Nonempty ι]
    {K : ι → Set X} (hdir : Directed (· ⊇ ·) K) (hclosed : ∀ i, IsClosed (K i))
    (hconn : ∀ i, IsPreconnected (K i)) : IsPreconnected (⋂ i, K i) := by
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed (isClosed_iInter hclosed)]
  intro A B hA hB hcover hdisj
  obtain ⟨V, W, hV, hW, hAV, hBW, hVW⟩ := normal_separation hA hB hdisj
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_compactSpace hdir hclosed
    (fun x hx ↦ (hV.union hW).mem_nhds (union_subset_union hAV hBW (hcover hx)))
  have hVW' : K i ∩ (V ∩ W) = ∅ := by rw [hVW.inter_eq, inter_empty]
  rcases (isPreconnected_iff_subset_of_disjoint.mp (hconn i) V W hV hW hi hVW') with hiV | hiW
  · left
    intro x hx
    exact (hcover hx).resolve_right
      (fun hxB ↦ disjoint_left.mp hVW (hiV (iInter_subset K i hx)) (hBW hxB))
  · right
    intro x hx
    exact (hcover hx).resolve_left
      (fun hxA ↦ disjoint_left.mp hVW (hAV hxA) (hiW (iInter_subset K i hx)))

private theorem exists_minimal_subcontinuum [ConnectedSpace X] {U : Set X}
    (hne : U.Nonempty) :
    ∃ K : Set X, Minimal (fun S ↦ Subcontinuum S ∧ U ⊆ S) K := by
  let S : Set (Set X) := {C | Subcontinuum C ∧ U ⊆ C}
  have huniv : univ ∈ S := ⟨⟨isCompact_univ, isConnected_univ⟩, subset_univ U⟩
  have hbound : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ lb ∈ S, ∀ R ∈ c, lb ⊆ R := by
    intro c hc hchain hnonempty
    have : Nonempty c := hnonempty.to_subtype
    have hclosed (i : c) : IsClosed (i : Set X) := (hc i.2).1.1.isClosed
    have hcontains : U ⊆ ⋂ i : c, (i : Set X) :=
      subset_iInter (fun i ↦ (hc i.2).2)
    have hdir : Directed (· ⊇ ·) (fun i : c ↦ (i : Set X)) := by
      intro i j
      rcases hchain.total i.2 j.2 with hij | hji
      · exact ⟨i, Subset.rfl, hij⟩
      · exact ⟨j, hji, Subset.rfl⟩
    have hconn : IsPreconnected (⋂ i : c, (i : Set X)) :=
      isPreconnected_iInter_of_directed hdir hclosed
        (fun i ↦ (hc i.2).1.2.isPreconnected)
    exact ⟨_, ⟨⟨(isClosed_iInter hclosed).isCompact, hne.mono hcontains, hconn⟩, hcontains⟩,
      fun i hi ↦ iInter_subset (fun j : c ↦ (j : Set X)) ⟨i, hi⟩⟩
  obtain ⟨K, _, hK⟩ := zorn_superset_nonempty S hbound univ huniv
  exact ⟨K, hK⟩

/-- Adjoin every component of `F` that intersects `A`. -/
private def adjoinComponents (F A : Set X) : Set X :=
  A ∪ (Subtype.val : F → X) ''
    (ConnectedComponents.mk ⁻¹' (ConnectedComponents.mk '' ((Subtype.val : F → X) ⁻¹' A)))

private theorem adjoinComponents_subcontinuum {F A : Set X} (hF : IsClosed F)
    (hA : Subcontinuum A) : Subcontinuum (adjoinComponents F A) := by
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  let q : F → ConnectedComponents F := ConnectedComponents.mk
  have hq : Continuous q := ConnectedComponents.continuous_coe
  have himage : IsClosed (q '' ((Subtype.val : F → X) ⁻¹' A)) :=
    ((hA.1.isClosed.preimage continuous_subtype_val).isCompact.image hq).isClosed
  refine ⟨hA.1.union ((himage.preimage hq).isCompact.image continuous_subtype_val),
    hA.2.nonempty.mono subset_union_left, ?_⟩
  obtain ⟨a, ha⟩ := hA.2.nonempty
  apply isPreconnected_of_forall a
  rintro x (hx | ⟨z, ⟨y, hy, hyz⟩, rfl⟩)
  · exact ⟨A, subset_union_left, ha, hx, hA.2.isPreconnected⟩
  · let C : Set X := (Subtype.val : F → X) '' connectedComponent y
    have hyC : (y : X) ∈ C := ⟨y, mem_connectedComponent, rfl⟩
    have hC : IsPreconnected C :=
      isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    refine ⟨A ∪ C, union_subset subset_union_left ?_, Or.inl ha, Or.inr ?_,
      IsPreconnected.union (y : X) (show (y : X) ∈ A from hy) hyC hA.2.isPreconnected hC⟩
    · rintro w ⟨w', hw', rfl⟩
      exact Or.inr ⟨w', ⟨y, hy, ConnectedComponents.coe_eq_coe'.2 hw' |>.symm⟩, rfl⟩
    · exact ⟨z, ConnectedComponents.coe_eq_coe'.1 hyz.symm, rfl⟩

/-- Every component of the closed complement meets the closure of the open set. -/
private theorem component_meets_closure [ConnectedSpace X] {U : Set X}
    (ho : IsOpen U) (hne : U.Nonempty) (x : (Uᶜ : Set X)) :
    ConnectedComponents.mk x ∈
      ConnectedComponents.mk '' ((Subtype.val : (Uᶜ : Set X) → X) ⁻¹' closure U) := by
  let F : Set X := Uᶜ
  have hF : IsClosed F := ho.isClosed_compl
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  let q : F → ConnectedComponents F := ConnectedComponents.mk
  have hq : Continuous q := ConnectedComponents.continuous_coe
  let P : Set (ConnectedComponents F) := q '' ((Subtype.val : F → X) ⁻¹' closure U)
  change q x ∈ P
  by_contra hx
  have hP : IsClosed P :=
    ((isClosed_closure.preimage continuous_subtype_val).isCompact.image hq).isClosed
  obtain ⟨V, hV, hxV, hVP⟩ := compact_exists_isClopen_in_isOpen hP.isOpen_compl hx
  let D : Set F := q ⁻¹' V
  have hD : IsClopen D := ⟨hV.isClosed.preimage hq, hV.isOpen.preimage hq⟩
  obtain ⟨O, hO, hOD⟩ := isOpen_induced_iff.mp hD.isOpen
  -- A clopen subset of the complement that avoids `closure U` is clopen in `X`.
  let C : Set X := (Subtype.val : F → X) '' D
  have hCeq : C = O ∩ (closure U)ᶜ := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, fun hwcl ↦ hVP hw ⟨w, hwcl, rfl⟩⟩
      change w ∈ (Subtype.val : F → X) ⁻¹' O
      rwa [hOD]
    · rintro ⟨hzo, hzcl⟩
      let w : F := ⟨z, fun hzU ↦ hzcl (subset_closure hzU)⟩
      refine ⟨w, ?_, rfl⟩
      rw [← hOD]
      exact hzo
  have hC : IsClopen C := ⟨hF.isClosedEmbedding_subtypeVal.isClosedMap _ hD.isClosed, by
    rw [hCeq]
    exact hO.inter isClosed_closure.isOpen_compl⟩
  have hCu := hC.eq_univ ⟨x, x, hxV, rfl⟩
  obtain ⟨u, hu⟩ := hne
  have huC : u ∈ C := hCu ▸ mem_univ u
  rw [hCeq] at huC
  exact huC.2 (subset_closure hu)

end

theorem OMA.solution : type_of% @OMA.S_mo_502020.main := by
  intro X _ _ _ _ _ hHD U ho hne
  have hU : U.Nontrivial := by
    rcases hne.exists_eq_singleton_or_nontrivial with ⟨x, hx⟩ | h
    · have hcl : IsClosed U := hx ▸ isClosed_singleton
      have heq := IsClopen.eq_univ ⟨hcl, ho⟩ hne
      exact (nontrivial_univ.not_subset_singleton (heq ▸ hx).subset).elim
    · exact h
  obtain ⟨K, hK⟩ := exists_minimal_subcontinuum hne
  obtain ⟨A, B, hA, hB, hAK, hBK, hAB⟩ := hHD K hK.prop.1 (hU.mono hK.prop.2)
  -- The closed set `K` meets each component of the complement.
  have hclosure : closure U ⊆ K := closure_minimal hK.prop.2 hK.prop.1.1.isClosed
  have hmiss (C : Set X) (hC : Subcontinuum C) (hCK : C ⊂ K) :
      ¬ U ⊆ adjoinComponents Uᶜ C := by
    intro h
    apply hCK.ne
    apply hK.eq_of_subset ⟨hC, ?_⟩ hCK.subset
    intro x hx
    rcases h hx with hxC | ⟨z, _, rfl⟩
    · exact hxC
    · exact (z.2 hx).elim
  have hAu := hmiss A hA hAK
  have hBu := hmiss B hB hBK
  have hcover : adjoinComponents Uᶜ A ∪ adjoinComponents Uᶜ B = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ U
    · have hxAB : x ∈ A ∪ B := hAB ▸ hK.prop.2 hx
      exact hxAB.imp (fun h ↦ Or.inl h) (fun h ↦ Or.inl h)
    · let z : (Uᶜ : Set X) := ⟨x, hx⟩
      obtain ⟨y, hy, hyz⟩ := component_meets_closure ho hne z
      have hyAB : (y : X) ∈ A ∪ B := hAB ▸ hclosure hy
      exact hyAB.imp (fun h ↦ Or.inr ⟨z, ⟨y, h, hyz⟩, rfl⟩)
        (fun h ↦ Or.inr ⟨z, ⟨y, h, hyz⟩, rfl⟩)
  refine ⟨_, _, ⟨adjoinComponents_subcontinuum ho.isClosed_compl hA,
    adjoinComponents_subcontinuum ho.isClosed_compl hB, ?_, ?_, hcover⟩, hAu, hBu⟩
  · exact ssubset_of_subset_of_ne (subset_univ _) (fun h ↦ hAu (h ▸ subset_univ _))
  · exact ssubset_of_subset_of_ne (subset_univ _) (fun h ↦ hBu (h ▸ subset_univ _))
