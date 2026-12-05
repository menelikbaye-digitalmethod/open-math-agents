import OMAStatements.S_mo_492262

open Set

/-- Isbell's separation property for the closures of the two open pieces. -/
private theorem stoneCech_closures_inter_subset {X : Type*} [TopologicalSpace X]
    {C U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hpartition : Cᶜ = U ∪ V) :
    closure (stoneCechUnit '' U) ∩ closure (stoneCechUnit '' V) ⊆
      closure (stoneCechUnit '' C) := by
  classical
  have hfrontier : frontier U ⊆ C := by
    intro y hy
    rw [frontier, hU.interior_eq] at hy
    by_contra hyC
    have hyUV : y ∈ U ∪ V := by
      rw [← hpartition]
      exact hyC
    exact hyUV.elim hy.2 (fun hyV => disjoint_left.mp (hUV.closure_left hV) hy.1 hyV)
  rintro x ⟨hxU, hxV⟩
  by_contra hxC
  obtain ⟨f, hf, hf_zero, hf_one⟩ :=
    CompletelyRegularSpace.completely_regular x _ isClosed_closure hxC
  let g : X → ↥unitInterval := U.piecewise (f ∘ stoneCechUnit) (fun _ => 1)
  have hg : Continuous g := by
    apply (hf.comp continuous_stoneCechUnit).piecewise _ continuous_const
    intro y hy
    exact hf_one (subset_closure (mem_image_of_mem _ (hfrontier hy)))
  have h_eq_U : EqOn (stoneCechExtend hg) f (stoneCechUnit '' U) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [stoneCechExtend_stoneCechUnit]
    exact piecewise_eq_of_mem U _ _ hy
  have h_eq_V : EqOn (stoneCechExtend hg) (fun _ => 1) (stoneCechUnit '' V) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [stoneCechExtend_stoneCechUnit]
    exact piecewise_eq_of_notMem U _ _ (fun hyU => disjoint_left.mp hUV hyU hy)
  have hzero : stoneCechExtend hg x = 0 :=
    (h_eq_U.closure (continuous_stoneCechExtend hg) hf hxU).trans hf_zero
  have hone : stoneCechExtend hg x = 1 :=
    h_eq_V.closure (continuous_stoneCechExtend hg) continuous_const hxV
  exact zero_ne_one (hzero.symm.trans hone)

/-- In the disjoint decomposition off the separator, a piece is the complement
of the separator together with the opposite closed set. -/
private theorem isOpen_diff_of_closed_cover {Y : Type*} [TopologicalSpace Y]
    {D E F : Set Y} (hD : IsClosed D) (hF : IsClosed F)
    (hcover : D ∪ (E ∪ F) = univ) (hoverlap : E ∩ F ⊆ D) :
    IsOpen (E \ D) := by
  have heq : E \ D = (D ∪ F)ᶜ := by
    ext x
    have hx : x ∈ D ∪ (E ∪ F) := hcover.symm ▸ mem_univ x
    have hmeet : x ∈ E → x ∈ F → x ∈ D := fun hxE hxF => hoverlap ⟨hxE, hxF⟩
    simp only [mem_sdiff, mem_compl_iff, mem_union] at hx ⊢
    tauto
  rw [heq]
  exact (hD.union hF).isOpen_compl

theorem OMA.solution : type_of% @OMA.S_mo_492262.main := by
  intro X _ _ A B C U V _ hU hV hUV hpartition _ _
  have hcover : C ∪ (U ∪ V) = univ := by
    rw [← hpartition, union_compl_self]
  have hclosureCover : closure (stoneCechUnit '' C) ∪
      (closure (stoneCechUnit '' U) ∪ closure (stoneCechUnit '' V)) = univ := by
    calc
      _ = closure (stoneCechUnit '' (C ∪ (U ∪ V))) := by
        rw [image_union, image_union, closure_union, closure_union]
      _ = univ := by
        rw [hcover, image_univ, denseRange_stoneCechUnit.closure_range]
  have hoverlap := stoneCech_closures_inter_subset hU hV hUV hpartition
  refine ⟨isOpen_diff_of_closed_cover isClosed_closure isClosed_closure hclosureCover hoverlap, ?_⟩
  exact isOpen_diff_of_closed_cover isClosed_closure isClosed_closure
    (by simpa only [union_comm (closure (stoneCechUnit '' V))] using hclosureCover)
    (by simpa only [inter_comm (closure (stoneCechUnit '' V))] using hoverlap)
