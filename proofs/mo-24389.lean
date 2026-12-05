import OMAStatements.S_mo_24389
import Mathlib
open Set Filter Topology
theorem OMA.solution : type_of% @OMA.S_mo_24389.main := by
  classical
  intro X _ _ _ E _ p hp S hS s hs hps
  by_cases he : S.Nonempty
  swap
  · have hz : S = ∅ := Set.not_nonempty_iff_eq_empty.mp he
    subst S
    exact ⟨∅, isOpen_empty, Subset.rfl, s, hs, hps, fun _ => rfl⟩
  have localData (x : X) : ∃ (D : Set X) (f : X → E), IsOpen D ∧ x ∈ D ∧
      (∀ y : S, y.val ∈ D → f y.val = s y) ∧
      ((D ∩ S).Nonempty → ∀ y ∈ D, ContinuousAt f y ∧ p (f y) = y) := by
    by_cases hx : x ∈ S
    swap
    · exact ⟨Sᶜ, fun _ => s ⟨he.choose, he.choose_spec⟩, hS.isOpen_compl,hx,
        fun y hy => False.elim (hy y.property), by simp⟩
    let a : S := ⟨x,hx⟩
    obtain ⟨e, ha, heq⟩ := hp (s a)
    have hpre : IsOpen (s ⁻¹' e.source) := e.open_source.preimage hs
    obtain ⟨V,hV,hVe⟩ := isOpen_induced_iff.mp hpre
    have hv : x ∈ V := by change a ∈ Subtype.val ⁻¹' V; rw [hVe]; exact ha
    have ht : x ∈ e.target := by change a.val ∈ e.target; rw [← hps a, heq]; exact e.map_source ha
    refine ⟨V ∩ e.target, e.symm, hV.inter e.open_target, ⟨hv,ht⟩, ?_, ?_⟩
    · intro y hy
      have h : s y ∈ e.source := by change y ∈ s ⁻¹' e.source; rw [← hVe]; exact hy.1
      rw [← hps y, heq]; exact e.left_inv h
    · intro _ y hy
      exact ⟨e.symm.continuousAt hy.2, by rw [heq]; exact e.right_inv hy.2⟩
  choose D f ho hD hmatch hsec using localData
  choose C hC hc hCD using fun x => exists_mem_nhds_isClosed_subset ((ho x).mem_nhds (hD x))
  obtain ⟨ι,V,hV,hcov,hfin,href⟩ := ParacompactSpace.locallyFinite_refinement X (fun x => interior (C x)) (fun _ => isOpen_interior) (eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hC x)⟩)
  choose k hk using href
  have hcl (i : ι) : closure (V i) ⊆ D (k i) := (closure_minimal ((hk i).trans interior_subset) (hc _)).trans (hCD _)
  have cover (x : X) : ∃ i, x ∈ V i := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
  choose j hj using cover
  let g := fun x => f (k (j x)) x
  let G := {y | ContinuousAt g y ∧ p (g y) = y}
  have near (a : S) : a.val ∈ interior G := by
    let x := a.val
    obtain ⟨e, ha, heq⟩ := hp (s a)
    have prop (i : ι) (hi : x ∈ closure (V i)) : ∀ᶠ y in 𝓝 x, f (k i) y ∈ e.source ∧ ContinuousAt (f (k i)) y ∧ p (f (k i) y) = y := by
      have hd := hcl i hi
      have H := hsec (k i) ⟨x,hd,a.property⟩
      have hh : f (k i) x ∈ e.source := by change f (k i) a.val ∈ e.source; rw [hmatch _ a hd]; exact ha
      filter_upwards [(H x hd).1 (e.open_source.mem_nhds hh), (ho _).mem_nhds hd] with y hy hy'
      exact ⟨hy,H y hy'⟩
    have allp := (hfin.closure.point_finite x).eventually_all.mpr prop
    have excl := hfin.closure.iInter_compl_mem_nhds (fun _ => isClosed_closure) x
    have H : ∀ᶠ y in 𝓝 x, g y = f (k (j x)) y ∧ ContinuousAt (f (k (j x))) y ∧ p (f (k (j x)) y) = y := by
      filter_upwards [allp,excl] with y hy hn
      have hji : x ∈ closure (V (j y)) := by
        by_contra h
        exact (mem_iInter.mp (mem_iInter.mp hn (j y)) h) (subset_closure (hj y))
      obtain ⟨h1,_,h2⟩ := hy (j y) hji
      obtain ⟨h3,h4,h5⟩ := hy (j x) (subset_closure (hj x))
      refine ⟨e.injOn h1 h3 ?_, h4,h5⟩
      simpa [heq] using h2.trans h5.symm
    obtain ⟨W,hW,hoW,hxW⟩ := eventually_nhds_iff.mp H
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hoW.mem_nhds hxW] with y hy
    exact ⟨(hW y hy).2.1.congr_of_eventuallyEq (Filter.mem_of_superset (hoW.mem_nhds hy) (fun z hz => (hW z hz).1)), (hW y hy).1 ▸ (hW y hy).2.2⟩
  exact ⟨interior G,isOpen_interior,fun x hx => near ⟨x,hx⟩, fun x => g x, continuous_iff_continuousAt.mpr (fun x => (interior_subset x.property).1.comp continuousAt_subtype_val), fun x => (interior_subset x.property).2, fun x => hmatch _ x (hcl _ (subset_closure (hj _)))⟩
