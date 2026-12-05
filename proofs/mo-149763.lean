import OMAStatements.S_mo_149763
import Mathlib
open OMA.S_mo_149763 Set Topology Manifold
open scoped ContDiff
 theorem OMA.solution : type_of% @OMA.S_mo_149763.main := by
  intro n hn M _ _ _ _ _ _ _ _ d c hc h
  classical
  by_contra hnc
  let K := CompactExhaustion.choice M
  have mono : Monotone (fun j => (K j : Set M)) := monotone_nat_of_le_succ fun j => (K.subset_interior_succ j).trans interior_subset
  have out (j : ℕ) : ∃ x : M, x ∉ K j := by
    by_contra! hh
    exact hnc ((show (K j : Set M) = univ from eq_univ_of_forall hh) ▸ K.isCompact j)
  choose v hv using out
  let s := range v
  have loc (p : M) : ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U, x ∈ s → x = p := by
    obtain ⟨j,hj⟩ := K.exists_mem p
    let T := ((Finset.range (j+1)).image v).erase p
    refine ⟨interior (K (j+1) : Set M) \ (T : Set M), isOpen_interior.sdiff T.finite_toSet.isClosed, ⟨K.subset_interior_succ j hj, by simp [T]⟩, ?_⟩
    rintro x hx ⟨k,rfl⟩
    by_contra ne
    have hk : k < j+1 := by
      by_contra! hle
      exact hv k (mono hle (interior_subset hx.1))
    exact hx.2 (Finset.mem_erase.mpr ⟨ne, Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,rfl⟩⟩)
  have ha : AnalyticSet (n := n) s := by
    intro p
    obtain ⟨U,hU,hp,hu⟩ := loc p
    by_cases ps : p ∈ s
    · let e := chartAt (E n) p
      refine ⟨U ∩ e.source, hU.inter e.open_source, ⟨hp,mem_chart_source _ _⟩, n, fun i x => e x i - e p i, ?_, ?_⟩
      · intro i
        exact (((ContinuousLinearMap.proj i : E n →L[ℂ] ℂ).contMDiff.comp_contMDiffOn ((contMDiffOn_chart (I := 𝓘(ℂ, E n)) (x := p)).mono inter_subset_right))).sub contMDiffOn_const
      · intro x hx
        constructor
        · intro hs
          simp [hu x hx.1 hs]
        · intro H
          have he : e x = e p := funext fun i => sub_eq_zero.mp (H i)
          exact (e.injOn hx.2 (mem_chart_source _ _) he) ▸ ps
    · refine ⟨U,hU,hp,1,fun _ _ => 1,fun _ => contMDiffOn_const,?_⟩
      intro x hx
      simp [show x ∉ s from fun hs => ps (hu x hx hs ▸ hs)]
  have hf (i : Fin d) : ((fun x => c x i) '' s).Finite := by
    obtain ⟨t,ht,he⟩ := h s ha i
    have hcnt : ((fun x => c x i) '' s).Countable := (countable_range v).image _
    rw [he] at hcnt ⊢
    apply t.finite_toSet.sUnion
    intro a ha'
    have small := hcnt.mono (subset_sUnion_of_mem ha')
    apply Set.Subsingleton.finite
    intro x hx y hy
    exact le_antisymm (Cardinal.Real.Icc_countable_iff.mp (small.mono ((ht a ha').out hy hx))) (Cardinal.Real.Icc_countable_iff.mp (small.mono ((ht a ha').out hx hy)))
  have fs : s.Finite := Set.Finite.of_finite_image (f := c) ((Set.Finite.pi hf).subset (by rintro _ ⟨x,hx,rfl⟩ i _; exact ⟨x,hx,rfl⟩)) hc.injOn
  obtain ⟨j,hj⟩ := K.exists_superset_of_isCompact fs.isCompact
  exact hv j (hj (mem_range_self j))
