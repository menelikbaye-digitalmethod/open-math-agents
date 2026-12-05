import OMAReductions.R_Homogeneous_monolithicSpace_exists_nhds_generated_countable_R1
-- Original proof and first-solve credit: @LordMike, PR #95205.
-- Shorter compactness argument: @ANaka.

/-!
The separable case. Monolithicity bounds the network weight of the whole space by its density,
so a countable network exists. In a compact Hausdorff space with a countable network N, for a
point x take, for each member n of N whose closure misses x, a closed neighbourhood of x missing
that closure; these countably many neighbourhoods meet in the point x alone, and compactness makes
the generated filter converge by uniqueness of its cluster point.
-/

open scoped Cardinal Topology

namespace OMA.R1FCMono

/-- In a compact Hausdorff space with a countable network every point has countable character. -/
lemma countablyGenerated_of_network {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {N : Set (Set X)} (hN : TopologicalSpace.IsNetwork N) (hNc : N.Countable) (x : X) :
    (𝓝 x).IsCountablyGenerated := by
  let C : Set (Set X) := {n | n ∈ N ∧ x ∉ closure n}
  have hCc : C.Countable := hNc.mono fun n hn => hn.1
  have : Countable C := hCc.to_subtype
  have hK : ∀ n : C, ∃ K ∈ 𝓝 x, IsClosed K ∧ K ⊆ (closure (n : Set X))ᶜ := fun n =>
    exists_mem_nhds_isClosed_subset (isClosed_closure.isOpen_compl.mem_nhds n.2.2)
  choose K hKx hKc hKs using hK
  have hsub : (⋂ n, K n) ⊆ {x} := by
    intro y hy
    by_contra hne
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation (Ne.symm hne)
    obtain ⟨n, hnN, hyn, hnV⟩ := hN hV y hyV
    have hxn : x ∉ closure n := by
      intro hx
      have h1 : (U ∩ n).Nonempty := mem_closure_iff.1 hx U hU hxU
      obtain ⟨z, hzU, hzn⟩ := h1
      exact Set.disjoint_left.1 hUV hzU (hnV hzn)
    have := hKs ⟨n, hnN, hxn⟩ (Set.mem_iInter.1 hy ⟨n, hnN, hxn⟩)
    exact this (subset_closure hyn)
  have heq : 𝓝 x = ⨅ n, Filter.principal (K n) := by
    refine le_antisymm (le_iInf fun n => Filter.le_principal_iff.2 (hKx n)) ?_
    apply le_nhds_of_unique_clusterPt
    intro y hy
    apply Set.mem_singleton_iff.mp
    apply hsub
    exact Set.mem_iInter.mpr fun n =>
      isClosed_iff_clusterPt.mp (hKc n) y (hy.mono (iInf_le _ n))
  rw [heq]
  infer_instance

/-- A separable monolithic space has a countable network. -/
lemma exists_countable_network (X : Type) [TopologicalSpace X] [Homogeneous.MonolithicSpace X]
    [TopologicalSpace.SeparableSpace X] :
    ∃ N : Set (Set X), TopologicalSpace.IsNetwork N ∧ N.Countable := by
  have hnw : TopologicalSpace.networkWeight X ≤ ℵ₀ :=
    (Homeomorph.Set.univ X).symm.isInducing.networkWeight_le.trans
      ((Homogeneous.MonolithicSpace.networkWeight_le_density (Set.univ : Set X)).trans
        (TopologicalSpace.density_le_aleph0_iff.mpr inferInstance))
  obtain ⟨N, hN, hcard⟩ :=
    TopologicalSpace.exists_isNetwork_mk_add_aleph0_eq_networkWeight (X := X)
  exact ⟨N, hN, Cardinal.le_aleph0_iff_set_countable.mp
    ((le_self_add : #N ≤ #N + ℵ₀).trans (hcard.trans_le hnw))⟩

end OMA.R1FCMono

open scoped Cardinal Topology in
theorem OMA.solution : OMA.R_Homogeneous_monolithicSpace_exists_nhds_generated_countable_R1.H1 := by
  intro X t _ _ hne _ _
  obtain ⟨N, hN, hNc⟩ := OMA.R1FCMono.exists_countable_network X
  obtain ⟨x⟩ := hne
  exact ⟨x, OMA.R1FCMono.countablyGenerated_of_network hN hNc x⟩
