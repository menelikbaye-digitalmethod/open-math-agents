import OMAStatements.S_arxiv_2402_15311

open Filter Topology Set

namespace K2402

theorem main_proof (V : Type*) [Finite V] (N : V → Finset V) (a : ℝ → V → V → ℝ)
    (u v du dv : ℝ → V → ℝ)
    (ha : ∀ t : ℝ, 0 ≤ t → ∀ i : V, ∀ j ∈ N i, 0 ≤ a t i j)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ i : V,
      HasDerivWithinAt (fun s : ℝ => u s i) (du t i) (Set.Ici 0) t)
    (hv : ∀ t : ℝ, 0 ≤ t → ∀ i : V,
      HasDerivWithinAt (fun s : ℝ => v s i) (dv t i) (Set.Ici 0) t)
    (hineq : ∀ t : ℝ, 0 ≤ t → ∀ i : V,
      dv t i - ∑ j ∈ N i, a t i j * (v t j - v t i) <
        du t i - ∑ j ∈ N i, a t i j * (u t j - u t i))
    (h0 : ∀ i : V, v 0 i ≤ u 0 i) :
    ∀ t : ℝ, 0 ≤ t → ∀ i : V, v t i ≤ u t i := by
  have hw : ∀ t : ℝ, 0 ≤ t → ∀ i : V,
      HasDerivWithinAt (fun s : ℝ => u s i - v s i) (du t i - dv t i) (Ici 0) t :=
    fun t ht i => (hu t ht i).sub (hv t ht i)
  let s : Set ℝ := {t | ∀ i, 0 ≤ u t i - v t i}
  intro T hT
  have hcont : ∀ i, ContinuousOn (fun t : ℝ => u t i - v t i) (Icc 0 T) := by
    intro i t ht
    exact ((hw t ht.1 i).continuousWithinAt).mono Icc_subset_Ici_self
  have hclosed : IsClosed (s ∩ Icc 0 T) := by
    have : s ∩ Icc 0 T = Icc 0 T ∩ ⋂ i, (Icc 0 T ∩ (fun t : ℝ => u t i - v t i) ⁻¹' Ici 0) := by
      ext t
      simp only [s, mem_inter_iff, mem_setOf_eq, mem_iInter, mem_preimage, mem_Ici]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, fun i => ⟨h2, h1 i⟩⟩
      · rintro ⟨h2, h1⟩
        exact ⟨fun i => (h1 i).2, h2⟩
    rw [this]
    exact isClosed_Icc.inter (isClosed_iInter fun i =>
      (hcont i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  have h0s : (0 : ℝ) ∈ s := fun i => sub_nonneg.mpr (h0 i)
  have hgt : ∀ x ∈ s ∩ Ico 0 T, s ∈ 𝓝[>] x := by
    rintro x ⟨hxs, hx0, hxT⟩
    have hsub : Ioi x ⊆ Ici (0 : ℝ) := fun t ht => le_trans hx0 (le_of_lt ht)
    show ∀ᶠ t in 𝓝[>] x, ∀ i, 0 ≤ u t i - v t i
    rw [Filter.eventually_all]
    intro i
    rcases (hxs i).lt_or_eq with hpos | hzero
    · have hc : ContinuousWithinAt (fun t : ℝ => u t i - v t i) (Ioi x) x :=
        ((hw x hx0 i).continuousWithinAt).mono hsub
      exact (Filter.Tendsto.eventually_const_lt hpos hc).mono fun t ht => le_of_lt ht
    · have hdpos : 0 < du x i - dv x i := by
        have h1 := hineq x hx0 i
        have h2 : 0 ≤ ∑ j ∈ N i, a x i j * ((u x j - v x j) - (u x i - v x i)) := by
          apply Finset.sum_nonneg
          intro j hj
          rw [← hzero, sub_zero]
          exact mul_nonneg (ha x hx0 i j hj) (hxs j)
        have h3 : ∑ j ∈ N i, a x i j * ((u x j - v x j) - (u x i - v x i)) =
            ∑ j ∈ N i, a x i j * (u x j - u x i) - ∑ j ∈ N i, a x i j * (v x j - v x i) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          ring
        linarith
      have hd : HasDerivWithinAt (fun t : ℝ => u t i - v t i) (du x i - dv x i) (Ioi x) x :=
        (hw x hx0 i).mono hsub
      have ht := (hasDerivWithinAt_iff_tendsto_slope' (fun h => lt_irrefl x h)).mp hd
      filter_upwards [Filter.Tendsto.eventually_const_lt hdpos ht, self_mem_nhdsWithin]
        with t hslope htx
      rw [slope_def_field] at hslope
      have htx' : 0 < t - x := sub_pos.mpr (show x < t from htx)
      have key : 0 < (u t i - v t i) - (u x i - v x i) :=
        (div_pos_iff_of_pos_right htx').mp hslope
      linarith
  have hsubset := hclosed.Icc_subset_of_forall_mem_nhdsWithin h0s hgt
  intro i
  have := hsubset ⟨hT, le_refl T⟩ i
  linarith

end K2402

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15311.main := by
  intro V _ N a u v du dv ha hu hv hineq h0
  exact K2402.main_proof V N a u v du dv ha hu hv hineq h0
