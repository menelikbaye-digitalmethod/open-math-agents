import OMAReductions.R_Green54_green_54_R1

open Set Filter MeasureTheory Topology

namespace W1G54

theorem key (μ : Measure (ℕ → ℝ)) [IsFiniteMeasure μ] (c : ENNReal) (B S : Set (ℕ → ℝ))
    (hB : IsCompact B) (hS : IsCompact S) (D : ℕ → Set (ℕ → ℝ))
    (hD : ∀ n, IsCompact (D n) ∧ Convex ℝ (D n) ∧ c ≤ μ (D n) ∧ D n ⊆ B ∧
      D n ⊆ (Finset.range (n + 1)).restrict ⁻¹' ((Finset.range (n + 1)).restrict '' S)) :
    ∃ C : Set (ℕ → ℝ), IsCompact C ∧ Convex ℝ C ∧ C ⊆ S ∧ c ≤ μ C := by
  classical
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hUcof : (U : Filter ℕ) ≤ cofinite := Filter.hyperfilter_le_cofinite
  let C : Set (ℕ → ℝ) := {x | ∀ V ∈ 𝓝 x, ∀ᶠ n in (U : Filter ℕ), (V ∩ D n).Nonempty}
  have hCclosed : IsClosed C := by
    rw [isClosed_iff_nhds]
    intro x hx V hV
    obtain ⟨W, hWV, hWo, hxW⟩ := mem_nhds_iff.1 hV
    obtain ⟨y, hyW, hyC⟩ := hx W (hWo.mem_nhds hxW)
    filter_upwards [hyC W (hWo.mem_nhds hyW)] with n hn
    obtain ⟨z, hzW, hzD⟩ := hn
    exact ⟨z, hWV hzW, hzD⟩
  have hCB : C ⊆ B := by
    intro x hx
    by_contra hxB
    have hev := hx Bᶜ (hB.isClosed.isOpen_compl.mem_nhds hxB)
    obtain ⟨n, z, hz1, hz2⟩ := hev.exists
    exact hz1 ((hD n).2.2.2.1 hz2)
  have hCcpt : IsCompact C := hB.of_isClosed_subset hCclosed hCB
  have hCconv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab V hV
    have hcont : Continuous (fun p : (ℕ → ℝ) × (ℕ → ℝ) => a • p.1 + b • p.2) := by
      fun_prop
    have hpre : (fun p : (ℕ → ℝ) × (ℕ → ℝ) => a • p.1 + b • p.2) ⁻¹' V ∈ 𝓝 (x, y) :=
      hcont.continuousAt.preimage_mem_nhds hV
    rw [nhds_prod_eq] at hpre
    obtain ⟨V1, hV1, V2, hV2, hsub⟩ := Filter.mem_prod_iff.1 hpre
    filter_upwards [hx V1 hV1, hy V2 hV2] with n h1 h2
    obtain ⟨p, hp1, hpD⟩ := h1
    obtain ⟨q, hq2, hqD⟩ := h2
    exact ⟨a • p + b • q, hsub (Set.mk_mem_prod hp1 hq2), (hD n).2.1 hpD hqD ha hb hab⟩
  have hCS : C ⊆ S := by
    intro x hx
    rw [← hS.isClosed.closure_eq, mem_closure_iff_nhds]
    intro V hV
    rw [nhds_pi, Filter.mem_pi] at hV
    obtain ⟨I, hI, t, ht, hIt⟩ := hV
    obtain ⟨m, hm⟩ := hI.bddAbove
    have hpi : I.pi t ∈ 𝓝 x := by
      rw [nhds_pi]
      exact Filter.pi_mem_pi hI (fun i _ => ht i)
    have hge : ∀ᶠ n in (U : Filter ℕ), m ≤ n :=
      hUcof (by rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop m)
    obtain ⟨n, ⟨y, hyI, hyD⟩, hmn⟩ := ((hx _ hpi).and hge).exists
    obtain ⟨s, hsS, hs⟩ := (hD n).2.2.2.2 hyD
    refine ⟨s, hIt ?_, hsS⟩
    intro i hi
    have hin : i ∈ Finset.range (n + 1) := Finset.mem_range.2 (by have := hm hi; omega)
    have hsi : s i = y i := congrFun hs ⟨i, hin⟩
    rw [hsi]
    exact hyI i hi
  have hsubW : ∀ W : Set (ℕ → ℝ), IsOpen W → C ⊆ W → ∀ᶠ n in (U : Filter ℕ), D n ⊆ W := by
    intro W hW hCW
    by_contra hne
    rw [Filter.not_eventually, Ultrafilter.frequently_iff_eventually] at hne
    let g : ℕ → (ℕ → ℝ) := fun n =>
      if h : ¬ D n ⊆ W then (Set.not_subset.1 h).choose else 0
    have hg : ∀ᶠ n in (U : Filter ℕ), g n ∈ D n ∧ g n ∉ W := by
      filter_upwards [hne] with n hn
      simp only [g, dif_pos hn]
      exact (Set.not_subset.1 hn).choose_spec
    have hle : ((Ultrafilter.map g U : Ultrafilter (ℕ → ℝ)) : Filter (ℕ → ℝ)) ≤ 𝓟 (B \ W) := by
      rw [Filter.le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
      filter_upwards [hg] with n hn
      exact ⟨(hD n).2.2.2.1 hn.1, hn.2⟩
    obtain ⟨z, hz, hzle⟩ := (hB.diff hW).ultrafilter_le_nhds _ hle
    have hzC : z ∈ C := by
      intro V hV
      have hV' : g ⁻¹' V ∈ (U : Filter ℕ) := by
        have := hzle hV
        rwa [Ultrafilter.coe_map, Filter.mem_map] at this
      filter_upwards [hV', hg] with n h1 h2
      exact ⟨g n, h1, h2.1⟩
    exact hz.2 (hCW hzC)
  refine ⟨C, hCcpt, hCconv, hCS, ?_⟩
  by_contra hlt
  push_neg at hlt
  obtain ⟨W, hCW, hWo, hWμ⟩ := Set.exists_isOpen_lt_of_lt C c hlt
  obtain ⟨n, hn⟩ := (hsubW W hWo hCW).exists
  exact absurd (((hD n).2.2.1).trans (measure_mono hn)) (not_le.2 hWμ)

end W1G54

theorem OMA.solution : OMA.R_Green54_green_54_R1.H2 := by
  intro μ _ c B S hB hS D hD
  exact W1G54.key μ c B S hB hS D hD
