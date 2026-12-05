import OMAStatements.S_mo_135967
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_135967.main := by
  intro n a b joint s jointInSpan
  set C := convexHull ℝ (Set.range jointInSpan) with hC
  have hspan : Submodule.span ℝ (Set.range jointInSpan) = ⊤ := by
    have h1 : Set.range jointInSpan = ((↑) : s → ℝ × ℝ) ⁻¹' (Set.range joint) := by
      ext v
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨x, rfl⟩
      · rintro ⟨x, hx⟩; exact ⟨x, Subtype.ext hx⟩
    rw [h1]
    exact Submodule.span_span_coe_preimage
  constructor
  · rintro ⟨c, d, hnn, x0, hx0⟩ h0
    let φ : (ℝ × ℝ) →L[ℝ] ℝ := c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ
    let ψ : s →L[ℝ] ℝ := φ.comp s.subtypeL
    have hψ : ∀ v : s, ψ v = c * (v : ℝ × ℝ).1 + d * (v : ℝ × ℝ).2 := by
      intro v; simp [ψ, φ]
    have hCnn : C ⊆ {v | 0 ≤ ψ v} := by
      apply convexHull_min
      · rintro _ ⟨x, rfl⟩
        simp only [Set.mem_ofPred_eq, hψ]
        exact hnn x
      · exact convex_halfSpace_ge ψ.isLinear 0
    set w := jointInSpan x0
    have hw : ψ w ≠ 0 := by rw [hψ]; exact hx0
    have hnhds : C ∈ nhds (0 : s) := mem_interior_iff_mem_nhds.mp h0
    have hcont : Continuous (fun t : ℝ => t • w) := continuous_id.smul continuous_const
    have : (fun t : ℝ => t • w) ⁻¹' C ∈ nhds (0 : ℝ) := by
      apply hcont.continuousAt.preimage_mem_nhds
      simpa using hnhds
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp this
    have hp : (ε / 2) • w ∈ C := hball (by simp [abs_of_pos hε]; linarith)
    have hm : (-(ε / 2)) • w ∈ C := hball (by simp [abs_of_pos hε]; linarith)
    have hp' := hCnn hp
    have hm' := hCnn hm
    simp only [Set.mem_ofPred_eq, map_smul, smul_eq_mul] at hp' hm'
    have h1 : ε / 2 * ψ w = 0 := by nlinarith
    rcases mul_eq_zero.mp h1 with h | h
    · linarith
    · exact hw h
  · intro h0
    have hconv : Convex ℝ C := convex_convexHull ℝ _
    have h0C : (0 : s) ∈ C := by
      apply subset_convexHull
      refine ⟨⟨0, fun i => le_refl 0⟩, ?_⟩
      apply Subtype.ext
      simp [jointInSpan, joint, OMA.S_mo_135967.form]
    have hint : (interior C).Nonempty := by
      rw [hconv.interior_nonempty_iff_affineSpan_eq_top,
        AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ s s ⟨0, h0C⟩]
      rw [eq_top_iff, ← hspan]
      apply Submodule.span_le.mpr
      intro v hv
      have hvC : v ∈ C := subset_convexHull ℝ _ hv
      have := vsub_mem_vectorSpan ℝ hvC h0C
      simpa using this
    obtain ⟨f, u, hf0, hfC, hu⟩ := geometric_hahn_banach_of_nonempty_interior hconv
      (convex_singleton (0 : s)) (Set.disjoint_singleton_right.mpr h0) hint
      (Set.singleton_nonempty 0)
    have hu0 : u ≤ 0 := by simpa using hu 0 rfl
    have hex : ∃ x, f (jointInSpan x) ≠ 0 := by
      by_contra hne
      push Not at hne
      apply hf0
      have : (f : s →ₗ[ℝ] ℝ) = 0 :=
        LinearMap.ext_on_range hspan (fun x => by simpa using hne x)
      ext v
      simpa using congrArg (fun g : s →ₗ[ℝ] ℝ => g v) this
    obtain ⟨g, hg⟩ := LinearMap.exists_extend (-(f : s →ₗ[ℝ] ℝ))
    have hgv : ∀ p : ℝ × ℝ, g p = g (1, 0) * p.1 + g (0, 1) * p.2 := by
      intro p
      have : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      conv_lhs => rw [this]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hgj : ∀ x, g (joint x) = - f (jointInSpan x) := by
      intro x
      have := congrArg (fun h : s →ₗ[ℝ] ℝ => h (jointInSpan x)) hg
      simpa using this
    refine ⟨g (1, 0), g (0, 1), fun x => ?_, ?_⟩
    · rw [← hgv, hgj]
      have := hfC _ (subset_convexHull ℝ _ (Set.mem_range_self x))
      linarith
    · obtain ⟨x, hx⟩ := hex
      refine ⟨x, ?_⟩
      rw [← hgv, hgj]
      exact neg_ne_zero.mpr hx
