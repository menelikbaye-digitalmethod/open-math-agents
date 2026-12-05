import OMAStatements.S_mo_160618

open Filter MeasureTheory Set Topology

namespace OMA.S_mo_160618_proof

private lemma integrable_of_continuous_compact
    {G : Type} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    {h : G → ℝ} (hh : Continuous h) :
    Integrable h μ :=
  hh.integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport h) (subset_univ _))

private lemma continuous_convolve
    {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M]
    {f : M → ℝ} (hf : Continuous f)
    {ψ : G → ℝ} (hψ_cont : Continuous ψ) (hψ_nonneg : ∀ g, 0 ≤ ψ g)
    (hψ_int : ∫ g, ψ g ∂μ = 1) :
    Continuous (fun x => ∫ g, f (g⁻¹ • x) * ψ g ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  let W : Set (G × M) := {p | |f (p.1⁻¹ • p.2) - f (p.1⁻¹ • x₀)| < ε / 2}
  have hW_open : IsOpen W := by
    have hcont : Continuous (fun p : G × M => |f (p.1⁻¹ • p.2) - f (p.1⁻¹ • x₀)|) := by
      have h1 : Continuous (fun p : G × M => f (p.1⁻¹ • p.2)) :=
        hf.comp (continuous_fst.inv.smul continuous_snd)
      have h2 : Continuous (fun p : G × M => f (p.1⁻¹ • x₀)) :=
        hf.comp (continuous_fst.inv.smul continuous_const)
      exact continuous_abs.comp (h1.sub h2)
    exact isOpen_Iio.preimage hcont
  have hW_sub : (univ : Set G) ×ˢ {x₀} ⊆ W := by
    rintro ⟨g, x⟩ ⟨_, hx⟩
    rw [mem_singleton_iff] at hx
    dsimp only at hx
    show |f (g⁻¹ • x) - f (g⁻¹ • x₀)| < ε / 2
    rw [hx, sub_self, abs_zero]
    linarith
  obtain ⟨u, v, _, hv_open, hu_sub, hv_sub, huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hW_open hW_sub
  filter_upwards [hv_open.mem_nhds (hv_sub rfl)] with x hx
  have hint_x : Integrable (fun g => f (g⁻¹ • x) * ψ g) μ :=
    integrable_of_continuous_compact μ
      ((hf.comp (continuous_inv.smul continuous_const)).mul hψ_cont)
  have hint_x₀ : Integrable (fun g => f (g⁻¹ • x₀) * ψ g) μ :=
    integrable_of_continuous_compact μ
      ((hf.comp (continuous_inv.smul continuous_const)).mul hψ_cont)
  have hint_diff : Integrable (fun g => |(f (g⁻¹ • x) - f (g⁻¹ • x₀)) * ψ g|) μ :=
    integrable_of_continuous_compact μ
      (continuous_abs.comp
        (((hf.comp (continuous_inv.smul continuous_const)).sub
          (hf.comp (continuous_inv.smul continuous_const))).mul hψ_cont))
  have hint_bound : Integrable (fun g => (ε / 2) * ψ g) μ :=
    (integrable_of_continuous_compact μ hψ_cont).const_mul (ε / 2)
  rw [Real.dist_eq, ← integral_sub hint_x hint_x₀]
  have hsub : (fun g => f (g⁻¹ • x) * ψ g - f (g⁻¹ • x₀) * ψ g) =
      fun g => (f (g⁻¹ • x) - f (g⁻¹ • x₀)) * ψ g := by
    ext g
    ring
  rw [hsub]
  have h1 : |∫ g, (f (g⁻¹ • x) - f (g⁻¹ • x₀)) * ψ g ∂μ| ≤
      ∫ g, |(f (g⁻¹ • x) - f (g⁻¹ • x₀)) * ψ g| ∂μ := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun g => (f (g⁻¹ • x) - f (g⁻¹ • x₀)) * ψ g)
  have h2 : ∫ g, |(f (g⁻¹ • x) - f (g⁻¹ • x₀)) * ψ g| ∂μ ≤ ∫ g, (ε / 2) * ψ g ∂μ := by
    refine integral_mono hint_diff hint_bound fun g => ?_
    rw [abs_mul, abs_of_nonneg (hψ_nonneg g)]
    have hgx : |f (g⁻¹ • x) - f (g⁻¹ • x₀)| < ε / 2 :=
      huv (mk_mem_prod (hu_sub (mem_univ g)) hx)
    exact mul_le_mul_of_nonneg_right hgx.le (hψ_nonneg g)
  have h3 : ∫ g, (ε / 2) * ψ g ∂μ = ε / 2 := by
    rw [integral_const_mul, hψ_int, mul_one]
  linarith

private lemma eventually_tsupport_subset
    {G : Type} [TopologicalSpace G] [CompactSpace G] [One G]
    {φ : ℕ → G → ℝ}
    (hmono : ∀ n, tsupport (φ (n + 1)) ⊆ tsupport (φ n))
    (hinter : (⋂ n, tsupport (φ n)) = {1})
    {U : Set G} (hU_open : IsOpen U) (h1U : (1 : G) ∈ U) :
    ∃ N : ℕ, ∀ n ≥ N, tsupport (φ n) ⊆ U := by
  have hant : Antitone (fun n => tsupport (φ n)) := antitone_nat_of_succ_le hmono
  have hK_compact : IsCompact (tsupport (φ 0) \ U) :=
    ((isClosed_tsupport (φ 0)).sdiff hU_open).isCompact
  have hK_cov : tsupport (φ 0) \ U ⊆ ⋃ n, (tsupport (φ n))ᶜ := by
    intro g ⟨_, hgU⟩
    have hg1 : g ∉ ({1} : Set G) := by
      intro h
      rw [mem_singleton_iff] at h
      exact hgU (h ▸ h1U)
    rw [← hinter, mem_iInter, not_forall] at hg1
    rcases hg1 with ⟨n, hgn⟩
    exact mem_iUnion.mpr ⟨n, hgn⟩
  obtain ⟨s, hs⟩ := hK_compact.elim_finite_subcover (fun n => (tsupport (φ n))ᶜ)
    (fun n => (isClosed_tsupport (φ n)).isOpen_compl) hK_cov
  refine ⟨s.sup id, fun n hn g hg => ?_⟩
  by_contra hgU
  have hgK : g ∈ tsupport (φ 0) \ U := ⟨hant (Nat.zero_le n) hg, hgU⟩
  have hmem := hs hgK
  simp only [mem_iUnion, mem_compl_iff] at hmem
  rcases hmem with ⟨m, hm, hgm⟩
  have hmn : m ≤ n := le_trans (Finset.le_sup (f := id) hm) hn
  exact hgm (hant hmn hg)

end OMA.S_mo_160618_proof

theorem OMA.solution : type_of% @OMA.S_mo_160618.main := by
  intro G M _ _ _ _ _ _ _ μ _ _ _ _ _ _ f φ hf hφ_cont hφ_nonneg
    hφ_supp_mono hφ_supp_inter hφ_int
  refine ⟨fun n => OMA.S_mo_160618_proof.continuous_convolve μ hf (hφ_cont n)
    (hφ_nonneg n) (hφ_int n), ?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let W : Set (G × M) := {p | |f (p.1⁻¹ • p.2) - f p.2| < ε / 2}
  have hW_open : IsOpen W := by
    have hcont : Continuous (fun p : G × M => |f (p.1⁻¹ • p.2) - f p.2|) := by
      have h1 : Continuous (fun p : G × M => f (p.1⁻¹ • p.2)) :=
        hf.comp (continuous_fst.inv.smul continuous_snd)
      have h2 : Continuous (fun p : G × M => f p.2) :=
        hf.comp continuous_snd
      exact continuous_abs.comp (h1.sub h2)
    exact isOpen_Iio.preimage hcont
  have hW_sub : ({1} : Set G) ×ˢ (univ : Set M) ⊆ W := by
    rintro ⟨g, x⟩ ⟨hg, _⟩
    rw [mem_singleton_iff] at hg
    subst hg
    show |f ((1 : G)⁻¹ • x) - f x| < ε / 2
    simp only [inv_one, one_smul, sub_self, abs_zero]
    linarith
  obtain ⟨U, V, hU_open, _, h1U, hV_sub, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hW_open hW_sub
  obtain ⟨N, hN⟩ := OMA.S_mo_160618_proof.eventually_tsupport_subset
    hφ_supp_mono hφ_supp_inter hU_open (h1U rfl)
  rw [eventually_atTop]
  refine ⟨N, fun n hn x => ?_⟩
  have hint_fx : Integrable (fun g => f x * φ n g) μ :=
    (OMA.S_mo_160618_proof.integrable_of_continuous_compact μ (hφ_cont n)).const_mul (f x)
  have hint_conv : Integrable (fun g => f (g⁻¹ • x) * φ n g) μ :=
    OMA.S_mo_160618_proof.integrable_of_continuous_compact μ
      ((hf.comp (continuous_inv.smul continuous_const)).mul (hφ_cont n))
  have hint_diff : Integrable (fun g => |(f (g⁻¹ • x) - f x) * φ n g|) μ :=
    OMA.S_mo_160618_proof.integrable_of_continuous_compact μ
      (continuous_abs.comp
        (((hf.comp (continuous_inv.smul continuous_const)).sub continuous_const).mul (hφ_cont n)))
  have hint_bound : Integrable (fun g => (ε / 2) * φ n g) μ :=
    (OMA.S_mo_160618_proof.integrable_of_continuous_compact μ (hφ_cont n)).const_mul (ε / 2)
  have hfx_eq : f x = ∫ g, f x * φ n g ∂μ := by
    rw [integral_const_mul, hφ_int n, mul_one]
  rw [Real.dist_eq, abs_sub_comm, hfx_eq, ← integral_sub hint_conv hint_fx]
  have hsub : (fun g => f (g⁻¹ • x) * φ n g - f x * φ n g) =
      fun g => (f (g⁻¹ • x) - f x) * φ n g := by
    ext g
    ring
  rw [hsub]
  have h1 : |∫ g, (f (g⁻¹ • x) - f x) * φ n g ∂μ| ≤
      ∫ g, |(f (g⁻¹ • x) - f x) * φ n g| ∂μ := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun g => (f (g⁻¹ • x) - f x) * φ n g)
  have h2 : ∫ g, |(f (g⁻¹ • x) - f x) * φ n g| ∂μ ≤ ∫ g, (ε / 2) * φ n g ∂μ := by
    refine integral_mono hint_diff hint_bound fun g => ?_
    by_cases hgU : g ∈ U
    · rw [abs_mul, abs_of_nonneg (hφ_nonneg n g)]
      have hgx : |f (g⁻¹ • x) - f x| < ε / 2 :=
        hUV (mk_mem_prod hgU (hV_sub (mem_univ x)))
      exact mul_le_mul_of_nonneg_right hgx.le (hφ_nonneg n g)
    · have hφ0 : φ n g = 0 := by
        by_contra hne
        exact hgU (hN n hn (subset_tsupport (φ n) hne))
      simp [hφ0]
  have h3 : ∫ g, (ε / 2) * φ n g ∂μ = ε / 2 := by
    rw [integral_const_mul, hφ_int n, mul_one]
  linarith
