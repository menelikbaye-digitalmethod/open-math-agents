import OMAStatements.S_mo_196090

open MeasureTheory Filter Topology BoundedContinuousFunction Metric
open scoped CompactlySupported ENNReal RealInnerProductSpace

namespace OMA_mo_196090_Proof

open OMA.S_mo_196090

/-- Finite-dimensional Cramér–Wold convergence for a family of `C_c(ℝ, ℝ)` test functions. -/
private lemma cramer_wold_pi {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    (eval : M → C_c(ℝ, ℝ) →ₗ[ℝ] ℝ)
    (heval_cont : ∀ f : C_c(ℝ, ℝ), Continuous (fun μ : M => eval μ f))
    {P : ℕ → ProbabilityMeasure M} {P₀ : ProbabilityMeasure M}
    (h_eval : ∀ f : C_c(ℝ, ℝ),
      Tendsto (fun n => (P n).map (heval_cont f).measurable.aemeasurable)
        atTop (𝓝 (P₀.map (heval_cont f).measurable.aemeasurable)))
    {N : ℕ} (g : Fin N → C_c(ℝ, ℝ)) :
    let π : M → EuclideanSpace ℝ (Fin N) := fun μ => WithLp.toLp 2 (fun i => eval μ (g i))
    have hπ_cont : Continuous π :=
      (PiLp.continuous_toLp 2 (fun _ : Fin N => ℝ)).comp
        (continuous_pi fun i => heval_cont (g i))
    Tendsto (fun n => (P n).map hπ_cont.measurable.aemeasurable)
      atTop (𝓝 (P₀.map hπ_cont.measurable.aemeasurable)) := by
  intro π hπ_cont
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  let f_t : C_c(ℝ, ℝ) := ∑ i : Fin N, (t i) • g i
  have h_inner : ∀ μ : M, ⟪π μ, t⟫ = eval μ f_t := by
    intro μ
    simp only [π, f_t, map_sum, map_smul, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct]
  have hchar_eq : ∀ Q : ProbabilityMeasure M,
      charFun ((Q.map hπ_cont.measurable.aemeasurable : ProbabilityMeasure (EuclideanSpace ℝ (Fin N)))
        : Measure (EuclideanSpace ℝ (Fin N))) t =
      charFun ((Q.map (heval_cont f_t).measurable.aemeasurable : ProbabilityMeasure ℝ) : Measure ℝ)
        (1 : ℝ) := by
    intro Q
    rw [charFun_apply, charFun_apply, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map]
    have h1 : ∫ x, Complex.exp ((⟪x, t⟫ : ℝ) * Complex.I) ∂((Q : Measure M).map π) =
        ∫ μ, Complex.exp ((⟪π μ, t⟫ : ℝ) * Complex.I) ∂(Q : Measure M) := by
      refine integral_map hπ_cont.measurable.aemeasurable ?_
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)).aestronglyMeasurable
    have h2 : ∫ x, Complex.exp ((⟪x, (1 : ℝ)⟫ : ℝ) * Complex.I) ∂((Q : Measure M).map (fun μ => eval μ f_t)) =
        ∫ μ, Complex.exp ((eval μ f_t : ℝ) * Complex.I) ∂(Q : Measure M) := by
      rw [integral_map (heval_cont f_t).measurable.aemeasurable]
      · congr 1; ext μ; simp
      · exact (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
            continuous_const)).aestronglyMeasurable
    rw [h1, h2]
    congr 1; ext μ
    rw [h_inner μ]
  simp_rw [hchar_eq]
  have hf := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 (h_eval f_t)) (1 : ℝ)
  exact hf

/-- General criterion: on any weak-`*` space of linear functionals on `C_c(ℝ, ℝ)` whose limit
probability measure `P₀` is tight, weak convergence in `ProbabilityMeasure M` is equivalent to
convergence of all 1-dimensional projections `μ ↦ μ(f)`. -/
private lemma tendsto_iff_eval_of_tight {M : Type*}
    [tM : TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    (eval : M → C_c(ℝ, ℝ) →ₗ[ℝ] ℝ)
    (h_ind : tM = TopologicalSpace.induced (fun μ f => eval μ f) Pi.topologicalSpace)
    (heval_cont : ∀ f : C_c(ℝ, ℝ), Continuous (fun μ : M => eval μ f))
    {P : ℕ → ProbabilityMeasure M} {P₀ : ProbabilityMeasure M}
    (h_tight : ∀ ε : ℝ, 0 < ε →
      ∃ K : Set M, IsCompact K ∧ (P₀ : Measure M) Kᶜ < ENNReal.ofReal ε) :
    Tendsto P atTop (𝓝 P₀) ↔
      ∀ f : C_c(ℝ, ℝ),
        Tendsto (fun n => (P n).map (heval_cont f).measurable.aemeasurable)
          atTop (𝓝 (P₀.map (heval_cont f).measurable.aemeasurable)) := by
  constructor
  · intro hP f
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P P₀ hP (heval_cont f)
  · intro h_eval
    classical
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro F
    rw [Metric.tendsto_atTop]
    intro η hη
    set C : ℝ := ‖F‖
    have hC0 : 0 ≤ C := norm_nonneg F
    set ε : ℝ := min (1 / 2) (η / (3 + 4 * C))
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hη (by linarith))
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    obtain ⟨K, hK_comp, hK_meas⟩ := h_tight ε hε0
    -- K is nonempty because P₀(Kᶜ) < ε < 1
    have hK_ne : K.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Set.compl_empty, measure_univ] at hK_meas
      have hle : ENNReal.ofReal ε ≤ 1 := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hε1.le
      exact not_lt_of_ge hle hK_meas
    -- For each μ ∈ K, extract a basic weak-* neighborhood where |F ν - F μ| < ε
    have hloc : ∀ μ ∈ K, ∃ (s : Finset C_c(ℝ, ℝ)) (δ : ℝ), 0 < δ ∧
        ∀ ν : M, (∀ f ∈ s, |eval ν f - eval μ f| < δ) → |F ν - F μ| < ε := by
      intro μ _
      have hnhd : F ⁻¹' Set.Ioo (F μ - ε) (F μ + ε) ∈ 𝓝 μ :=
        F.continuous.continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
      have hind : Topology.IsInducing (fun ν : M => fun f => eval ν f) := ⟨h_ind⟩
      rw [hind.nhds_eq_comap, nhds_pi] at hnhd
      rcases Filter.mem_comap.1 hnhd with ⟨V, hV, hVsub⟩
      rcases Filter.mem_pi.1 hV with ⟨I, hIfin, t, ht, hIsub⟩
      have hδ_ex : ∀ f : I, ∃ δ : ℝ, 0 < δ ∧ Metric.ball (eval μ f.1) δ ⊆ t f.1 := fun f =>
        Metric.mem_nhds_iff.1 (ht f.1)
      choose δf hδf_pos hδf_sub using hδ_ex
      let s : Finset C_c(ℝ, ℝ) := hIfin.toFinset
      by_cases hs_ne : s.Nonempty
      · let δ : ℝ := (s.attach.image fun f => δf ⟨f.1, hIfin.mem_toFinset.1 f.2⟩).min'
          (Finset.image_nonempty.2 (Finset.attach_nonempty_iff.2 hs_ne))
        have hδ_pos : 0 < δ := by
          simp only [δ, Finset.lt_min'_iff, Finset.mem_image, Finset.mem_attach, true_and,
            Subtype.exists, forall_exists_index]
          rintro _ f hf rfl
          exact hδf_pos ⟨f, hIfin.mem_toFinset.1 hf⟩
        refine ⟨s, δ, hδ_pos, fun ν hν => ?_⟩
        have hmem_pi : (fun f => eval ν f) ∈ Set.pi I t := by
          intro f hf
          have hfs : f ∈ s := hIfin.mem_toFinset.2 hf
          have hδle : δ ≤ δf ⟨f, hf⟩ :=
            Finset.min'_le _ _ (Finset.mem_image.2 ⟨⟨f, hfs⟩, Finset.mem_attach _ _, rfl⟩)
          have hball : eval ν f ∈ Metric.ball (eval μ f) (δf ⟨f, hf⟩) := by
            rw [Metric.mem_ball, Real.dist_eq]
            exact (hν f hfs).trans_le hδle
          exact hδf_sub ⟨f, hf⟩ hball
        have hmem_F : ν ∈ F ⁻¹' Set.Ioo (F μ - ε) (F μ + ε) := hVsub (hIsub hmem_pi)
        rw [abs_lt]
        exact ⟨by linarith [hmem_F.1], by linarith [hmem_F.2]⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne
        have hI_empty : I = ∅ := by
          ext f; simp only [Set.mem_empty_iff_false, iff_false]
          intro hf
          have : f ∈ s := hIfin.mem_toFinset.2 hf
          rw [hs_ne] at this; exact Finset.notMem_empty _ this
        refine ⟨∅, 1, zero_lt_one, fun ν _ => ?_⟩
        have hmem_pi : (fun f => eval ν f) ∈ Set.pi I t := by rw [hI_empty]; simp
        have hmem_F : ν ∈ F ⁻¹' Set.Ioo (F μ - ε) (F μ + ε) := hVsub (hIsub hmem_pi)
        rw [abs_lt]
        exact ⟨by linarith [hmem_F.1], by linarith [hmem_F.2]⟩
    -- Choose finite subcover of compact K
    have hloc' : ∀ μ : K, ∃ (s : Finset C_c(ℝ, ℝ)) (δ : ℝ), 0 < δ ∧
        ∀ ν : M, (∀ f ∈ s, |eval ν f - eval μ.1 f| < δ) → |F ν - F μ.1| < ε :=
      fun μ => hloc μ.1 μ.2
    choose sμ δμ hδμ_pos hδμ_ball using hloc'
    let Vopen : K → Set M := fun a => { ν : M | ∀ f ∈ sμ a, |eval ν f - eval a.1 f| < δμ a }
    have hVopen_open : ∀ a : K, IsOpen (Vopen a) := by
      intro a
      have heq : Vopen a = ⋂ f : sμ a, { ν : M | |eval ν f.1 - eval a.1 f.1| < δμ a } := by
        ext ν; simp [Vopen]
      rw [heq]
      refine isOpen_iInter_of_finite fun f => ?_
      exact isOpen_lt ((heval_cont f.1).sub continuous_const).abs continuous_const
    have hK_cov : K ⊆ ⋃ a : K, Vopen a := by
      intro μ hμ
      refine Set.mem_iUnion.2 ⟨⟨μ, hμ⟩, ?_⟩
      intro f _; simp [hδμ_pos ⟨μ, hμ⟩]
    obtain ⟨t, ht_cov⟩ := hK_comp.elim_finite_subcover Vopen hVopen_open hK_cov
    -- Collect all test functions in the finite subcover into a single Fin N tuple
    let S : Finset C_c(ℝ, ℝ) := t.biUnion sμ
    let N : ℕ := S.card
    let e : Fin N ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let g : Fin N → C_c(ℝ, ℝ) := fun i => (e i).1
    let π : M → EuclideanSpace ℝ (Fin N) := fun μ => WithLp.toLp 2 (fun i => eval μ (g i))
    have hπ_cont : Continuous π :=
      (PiLp.continuous_toLp 2 (fun _ : Fin N => ℝ)).comp
        (continuous_pi fun i => heval_cont (g i))
    -- Corresponding open sets U a in EuclideanSpace ℝ (Fin N)
    let U : K → Set (EuclideanSpace ℝ (Fin N)) := fun a =>
      { y | ∀ i : Fin N, g i ∈ sμ a → |y i - eval a.1 (g i)| < δμ a }
    have hU_open : ∀ a : K, IsOpen (U a) := by
      intro a
      have heq : U a = ⋂ i : Fin N, ⋂ (_ : g i ∈ sμ a),
          { y : EuclideanSpace ℝ (Fin N) | |y i - eval a.1 (g i)| < δμ a } := by
        ext y; simp [U]
      rw [heq]
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ => ?_
      exact isOpen_lt ((PiLp.continuous_apply 2 _ i).sub continuous_const).abs continuous_const
    have hU_pre : ∀ a ∈ t, π ⁻¹' U a ⊆ Vopen a := by
      intro a ha ν hν f hf
      have hfS : f ∈ S := Finset.mem_biUnion.2 ⟨a, ha, hf⟩
      let i : Fin N := e.symm ⟨f, hfS⟩
      have hgi : g i = f := by simp [g, i]
      have h1 := hν i (by rwa [hgi])
      simpa [π, hgi] using h1
    have hK_img_sub : π '' K ⊆ ⋃ a ∈ t, U a := by
      rintro _ ⟨μ, hμ, rfl⟩
      have hmem := ht_cov hμ
      rcases Set.mem_iUnion₂.1 hmem with ⟨a, ha, hV⟩
      refine Set.mem_iUnion₂.2 ⟨a, ha, fun i hi => ?_⟩
      simpa [π] using hV (g i) hi
    let W : Set (EuclideanSpace ℝ (Fin N)) := ⋃ a ∈ t, U a
    have hW_open : IsOpen W := isOpen_biUnion fun a _ => hU_open a
    have hK_img_comp : IsCompact (π '' K) := hK_comp.image hπ_cont
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := hK_img_comp.exists_cthickening_subset_open hW_open hK_img_sub
    let W₀ : Set (EuclideanSpace ℝ (Fin N)) := Metric.thickening (ρ / 2) (π '' K)
    have hW₀_open : IsOpen W₀ := Metric.isOpen_thickening
    have hK_sub_W₀ : π '' K ⊆ W₀ := Metric.self_subset_thickening (by positivity) _
    have hclW₀_sub : closure W₀ ⊆ W :=
      (Metric.closure_thickening_subset_cthickening _ _).trans
        ((Metric.cthickening_mono (by linarith) _).trans hρ_sub)
    have hclW₀_ne : (closure W₀).Nonempty :=
      (hK_ne.image π).mono (hK_sub_W₀.trans subset_closure)
    -- Explicit distance-based partition of unity on EuclideanSpace ℝ (Fin N)
    let da : K → EuclideanSpace ℝ (Fin N) → ℝ := fun a y =>
      if (U a)ᶜ = ∅ then 1 else Metric.infDist y (U a)ᶜ
    let d₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun y => Metric.infDist y (closure W₀)
    let D : EuclideanSpace ℝ (Fin N) → ℝ := fun y => d₀ y + ∑ a ∈ t, da a y
    have hda_nonneg : ∀ a y, 0 ≤ da a y := fun a y => by
      dsimp [da]; split_ifs
      · exact zero_le_one
      · exact Metric.infDist_nonneg
    have hda_cont : ∀ a, Continuous (da a) := fun a => by
      dsimp [da]; split_ifs
      · exact continuous_const
      · exact Metric.continuous_infDist_pt _
    have hd₀_nonneg : ∀ y, 0 ≤ d₀ y := fun _ => Metric.infDist_nonneg
    have hd₀_cont : Continuous d₀ := Metric.continuous_infDist_pt _
    have hda_pos_mem : ∀ a y, y ∈ U a → 0 < da a y := by
      intro a y hy
      dsimp [da]; split_ifs with hemp
      · exact zero_lt_one
      · have hne : (U a)ᶜ.Nonempty := Set.nonempty_iff_ne_empty.2 hemp
        exact ((hU_open a).isClosed_compl.notMem_iff_infDist_pos hne).1
          (Set.notMem_compl_iff.2 hy)
    have hda_eq_zero_of_notMem : ∀ a y, y ∉ U a → da a y = 0 := by
      intro a y hy
      dsimp [da]; split_ifs with hemp
      · exfalso
        have hmem : y ∈ (U a)ᶜ := hy
        rw [hemp] at hmem; exact hmem
      · exact Metric.infDist_zero_of_mem hy
    have hD_pos : ∀ y, 0 < D y := by
      intro y
      by_cases hy : y ∈ closure W₀
      · rcases Set.mem_iUnion₂.1 (hclW₀_sub hy) with ⟨a, ha, hya⟩
        have hsum_pos : 0 < ∑ b ∈ t, da b y :=
          lt_of_lt_of_le (hda_pos_mem a y hya)
            (Finset.single_le_sum (fun b _ => hda_nonneg b y) ha)
        linarith [hd₀_nonneg y]
      · have hd0p : 0 < d₀ y :=
          (isClosed_closure.notMem_iff_infDist_pos hclW₀_ne).1 hy
        have hsum0 : 0 ≤ ∑ b ∈ t, da b y := Finset.sum_nonneg fun b _ => hda_nonneg b y
        linarith
    have hD_cont : Continuous D :=
      hd₀_cont.add (continuous_finsetSum t fun a _ => hda_cont a)
    let Φ_fun : EuclideanSpace ℝ (Fin N) → ℝ := fun y => (∑ a ∈ t, F a.1 * da a y) / D y
    have hΦ_cont : Continuous Φ_fun :=
      (continuous_finsetSum t fun a _ => continuous_const.mul (hda_cont a)).div hD_cont
        (fun y => (hD_pos y).ne')
    have hΦ_bdd : ∀ y, ‖Φ_fun y‖ ≤ C := by
      intro y
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hD_pos y), div_le_iff₀ (hD_pos y)]
      calc
        |∑ a ∈ t, F a.1 * da a y|
            ≤ ∑ a ∈ t, |F a.1 * da a y| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a ∈ t, |F a.1| * da a y := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [abs_mul, abs_of_nonneg (hda_nonneg a y)]
        _ ≤ ∑ a ∈ t, C * da a y := by
            refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ?_ (hda_nonneg a y)
            rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm a.1
        _ = C * ∑ a ∈ t, da a y := (Finset.mul_sum _ _ _).symm
        _ ≤ C * D y := mul_le_mul_of_nonneg_left (by dsimp [D]; linarith [hd₀_nonneg y]) hC0
    let Φ : EuclideanSpace ℝ (Fin N) →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup Φ_fun hΦ_cont C hΦ_bdd
    -- Approximation error on W₀
    have happrox_W₀ : ∀ ν : M, π ν ∈ W₀ → |F ν - Φ (π ν)| ≤ ε := by
      intro ν hν
      have hd0 : d₀ (π ν) = 0 := Metric.infDist_zero_of_mem (subset_closure hν)
      have hD_eq : D (π ν) = ∑ a ∈ t, da a (π ν) := by simp [D, hd0]
      have hD_p : 0 < D (π ν) := hD_pos (π ν)
      have hdiff : F ν - Φ (π ν) = (∑ a ∈ t, (F ν - F a.1) * da a (π ν)) / D (π ν) := by
        change F ν - (∑ a ∈ t, F a.1 * da a (π ν)) / D (π ν) = _
        rw [eq_div_iff hD_p.ne', sub_mul, div_mul_cancel₀ _ hD_p.ne', hD_eq, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hdiff, abs_div, abs_of_pos hD_p, div_le_iff₀ hD_p]
      calc
        |∑ a ∈ t, (F ν - F a.1) * da a (π ν)|
            ≤ ∑ a ∈ t, |(F ν - F a.1) * da a (π ν)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ t, ε * da a (π ν) := by
            refine Finset.sum_le_sum fun a ha => ?_
            rw [abs_mul, abs_of_nonneg (hda_nonneg a (π ν))]
            by_cases hmem : π ν ∈ U a
            · have hball : |F ν - F a.1| < ε := hδμ_ball a ν (hU_pre a ha hmem)
              exact mul_le_mul_of_nonneg_right hball.le (hda_nonneg a (π ν))
            · rw [hda_eq_zero_of_notMem a (π ν) hmem, mul_zero, mul_zero]
        _ = ε * D (π ν) := by rw [← Finset.mul_sum, hD_eq]
    have happrox_all : ∀ ν : M, |F ν - Φ (π ν)| ≤ 2 * C := by
      intro ν
      calc
        |F ν - Φ (π ν)| ≤ |F ν| + |Φ (π ν)| := abs_sub _ _
        _ ≤ C + C := add_le_add
            (by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm ν)
            (by rw [← Real.norm_eq_abs]; exact hΦ_bdd (π ν))
        _ = 2 * C := (two_mul C).symm
    -- Integral approximation bound for any probability measure Q on M
    have hint_approx : ∀ Q : ProbabilityMeasure M,
        |(∫ ν, F ν ∂(Q : Measure M)) -
          (∫ y, Φ y ∂((Q.map hπ_cont.measurable.aemeasurable : ProbabilityMeasure _) : Measure _))| ≤
          ε + 2 * C * ((Q.map hπ_cont.measurable.aemeasurable : Measure _) W₀ᶜ).toReal := by
      intro Q
      have hmap_int : ∫ y, Φ y ∂((Q.map hπ_cont.measurable.aemeasurable : ProbabilityMeasure _) : Measure _) =
          ∫ ν, Φ (π ν) ∂(Q : Measure M) := by
        rw [ProbabilityMeasure.toMeasure_map]
        exact integral_map hπ_cont.measurable.aemeasurable Φ.continuous.aestronglyMeasurable
      have hΦπ_int : Integrable (fun ν : M => Φ (π ν)) (Q : Measure M) :=
        (Φ.compContinuous ⟨π, hπ_cont⟩).integrable _
      rw [hmap_int, ← integral_sub (F.integrable _) hΦπ_int]
      have hdom : ∀ ν : M, ‖F ν - Φ (π ν)‖ ≤
          ε + 2 * C * (π ⁻¹' W₀ᶜ).indicator (fun _ => (1 : ℝ)) ν := by
        intro ν
        rw [Real.norm_eq_abs]
        by_cases hmem : π ν ∈ W₀
        · have hnot : ν ∉ π ⁻¹' W₀ᶜ := by simp [hmem]
          rw [Set.indicator_of_notMem hnot, mul_zero, add_zero]
          exact happrox_W₀ ν hmem
        · have hyes : ν ∈ π ⁻¹' W₀ᶜ := hmem
          rw [Set.indicator_of_mem hyes, mul_one]
          linarith [happrox_all ν]
      have hmW₀ : MeasurableSet (π ⁻¹' W₀ᶜ) := hW₀_open.isClosed_compl.measurableSet.preimage hπ_cont.measurable
      have hint_dom : Integrable (fun ν : M =>
          ε + 2 * C * (π ⁻¹' W₀ᶜ).indicator (fun _ => (1 : ℝ)) ν) (Q : Measure M) :=
        (integrable_const ε).add
          (((integrable_indicator_iff hmW₀).2 (integrableOn_const (measure_ne_top _ _))).const_mul (2 * C))
      calc
        |∫ ν, (F ν - Φ (π ν)) ∂(Q : Measure M)|
            = ‖∫ ν, (F ν - Φ (π ν)) ∂(Q : Measure M)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ ν, ‖F ν - Φ (π ν)‖ ∂(Q : Measure M) := norm_integral_le_integral_norm _
        _ ≤ ∫ ν, (ε + 2 * C * (π ⁻¹' W₀ᶜ).indicator (fun _ => (1 : ℝ)) ν) ∂(Q : Measure M) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              hint_dom (Filter.Eventually.of_forall hdom)
        _ = ε + 2 * C * ((Q.map hπ_cont.measurable.aemeasurable : Measure _) W₀ᶜ).toReal := by
            rw [integral_add (integrable_const ε)
              (((integrable_indicator_iff hmW₀).2 (integrableOn_const (measure_ne_top _ _))).const_mul _),
              integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
              integral_const_mul, integral_indicator hmW₀, setIntegral_const, smul_eq_mul, mul_one,
              Measure.real, ProbabilityMeasure.map_apply' _ _ hW₀_open.isClosed_compl.measurableSet]
    -- Apply Cramér–Wold + Portmanteau on EuclideanSpace ℝ (Fin N)
    have hπ_lim := cramer_wold_pi eval heval_cont h_eval g
    have hΦ_lim : Tendsto
        (fun n => ∫ y, Φ y ∂(((P n).map hπ_cont.measurable.aemeasurable : ProbabilityMeasure _) : Measure _))
        atTop (𝓝 (∫ y, Φ y ∂((P₀.map hπ_cont.measurable.aemeasurable : ProbabilityMeasure _) : Measure _))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hπ_lim) Φ
    have hP₀_W₀c : ((P₀.map hπ_cont.measurable.aemeasurable : Measure _) W₀ᶜ) < ENNReal.ofReal ε := by
      rw [ProbabilityMeasure.map_apply' _ _ hW₀_open.isClosed_compl.measurableSet]
      have hsub : π ⁻¹' W₀ᶜ ⊆ Kᶜ := fun ν hν hK => hν (hK_sub_W₀ ⟨ν, hK, rfl⟩)
      exact (measure_mono hsub).trans_lt hK_meas
    have hP₀_W₀c_real : ((P₀.map hπ_cont.measurable.aemeasurable : Measure _) W₀ᶜ).toReal ≤ ε := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP₀_W₀c.le
      rwa [ENNReal.toReal_ofReal hε0.le] at h1
    have hlimsup : atTop.limsup
        (fun n => ((P n).map hπ_cont.measurable.aemeasurable : Measure _) W₀ᶜ) ≤
        ((P₀.map hπ_cont.measurable.aemeasurable : Measure _) W₀ᶜ) :=
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hπ_lim hW₀_open.isClosed_compl
    have hev_W₀c : ∀ᶠ n in atTop,
        ((P n).map hπ_cont.measurable.aemeasurable : Measure _) W₀ᶜ < ENNReal.ofReal ε :=
      eventually_lt_of_limsup_lt (hlimsup.trans_lt hP₀_W₀c)
    have hev_Φ : ∀ᶠ n in atTop,
        |(∫ y, Φ y ∂(((P n).map hπ_cont.measurable.aemeasurable : ProbabilityMeasure _) : Measure _)) -
         (∫ y, Φ y ∂((P₀.map hπ_cont.measurable.aemeasurable : ProbabilityMeasure _) : Measure _))| < ε := by
      rw [Metric.tendsto_atTop] at hΦ_lim
      rcases hΦ_lim ε hε0 with ⟨N₀, hN₀⟩
      exact Filter.eventually_atTop.2 ⟨N₀, fun n hn => by simpa [Real.dist_eq] using hN₀ n hn⟩
    rcases (hev_W₀c.and hev_Φ).exists_forall_of_atTop with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun n hn => ?_⟩
    rcases hN₀ n hn with ⟨hW_n, hΦ_n⟩
    have hW_n_real : (((P n).map hπ_cont.measurable.aemeasurable : Measure _) W₀ᶜ).toReal ≤ ε := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hW_n.le
      rwa [ENNReal.toReal_ofReal hε0.le] at h1
    have ha1 := hint_approx (P n)
    have ha0 := hint_approx P₀
    have htri : |(∫ ν, F ν ∂(P n : Measure M)) - (∫ ν, F ν ∂(P₀ : Measure M))| ≤
        |(∫ ν, F ν ∂(P n : Measure M)) -
          (∫ y, Φ y ∂(((P n).map hπ_cont.measurable.aemeasurable : ProbabilityMeasure _) : Measure _))| +
        |(∫ y, Φ y ∂(((P n).map hπ_cont.measurable.aemeasurable : ProbabilityMeasure _) : Measure _)) -
          (∫ y, Φ y ∂((P₀.map hπ_cont.measurable.aemeasurable : ProbabilityMeasure _) : Measure _))| +
        |(∫ ν, F ν ∂(P₀ : Measure M)) -
          (∫ y, Φ y ∂((P₀.map hπ_cont.measurable.aemeasurable : ProbabilityMeasure _) : Measure _))| := by
      have h1 := abs_sub_le (∫ ν, F ν ∂(P n : Measure M))
        (∫ y, Φ y ∂(((P n).map hπ_cont.measurable.aemeasurable : ProbabilityMeasure _) : Measure _))
        (∫ ν, F ν ∂(P₀ : Measure M))
      have h2 := abs_sub_le
        (∫ y, Φ y ∂(((P n).map hπ_cont.measurable.aemeasurable : ProbabilityMeasure _) : Measure _))
        (∫ y, Φ y ∂((P₀.map hπ_cont.measurable.aemeasurable : ProbabilityMeasure _) : Measure _))
        (∫ ν, F ν ∂(P₀ : Measure M))
      rw [abs_sub_comm (∫ y, Φ y ∂((P₀.map hπ_cont.measurable.aemeasurable : ProbabilityMeasure _) : Measure _))] at h2
      linarith
    have hbound1 : 2 * C * (((P n).map hπ_cont.measurable.aemeasurable : Measure _) W₀ᶜ).toReal ≤ 2 * C * ε :=
      mul_le_mul_of_nonneg_left hW_n_real (by linarith)
    have hbound0 : 2 * C * ((P₀.map hπ_cont.measurable.aemeasurable : Measure _) W₀ᶜ).toReal ≤ 2 * C * ε :=
      mul_le_mul_of_nonneg_left hP₀_W₀c_real (by linarith)
    have hε_bound : (3 + 4 * C) * ε ≤ η := by
      have hle : ε ≤ η / (3 + 4 * C) := min_le_right _ _
      have hpos : 0 < 3 + 4 * C := by linarith
      exact (le_div_iff₀' hpos).1 hle
    rw [Real.dist_eq]
    linarith

/-- Every Borel probability measure on `UnboundedRadonMeasure` is vaguely tight. -/
private lemma tight_unbounded (P₀ : ProbabilityMeasure UnboundedRadonMeasure) :
    ∀ ε : ℝ, 0 < ε →
      ∃ K : Set UnboundedRadonMeasure, IsCompact K ∧ (P₀ : Measure _) Kᶜ < ENNReal.ofReal ε := by
  intro ε hε
  let Kmr : ℕ → ℕ → Set UnboundedRadonMeasure := fun m R =>
    { μ | ∀ f : C_c(ℝ, ℝ), tsupport f ⊆ Set.Icc (-(m : ℝ)) m →
      |μ.1 f| ≤ (R : ℝ) * ‖f.toBoundedContinuousFunction‖ }
  have hKmr_closed : ∀ m R, IsClosed (Kmr m R) := by
    intro m R
    have heq : Kmr m R = ⋂ f : C_c(ℝ, ℝ), ⋂ (_ : tsupport f ⊆ Set.Icc (-(m : ℝ)) m),
        { μ : UnboundedRadonMeasure | |μ.1 f| ≤ (R : ℝ) * ‖f.toBoundedContinuousFunction‖ } := by
      ext μ; simp [Kmr]
    rw [heq]
    refine isClosed_iInter fun f => isClosed_iInter fun _ => ?_
    exact isClosed_le (evalUnbounded f).continuous.abs continuous_const
  have hKmr_mono : ∀ m, Monotone (Kmr m) := by
    intro m R₁ R₂ hle μ hμ f hf
    exact (hμ f hf).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hle) (norm_nonneg _))
  have hKmr_union : ∀ m, ⋃ R : ℕ, Kmr m R = Set.univ := by
    intro m
    ext μ
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases μ.2 m with ⟨C, hC⟩
    obtain ⟨R, hR⟩ := exists_nat_ge C
    refine ⟨R, fun f hf => (hC f hf).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))⟩
  have hchoose : ∀ m : ℕ, ∃ R : ℕ,
      (P₀ : Measure _) (Kmr m R)ᶜ < ENNReal.ofReal (ε / 2 ^ (m + 2)) := by
    intro m
    have hlim : Tendsto (fun R => (P₀ : Measure _) (Kmr m R)) atTop (𝓝 1) := by
      have h := MeasureTheory.tendsto_measure_iUnion_atTop (μ := (P₀ : Measure _)) (hKmr_mono m)
      rwa [hKmr_union m, measure_univ] at h
    have hcompl_lim : Tendsto (fun R => (P₀ : Measure _) (Kmr m R)ᶜ) atTop (𝓝 0) := by
      have hsub : Tendsto (fun R => (1 : ℝ≥0∞) - (P₀ : Measure _) (Kmr m R)) atTop (𝓝 (1 - 1)) :=
        ENNReal.Tendsto.sub tendsto_const_nhds hlim (Or.inl ENNReal.one_ne_top)
      rw [tsub_self] at hsub
      refine hsub.congr fun R => ?_
      rw [prob_compl_eq_one_sub (hKmr_closed m R).measurableSet]
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2 ^ (m + 2)) :=
      ENNReal.ofReal_pos.2 (by positivity)
    exact (hcompl_lim.eventually (gt_mem_nhds hpos)).exists
  choose Rm hRm using hchoose
  let K : Set UnboundedRadonMeasure := ⋂ m : ℕ, Kmr m (Rm m)
  refine ⟨K, ?_, ?_⟩
  · -- Compactness via Tychonoff
    let ι : UnboundedRadonMeasure → (C_c(ℝ, ℝ) → ℝ) := fun μ f => μ.1 f
    have hind : Topology.IsInducing ι := Topology.IsInducing.induced ι
    rw [hind.isCompact_iff]
    have hbound_f : ∀ f : C_c(ℝ, ℝ), ∃ m : ℕ, tsupport f ⊆ Set.Icc (-(m : ℝ)) m := by
      intro f
      rcases f.hasCompactSupport.isBounded.subset_closedBall (0 : ℝ) with ⟨r, hr⟩
      obtain ⟨m, hm⟩ := exists_nat_ge r
      refine ⟨m, fun x hx => ?_⟩
      have hx' : |x| ≤ r := by simpa [Real.dist_eq] using hr hx
      rw [Set.mem_Icc]
      exact ⟨by linarith [abs_le.1 hx'], by linarith [abs_le.1 hx']⟩
    choose mf hmf using hbound_f
    let B : C_c(ℝ, ℝ) → ℝ := fun f => (Rm (mf f) : ℝ) * ‖f.toBoundedContinuousFunction‖
    let box : Set (C_c(ℝ, ℝ) → ℝ) := Set.univ.pi fun f => Set.Icc (-B f) (B f)
    have hbox_comp : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
    have himg_sub : ι '' K ⊆ box := by
      rintro _ ⟨μ, hμ, rfl⟩ f _
      have hμm := Set.mem_iInter.1 hμ (mf f) f (hmf f)
      exact abs_le.1 hμm
    have himg_eq : ι '' K =
        (⋂ f : C_c(ℝ, ℝ), ⋂ g : C_c(ℝ, ℝ), { φ : C_c(ℝ, ℝ) → ℝ | φ (f + g) = φ f + φ g }) ∩
        (⋂ c : ℝ, ⋂ f : C_c(ℝ, ℝ), { φ : C_c(ℝ, ℝ) → ℝ | φ (c • f) = c * φ f }) ∩
        (⋂ m : ℕ, ⋂ f : C_c(ℝ, ℝ), ⋂ (_ : tsupport f ⊆ Set.Icc (-(m : ℝ)) m),
          { φ : C_c(ℝ, ℝ) → ℝ | |φ f| ≤ (Rm m : ℝ) * ‖f.toBoundedContinuousFunction‖ }) := by
      ext φ
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, K, Kmr]
      constructor
      · rintro ⟨μ, hμ, rfl⟩
        exact ⟨⟨fun f g => μ.1.map_add f g, fun c f => μ.1.map_smul c f⟩, hμ⟩
      · rintro ⟨⟨hadd, hsmul⟩, hbd⟩
        let L : C_c(ℝ, ℝ) →ₗ[ℝ] ℝ :=
          { toFun := φ
            map_add' := hadd
            map_smul' := hsmul }
        exact ⟨⟨L, fun m => ⟨Rm m, hbd m⟩⟩, hbd, rfl⟩
    have himg_closed : IsClosed (ι '' K) := by
      rw [himg_eq]
      refine ((isClosed_iInter fun f => isClosed_iInter fun g =>
          isClosed_eq (continuous_apply (f + g))
            ((continuous_apply f).add (continuous_apply g))).inter
        (isClosed_iInter fun c => isClosed_iInter fun f =>
          isClosed_eq (continuous_apply (c • f))
            (continuous_const.mul (continuous_apply f)))).inter
        (isClosed_iInter fun m => isClosed_iInter fun f => isClosed_iInter fun _ =>
          isClosed_le (continuous_apply f).abs continuous_const)
    exact hbox_comp.of_isClosed_subset himg_closed himg_sub
  · -- Measure bound P₀(Kᶜ) < ε
    have hcompl : Kᶜ = ⋃ m : ℕ, (Kmr m (Rm m))ᶜ := Set.compl_iInter _
    rw [hcompl]
    calc
      (P₀ : Measure _) (⋃ m : ℕ, (Kmr m (Rm m))ᶜ)
          ≤ ∑' m : ℕ, (P₀ : Measure _) (Kmr m (Rm m))ᶜ := measure_iUnion_le _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (ε / 2 ^ (m + 2)) := ENNReal.tsum_le_tsum fun m => (hRm m).le
      _ = ENNReal.ofReal (ε / 2) := by
          have hsum_real : HasSum (fun m : ℕ => ε / 2 ^ (m + 2)) (ε / 2) := by
            have hg := hasSum_geometric_two
            have h1 : HasSum (fun m : ℕ => (ε / 4) * ((1 / 2 : ℝ) ^ m)) ((ε / 4) * 2) :=
              hg.mul_left (ε / 4)
            have h2 : (ε / 4) * 2 = ε / 2 := by ring
            rw [h2] at h1
            refine h1.congr_fun fun m => ?_
            rw [one_div_pow, pow_add]
            ring
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum_real.summable,
            hsum_real.tsum_eq]
      _ < ENNReal.ofReal ε := ENNReal.ofReal_lt_ofReal_iff hε |>.2 (by linarith)

/-- Every Borel probability measure on `BoundedRadonMeasure` is vaguely tight. -/
private lemma tight_bounded (P₀ : ProbabilityMeasure BoundedRadonMeasure) :
    ∀ ε : ℝ, 0 < ε →
      ∃ K : Set BoundedRadonMeasure, IsCompact K ∧ (P₀ : Measure _) Kᶜ < ENNReal.ofReal ε := by
  intro ε hε
  let KR : ℕ → Set BoundedRadonMeasure := fun R =>
    { μ | ∀ f : C_c(ℝ, ℝ), |μ.1 f| ≤ (R : ℝ) * ‖f.toBoundedContinuousFunction‖ }
  have hKR_closed : ∀ R, IsClosed (KR R) := by
    intro R
    have heq : KR R = ⋂ f : C_c(ℝ, ℝ),
        { μ : BoundedRadonMeasure | |μ.1 f| ≤ (R : ℝ) * ‖f.toBoundedContinuousFunction‖ } := by
      ext μ; simp [KR]
    rw [heq]
    exact isClosed_iInter fun f => isClosed_le (evalBounded f).continuous.abs continuous_const
  have hKR_mono : Monotone KR := fun R₁ R₂ hle μ hμ f =>
    (hμ f).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hle) (norm_nonneg _))
  have hKR_union : ⋃ R : ℕ, KR R = Set.univ := by
    ext μ
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases μ.2 with ⟨C, hC⟩
    obtain ⟨R, hR⟩ := exists_nat_ge C
    exact ⟨R, fun f => (hC f).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))⟩
  have hlim : Tendsto (fun R => (P₀ : Measure _) (KR R)) atTop (𝓝 1) := by
    have h := MeasureTheory.tendsto_measure_iUnion_atTop (μ := (P₀ : Measure _)) hKR_mono
    rwa [hKR_union, measure_univ] at h
  have hcompl_lim : Tendsto (fun R => (P₀ : Measure _) (KR R)ᶜ) atTop (𝓝 0) := by
    have hsub : Tendsto (fun R => (1 : ℝ≥0∞) - (P₀ : Measure _) (KR R)) atTop (𝓝 (1 - 1)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds hlim (Or.inl ENNReal.one_ne_top)
    rw [tsub_self] at hsub
    refine hsub.congr fun R => ?_
    rw [prob_compl_eq_one_sub (hKR_closed R).measurableSet]
  obtain ⟨R, hR⟩ := (hcompl_lim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨KR R, ?_, hR⟩
  let ι : BoundedRadonMeasure → (C_c(ℝ, ℝ) → ℝ) := fun μ f => μ.1 f
  have hind : Topology.IsInducing ι := Topology.IsInducing.induced ι
  rw [hind.isCompact_iff]
  let B : C_c(ℝ, ℝ) → ℝ := fun f => (R : ℝ) * ‖f.toBoundedContinuousFunction‖
  let box : Set (C_c(ℝ, ℝ) → ℝ) := Set.univ.pi fun f => Set.Icc (-B f) (B f)
  have hbox_comp : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have himg_sub : ι '' KR R ⊆ box := by
    rintro _ ⟨μ, hμ, rfl⟩ f _
    exact abs_le.1 (hμ f)
  have himg_eq : ι '' KR R =
      (⋂ f : C_c(ℝ, ℝ), ⋂ g : C_c(ℝ, ℝ), { φ : C_c(ℝ, ℝ) → ℝ | φ (f + g) = φ f + φ g }) ∩
      (⋂ c : ℝ, ⋂ f : C_c(ℝ, ℝ), { φ : C_c(ℝ, ℝ) → ℝ | φ (c • f) = c * φ f }) ∩
      (⋂ f : C_c(ℝ, ℝ), { φ : C_c(ℝ, ℝ) → ℝ | |φ f| ≤ (R : ℝ) * ‖f.toBoundedContinuousFunction‖ }) := by
    ext φ
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, KR]
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      exact ⟨⟨fun f g => μ.1.map_add f g, fun c f => μ.1.map_smul c f⟩, hμ⟩
    · rintro ⟨⟨hadd, hsmul⟩, hbd⟩
      let L : C_c(ℝ, ℝ) →ₗ[ℝ] ℝ :=
        { toFun := φ
          map_add' := hadd
          map_smul' := hsmul }
      exact ⟨⟨L, ⟨R, hbd⟩⟩, hbd, rfl⟩
  have himg_closed : IsClosed (ι '' KR R) := by
    rw [himg_eq]
    refine ((isClosed_iInter fun f => isClosed_iInter fun g =>
        isClosed_eq (continuous_apply (f + g))
          ((continuous_apply f).add (continuous_apply g))).inter
      (isClosed_iInter fun c => isClosed_iInter fun f =>
        isClosed_eq (continuous_apply (c • f))
          (continuous_const.mul (continuous_apply f)))).inter
      (isClosed_iInter fun f => isClosed_le (continuous_apply f).abs continuous_const)
  exact hbox_comp.of_isClosed_subset himg_closed himg_sub

/-- Counterexample showing Jordan decomposition does not preserve vague convergence in distribution:
`s_n = δ_{1/(n+1)} - δ_0 → 0` vaguely, yet `s_n⁺ = δ_{1/(n+1)} → δ_0 ≠ 0 = 0⁺`. -/
private lemma jordan_counterexample :
    ∃ (s : ℕ → SignedMeasure ℝ) (s₀ : SignedMeasure ℝ),
      Tendsto (fun n => diracProb (signedToBounded (s n)))
        atTop (𝓝 (diracProb (signedToBounded s₀))) ∧
      ¬ Tendsto (fun n => diracProb (posToBounded (s n).toJordanDecomposition.posPart))
        atTop (𝓝 (diracProb (posToBounded s₀.toJordanDecomposition.posPart))) := by
  let x : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hx_ne : ∀ n, x n ≠ 0 := fun n => by dsimp [x]; positivity
  have hmut : ∀ n, Measure.dirac (x n) ⟂ₘ Measure.dirac (0 : ℝ) := fun n => by
    refine ⟨{0}, measurableSet_singleton 0, ?_, ?_⟩
    · rw [Measure.dirac_apply' _ (measurableSet_singleton 0)]
      simp [hx_ne n]
    · rw [Measure.dirac_apply' _ (measurableSet_singleton 0).compl]
      simp
  let jn : ℕ → JordanDecomposition ℝ := fun n =>
    ⟨Measure.dirac (x n), Measure.dirac 0, hmut n⟩
  let s : ℕ → SignedMeasure ℝ := fun n => (jn n).toSignedMeasure
  have hs_jordan : ∀ n, (s n).toJordanDecomposition = jn n := fun n =>
    JordanDecomposition.toJordanDecomposition_toSignedMeasure (jn n)
  refine ⟨s, 0, ?_, ?_⟩
  · -- diracProb (signedToBounded (s n)) → diracProb (signedToBounded 0)
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro F
    have hpt : Tendsto (fun n => signedToBounded (s n)) atTop (𝓝 (signedToBounded 0)) := by
      rw [nhds_induced, Filter.tendsto_comap_iff, tendsto_pi_nhds]
      intro f
      have hval_n : ∀ n, (signedToBounded (s n)).1 f = f (x n) - f 0 := fun n => by
        change (∫ t, f t ∂(s n).toJordanDecomposition.posPart) -
            (∫ t, f t ∂(s n).toJordanDecomposition.negPart) = f (x n) - f 0
        rw [hs_jordan n]
        dsimp [jn]
        rw [integral_dirac (fun t => f t) (x n), integral_dirac (fun t => f t) 0]
      have hval_0 : (signedToBounded 0).1 f = 0 := by
        change (∫ t, f t ∂(0 : SignedMeasure ℝ).toJordanDecomposition.posPart) -
            (∫ t, f t ∂(0 : SignedMeasure ℝ).toJordanDecomposition.negPart) = 0
        rw [SignedMeasure.toJordanDecomposition_zero, JordanDecomposition.zero_posPart,
          JordanDecomposition.zero_negPart, integral_zero_measure, sub_self]
      simp only [Function.comp_apply, hval_n, hval_0]
      have hx_lim : Tendsto x atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hf_lim : Tendsto (fun n => f (x n)) atTop (𝓝 (f 0)) :=
        (f.continuous.tendsto 0).comp hx_lim
      simpa [sub_self] using hf_lim.sub (tendsto_const_nhds (x := f 0))
    have hF_lim : Tendsto (fun n => F (signedToBounded (s n))) atTop (𝓝 (F (signedToBounded 0))) :=
      (F.continuous.tendsto _).comp hpt
    have hF_0 : ∫ μ, F μ ∂((diracProb (signedToBounded 0) : ProbabilityMeasure _) : Measure _) =
        F (signedToBounded 0) :=
      integral_dirac' (fun μ => F μ) (signedToBounded 0) F.continuous.stronglyMeasurable
    rw [hF_0]
    refine hF_lim.congr fun n => ?_
    exact (integral_dirac' (fun μ => F μ) (signedToBounded (s n))
      F.continuous.stronglyMeasurable).symm
  · -- Jordan positive parts do NOT converge to 0⁺ = 0
    intro hconv
    -- Construct a compactly supported bump function f₀ with f₀ 0 = 1
    let bump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, by norm_num⟩
    let f₀ : C_c(ℝ, ℝ) := ⟨⟨bump, bump.continuous⟩, bump.hasCompactSupport⟩
    have hf₀_zero : f₀ 0 = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    -- Test weak convergence against G(μ) = Real.arctan (μ.1 f₀) ∈ C_b
    have hG_bdd : ∀ μ : BoundedRadonMeasure, ‖Real.arctan (μ.1 f₀)‖ ≤ Real.pi / 2 := fun μ => by
      rw [Real.norm_eq_abs]
      exact (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩).le
    let G : BoundedRadonMeasure →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun μ => Real.arctan (μ.1 f₀))
        (Real.continuous_arctan.comp (evalBounded f₀).continuous) (Real.pi / 2) hG_bdd
    have hG_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hconv) G
    have hG_lhs : ∀ n, ∫ μ, G μ ∂((diracProb (posToBounded (s n).toJordanDecomposition.posPart))
        : Measure BoundedRadonMeasure) = Real.arctan (f₀ (x n)) := fun n => by
      have h1 : ∫ μ, G μ ∂((diracProb (posToBounded (s n).toJordanDecomposition.posPart) :
          ProbabilityMeasure _) : Measure _) =
          G (posToBounded (s n).toJordanDecomposition.posPart) :=
        integral_dirac' (fun μ => G μ) _ G.continuous.stronglyMeasurable
      rw [h1]
      change Real.arctan (∫ t, f₀ t ∂(s n).toJordanDecomposition.posPart) = Real.arctan (f₀ (x n))
      rw [hs_jordan n]
      dsimp [jn]
      rw [integral_dirac (fun t => f₀ t) (x n)]
    have hG_rhs : ∫ μ, G μ ∂((diracProb (posToBounded (0 : SignedMeasure ℝ).toJordanDecomposition.posPart))
        : Measure BoundedRadonMeasure) = 0 := by
      have h1 : ∫ μ, G μ ∂((diracProb (posToBounded (0 : SignedMeasure ℝ).toJordanDecomposition.posPart) :
          ProbabilityMeasure _) : Measure _) =
          G (posToBounded (0 : SignedMeasure ℝ).toJordanDecomposition.posPart) :=
        integral_dirac' (fun μ => G μ) _ G.continuous.stronglyMeasurable
      rw [h1]
      change Real.arctan (∫ t, f₀ t ∂(0 : SignedMeasure ℝ).toJordanDecomposition.posPart) = 0
      rw [SignedMeasure.toJordanDecomposition_zero, JordanDecomposition.zero_posPart,
        integral_zero_measure, Real.arctan_zero]
    simp_rw [hG_lhs, hG_rhs] at hG_lim
    have hG_lim' : Tendsto (fun n => Real.arctan (f₀ (x n))) atTop (𝓝 (Real.arctan 1)) := by
      rw [← hf₀_zero]
      exact (Real.continuous_arctan.tendsto _).comp
        ((f₀.continuous.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
    have heq : Real.arctan 1 = 0 := tendsto_nhds_unique hG_lim' hG_lim
    have hpos : (0 : ℝ) < Real.arctan 1 := by
      rw [Real.arctan_one]; positivity
    linarith

end OMA_mo_196090_Proof

open OMA_mo_196090_Proof OMA.S_mo_196090

theorem OMA.solution : type_of% @OMA.S_mo_196090.main := by
  refine ⟨?_, ?_, jordan_counterexample⟩
  · intro P P₀
    exact tendsto_iff_eval_of_tight (fun μ : UnboundedRadonMeasure => μ.1) rfl
      (fun f => (evalUnbounded f).continuous) (tight_unbounded P₀)
  · intro P P₀
    exact tendsto_iff_eval_of_tight (fun μ : BoundedRadonMeasure => μ.1) rfl
      (fun f => (evalBounded f).continuous) (tight_bounded P₀)
