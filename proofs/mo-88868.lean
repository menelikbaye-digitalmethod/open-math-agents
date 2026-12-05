import OMAStatements.S_mo_88868

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace OMA.P_mo_88868

open OMA.S_mo_88868

lemma isCompactOperator_of_isNuclearOperator {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : H →L[ℝ] H} (hT : IsNuclearOperator T) : IsCompactOperator T := by
  obtain ⟨u, w, hsum, hhas⟩ := hT
  let R : ℕ → H →L[ℝ] H := fun n => (innerSL ℝ (u n)).smulRight (w n)
  have hR_norm : ∀ n, ‖R n‖ ≤ ‖u n‖ * ‖w n‖ := fun n => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    simp only [R, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul,
      Real.norm_eq_abs]
    calc |⟪u n, x⟫_ℝ| * ‖w n‖
        ≤ (‖u n‖ * ‖x‖) * ‖w n‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ = ‖u n‖ * ‖w n‖ * ‖x‖ := by ring
  have hR_sum : Summable R := .of_norm_bounded hsum hR_norm
  have hR_eq : ∑' n, R n = T := by
    ext x
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hR_sum.hasSum.tendsto_sum_nat
      (ε / 2 / (‖x‖ + 1)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hhas x).tendsto_sum_nat (ε / 2) (by positivity)
    set N := max N₁ N₂
    have h1 : ‖(∑ n ∈ Finset.range N, R n) x - (∑' n, R n) x‖ ≤ ε / 2 := by
      rw [← sub_apply]
      calc ‖(∑ n ∈ Finset.range N, R n - ∑' n, R n) x‖
          ≤ ‖∑ n ∈ Finset.range N, R n - ∑' n, R n‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (ε / 2 / (‖x‖ + 1)) * ‖x‖ :=
            mul_le_mul_of_nonneg_right
              (by simpa [dist_eq_norm] using (hN₁ N (le_max_left _ _)).le) (norm_nonneg _)
        _ ≤ ε / 2 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith [norm_nonneg x]
    have h2 : ‖(∑ n ∈ Finset.range N, R n) x - T x‖ < ε / 2 := by
      have h2' := hN₂ N (le_max_right _ _)
      rw [dist_eq_norm] at h2'
      simpa only [FunLike.coe_sum, Finset.sum_apply, R, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply] using h2'
    rw [dist_eq_norm]
    calc ‖(∑' n, R n) x - T x‖
        = ‖((∑' n, R n) x - (∑ n ∈ Finset.range N, R n) x) +
            ((∑ n ∈ Finset.range N, R n) x - T x)‖ := by abel_nf
      _ ≤ ‖(∑' n, R n) x - (∑ n ∈ Finset.range N, R n) x‖ +
            ‖(∑ n ∈ Finset.range N, R n) x - T x‖ := norm_add_le _ _
      _ = ‖(∑ n ∈ Finset.range N, R n) x - (∑' n, R n) x‖ +
            ‖(∑ n ∈ Finset.range N, R n) x - T x‖ := by rw [norm_sub_rev]
      _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2.le
      _ = ε := by ring
  have h_tend : Tendsto (fun N => ∑ n ∈ Finset.range N, R n) atTop (𝓝 T) := by
    rw [← hR_eq]
    exact hR_sum.hasSum.tendsto_sum_nat
  refine isCompactOperator_of_tendsto h_tend (Eventually.of_forall fun N => ?_)
  have h_mem : ∀ n, IsCompactOperator (R n) := fun n => by
    let V : Submodule ℝ H := ℝ ∙ w n
    have : FiniteDimensional ℝ V :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_singleton (w n))
    have : LocallyCompactSpace V := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ V
    let f : H →L[ℝ] V := (R n).codRestrict V
      (fun x => Submodule.mem_span_singleton.mpr ⟨⟪u n, x⟫_ℝ, rfl⟩)
    have hf : IsCompactOperator f := isCompactOperator_of_locallyCompactSpace_dom f
    exact hf.clm_comp V.subtypeL
  induction N with
  | zero => simpa using isCompactOperator_zero
  | succ N ih =>
    rw [Finset.sum_range_succ]
    exact ih.add (h_mem N)

lemma measurable_apply_const_of_matrix {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (e : HilbertBasis ℕ ℝ H)
    (T : α → (H →L[ℝ] H))
    (hT_meas : ∀ i j, Measurable (fun a => ⟪e i, T a (e j)⟫_ℝ))
    (hT_symm : ∀ a, (T a : H →ₗ[ℝ] H).IsSymmetric)
    (x : H) : Measurable (fun a => T a x) := by
  have h_coord : ∀ i, Measurable (fun a => ⟪e i, T a x⟫_ℝ) := fun i => by
    have h_lim : ∀ a, Tendsto
        (fun N => ∑ j ∈ Finset.range N, ⟪e i, T a (e j)⟫_ℝ * ⟪e j, x⟫_ℝ)
        atTop (𝓝 ⟪e i, T a x⟫_ℝ) := fun a => by
      have hs := (e.hasSum_inner_mul_inner (T a (e i)) x).tendsto_sum_nat
      rw [← (hT_symm a).apply_clm (e i) x]
      refine hs.congr (fun N => Finset.sum_congr rfl fun j _ => ?_)
      rw [(hT_symm a).apply_clm (e i) (e j)]
    refine measurable_of_tendsto_metrizable (fun N => ?_) (tendsto_pi_nhds.mpr h_lim)
    exact Finset.measurable_sum _ fun j _ => (hT_meas i j).mul_const _
  have h_lim : ∀ a, Tendsto
      (fun N => ∑ i ∈ Finset.range N, ⟪e i, T a x⟫_ℝ • e i)
      atTop (𝓝 (T a x)) := fun a => by
    have hs := (e.hasSum_repr (T a x)).tendsto_sum_nat
    refine hs.congr (fun N => Finset.sum_congr rfl fun i _ => ?_)
    rw [e.repr_apply_apply]
  refine measurable_of_tendsto_metrizable (fun N => ?_) (tendsto_pi_nhds.mpr h_lim)
  exact Finset.measurable_sum _ fun i _ => (h_coord i).smul_const (e i)

lemma measurable_apply_of_const {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (e : HilbertBasis ℕ ℝ H)
    (T : α → (H →L[ℝ] H))
    (hT_const : ∀ x : H, Measurable (fun a => T a x))
    {x : α → H} (hx : Measurable x) :
    Measurable (fun a => T a (x a)) := by
  have h_lim : ∀ a, Tendsto
      (fun N => ∑ j ∈ Finset.range N, ⟪e j, x a⟫_ℝ • T a (e j))
      atTop (𝓝 (T a (x a))) := fun a => by
    have hs := ((e.hasSum_repr (x a)).mapL (T a)).tendsto_sum_nat
    refine hs.congr (fun N => Finset.sum_congr rfl fun j _ => ?_)
    rw [e.repr_apply_apply, map_smul]
  refine measurable_of_tendsto_metrizable (fun N => ?_) (tendsto_pi_nhds.mpr h_lim)
  exact Finset.measurable_sum _ fun j _ =>
    ((continuous_inner.comp (continuous_const.prodMk continuous_id)).measurable.comp hx).smul
      (hT_const (e j))

lemma measurable_opNorm_of_symm {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (T : α → (H →L[ℝ] H))
    (hT_const : ∀ x : H, Measurable (fun a => T a x))
    (hT_symm : ∀ a, (T a : H →ₗ[ℝ] H).IsSymmetric) :
    Measurable (fun a => ‖T a‖) := by
  let d : ℕ → H := TopologicalSpace.denseSeq H
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq H
  have h_eq : ∀ a, ‖T a‖ =
      (⨆ n : ℕ, ENNReal.ofReal |(T a).rayleighQuotient (d n)|).toReal := fun a => by
    have h_bdd : ⨆ n : ℕ, ENNReal.ofReal |(T a).rayleighQuotient (d n)| ≤ ENNReal.ofReal ‖T a‖ :=
      iSup_le fun n => ENNReal.ofReal_le_ofReal ((T a).rayleighQuotient_le_norm _)
    have h_ne_top : (⨆ n : ℕ, ENNReal.ofReal |(T a).rayleighQuotient (d n)|) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_bdd
    symm
    refine le_antisymm ?_ ?_
    · exact (ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) h_bdd)
    · by_cases hTa : T a = 0
      · simp [hTa]
      have h_sup : ‖T a‖ = ⨆ x, |(T a).rayleighQuotient x| :=
        (T a).norm_eq_iSup_rayleighQuotient (hT_symm a)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hlt : max 0 (‖T a‖ - ε) < ‖T a‖ := max_lt (norm_pos_iff.mpr hTa) (by linarith)
      conv_rhs at hlt => rw [h_sup]
      obtain ⟨x, hx⟩ := (lt_ciSup_iff (T a).bddAbove_rayleighQuotient).mp hlt
      have hx0 : x ≠ 0 := by
        rintro rfl
        simp only [ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero] at hx
        exact (le_max_left 0 _).not_gt hx
      let U : Set H := {y : H | y ≠ 0 ∧ max 0 (‖T a‖ - ε) < |(T a).rayleighQuotient y|}
      have hU_open : IsOpen U := by
        have h_cont : ContinuousOn (fun y => |(T a).rayleighQuotient y|) {0}ᶜ := by
          intro y hy
          refine ContinuousWithinAt.abs ?_
          refine ContinuousWithinAt.div ?_ ?_ (by simpa using hy)
          · exact (T a).reApplyInnerSelf_continuous.continuousWithinAt
          · exact (continuous_norm.pow 2).continuousWithinAt
        have h_open_pre := h_cont.isOpen_inter_preimage isOpen_compl_singleton
          (isOpen_Ioi (a := max 0 (‖T a‖ - ε)))
        convert h_open_pre using 1
        ext y
        simp [U]
      have hU_ne : U.Nonempty := ⟨x, hx0, hx⟩
      obtain ⟨n, hn⟩ := hd.exists_mem_open hU_open hU_ne
      have hn_le : ENNReal.ofReal (max 0 (‖T a‖ - ε)) ≤
          ⨆ k : ℕ, ENNReal.ofReal |(T a).rayleighQuotient (d k)| :=
        le_iSup_of_le n (ENNReal.ofReal_le_ofReal hn.2.le)
      have hn_real : max 0 (‖T a‖ - ε) ≤
          (⨆ k : ℕ, ENNReal.ofReal |(T a).rayleighQuotient (d k)|).toReal := by
        calc max 0 (‖T a‖ - ε)
            = (ENNReal.ofReal (max 0 (‖T a‖ - ε))).toReal :=
              (ENNReal.toReal_ofReal (le_max_left _ _)).symm
          _ ≤ (⨆ k : ℕ, ENNReal.ofReal |(T a).rayleighQuotient (d k)|).toReal :=
              ENNReal.toReal_mono h_ne_top hn_le
      linarith [le_max_right 0 (‖T a‖ - ε)]
  have h_meas_sup : Measurable (fun a => ⨆ n : ℕ, ENNReal.ofReal |(T a).rayleighQuotient (d n)|) := by
    refine Measurable.iSup fun n => ?_
    refine ENNReal.measurable_ofReal.comp (Measurable.abs ?_)
    have h_inner : Measurable (fun a => ⟪T a (d n), d n⟫_ℝ) :=
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable.comp (hT_const (d n))
    exact h_inner.div_const (‖d n‖ ^ 2)
  simpa only [funext h_eq] using h_meas_sup.ennreal_toReal

private lemma hasEigenvalue_norm_of_compact_nonneg {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : H →L[ℝ] H}
    (hTc : IsCompactOperator T) (hTs : (T : H →ₗ[ℝ] H).IsSymmetric)
    (hTp : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) (hTne : T ≠ 0) :
    Module.End.HasEigenvalue (T : Module.End ℝ H) ‖T‖ := by
  have hNontriv : Nontrivial H := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hTne (Subsingleton.elim _ _)
  have hnn : ∀ x : H, 0 ≤ T.rayleighQuotient x := fun x => by
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      RCLike.re_to_real, hTs.apply_clm]
    exact div_nonneg (hTp x) (sq_nonneg _)
  by_contra h_not
  have h_res : algebraMap ℝ ℝ ‖T‖ ∈ resolventSet ℝ T := by
    by_contra h_mem
    exact h_not ((hTc.hasEigenvalue_iff_mem_spectrum (norm_ne_zero_iff.mpr hTne)).mpr h_mem)
  obtain ⟨ε, hε0, hε⟩ := T.rayleighQuotient_le_of_norm_mem_resolventSet h_res
  have h_abs : ∀ x, |T.rayleighQuotient x| ≤ ‖T‖ - ε := fun x => by
    rw [abs_of_nonneg (hnn x)]
    exact hε x
  have h_sup : ‖T‖ ≤ ‖T‖ - ε := by
    calc ‖T‖ = ⨆ x, |T.rayleighQuotient x| := T.norm_eq_iSup_rayleighQuotient hTs
      _ ≤ ‖T‖ - ε := ciSup_le h_abs
  linarith

open Classical in
noncomputable def topProj {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H) (x : H) : H :=
  if T = 0 then 0 else
    let V : Submodule ℝ H := Module.End.eigenspace (T : Module.End ℝ H) ‖T‖
    have hV_set : (V : Set H) = (T - ‖T‖ • ContinuousLinearMap.id ℝ H) ⁻¹' {0} := by
      ext y
      simp [V, sub_eq_zero]
    have hV_closed : IsClosed (V : Set H) := by
      rw [hV_set]
      exact isClosed_singleton.preimage (T - ‖T‖ • ContinuousLinearMap.id ℝ H).continuous
    haveI : CompleteSpace V := hV_closed.completeSpace_coe
    V.starProjection x

private lemma tendsto_pow_succ_mul_zero {r c : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ => r ^ (n + 1) * c) atTop (𝓝 0) := by
  have hp : Tendsto (fun n : ℕ => r ^ (n + 1) * c) atTop (𝓝 (0 * c)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (tendsto_add_atTop_nat 1)).mul_const c
  rwa [zero_mul] at hp

lemma tendsto_pow_smul_eq_topProj {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : H →L[ℝ] H}
    (hTc : IsCompactOperator T) (hTs : (T : H →ₗ[ℝ] H).IsSymmetric)
    (hTp : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) (x : H) :
    Tendsto (fun n : ℕ => ((‖T‖⁻¹ • T) ^ (n + 1)) x) atTop (𝓝 (topProj T x)) := by
  by_cases hT0 : T = 0
  · simp [topProj, hT0]
  simp only [topProj, if_neg hT0]
  set μ : ℝ := ‖T‖
  have hμ : 0 < μ := norm_pos_iff.mpr hT0
  set V : Submodule ℝ H := Module.End.eigenspace (T : Module.End ℝ H) μ
  have : FiniteDimensional ℝ V :=
    ContinuousLinearMap.finite_dimensional_eigenspace hTc μ hμ.ne'
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have : V.HasOrthogonalProjection := inferInstance
  set S : H →L[ℝ] H := μ⁻¹ • T
  have hSc : IsCompactOperator S := hTc.smul μ⁻¹
  have hSs : (S : H →ₗ[ℝ] H).IsSymmetric := fun a b => by
    change ⟪μ⁻¹ • T a, b⟫_ℝ = ⟪a, μ⁻¹ • T b⟫_ℝ
    simp [inner_smul_left, inner_smul_right, hTs.apply_clm]
  have hSp : ∀ y, 0 ≤ ⟪y, S y⟫_ℝ := fun y => by
    change 0 ≤ ⟪y, μ⁻¹ • T y⟫_ℝ
    rw [inner_smul_right]
    exact mul_nonneg (inv_nonneg.mpr hμ.le) (hTp y)
  have hS_norm : ‖S‖ = 1 := by
    simp only [S, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (inv_pos.mpr hμ)]
    exact inv_mul_cancel₀ hμ.ne'
  have hV_inv : ∀ v ∈ Vᗮ, S v ∈ Vᗮ := fun v hv => by
    have h1 := hTs.invariant_orthogonalComplement_eigenspace μ v hv
    exact Vᗮ.smul_mem μ⁻¹ h1
  set S' : Vᗮ →L[ℝ] Vᗮ := S.restrict hV_inv
  have hS'c : IsCompactOperator S' := hSc.restrict' hV_inv
  have hS's : (S' : Vᗮ →ₗ[ℝ] Vᗮ).IsSymmetric := hSs.restrict_invariant hV_inv
  have hS'p : ∀ y : Vᗮ, 0 ≤ ⟪y, S' y⟫_ℝ := fun y => hSp (y : H)
  have hS'_le : ‖S'‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    change ‖S (y : H)‖ ≤ 1 * ‖(y : H)‖
    calc ‖S (y : H)‖ ≤ ‖S‖ * ‖(y : H)‖ := S.le_opNorm (y : H)
      _ = 1 * ‖(y : H)‖ := by rw [hS_norm]
  have hS'_lt : ‖S'‖ < 1 := by
    refine lt_of_le_of_ne hS'_le fun h_eq => ?_
    have hS'ne : S' ≠ 0 := by
      intro h0
      rw [h0, ContinuousLinearMap.opNorm_zero] at h_eq
      exact zero_ne_one h_eq
    have heig := hasEigenvalue_norm_of_compact_nonneg hS'c hS's hS'p hS'ne
    rw [h_eq] at heig
    obtain ⟨z, hz_mem, hz_ne⟩ := heig.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff, one_smul] at hz_mem
    have hz_in_V : (z : H) ∈ V := by
      rw [Module.End.mem_eigenspace_iff]
      have hSz : S (z : H) = (z : H) := congrArg Subtype.val hz_mem
      have hTz : T (z : H) = μ • (z : H) := by
        calc T (z : H) = μ • (μ⁻¹ • T (z : H)) := by rw [smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
          _ = μ • S (z : H) := rfl
          _ = μ • (z : H) := by rw [hSz]
      exact hTz
    have hz_orth : (z : H) ∈ Vᗮ := z.2
    have hz0 : (z : H) = 0 := Submodule.disjoint_def.mp (Submodule.isOrtho_orthogonal_right V).disjoint _ hz_in_V hz_orth
    exact hz_ne (Subtype.ext hz0)
  let u : H := V.starProjection x
  let w : H := x - u
  have hu : u ∈ V := V.starProjection_apply_mem x
  have hw : w ∈ Vᗮ := V.sub_starProjection_mem_orthogonal x
  have hSu : ∀ n : ℕ, (S ^ n) u = u := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change S ((S ^ n) u) = u
      rw [ih]
      have hTu : T u = μ • u := Module.End.mem_eigenspace_iff.mp hu
      change μ⁻¹ • T u = u
      rw [hTu, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
  have hSw : ∀ n : ℕ, (S ^ n) w = ((S' ^ n) ⟨w, hw⟩ : H) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change S ((S ^ n) w) = (S' ((S' ^ n) ⟨w, hw⟩) : H)
      rw [ih]
      rfl
  have h_decomp : ∀ n : ℕ, (S ^ (n + 1)) x = u + ((S' ^ (n + 1)) ⟨w, hw⟩ : H) := fun n => by
    have hxw : x = u + w := by simp [w]
    conv_lhs => rw [hxw, map_add, hSu (n + 1), hSw (n + 1)]
  have h_pow_le : ∀ n : ℕ, ‖S' ^ (n + 1)‖ ≤ ‖S'‖ ^ (n + 1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact (ContinuousLinearMap.opNorm_comp_le (S' ^ (n + 1)) S').trans
        (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
  have h_tend_w : Tendsto (fun n : ℕ => ((S' ^ (n + 1)) ⟨w, hw⟩ : H)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ => ‖S'‖ ^ (n + 1) * ‖w‖)
      (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · change ‖(S' ^ (n + 1)) ⟨w, hw⟩‖ ≤ ‖S'‖ ^ (n + 1) * ‖w‖
      calc ‖(S' ^ (n + 1)) ⟨w, hw⟩‖
          ≤ ‖S' ^ (n + 1)‖ * ‖(⟨w, hw⟩ : Vᗮ)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖S'‖ ^ (n + 1) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (h_pow_le n) (norm_nonneg _)
    · exact tendsto_pow_succ_mul_zero (norm_nonneg S') hS'_lt
  have h_res : Tendsto (fun n : ℕ => u + ((S' ^ (n + 1)) ⟨w, hw⟩ : H)) atTop (𝓝 (u + 0)) :=
    tendsto_const_nhds.add h_tend_w
  rw [add_zero] at h_res
  exact h_res.congr (fun n => (h_decomp n).symm)

private lemma topProj_selfAdjoint_nonneg_exists_ne_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) {T : H →L[ℝ] H}
    (hTc : IsCompactOperator T) (hTs : (T : H →ₗ[ℝ] H).IsSymmetric)
    (hTp : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) (hTne : T ≠ 0) :
    ∃ i : ℕ, topProj T (e i) ≠ 0 := by
  have heig := hasEigenvalue_norm_of_compact_nonneg hTc hTs hTp hTne
  obtain ⟨z, hz_mem, hz_ne⟩ := heig.exists_hasEigenvector
  set V : Submodule ℝ H := Module.End.eigenspace (T : Module.End ℝ H) ‖T‖
  have hμ : 0 < ‖T‖ := norm_pos_iff.mpr hTne
  have : FiniteDimensional ℝ V :=
    ContinuousLinearMap.finite_dimensional_eigenspace hTc ‖T‖ hμ.ne'
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have : V.HasOrthogonalProjection := inferInstance
  by_contra h_all
  push Not at h_all
  have h_inner : ∀ i : ℕ, ⟪e i, z⟫_ℝ = 0 := fun i => by
    have h1 : V.starProjection (e i) = 0 := by
      have hi := h_all i
      simpa only [topProj, if_neg hTne] using hi
    have h_orth : e i ∈ Vᗮ := by
      simpa [h1] using V.sub_starProjection_mem_orthogonal (e i)
    exact (Submodule.mem_orthogonal' V (e i)).mp h_orth z hz_mem
  have hz0 : z = 0 := by
    have hs := e.hasSum_repr z
    have hzero : (fun i => e.repr z i • e i) = 0 := by
      ext i
      rw [e.repr_apply_apply, h_inner i, zero_smul, Pi.zero_apply]
    rw [hzero] at hs
    exact (hs.unique hasSum_zero)
  exact hz_ne hz0

open Classical in
noncomputable def topVec {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) (T : H →L[ℝ] H) : H :=
  if h : ∃ i : ℕ, topProj T (e i) ≠ 0 then
    let i := Nat.find h
    ‖topProj T (e i)‖⁻¹ • topProj T (e i)
  else e 0

private lemma topVec_spec {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) {T : H →L[ℝ] H}
    (hTc : IsCompactOperator T) (hTs : (T : H →ₗ[ℝ] H).IsSymmetric)
    (hTp : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) (hTne : T ≠ 0) :
    ‖topVec e T‖ = 1 ∧ T (topVec e T) = ‖T‖ • topVec e T := by
  classical
  have hex := topProj_selfAdjoint_nonneg_exists_ne_zero e hTc hTs hTp hTne
  have hspec := Nat.find_spec hex
  set i := Nat.find hex
  have h_eq : topVec e T = ‖topProj T (e i)‖⁻¹ • topProj T (e i) := by
    simp [topVec, dif_pos hex, i]
  have h_norm : ‖topVec e T‖ = 1 := by
    rw [h_eq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hspec)]
  have hμ : 0 < ‖T‖ := norm_pos_iff.mpr hTne
  set V : Submodule ℝ H := Module.End.eigenspace (T : Module.End ℝ H) ‖T‖
  have : FiniteDimensional ℝ V :=
    ContinuousLinearMap.finite_dimensional_eigenspace hTc ‖T‖ hμ.ne'
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  haveI : V.HasOrthogonalProjection := inferInstance
  have h_in_V : topProj T (e i) ∈ V := by
    simp only [topProj, if_neg hTne]
    exact V.starProjection_apply_mem (e i)
  have h_eig_app : T (topProj T (e i)) = ‖T‖ • topProj T (e i) :=
    Module.End.mem_eigenspace_iff.mp h_in_V
  have h_eig : T (topVec e T) = ‖T‖ • topVec e T := by
    rw [h_eq, map_smul, h_eig_app, smul_comm]
  exact ⟨h_norm, h_eig⟩

lemma measurable_topProj_apply {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (e : HilbertBasis ℕ ℝ H)
    (T : α → (H →L[ℝ] H))
    (hT_const : ∀ x : H, Measurable (fun a => T a x))
    (hTc : ∀ a, IsCompactOperator (T a))
    (hTs : ∀ a, (T a : H →ₗ[ℝ] H).IsSymmetric)
    (hTp : ∀ a x, 0 ≤ ⟪x, T a x⟫_ℝ)
    (x : H) : Measurable (fun a => topProj (T a) x) := by
  have h_norm : Measurable (fun a => ‖T a‖) := measurable_opNorm_of_symm T hT_const hTs
  have h_pow : ∀ n : ℕ, Measurable (fun a => ((‖T a‖⁻¹ • T a) ^ n) x) := fun n => by
    induction n with
    | zero =>
      simp only [pow_zero, one_apply_eq_self]
      exact measurable_const
    | succ n ih =>
      have h_next : (fun a => ((‖T a‖⁻¹ • T a) ^ (n + 1)) x) =
          fun a => ‖T a‖⁻¹ • T a (((‖T a‖⁻¹ • T a) ^ n) x) := by
        ext a
        rw [pow_succ']
        rfl
      rw [h_next]
      exact (h_norm.inv).smul (measurable_apply_of_const e T hT_const ih)
  refine measurable_of_tendsto_metrizable (fun n => h_pow (n + 1)) (tendsto_pi_nhds.mpr fun a => ?_)
  exact tendsto_pow_smul_eq_topProj (hTc a) (hTs a) (hTp a) x

lemma measurable_topVec {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (e : HilbertBasis ℕ ℝ H)
    (T : α → (H →L[ℝ] H))
    (hT_const : ∀ x : H, Measurable (fun a => T a x))
    (hTc : ∀ a, IsCompactOperator (T a))
    (hTs : ∀ a, (T a : H →ₗ[ℝ] H).IsSymmetric)
    (hTp : ∀ a x, 0 ≤ ⟪x, T a x⟫_ℝ) :
    Measurable (fun a => topVec e (T a)) := by
  classical
  let w : ℕ → α → H := fun i a => topProj (T a) (e i)
  have hw : ∀ i, Measurable (w i) := fun i =>
    measurable_topProj_apply e T hT_const hTc hTs hTp (e i)
  let u : ℕ → α → H := fun i a => ‖w i a‖⁻¹ • w i a
  have hu : ∀ i, Measurable (u i) := fun i => (hw i).norm.inv.smul (hw i)
  let A : ℕ → Set α := fun i => {a | w i a ≠ 0 ∧ ∀ j < i, w j a = 0}
  have hA : ∀ i, MeasurableSet (A i) := fun i => by
    have h1 : MeasurableSet {a | w i a ≠ 0} := (hw i (measurableSet_singleton 0)).compl
    have h2 : MeasurableSet {a | ∀ j < i, w j a = 0} := by
      have : {a | ∀ j < i, w j a = 0} = ⋂ j ∈ Finset.range i, {a | w j a = 0} := by
        ext a; simp [Finset.mem_range]
      rw [this]
      exact Finset.measurableSet_biInter _ fun j _ => hw j (measurableSet_singleton 0)
    exact h1.inter h2
  intro s hs
  have h_pre : (fun a => topVec e (T a)) ⁻¹' s =
      (⋃ i : ℕ, A i ∩ (u i ⁻¹' s)) ∪ ((⋃ i : ℕ, A i)ᶜ ∩ {a | e 0 ∈ s}) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_ofPred_eq]
    by_cases hex : ∃ i : ℕ, w i a ≠ 0
    · have h_spec : a ∈ A (Nat.find hex) :=
        ⟨Nat.find_spec hex, fun j hj => not_not.mp (Nat.find_min hex hj)⟩
      constructor
      · intro ha
        left
        refine ⟨Nat.find hex, h_spec, ?_⟩
        simpa [topVec, dif_pos hex, u, w] using ha
      · rintro (⟨i, hi, hui⟩ | ⟨hnot, _⟩)
        · have hi_eq : i = Nat.find hex := by
            refine le_antisymm ?_ (Nat.find_le hi.1)
            by_contra hlt
            push Not at hlt
            exact Nat.find_spec hex (hi.2 (Nat.find hex) hlt)
          subst hi_eq
          simpa [topVec, dif_pos hex, u, w] using hui
        · exact absurd ⟨Nat.find hex, h_spec⟩ hnot
    · have hnot : ¬ ∃ i, a ∈ A i := by
        rintro ⟨i, hi⟩
        exact hex ⟨i, hi.1⟩
      have h_tv : topVec e (T a) = e 0 := by
        unfold topVec
        rw [dif_neg hex]
      constructor
      · intro ha
        right
        exact ⟨hnot, h_tv ▸ ha⟩
      · rintro (⟨i, hi, _⟩ | ⟨_, ha⟩)
        · exact absurd ⟨i, hi⟩ hnot
        · rwa [h_tv]
  rw [h_pre]
  refine (MeasurableSet.iUnion fun i => (hA i).inter (hu i hs)).union ?_
  refine (MeasurableSet.iUnion hA).compl.inter ?_
  by_cases h0 : e 0 ∈ s
  · simp [h0]
  · simp [h0]

noncomputable def stepOp {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) (T : H →L[ℝ] H) : H →L[ℝ] H :=
  T - ‖T‖ • ((innerSL ℝ (topVec e T)).smulRight (topVec e T))

noncomputable def seqOp {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) (T : H →L[ℝ] H) : ℕ → (H →L[ℝ] H)
  | 0 => T
  | k + 1 => stepOp e (seqOp e T k)

lemma stepOp_props {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) {T : H →L[ℝ] H}
    (hTc : IsCompactOperator T) (hTs : (T : H →ₗ[ℝ] H).IsSymmetric)
    (hTp : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) :
    IsCompactOperator (stepOp e T) ∧
    ((stepOp e T : H →ₗ[ℝ] H).IsSymmetric) ∧
    (∀ x, 0 ≤ ⟪x, stepOp e T x⟫_ℝ) ∧
    (‖stepOp e T‖ ≤ ‖T‖) := by
  by_cases hT0 : T = 0
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [stepOp, hT0] using isCompactOperator_zero
    · intro x y; simp [stepOp, hT0]
    · intro x; simp [stepOp, hT0]
    · simp [stepOp, hT0]
  obtain ⟨hv_norm, hv_eig⟩ := topVec_spec e hTc hTs hTp hT0
  set v := topVec e T
  set R : H →L[ℝ] H := ‖T‖ • ((innerSL ℝ v).smulRight v)
  have hRc : IsCompactOperator R := by
    let V : Submodule ℝ H := ℝ ∙ v
    haveI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton v)
    haveI : LocallyCompactSpace V := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ V
    let f : H →L[ℝ] V := R.codRestrict V (fun x => by
      refine Submodule.mem_span_singleton.mpr ⟨‖T‖ * ⟪v, x⟫_ℝ, ?_⟩
      simp [R, ContinuousLinearMap.smulRight_apply, smul_smul])
    exact (isCompactOperator_of_locallyCompactSpace_dom f).clm_comp V.subtypeL
  have h_step_c : IsCompactOperator (stepOp e T) := hTc.sub hRc
  have h_step_s : (stepOp e T : H →ₗ[ℝ] H).IsSymmetric := fun x y => by
    change ⟪stepOp e T x, y⟫_ℝ = ⟪x, stepOp e T y⟫_ℝ
    simp only [stepOp, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    rw [hTs.apply_clm x y, real_inner_comm v x, real_inner_comm y v]
    ring
  have h_step_eq : ∀ x : H, ⟪x, stepOp e T x⟫_ℝ = ⟪x - ⟪v, x⟫_ℝ • v, T (x - ⟪v, x⟫_ℝ • v)⟫_ℝ := fun x => by
    set c : ℝ := ⟪v, x⟫_ℝ
    set y : H := x - c • v
    have hxy : x = y + c • v := by simp [y]
    have h_inner_yv : ⟪y, v⟫_ℝ = 0 := by
      simp [y, inner_sub_left, inner_smul_left, c, hv_norm, real_inner_comm]
    have h_inner_yTv : ⟪y, T v⟫_ℝ = 0 := by
      rw [hv_eig, inner_smul_right, h_inner_yv, mul_zero]
    have h_inner_vyT : ⟪v, T y⟫_ℝ = 0 := by
      rw [← hTs.apply_clm, real_inner_comm, h_inner_yTv]
    have h_Tx : ⟪x, T x⟫_ℝ = ⟪y, T y⟫_ℝ + c ^ 2 * ‖T‖ := by
      rw [hxy, map_add, map_smul]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        hv_eig, real_inner_self_eq_norm_sq, hv_norm, RCLike.conj_to_real]
      rw [h_inner_yv, h_inner_vyT]
      ring
    have h_Rx : ⟪x, R x⟫_ℝ = c ^ 2 * ‖T‖ := by
      simp [R, ContinuousLinearMap.smulRight_apply, inner_smul_right, real_inner_comm x v, c]
      ring
    change ⟪x, T x - R x⟫_ℝ = ⟪y, T y⟫_ℝ
    rw [inner_sub_right, h_Tx, h_Rx]
    ring
  have h_step_p : ∀ x, 0 ≤ ⟪x, stepOp e T x⟫_ℝ := fun x => by
    rw [h_step_eq x]
    exact hTp _
  have h_step_norm : ‖stepOp e T‖ ≤ ‖T‖ := by
    rw [(stepOp e T).norm_eq_iSup_rayleighQuotient h_step_s]
    refine ciSup_le fun x => ?_
    by_cases hx : x = 0
    · simp [hx]
    have h_nonneg : 0 ≤ (stepOp e T).rayleighQuotient x := by
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        RCLike.re_to_real, h_step_s.apply_clm]
      exact div_nonneg (h_step_p x) (sq_nonneg _)
    rw [abs_of_nonneg h_nonneg, ContinuousLinearMap.rayleighQuotient,
      ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, h_step_s.apply_clm,
      h_step_eq x]
    set y := x - ⟪v, x⟫_ℝ • v
    have h_norm_y : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have h_yv : ⟪y, v⟫_ℝ = 0 := by
        simp [y, inner_sub_left, inner_smul_left, hv_norm, real_inner_comm]
      have hx_sq : ‖x‖ ^ 2 = ‖y‖ ^ 2 + ‖⟪v, x⟫_ℝ • v‖ ^ 2 := by
        have hxy : x = y + ⟪v, x⟫_ℝ • v := by simp [y]
        conv_lhs => rw [hxy]
        rw [norm_add_sq_real, inner_smul_right, h_yv, mul_zero, mul_zero, add_zero]
      linarith [sq_nonneg ‖⟪v, x⟫_ℝ • v‖]
    have h_yTy : ⟪y, T y⟫_ℝ ≤ ‖T‖ * ‖y‖ ^ 2 := by
      calc ⟪y, T y⟫_ℝ ≤ ‖y‖ * ‖T y‖ := real_inner_le_norm _ _
        _ ≤ ‖y‖ * (‖T‖ * ‖y‖) := mul_le_mul_of_nonneg_left (T.le_opNorm y) (norm_nonneg _)
        _ = ‖T‖ * ‖y‖ ^ 2 := by ring
    calc ⟪y, T y⟫_ℝ / ‖x‖ ^ 2
        ≤ (‖T‖ * ‖y‖ ^ 2) / ‖x‖ ^ 2 := div_le_div_of_nonneg_right h_yTy (sq_nonneg _)
      _ ≤ (‖T‖ * ‖x‖ ^ 2) / ‖x‖ ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h_norm_y (norm_nonneg _)) (sq_nonneg _)
      _ = ‖T‖ := by field_simp [hx]
  exact ⟨h_step_c, h_step_s, h_step_p, h_step_norm⟩

lemma seqOp_pointwise_props {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) {T : H →L[ℝ] H}
    (hTc : IsCompactOperator T) (hTs : (T : H →ₗ[ℝ] H).IsSymmetric)
    (hTp : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) (k : ℕ) :
    IsCompactOperator (seqOp e T k) ∧
    ((seqOp e T k : H →ₗ[ℝ] H).IsSymmetric) ∧
    (∀ x, 0 ≤ ⟪x, seqOp e T k x⟫_ℝ) := by
  induction k with
  | zero => exact ⟨hTc, hTs, hTp⟩
  | succ k ih =>
    have h := stepOp_props e ih.1 ih.2.1 ih.2.2
    exact ⟨h.1, h.2.1, h.2.2.1⟩

lemma seqOp_measurable {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (e : HilbertBasis ℕ ℝ H) (T : α → (H →L[ℝ] H))
    (hT_const : ∀ x : H, Measurable (fun a => T a x))
    (hTc : ∀ a, IsCompactOperator (T a))
    (hTs : ∀ a, (T a : H →ₗ[ℝ] H).IsSymmetric)
    (hTp : ∀ a x, 0 ≤ ⟪x, T a x⟫_ℝ) (k : ℕ) :
    ∀ x : H, Measurable (fun a => seqOp e (T a) k x) := by
  induction k with
  | zero => exact hT_const
  | succ k ih =>
    intro x
    have hk_c : ∀ a, IsCompactOperator (seqOp e (T a) k) := fun a =>
      (seqOp_pointwise_props e (hTc a) (hTs a) (hTp a) k).1
    have hk_s : ∀ a, (seqOp e (T a) k : H →ₗ[ℝ] H).IsSymmetric := fun a =>
      (seqOp_pointwise_props e (hTc a) (hTs a) (hTp a) k).2.1
    have hk_p : ∀ a y, 0 ≤ ⟪y, seqOp e (T a) k y⟫_ℝ := fun a =>
      (seqOp_pointwise_props e (hTc a) (hTs a) (hTp a) k).2.2
    have h_norm := measurable_opNorm_of_symm (fun a => seqOp e (T a) k) ih hk_s
    have h_vec := measurable_topVec e (fun a => seqOp e (T a) k) ih hk_c hk_s hk_p
    have h_inner : Measurable (fun a => ⟪topVec e (seqOp e (T a) k), x⟫_ℝ) :=
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable.comp h_vec
    have h_eq : (fun a => seqOp e (T a) (k + 1) x) =
        fun a => seqOp e (T a) k x - (‖seqOp e (T a) k‖ * ⟪topVec e (seqOp e (T a) k), x⟫_ℝ) •
          topVec e (seqOp e (T a) k) := by
      ext a
      simp [seqOp, stepOp, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul]
    rw [h_eq]
    exact (ih x).sub ((h_norm.mul h_inner).smul h_vec)

private lemma not_finiteDimensional_of_hilbertBasis_nat {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : HilbertBasis ℕ ℝ H) : ¬ FiniteDimensional ℝ H := by
  intro hfin
  have hli : LinearIndependent ℝ e := e.orthonormal.linearIndependent
  haveI : Finite ℕ := hli.finite
  exact not_finite ℕ

lemma seqOp_eigen_onb {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) {T : H →L[ℝ] H}
    (hTc : IsCompactOperator T) (hTs : (T : H →ₗ[ℝ] H).IsSymmetric)
    (hTpos : ∀ x : H, x ≠ 0 → 0 < ⟪x, T x⟫_ℝ) :
    let ev : ℕ → ℝ := fun k => ‖seqOp e T k‖
    let vec : ℕ → H := fun k => topVec e (seqOp e T k)
    Orthonormal ℝ vec ∧
    (Submodule.span ℝ (Set.range vec)).topologicalClosure = ⊤ ∧
    (∀ k, T (vec k) = ev k • vec k) := by
  have hTp : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hTpos x hx).le
  let ev : ℕ → ℝ := fun k => ‖seqOp e T k‖
  let vec : ℕ → H := fun k => topVec e (seqOp e T k)
  have h_inv : ∀ k : ℕ,
      seqOp e T k ≠ 0 ∧
      ‖vec k‖ = 1 ∧
      (∀ j < k, seqOp e T k (vec j) = 0) ∧
      (∀ j < k, ⟪vec j, vec k⟫_ℝ = 0) ∧
      (∀ x, (∀ j < k, ⟪vec j, x⟫_ℝ = 0) → seqOp e T k x = T x) := by
    intro k
    induction k with
    | zero =>
      have hTne : T ≠ 0 := by
        intro h0
        have := hTpos (e 0) (e.orthonormal.ne_zero 0)
        simp [h0] at this
      have hk_props := seqOp_pointwise_props e hTc hTs hTp 0
      have hv0 := topVec_spec e hk_props.1 hk_props.2.1 hk_props.2.2 hTne
      exact ⟨hTne, hv0.1, fun j hj => by omega, fun j hj => by omega, fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨hk_ne, hvk_norm, hk_zero, hk_orth, hk_eqT⟩ := ih
      have hk_props := seqOp_pointwise_props e hTc hTs hTp k
      have hk_eig := (topVec_spec e hk_props.1 hk_props.2.1 hk_props.2.2 hk_ne).2
      have h_succ_zero : ∀ j < k + 1, seqOp e T (k + 1) (vec j) = 0 := fun j hj => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · have h_orth_jk : ⟪vec k, vec j⟫_ℝ = 0 := by
            rw [real_inner_comm]
            exact hk_orth j hlt
          simp only [seqOp, stepOp, sub_apply, smul_apply,
            ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
          rw [hk_zero j hlt, h_orth_jk, zero_smul, smul_zero, sub_zero]
        · simp only [seqOp, stepOp, sub_apply, smul_apply,
            ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
          rw [hk_eig, real_inner_self_eq_norm_sq, hvk_norm, one_pow, one_smul, sub_self]
      have h_succ_eqT : ∀ x, (∀ j < k + 1, ⟪vec j, x⟫_ℝ = 0) → seqOp e T (k + 1) x = T x :=
        fun x hx => by
          have hx_k : ∀ j < k, ⟪vec j, x⟫_ℝ = 0 := fun j hj => hx j (Nat.lt_succ_of_lt hj)
          have hxk : ⟪vec k, x⟫_ℝ = 0 := hx k (Nat.lt_succ_self k)
          simp only [seqOp, stepOp, sub_apply, smul_apply,
            ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
          rw [hk_eqT x hx_k, hxk, zero_smul, smul_zero, sub_zero]
      have h_succ_ne : seqOp e T (k + 1) ≠ 0 := by
        let V : Submodule ℝ H := Submodule.span ℝ (Set.range (fun j : Fin (k + 1) => vec j))
        have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
        have hV_ne_top : V ≠ ⊤ := by
          intro htop
          apply not_finiteDimensional_of_hilbertBasis_nat e
          have htop_fin : FiniteDimensional ℝ (⊤ : Submodule ℝ H) := htop ▸ this
          exact (Submodule.topEquiv : (⊤ : Submodule ℝ H) ≃ₗ[ℝ] H).finiteDimensional
        have hV_orth_bot : Vᗮ ≠ ⊥ := by
          intro hbot
          have hbot_orth : (⊥ : Submodule ℝ H)ᗮ = ⊤ :=
            eq_top_iff.mpr fun z _ => (Submodule.mem_orthogonal' _ z).mpr fun w hw => by
              rw [Submodule.mem_bot] at hw
              simp [hw]
          have hcl : V.topologicalClosure = ⊤ := by
            rw [← Submodule.orthogonal_orthogonal_eq_closure, hbot, hbot_orth]
          rw [V.closed_of_finiteDimensional.submodule_topologicalClosure_eq] at hcl
          exact hV_ne_top hcl
        obtain ⟨x, hxV, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_orth_bot
        have hx_orth : ∀ j < k + 1, ⟪vec j, x⟫_ℝ = 0 := fun j hj => by
          have hjV : vec j ∈ V := Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal' V x).mp hxV (vec j) hjV
        have h_pos : 0 < ⟪x, seqOp e T (k + 1) x⟫_ℝ := by
          rw [h_succ_eqT x hx_orth]
          exact hTpos x hx0
        intro h0
        simp [h0] at h_pos
      have hk1_props := seqOp_pointwise_props e hTc hTs hTp (k + 1)
      have hv_succ := topVec_spec e hk1_props.1 hk1_props.2.1 hk1_props.2.2 h_succ_ne
      have h_succ_orth : ∀ j < k + 1, ⟪vec j, vec (k + 1)⟫_ℝ = 0 := fun j hj => by
        have h1 : ⟪vec j, seqOp e T (k + 1) (vec (k + 1))⟫_ℝ = 0 := by
          rw [← hk1_props.2.1.apply_clm, h_succ_zero j hj, inner_zero_left]
        rw [hv_succ.2, inner_smul_right] at h1
        exact (mul_eq_zero.mp h1).resolve_left (norm_ne_zero_iff.mpr h_succ_ne)
      exact ⟨h_succ_ne, hv_succ.1, h_succ_zero, h_succ_orth, h_succ_eqT⟩
  have h_ortho : Orthonormal ℝ vec := by
    rw [orthonormal_iff_ite]
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij.ne, ↓reduceIte]
      exact (h_inv j).2.2.2.1 i hij
    · simp only [↓reduceIte, real_inner_self_eq_norm_sq, (h_inv i).2.1, one_pow]
    · simp only [hji.ne', ↓reduceIte]
      rw [real_inner_comm]
      exact (h_inv i).2.2.2.1 j hji
  have h_eig : ∀ k, T (vec k) = ev k • vec k := fun k => by
    have hk_props := seqOp_pointwise_props e hTc hTs hTp k
    have hk_eig := (topVec_spec e hk_props.1 hk_props.2.1 hk_props.2.2 (h_inv k).1).2
    have hk_eqT := (h_inv k).2.2.2.2 (vec k) (fun j hj => (h_inv k).2.2.2.1 j hj)
    rw [← hk_eqT, hk_eig]
  have h_anti : Antitone ev := antitone_nat_of_succ_le fun k => by
    have hk_props := seqOp_pointwise_props e hTc hTs hTp k
    exact (stepOp_props e hk_props.1 hk_props.2.1 hk_props.2.2).2.2.2
  have h_tend0 : Tendsto ev atTop (𝓝 0) := by
    by_contra h_not
    have h_pos_ev : ∀ k, 0 ≤ ev k := fun k => norm_nonneg _
    have h_bdd : ∃ δ > 0, ∀ k, δ ≤ ev k := by
      have h_inf : 0 < ⨅ k, ev k := by
        by_contra hle
        push Not at hle
        have h0 : ⨅ k, ev k = 0 := le_antisymm hle (le_ciInf h_pos_ev)
        have ht : Tendsto ev atTop (𝓝 (⨅ k, ev k)) :=
          tendsto_atTop_ciInf h_anti ⟨0, fun _ ⟨k, hk⟩ => hk ▸ h_pos_ev k⟩
        rw [h0] at ht
        exact h_not ht
      exact ⟨⨅ k, ev k, h_inf, fun k => ciInf_le ⟨0, fun _ ⟨m, hm⟩ => hm ▸ h_pos_ev m⟩ k⟩
    obtain ⟨δ, hδ0, hδ⟩ := h_bdd
    obtain ⟨K, hKc, hKsub⟩ := hTc.image_closedBall_subset_compact 1
    have h_in_K : ∀ k, T (vec k) ∈ K := fun k =>
      hKsub ⟨vec k, by simp [(h_inv k).2.1], rfl⟩
    obtain ⟨y, -, φ, hφ, hφ_lim⟩ := hKc.tendsto_subseq h_in_K
    have h_cauchy : CauchySeq (fun n => T (vec (φ n))) := hφ_lim.cauchySeq
    rw [Metric.cauchySeq_iff] at h_cauchy
    obtain ⟨N, hN⟩ := h_cauchy δ hδ0
    have h_ne : φ N ≠ φ (N + 1) := hφ.injective.ne (Nat.lt_succ_self N).ne
    have h_dist := hN N le_rfl (N + 1) (Nat.le_succ N)
    rw [dist_eq_norm, h_eig (φ N), h_eig (φ (N + 1))] at h_dist
    have h_sq : ‖ev (φ N) • vec (φ N) - ev (φ (N + 1)) • vec (φ (N + 1))‖ ^ 2 =
        ev (φ N) ^ 2 + ev (φ (N + 1)) ^ 2 := by
      have ho := orthonormal_iff_ite.mp h_ortho (φ N) (φ (N + 1))
      simp only [h_ne, ↓reduceIte] at ho
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        (h_inv (φ N)).2.1, (h_inv (φ (N + 1))).2.1, mul_one, mul_one,
        inner_smul_left, inner_smul_right, ho, mul_zero, mul_zero, mul_zero, sub_zero,
        sq_abs, sq_abs]
    have h_ge : 2 * δ ^ 2 ≤ ‖ev (φ N) • vec (φ N) - ev (φ (N + 1)) • vec (φ (N + 1))‖ ^ 2 := by
      rw [h_sq]
      nlinarith [hδ (φ N), hδ (φ (N + 1))]
    have h_lt : ‖ev (φ N) • vec (φ N) - ev (φ (N + 1)) • vec (φ (N + 1))‖ ^ 2 < δ ^ 2 := by
      nlinarith [norm_nonneg (ev (φ N) • vec (φ N) - ev (φ (N + 1)) • vec (φ (N + 1))), h_dist]
    nlinarith [sq_nonneg δ]
  have h_orth_bot : (Submodule.span ℝ (Set.range vec))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    by_contra hx0
    have hx_orth : ∀ k : ℕ, ⟪vec k, x⟫_ℝ = 0 := fun k => by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ x).mp hx (vec k) (Submodule.subset_span ⟨k, rfl⟩)
    have h_le : ∀ k : ℕ, ⟪x, T x⟫_ℝ ≤ ev k * ‖x‖ ^ 2 := fun k => by
      have h_eq : seqOp e T k x = T x := (h_inv k).2.2.2.2 x fun j _ => hx_orth j
      rw [← h_eq]
      calc ⟪x, seqOp e T k x⟫_ℝ ≤ ‖x‖ * ‖seqOp e T k x‖ := real_inner_le_norm _ _
        _ ≤ ‖x‖ * (ev k * ‖x‖) := mul_le_mul_of_nonneg_left ((seqOp e T k).le_opNorm x) (norm_nonneg _)
        _ = ev k * ‖x‖ ^ 2 := by ring
    have h_lim_le : ⟪x, T x⟫_ℝ ≤ 0 := by
      have h_tend_rhs : Tendsto (fun k => ev k * ‖x‖ ^ 2) atTop (𝓝 (0 * ‖x‖ ^ 2)) :=
        h_tend0.mul_const _
      rw [zero_mul] at h_tend_rhs
      exact ge_of_tendsto h_tend_rhs (Eventually.of_forall h_le)
    exact (hTpos x hx0).not_ge h_lim_le
  have h_bot_orth : (⊥ : Submodule ℝ H)ᗮ = ⊤ :=
    eq_top_iff.mpr fun z _ => (Submodule.mem_orthogonal' _ z).mpr fun w hw => by
      rw [Submodule.mem_bot] at hw
      simp [hw]
  exact ⟨h_ortho,
    by rw [← Submodule.orthogonal_orthogonal_eq_closure, h_orth_bot, h_bot_orth],
    h_eig⟩

end OMA.P_mo_88868

theorem OMA.solution : type_of% @OMA.S_mo_88868.main := by
  intro Ω ι H mΩ _ _ 𝓕 _ _ _ _ e q hq Q hQ_eq hQ_pos hQ_symm hQ_nuc
  let α := ι × Ω
  letI : MeasurableSpace α := 𝓕.predictable
  letI : MeasurableSpace H := borel H
  haveI : BorelSpace H := ⟨rfl⟩
  let Q' : α → (H →L[ℝ] H) := Function.uncurry Q
  have hQ'_meas : ∀ i j, Measurable (fun a : α => ⟪e i, Q' a (e j)⟫_ℝ) := fun i j => by
    have h := (hq i j).measurable
    convert h using 1
    ext ⟨t, ω⟩
    exact hQ_eq t ω i j
  have hQ'_symm : ∀ a : α, (Q' a : H →ₗ[ℝ] H).IsSymmetric := fun ⟨t, ω⟩ => hQ_symm t ω
  have hQ'_c : ∀ a : α, IsCompactOperator (Q' a) := fun ⟨t, ω⟩ =>
    OMA.P_mo_88868.isCompactOperator_of_isNuclearOperator (hQ_nuc t ω)
  have hQ'_p : ∀ a : α, ∀ x : H, 0 ≤ ⟪x, Q' a x⟫_ℝ := fun ⟨t, ω⟩ x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hQ_pos t ω x hx).le
  have hQ'_const : ∀ x : H, Measurable (fun a : α => Q' a x) :=
    OMA.P_mo_88868.measurable_apply_const_of_matrix e Q' hQ'_meas hQ'_symm
  let ev : ℕ → ι → Ω → ℝ := fun k t ω => ‖OMA.P_mo_88868.seqOp e (Q t ω) k‖
  let vec : ℕ → ι → Ω → H := fun k t ω => OMA.P_mo_88868.topVec e (OMA.P_mo_88868.seqOp e (Q t ω) k)
  refine ⟨ev, vec, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have hk_const := OMA.P_mo_88868.seqOp_measurable e Q' hQ'_const hQ'_c hQ'_symm hQ'_p k
    have hk_symm : ∀ a : α, (OMA.P_mo_88868.seqOp e (Q' a) k : H →ₗ[ℝ] H).IsSymmetric := fun a =>
      (OMA.P_mo_88868.seqOp_pointwise_props e (hQ'_c a) (hQ'_symm a) (hQ'_p a) k).2.1
    exact (OMA.P_mo_88868.measurable_opNorm_of_symm _ hk_const hk_symm).stronglyMeasurable
  · intro k
    have hk_const := OMA.P_mo_88868.seqOp_measurable e Q' hQ'_const hQ'_c hQ'_symm hQ'_p k
    have hk_c : ∀ a : α, IsCompactOperator (OMA.P_mo_88868.seqOp e (Q' a) k) := fun a =>
      (OMA.P_mo_88868.seqOp_pointwise_props e (hQ'_c a) (hQ'_symm a) (hQ'_p a) k).1
    have hk_s : ∀ a : α, (OMA.P_mo_88868.seqOp e (Q' a) k : H →ₗ[ℝ] H).IsSymmetric := fun a =>
      (OMA.P_mo_88868.seqOp_pointwise_props e (hQ'_c a) (hQ'_symm a) (hQ'_p a) k).2.1
    have hk_p : ∀ a : α, ∀ x, 0 ≤ ⟪x, OMA.P_mo_88868.seqOp e (Q' a) k x⟫_ℝ := fun a =>
      (OMA.P_mo_88868.seqOp_pointwise_props e (hQ'_c a) (hQ'_symm a) (hQ'_p a) k).2.2
    exact (OMA.P_mo_88868.measurable_topVec e _ hk_const hk_c hk_s hk_p).stronglyMeasurable
  · intro t ω
    exact (OMA.P_mo_88868.seqOp_eigen_onb e (hQ'_c ⟨t, ω⟩) (hQ'_symm ⟨t, ω⟩) (hQ_pos t ω)).1
  · intro t ω
    exact (OMA.P_mo_88868.seqOp_eigen_onb e (hQ'_c ⟨t, ω⟩) (hQ'_symm ⟨t, ω⟩) (hQ_pos t ω)).2.1
  · intro t ω k
    exact (OMA.P_mo_88868.seqOp_eigen_onb e (hQ'_c ⟨t, ω⟩) (hQ'_symm ⟨t, ω⟩) (hQ_pos t ω)).2.2 k
