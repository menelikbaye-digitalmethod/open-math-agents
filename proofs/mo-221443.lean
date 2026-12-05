import OMAStatements.S_mo_221443

open MeasureTheory Set Filter Topology
open scoped ENNReal
open OMA.S_mo_221443

noncomputable section

private lemma integrableOn_log_sq (a : ℝ) :
    IntegrableOn (fun u => (Real.log u) ^ 2) (Ioc 0 a) volume := by
  have h01 : IntegrableOn (fun u => (Real.log u) ^ 2) (Ioc 0 1) volume := by
    have hdom : IntervalIntegrable (fun u : ℝ => (16 : ℝ) * u ^ (-1 / 2 : ℝ)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)).const_mul 16
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hdom
    refine hdom.mono' (by fun_prop) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_
    rcases hu with ⟨hu0, hu1⟩
    have hlog_nonpos : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
    have h1 : Real.log (u ^ (-1 / 4 : ℝ)) ≤ u ^ (-1 / 4 : ℝ) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 _)).trans (by linarith)
    rw [Real.log_rpow hu0] at h1
    have h2 : |Real.log u| ≤ 4 * u ^ (-1 / 4 : ℝ) := by
      rw [abs_of_nonpos hlog_nonpos]
      linarith
    have hsq : (Real.log u) ^ 2 ≤ (4 * u ^ (-1 / 4 : ℝ)) ^ 2 := by
      nlinarith [abs_nonneg (Real.log u), sq_abs (Real.log u)]
    have hrpow : (u ^ (-1 / 4 : ℝ)) ^ 2 = u ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
      norm_num
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc (Real.log u) ^ 2 ≤ (4 * u ^ (-1 / 4 : ℝ)) ^ 2 := hsq
      _ = 16 * (u ^ (-1 / 4 : ℝ)) ^ 2 := by ring
      _ = 16 * u ^ (-1 / 2 : ℝ) := by rw [hrpow]
  rcases le_or_gt a 1 with ha1 | ha1
  · exact h01.mono_set (Ioc_subset_Ioc_right ha1)
  · have h1a : IntegrableOn (fun u => (Real.log u) ^ 2) (Ioc 1 a) volume := by
      have hcont : ContinuousOn (fun u => (Real.log u) ^ 2) (Icc 1 a) := fun u hu =>
        ((Real.continuousAt_log (by linarith [hu.1])).pow 2).continuousWithinAt
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← Ioc_union_Ioc_eq_Ioc zero_le_one ha1.le]
    exact h01.union h1a

private lemma integrableOn_log_sq_shift {x t : ℝ} (ht : t ∈ Icc 0 x) :
    IntegrableOn (fun s => (Real.log |t - s|) ^ 2) (Icc 0 x) volume ∧
    ∫ s in Icc 0 x, (Real.log |t - s|) ^ 2 ≤ 2 * ∫ u in Ioc 0 x, (Real.log u) ^ 2 := by
  have hint_x := integrableOn_log_sq x
  have h1 : IntegrableOn (fun s => (Real.log |t - s|) ^ 2) (Ioc 0 t) volume := by
    have hi : IntervalIntegrable (fun u => (Real.log u) ^ 2) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (hint_x.mono_set (Ioc_subset_Ioc_right ht.2))
    have hc := (hi.comp_sub_left t).symm
    simp only [sub_zero, sub_self] at hc
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at hc
    refine hc.congr_fun (fun s hs => ?_) measurableSet_Ioc
    simp only [abs_of_nonneg (sub_nonneg.mpr hs.2)]
  have h2 : IntegrableOn (fun s => (Real.log |t - s|) ^ 2) (Ioc t x) volume := by
    have hi : IntervalIntegrable (fun u => (Real.log u) ^ 2) volume 0 (x - t) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_nonneg.mpr ht.2)).mpr
        (hint_x.mono_set (Ioc_subset_Ioc_right (by linarith [ht.1])))
    have hc := hi.comp_sub_right t
    rw [zero_add, sub_add_cancel] at hc
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2] at hc
    refine hc.congr_fun (fun s hs => ?_) measurableSet_Ioc
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hs.1)]
  have h0x : IntegrableOn (fun s => (Real.log |t - s|) ^ 2) (Icc 0 x) volume := by
    refine (h1.union h2).congr_set_ae ?_
    rw [Ioc_union_Ioc_eq_Ioc ht.1 ht.2]
    exact Ioc_ae_eq_Icc.symm
  refine ⟨h0x, ?_⟩
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm]
  nth_rw 1 [← Ioc_union_Ioc_eq_Ioc ht.1 ht.2]
  rw [setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl t)) measurableSet_Ioc h1 h2]
  have hi1 : ∫ s in Ioc 0 t, (Real.log |t - s|) ^ 2 = ∫ u in Ioc 0 t, (Real.log u) ^ 2 := by
    rw [← intervalIntegral.integral_of_le ht.1, ← intervalIntegral.integral_of_le ht.1]
    have hc : ∫ s in (0 : ℝ)..t, (Real.log |t - s|) ^ 2 = ∫ s in (0 : ℝ)..t, (Real.log (t - s)) ^ 2 := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
      rw [Set.uIoc_of_le ht.1] at hs
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
    rw [hc, intervalIntegral.integral_comp_sub_left (fun u => (Real.log u) ^ 2) t, sub_self, sub_zero]
  have hi2 : ∫ s in Ioc t x, (Real.log |t - s|) ^ 2 = ∫ u in Ioc 0 (x - t), (Real.log u) ^ 2 := by
    rw [← intervalIntegral.integral_of_le ht.2, ← intervalIntegral.integral_of_le (sub_nonneg.mpr ht.2)]
    have hc : ∫ s in t..x, (Real.log |t - s|) ^ 2 = ∫ s in t..x, (Real.log (s - t)) ^ 2 := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
      rw [Set.uIoc_of_le ht.2] at hs
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hs.1)]
    rw [hc, intervalIntegral.integral_comp_sub_right (fun u => (Real.log u) ^ 2) t, sub_self]
  rw [hi1, hi2]
  have hm1 : ∫ u in Ioc 0 t, (Real.log u) ^ 2 ≤ ∫ u in Ioc 0 x, (Real.log u) ^ 2 :=
    setIntegral_mono_set hint_x (ae_of_all _ fun u => sq_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc_right ht.2))
  have hm2 : ∫ u in Ioc 0 (x - t), (Real.log u) ^ 2 ≤ ∫ u in Ioc 0 x, (Real.log u) ^ 2 :=
    setIntegral_mono_set hint_x (ae_of_all _ fun u => sq_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc_right (by linarith [ht.1])))
  linarith

private lemma memLp_log_abs_sub (x : ℝ) :
    MemLp (fun p : ℝ × ℝ => Real.log |p.1 - p.2|) 2
      ((volume.restrict (Icc (0 : ℝ) x)).prod (volume.restrict (Icc (0 : ℝ) x))) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => Real.log |p.1 - p.2|)
      ((volume.restrict (Icc (0 : ℝ) x)).prod (volume.restrict (Icc (0 : ℝ) x))) :=
    Measurable.aestronglyMeasurable (by fun_prop)
  rw [memLp_two_iff_integrable_sq hm]
  refine (integrable_prod_iff (hm.pow 2)).mpr ⟨?_, ?_⟩
  · refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
    exact (integrableOn_log_sq_shift ht).1
  · have hbound : Integrable (fun _ : ℝ => 2 * ∫ u in Ioc 0 x, (Real.log u) ^ 2)
        (volume.restrict (Icc 0 x)) := integrable_const _
    refine hbound.mono' ((hm.pow 2).norm.integral_prod_right') ?_
    refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun s => norm_nonneg _)]
    calc ∫ s in Icc 0 x, ‖Real.log |t - s| ^ 2‖
        = ∫ s in Icc 0 x, (Real.log |t - s|) ^ 2 :=
          integral_congr_ae (ae_of_all _ fun s => Real.norm_of_nonneg (sq_nonneg _))
      _ ≤ 2 * ∫ u in Ioc 0 x, (Real.log u) ^ 2 := (integrableOn_log_sq_shift ht).2

private lemma lp_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (f : Lp ℝ 2 ν) : ‖f‖ ^ 2 = ∫ t, (f t) ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp [sq]

private def hsFn (μ : Measure ℝ) (κ : Lp ℝ 2 (μ.prod μ)) (f : Lp ℝ 2 μ) (t : ℝ) : ℝ :=
  ∫ s, κ (t, s) * f s ∂μ

private lemma hsFn_memLp (μ : Measure ℝ) [IsFiniteMeasure μ] (κ : Lp ℝ 2 (μ.prod μ))
    (f : Lp ℝ 2 μ) :
    MemLp (hsFn μ κ f) 2 μ ∧ ∫ t, (hsFn μ κ f t) ^ 2 ∂μ ≤ ‖κ‖ ^ 2 * ‖f‖ ^ 2 := by
  have hκ_sm : StronglyMeasurable (κ : ℝ × ℝ → ℝ) := Lp.stronglyMeasurable κ
  have hf_sm : StronglyMeasurable (f : ℝ → ℝ) := Lp.stronglyMeasurable f
  have hs_sm : StronglyMeasurable (hsFn μ κ f) :=
    (hκ_sm.mul (hf_sm.comp_measurable measurable_snd)).integral_prod_right
  have hκ_sq : Integrable (fun p => (κ p) ^ 2) (μ.prod μ) :=
    (memLp_two_iff_integrable_sq hκ_sm.aestronglyMeasurable).mp (Lp.memLp κ)
  obtain ⟨hκ_ae, hκ_int⟩ := (integrable_prod_iff hκ_sq.1).mp hκ_sq
  have hpt : ∀ᵐ t ∂μ, (hsFn μ κ f t) ^ 2 ≤ (∫ s, (κ (t, s)) ^ 2 ∂μ) * ‖f‖ ^ 2 := by
    refine hκ_ae.mono fun t ht => ?_
    have hκt_sm : StronglyMeasurable (fun s => κ (t, s)) :=
      hκ_sm.comp_measurable measurable_prodMk_left
    have hκt_mem : MemLp (fun s => κ (t, s)) 2 μ :=
      (memLp_two_iff_integrable_sq hκt_sm.aestronglyMeasurable).mpr ht
    have hcs : |hsFn μ κ f t| ≤ ‖hκt_mem.toLp (fun s => κ (t, s))‖ * ‖f‖ := by
      have h_eq : hsFn μ κ f t = inner ℝ (hκt_mem.toLp (fun s => κ (t, s))) f := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hκt_mem.coeFn_toLp] with s hs
        rw [hs, real_inner_eq_re_inner, RCLike.inner_apply']
        simp [mul_comm]
      rw [h_eq]
      exact abs_real_inner_le_norm _ _
    have hnorm_sq : ‖hκt_mem.toLp (fun s => κ (t, s))‖ ^ 2 = ∫ s, (κ (t, s)) ^ 2 ∂μ := by
      rw [lp_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hκt_mem.coeFn_toLp] with s hs
      rw [hs]
    calc (hsFn μ κ f t) ^ 2 = |hsFn μ κ f t| ^ 2 := (sq_abs _).symm
      _ ≤ (‖hκt_mem.toLp (fun s => κ (t, s))‖ * ‖f‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hcs 2
      _ = ‖hκt_mem.toLp (fun s => κ (t, s))‖ ^ 2 * ‖f‖ ^ 2 := by ring
      _ = (∫ s, (κ (t, s)) ^ 2 ∂μ) * ‖f‖ ^ 2 := by rw [hnorm_sq]
  have hdom : Integrable (fun t => (∫ s, (κ (t, s)) ^ 2 ∂μ) * ‖f‖ ^ 2) μ := by
    refine (hκ_int.congr (ae_of_all _ fun t => ?_)).mul_const (‖f‖ ^ 2)
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    exact Real.norm_of_nonneg (sq_nonneg _)
  have hint_sq : Integrable (fun t => (hsFn μ κ f t) ^ 2) μ := by
    refine hdom.mono' (hs_sm.pow 2).aestronglyMeasurable ?_
    refine hpt.mono fun t ht => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact ht
  refine ⟨(memLp_two_iff_integrable_sq hs_sm.aestronglyMeasurable).mpr hint_sq, ?_⟩
  calc ∫ t, (hsFn μ κ f t) ^ 2 ∂μ
      ≤ ∫ t, (∫ s, (κ (t, s)) ^ 2 ∂μ) * ‖f‖ ^ 2 ∂μ := integral_mono_ae hint_sq hdom hpt
    _ = (∫ t, ∫ s, (κ (t, s)) ^ 2 ∂μ ∂μ) * ‖f‖ ^ 2 := integral_mul_const _ _
    _ = (∫ p, (κ p) ^ 2 ∂(μ.prod μ)) * ‖f‖ ^ 2 := by rw [← integral_prod _ hκ_sq]
    _ = ‖κ‖ ^ 2 * ‖f‖ ^ 2 := by rw [← lp_norm_sq_eq_integral]

private def hsCLM (μ : Measure ℝ) [IsFiniteMeasure μ] (κ : Lp ℝ 2 (μ.prod μ)) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (hsFn_memLp μ κ f).1.toLp (hsFn μ κ f)
      map_add' := fun f g => by
        ext1
        have hκ_sm : StronglyMeasurable (κ : ℝ × ℝ → ℝ) := Lp.stronglyMeasurable κ
        have hκ_sq : Integrable (fun p => (κ p) ^ 2) (μ.prod μ) :=
          (memLp_two_iff_integrable_sq hκ_sm.aestronglyMeasurable).mp (Lp.memLp κ)
        obtain ⟨hκ_ae, _⟩ := (integrable_prod_iff hκ_sq.1).mp hκ_sq
        filter_upwards [(hsFn_memLp μ κ (f + g)).1.coeFn_toLp,
          (hsFn_memLp μ κ f).1.coeFn_toLp,
          (hsFn_memLp μ κ g).1.coeFn_toLp,
          Lp.coeFn_add ((hsFn_memLp μ κ f).1.toLp _) ((hsFn_memLp μ κ g).1.toLp _),
          hκ_ae] with t hfg hf hg hadd ht
        rw [hfg, hadd, Pi.add_apply, hf, hg]
        have hκt : MemLp (fun s => κ (t, s)) 2 μ :=
          (memLp_two_iff_integrable_sq
            (hκ_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable).mpr ht
        have hi1 : Integrable (fun s => κ (t, s) * f s) μ := hκt.integrable_mul (Lp.memLp f)
        have hi2 : Integrable (fun s => κ (t, s) * g s) μ := hκt.integrable_mul (Lp.memLp g)
        have hae : (fun s => κ (t, s) * (f + g) s) =ᵐ[μ] (fun s => κ (t, s) * f s + κ (t, s) * g s) := by
          filter_upwards [Lp.coeFn_add f g] with s hs
          rw [hs, Pi.add_apply, mul_add]
        simp only [hsFn]
        rw [integral_congr_ae hae, integral_add hi1 hi2]
      map_smul' := fun c f => by
        ext1
        filter_upwards [(hsFn_memLp μ κ (c • f)).1.coeFn_toLp,
          (hsFn_memLp μ κ f).1.coeFn_toLp,
          Lp.coeFn_smul c ((hsFn_memLp μ κ f).1.toLp _)] with t hcf hf hsm
        rw [hcf, RingHom.id_apply, hsm, Pi.smul_apply, smul_eq_mul, hf]
        have hae : (fun s => κ (t, s) * (c • f) s) =ᵐ[μ] (fun s => c * (κ (t, s) * f s)) := by
          filter_upwards [Lp.coeFn_smul c f] with s hs
          rw [hs, Pi.smul_apply, smul_eq_mul]; ring
        simp only [hsFn]
        rw [integral_congr_ae hae, integral_const_mul] }
    ‖κ‖ fun f => by
      have hle := (hsFn_memLp μ κ f).2
      have hnorm : ‖(hsFn_memLp μ κ f).1.toLp (hsFn μ κ f)‖ ^ 2 = ∫ t, (hsFn μ κ f t) ^ 2 ∂μ := by
        rw [lp_norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [(hsFn_memLp μ κ f).1.coeFn_toLp] with t ht
        rw [ht]
      change ‖(hsFn_memLp μ κ f).1.toLp (hsFn μ κ f)‖ ≤ ‖κ‖ * ‖f‖
      rw [← hnorm] at hle
      have hmul : ‖(hsFn_memLp μ κ f).1.toLp (hsFn μ κ f)‖ ^ 2 ≤ (‖κ‖ * ‖f‖) ^ 2 := by
        calc _ ≤ ‖κ‖ ^ 2 * ‖f‖ ^ 2 := hle
          _ = (‖κ‖ * ‖f‖) ^ 2 := by ring
      nlinarith [norm_nonneg ((hsFn_memLp μ κ f).1.toLp (hsFn μ κ f)),
        mul_nonneg (norm_nonneg κ) (norm_nonneg f)]

private def hsOp (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Lp ℝ 2 (μ.prod μ) →L[ℝ] (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :=
  LinearMap.mkContinuous
    { toFun := hsCLM μ
      map_add' := fun κ₁ κ₂ => by
        ext1 f
        ext1
        have hκ₁_sq : Integrable (fun p => (κ₁ p) ^ 2) (μ.prod μ) :=
          (memLp_two_iff_integrable_sq (Lp.stronglyMeasurable κ₁).aestronglyMeasurable).mp (Lp.memLp κ₁)
        have hκ₂_sq : Integrable (fun p => (κ₂ p) ^ 2) (μ.prod μ) :=
          (memLp_two_iff_integrable_sq (Lp.stronglyMeasurable κ₂).aestronglyMeasurable).mp (Lp.memLp κ₂)
        obtain ⟨hκ₁_ae, _⟩ := (integrable_prod_iff hκ₁_sq.1).mp hκ₁_sq
        obtain ⟨hκ₂_ae, _⟩ := (integrable_prod_iff hκ₂_sq.1).mp hκ₂_sq
        have hae_prod := Measure.ae_ae_of_ae_prod (Lp.coeFn_add κ₁ κ₂)
        filter_upwards [(hsFn_memLp μ (κ₁ + κ₂) f).1.coeFn_toLp,
          (hsFn_memLp μ κ₁ f).1.coeFn_toLp,
          (hsFn_memLp μ κ₂ f).1.coeFn_toLp,
          Lp.coeFn_add (hsCLM μ κ₁ f) (hsCLM μ κ₂ f),
          hκ₁_ae, hκ₂_ae, hae_prod] with t h12 h1 h2 hadd ht1 ht2 hprod
        change (hsFn_memLp μ (κ₁ + κ₂) f).1.toLp _ t = (hsCLM μ κ₁ f + hsCLM μ κ₂ f) t
        rw [h12, hadd, Pi.add_apply]
        have h1' : hsCLM μ κ₁ f t = hsFn μ κ₁ f t := h1
        have h2' : hsCLM μ κ₂ f t = hsFn μ κ₂ f t := h2
        rw [h1', h2']
        have hκ1t : MemLp (fun s => κ₁ (t, s)) 2 μ :=
          (memLp_two_iff_integrable_sq
            ((Lp.stronglyMeasurable κ₁).comp_measurable measurable_prodMk_left).aestronglyMeasurable).mpr ht1
        have hκ2t : MemLp (fun s => κ₂ (t, s)) 2 μ :=
          (memLp_two_iff_integrable_sq
            ((Lp.stronglyMeasurable κ₂).comp_measurable measurable_prodMk_left).aestronglyMeasurable).mpr ht2
        have hi1 : Integrable (fun s => κ₁ (t, s) * f s) μ := hκ1t.integrable_mul (Lp.memLp f)
        have hi2 : Integrable (fun s => κ₂ (t, s) * f s) μ := hκ2t.integrable_mul (Lp.memLp f)
        have hae : (fun s => (κ₁ + κ₂) (t, s) * f s) =ᵐ[μ] (fun s => κ₁ (t, s) * f s + κ₂ (t, s) * f s) := by
          filter_upwards [hprod] with s hs
          rw [hs, Pi.add_apply, add_mul]
        simp only [hsFn]
        rw [integral_congr_ae hae, integral_add hi1 hi2]
      map_smul' := fun c κ => by
        ext1 f
        ext1
        have hae_prod := Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c κ)
        filter_upwards [(hsFn_memLp μ (c • κ) f).1.coeFn_toLp,
          (hsFn_memLp μ κ f).1.coeFn_toLp,
          Lp.coeFn_smul c (hsCLM μ κ f),
          hae_prod] with t hcκ hκ hsm hprod
        change (hsFn_memLp μ (c • κ) f).1.toLp _ t = (c • hsCLM μ κ f) t
        rw [hcκ, hsm, Pi.smul_apply, smul_eq_mul]
        have hκ' : hsCLM μ κ f t = hsFn μ κ f t := hκ
        rw [hκ']
        have hae : (fun s => (c • κ) (t, s) * f s) =ᵐ[μ] (fun s => c * (κ (t, s) * f s)) := by
          filter_upwards [hprod] with s hs
          rw [hs, Pi.smul_apply, smul_eq_mul]; ring
        simp only [hsFn]
        rw [integral_congr_ae hae, integral_const_mul] }
    1 fun κ => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg κ) fun f => ?_
      exact (ContinuousLinearMap.le_opNorm (hsCLM μ κ) f).trans
        (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (norm_nonneg κ) _) (norm_nonneg f))

private lemma tensor_memLp (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : Lp ℝ 2 μ) :
    MemLp (fun p : ℝ × ℝ => a p.1 * b p.2) 2 (μ.prod μ) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => a p.1 * b p.2) (μ.prod μ) :=
    ((Lp.stronglyMeasurable a).comp_measurable measurable_fst).mul
      ((Lp.stronglyMeasurable b).comp_measurable measurable_snd) |>.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  have ha : Integrable (fun t => (a t) ^ 2) μ :=
    (memLp_two_iff_integrable_sq (Lp.stronglyMeasurable a).aestronglyMeasurable).mp (Lp.memLp a)
  have hb : Integrable (fun s => (b s) ^ 2) μ :=
    (memLp_two_iff_integrable_sq (Lp.stronglyMeasurable b).aestronglyMeasurable).mp (Lp.memLp b)
  refine (integrable_prod_iff (hm.pow 2)).mpr
    ⟨ae_of_all _ fun t => (hb.const_mul ((a t) ^ 2)).congr (ae_of_all _ fun s => by dsimp; ring), ?_⟩
  have heq : (fun t => ∫ s, ‖((fun p : ℝ × ℝ => a p.1 * b p.2) ^ 2) (t, s)‖ ∂μ) =
      fun t => (a t) ^ 2 * ∫ s, (b s) ^ 2 ∂μ := by
    ext t
    calc ∫ s, ‖((fun p : ℝ × ℝ => a p.1 * b p.2) ^ 2) (t, s)‖ ∂μ
        = ∫ s, (a t) ^ 2 * (b s) ^ 2 ∂μ :=
          integral_congr_ae (ae_of_all _ fun s => by dsimp; rw [abs_of_nonneg (sq_nonneg _)]; ring)
      _ = (a t) ^ 2 * ∫ s, (b s) ^ 2 ∂μ := integral_const_mul _ _
  rw [heq]
  exact ha.mul_const _

private def tensorLp (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : Lp ℝ 2 μ) : Lp ℝ 2 (μ.prod μ) :=
  (tensor_memLp μ a b).toLp (fun p => a p.1 * b p.2)

private lemma isCompactOperator_hsOp_tensorLp (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : Lp ℝ 2 μ) :
    IsCompactOperator (hsOp μ (tensorLp μ a b)) := by
  have heq : hsOp μ (tensorLp μ a b) = (ContinuousLinearMap.toSpanSingleton ℝ a).comp (innerSL ℝ b) := by
    ext1 f
    ext1
    have hae_prod := Measure.ae_ae_of_ae_prod (tensor_memLp μ a b).coeFn_toLp
    filter_upwards [(hsFn_memLp μ (tensorLp μ a b) f).1.coeFn_toLp,
      Lp.coeFn_smul (inner ℝ b f) a, hae_prod] with t ht hsm hprod
    change (hsFn_memLp μ (tensorLp μ a b) f).1.toLp _ t = (inner ℝ b f • a) t
    rw [ht, hsm, Pi.smul_apply, smul_eq_mul]
    have hae : (fun s => (tensorLp μ a b) (t, s) * f s) =ᵐ[μ] (fun s => a t * (b s * f s)) := by
      filter_upwards [hprod] with s hs
      change (tensorLp μ a b) (t, s) = a t * b s at hs
      rw [hs]; ring
    simp only [hsFn]
    rw [integral_congr_ae hae, integral_const_mul, L2.inner_def]
    simp [mul_comm]
  rw [heq, ContinuousLinearMap.coe_comp]
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ b)).clm_comp _

private def evalTensorList {x : ℝ} (l : List (C(Icc (0 : ℝ) x, ℝ) × C(Icc (0 : ℝ) x, ℝ))) :
    C(Icc (0 : ℝ) x × Icc (0 : ℝ) x, ℝ) :=
  (l.map fun ab => (ab.1.comp ContinuousMap.fst) * (ab.2.comp ContinuousMap.snd)).sum

private lemma evalTensorList_apply {x : ℝ} (l : List (C(Icc (0 : ℝ) x, ℝ) × C(Icc (0 : ℝ) x, ℝ)))
    (p : Icc (0 : ℝ) x × Icc (0 : ℝ) x) :
    evalTensorList l p = (l.map fun ab => ab.1 p.1 * ab.2 p.2).sum := by
  induction l with
  | nil => simp [evalTensorList]
  | cons ab t ih => simp [evalTensorList] at ih ⊢; exact ih

private def tensorSubalgebra (x : ℝ) : Subalgebra ℝ C(Icc (0 : ℝ) x × Icc (0 : ℝ) x, ℝ) where
  carrier := {F | ∃ l : List (C(Icc (0 : ℝ) x, ℝ) × C(Icc (0 : ℝ) x, ℝ)), F = evalTensorList l}
  mul_mem' := by
    rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
    refine ⟨l₁.flatMap fun ab₁ => l₂.map fun ab₂ => (ab₁.1 * ab₂.1, ab₁.2 * ab₂.2), ?_⟩
    ext p
    simp only [ContinuousMap.mul_apply, evalTensorList_apply]
    induction l₁ with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        add_mul, ih]
      congr 1
      clear ih
      induction l₂ with
      | nil => simp
      | cons b t2 ih2 =>
        simp only [List.map_cons, List.sum_cons, mul_add, ih2, ContinuousMap.mul_apply]
        ring
  one_mem' := ⟨[(1, 1)], by ext p; simp [evalTensorList_apply]⟩
  add_mem' := by
    rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
    exact ⟨l₁ ++ l₂, by ext p; simp [evalTensorList_apply]⟩
  zero_mem' := ⟨[], by ext p; simp [evalTensorList_apply]⟩
  algebraMap_mem' r := ⟨[(r • 1, 1)], by ext p; simp [evalTensorList_apply]⟩

private lemma tensorSubalgebra_separatesPoints (x : ℝ) : (tensorSubalgebra x).SeparatesPoints := by
  intro p q hpq
  by_cases h1 : p.1 ≠ q.1
  · refine ⟨⇑(evalTensorList [(⟨fun t => (t : ℝ), continuous_subtype_val⟩, 1)]),
      ⟨_, ⟨_, rfl⟩, rfl⟩, by simp [evalTensorList_apply, Subtype.coe_inj, h1]⟩
  · have h2 : p.2 ≠ q.2 := fun h => hpq (Prod.ext (not_not.mp h1) h)
    refine ⟨⇑(evalTensorList [(1, ⟨fun s => (s : ℝ), continuous_subtype_val⟩)]),
      ⟨_, ⟨_, rfl⟩, rfl⟩, by simp [evalTensorList_apply, Subtype.coe_inj, h2]⟩

private lemma liftC1_memLp {x : ℝ} (hx : 0 ≤ x) (g : C(Icc (0 : ℝ) x, ℝ)) :
    MemLp (fun t : ℝ => g (Set.projIcc 0 x hx t)) 2 (volume.restrict (Icc (0 : ℝ) x)) :=
  MemLp.of_bound
    (g.continuous.comp continuous_projIcc).aestronglyMeasurable
    ‖g‖ (ae_of_all _ fun _ => g.norm_coe_le_norm _)

private def liftC1 {x : ℝ} (hx : 0 ≤ x) (g : C(Icc (0 : ℝ) x, ℝ)) :
    Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) x)) :=
  (liftC1_memLp hx g).toLp _

private lemma liftC2_memLp {x : ℝ} (hx : 0 ≤ x) (F : C(Icc (0 : ℝ) x × Icc (0 : ℝ) x, ℝ)) :
    MemLp (fun p : ℝ × ℝ => F (Set.projIcc 0 x hx p.1, Set.projIcc 0 x hx p.2)) 2
      ((volume.restrict (Icc (0 : ℝ) x)).prod (volume.restrict (Icc (0 : ℝ) x))) :=
  MemLp.of_bound
    (F.continuous.comp (continuous_projIcc.prodMap continuous_projIcc)).aestronglyMeasurable
    ‖F‖ (ae_of_all _ fun _ => F.norm_coe_le_norm _)

private def liftC2 {x : ℝ} (hx : 0 ≤ x) (F : C(Icc (0 : ℝ) x × Icc (0 : ℝ) x, ℝ)) :
    Lp ℝ 2 ((volume.restrict (Icc (0 : ℝ) x)).prod (volume.restrict (Icc (0 : ℝ) x))) :=
  (liftC2_memLp hx F).toLp _

private lemma liftC2_continuous {x : ℝ} (hx : 0 < x) :
    Continuous (liftC2 hx.le) := by
  let μx := volume.restrict (Icc (0 : ℝ) x)
  let L : C(Icc (0 : ℝ) x × Icc (0 : ℝ) x, ℝ) →ₗ[ℝ] Lp ℝ 2 (μx.prod μx) :=
    { toFun := liftC2 hx.le
      map_add' := fun F G => by
        ext1
        filter_upwards [(liftC2_memLp hx.le (F + G)).coeFn_toLp,
          (liftC2_memLp hx.le F).coeFn_toLp, (liftC2_memLp hx.le G).coeFn_toLp,
          Lp.coeFn_add (liftC2 hx.le F) (liftC2 hx.le G)] with p hFG hF hG hadd
        change liftC2 hx.le (F + G) p = (liftC2 hx.le F + liftC2 hx.le G) p
        rw [hadd, Pi.add_apply]
        have hFG' : liftC2 hx.le (F + G) p = _ := hFG
        have hF' : liftC2 hx.le F p = _ := hF
        have hG' : liftC2 hx.le G p = _ := hG
        rw [hFG', hF', hG']
        rfl
      map_smul' := fun c F => by
        ext1
        filter_upwards [(liftC2_memLp hx.le (c • F)).coeFn_toLp,
          (liftC2_memLp hx.le F).coeFn_toLp,
          Lp.coeFn_smul c (liftC2 hx.le F)] with p hcF hF hsm
        change liftC2 hx.le (c • F) p = (c • liftC2 hx.le F) p
        rw [hsm, Pi.smul_apply, smul_eq_mul]
        have hcF' : liftC2 hx.le (c • F) p = _ := hcF
        have hF' : liftC2 hx.le F p = _ := hF
        rw [hcF', hF']
        rfl }
  refine (LinearMap.mkContinuous L x fun F => ?_).continuous
  change ‖liftC2 hx.le F‖ ≤ x * ‖F‖
  have hsq : ‖liftC2 hx.le F‖ ^ 2 ≤ (x * ‖F‖) ^ 2 := by
    rw [lp_norm_sq_eq_integral]
    have hint : ∫ p, (liftC2 hx.le F p) ^ 2 ∂(μx.prod μx) ≤ ∫ _ : ℝ × ℝ, ‖F‖ ^ 2 ∂(μx.prod μx) := by
      refine integral_mono_ae ?_ (integrable_const _) ?_
      · exact (memLp_two_iff_integrable_sq (Lp.stronglyMeasurable _).aestronglyMeasurable).mp (Lp.memLp _)
      · filter_upwards [(liftC2_memLp hx.le F).coeFn_toLp] with p hp
        have hp' : liftC2 hx.le F p = F (Set.projIcc 0 x hx.le p.1, Set.projIcc 0 x hx.le p.2) := hp
        rw [hp']
        have hle := F.norm_coe_le_norm (Set.projIcc 0 x hx.le p.1, Set.projIcc 0 x hx.le p.2)
        rw [Real.norm_eq_abs] at hle
        rw [← sq_abs (F (Set.projIcc 0 x hx.le p.1, Set.projIcc 0 x hx.le p.2))]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    refine hint.trans_eq ?_
    rw [integral_const, smul_eq_mul, Measure.real_def, ← univ_prod_univ, Measure.prod_prod]
    dsimp [μx]
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc, sub_zero,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hx.le]
    ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hx.le (norm_nonneg _))).mp hsq

private lemma isCompactOperator_hsOp_log {x : ℝ} (hx : 0 < x) :
    let μx := volume.restrict (Icc (0 : ℝ) x)
    IsCompactOperator (hsOp μx ((memLp_log_abs_sub x).toLp (fun p => Real.log |p.1 - p.2|))) := by
  intro μx
  let hκ_mem := memLp_log_abs_sub x
  let κ_log : Lp ℝ 2 (μx.prod μx) := hκ_mem.toLp (fun p => Real.log |p.1 - p.2|)
  have hclosed : IsClosed {κ : Lp ℝ 2 (μx.prod μx) | IsCompactOperator (hsOp μx κ)} :=
    isClosed_setOfPred_isCompactOperator.preimage (hsOp μx).continuous
  have hC : ∀ F : C(Icc (0 : ℝ) x × Icc (0 : ℝ) x, ℝ), IsCompactOperator (hsOp μx (liftC2 hx.le F)) := by
    have hsub : (tensorSubalgebra x : Set C(Icc (0 : ℝ) x × Icc (0 : ℝ) x, ℝ)) ⊆
        (liftC2 hx.le ⁻¹' {κ | IsCompactOperator (hsOp μx κ)}) := by
      rintro _ ⟨l, rfl⟩
      change IsCompactOperator (hsOp μx (liftC2 hx.le (evalTensorList l)))
      have heq : liftC2 hx.le (evalTensorList l) =
          (l.map fun ab => tensorLp μx (liftC1 hx.le ab.1) (liftC1 hx.le ab.2)).sum := by
        induction l with
        | nil =>
          ext1
          filter_upwards [(liftC2_memLp hx.le (evalTensorList [])).coeFn_toLp,
            Lp.coeFn_zero ℝ 2 (μx.prod μx)] with p hp hz
          have hp' : liftC2 hx.le (evalTensorList []) p = _ := hp
          change liftC2 hx.le (evalTensorList []) p = (0 : Lp ℝ 2 (μx.prod μx)) p
          rw [hz, Pi.zero_apply, hp']
          simp [evalTensorList_apply]
        | cons ab t ih =>
          simp only [List.map_cons, List.sum_cons, ← ih]
          ext1
          have hfst := (Measure.quasiMeasurePreserving_fst (μ := μx) (ν := μx)).ae
            (liftC1_memLp hx.le ab.1).coeFn_toLp
          have hsnd := (Measure.quasiMeasurePreserving_snd (μ := μx) (ν := μx)).ae
            (liftC1_memLp hx.le ab.2).coeFn_toLp
          filter_upwards [(liftC2_memLp hx.le (evalTensorList (ab :: t))).coeFn_toLp,
            (liftC2_memLp hx.le (evalTensorList t)).coeFn_toLp,
            (tensor_memLp μx (liftC1 hx.le ab.1) (liftC1 hx.le ab.2)).coeFn_toLp,
            Lp.coeFn_add (tensorLp μx (liftC1 hx.le ab.1) (liftC1 hx.le ab.2))
              (liftC2 hx.le (evalTensorList t)),
            hfst, hsnd] with p h1 h2 ht hadd hpa hpb
          rw [hadd, Pi.add_apply]
          have ht' : tensorLp μx (liftC1 hx.le ab.1) (liftC1 hx.le ab.2) p =
              liftC1 hx.le ab.1 p.1 * liftC1 hx.le ab.2 p.2 := ht
          have h1' : liftC2 hx.le (evalTensorList (ab :: t)) p = _ := h1
          have h2' : liftC2 hx.le (evalTensorList t) p = _ := h2
          have hpa' : liftC1 hx.le ab.1 p.1 = _ := hpa
          have hpb' : liftC1 hx.le ab.2 p.2 = _ := hpb
          rw [ht', h1', h2', hpa', hpb']
          simp [evalTensorList_apply]
      rw [heq]
      have hsum_compact : ∀ xs : List (Lp ℝ 2 (μx.prod μx)),
          (∀ y ∈ xs, IsCompactOperator (hsOp μx y)) → IsCompactOperator (hsOp μx xs.sum) := by
        intro xs hxs
        induction xs with
        | nil =>
          simp only [List.sum_nil, map_zero]
          exact isCompactOperator_zero
        | cons y ys ihys =>
          simp only [List.sum_cons, map_add]
          exact (hxs y (by simp)).add (ihys fun z hz => hxs z (by simp [hz]))
      refine hsum_compact _ ?_
      rintro y hy
      obtain ⟨ab, _, rfl⟩ := List.mem_map.mp hy
      exact isCompactOperator_hsOp_tensorLp μx (liftC1 hx.le ab.1) (liftC1 hx.le ab.2)
    have hdense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
      (tensorSubalgebra x) (tensorSubalgebra_separatesPoints x)
    intro F
    have hmem : F ∈ (tensorSubalgebra x).topologicalClosure := by rw [hdense]; trivial
    exact (hclosed.preimage (liftC2_continuous hx)).closure_subset_iff.mpr hsub hmem
  let Fn : ℕ → C(Icc (0 : ℝ) x × Icc (0 : ℝ) x, ℝ) := fun n =>
    { toFun := fun p => Real.log (max (Real.exp (-(n : ℝ))) |p.1.1 - p.2.1|)
      continuous_toFun := by
        refine Continuous.log ?_ (fun p => (lt_max_of_lt_left (Real.exp_pos _)).ne')
        exact continuous_const.max (((continuous_subtype_val.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd)).abs) }
  have htend : Tendsto (fun n => liftC2 hx.le (Fn n)) atTop (𝓝 κ_log) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tend : Tendsto (fun n => ‖liftC2 hx.le (Fn n) - κ_log‖ ^ 2) atTop (𝓝 0) := by
      have hp_ae : ∀ᵐ p : ℝ × ℝ ∂(μx.prod μx), p.1 ∈ Icc (0 : ℝ) x ∧ p.2 ∈ Icc (0 : ℝ) x :=
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
          (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
      have hint_eq : ∀ n, ‖liftC2 hx.le (Fn n) - κ_log‖ ^ 2 =
          ∫ p : ℝ × ℝ, (Real.log (max (Real.exp (-(n : ℝ))) |p.1 - p.2|) - Real.log |p.1 - p.2|) ^ 2
            ∂(μx.prod μx) := by
        intro n
        rw [lp_norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (liftC2 hx.le (Fn n)) κ_log, (liftC2_memLp hx.le (Fn n)).coeFn_toLp,
          hκ_mem.coeFn_toLp, hp_ae] with p hsub hfn hlog hp
        rw [hsub, Pi.sub_apply]
        have hfn' : liftC2 hx.le (Fn n) p = _ := hfn
        have hlog' : κ_log p = Real.log |p.1 - p.2| := hlog
        have hp1 : Set.projIcc 0 x hx.le p.1 = ⟨p.1, hp.1⟩ := Set.projIcc_val hx.le ⟨p.1, hp.1⟩
        have hp2 : Set.projIcc 0 x hx.le p.2 = ⟨p.2, hp.2⟩ := Set.projIcc_val hx.le ⟨p.2, hp.2⟩
        rw [hfn', hlog', hp1, hp2]
        rfl
      simp_rw [hint_eq]
      have hm_n : ∀ n : ℕ, AEStronglyMeasurable
          (fun p : ℝ × ℝ => (Real.log (max (Real.exp (-(n : ℝ))) |p.1 - p.2|) - Real.log |p.1 - p.2|) ^ 2)
          (μx.prod μx) := fun n => Measurable.aestronglyMeasurable (by fun_prop)
      have hdom_int : Integrable (fun p : ℝ × ℝ => 4 * (Real.log |p.1 - p.2|) ^ 2) (μx.prod μx) :=
        ((memLp_two_iff_integrable_sq (Lp.stronglyMeasurable κ_log).aestronglyMeasurable).mp
          (Lp.memLp κ_log)).congr
          (hκ_mem.coeFn_toLp.mono fun p hp => by
            have hp' : κ_log p = Real.log |p.1 - p.2| := hp
            dsimp
            rw [hp']) |>.const_mul 4
      have hdiag : ∀ᵐ p : ℝ × ℝ ∂(μx.prod μx), p.1 ≠ p.2 := by
        have hzero : (μx.prod μx) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
          rw [Measure.measure_prod_null (isClosed_eq continuous_fst continuous_snd).measurableSet]
          refine ae_of_all _ fun t => ?_
          have hset : Prod.mk t ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {t} := by ext s; simp [eq_comm]
          change μx (Prod.mk t ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
          rw [hset, ← le_zero_iff]
          exact (Measure.restrict_apply_le _ _).trans (by simp)
        exact ae_iff.mpr (by simpa [ne_eq, not_not] using hzero)
      have hbound : ∀ n : ℕ, ∀ᵐ p : ℝ × ℝ ∂(μx.prod μx),
          ‖(Real.log (max (Real.exp (-(n : ℝ))) |p.1 - p.2|) - Real.log |p.1 - p.2|) ^ 2‖ ≤
            4 * (Real.log |p.1 - p.2|) ^ 2 := by
        intro n
        refine hdiag.mono fun p hp => ?_
        have hpos : 0 < |p.1 - p.2| := abs_pos.mpr (sub_ne_zero.mpr hp)
        have hexp_le : Real.exp (-(n : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))
        have hlog_le : |Real.log (max (Real.exp (-(n : ℝ))) |p.1 - p.2|)| ≤ |Real.log (|p.1 - p.2|)| := by
          rcases le_total |p.1 - p.2| 1 with h1 | h1
          · have hle1 : max (Real.exp (-(n : ℝ))) |p.1 - p.2| ≤ 1 := max_le hexp_le h1
            have hpos_m : 0 < max (Real.exp (-(n : ℝ))) |p.1 - p.2| := lt_max_of_lt_left (Real.exp_pos _)
            rw [abs_of_nonpos (Real.log_nonpos hpos_m.le hle1),
              abs_of_nonpos (Real.log_nonpos hpos.le h1)]
            exact neg_le_neg (Real.log_le_log hpos (le_max_right _ _))
          · rw [max_eq_right (hexp_le.trans h1)]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hdiff_le : |Real.log (max (Real.exp (-(n : ℝ))) |p.1 - p.2|) - Real.log (|p.1 - p.2|)| ≤
            2 * |Real.log (|p.1 - p.2|)| :=
          (abs_sub _ _).trans (by linarith)
        calc (Real.log (max (Real.exp (-(n : ℝ))) |p.1 - p.2|) - Real.log |p.1 - p.2|) ^ 2
            = |Real.log (max (Real.exp (-(n : ℝ))) |p.1 - p.2|) - Real.log (|p.1 - p.2|)| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * |Real.log (|p.1 - p.2|)|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
          _ = 4 * (Real.log |p.1 - p.2|) ^ 2 := by rw [mul_pow, sq_abs]; ring
      have hlim_ae : ∀ᵐ p : ℝ × ℝ ∂(μx.prod μx),
          Tendsto (fun n : ℕ => (Real.log (max (Real.exp (-(n : ℝ))) |p.1 - p.2|) - Real.log |p.1 - p.2|) ^ 2)
            atTop (𝓝 0) := by
        refine hdiag.mono fun p hp => ?_
        have hpos : 0 < |p.1 - p.2| := abs_pos.mpr (sub_ne_zero.mpr hp)
        have hexp_lim : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        have hev : ∀ᶠ n : ℕ in atTop,
            (Real.log (max (Real.exp (-(n : ℝ))) |p.1 - p.2|) - Real.log |p.1 - p.2|) ^ 2 = 0 := by
          filter_upwards [hexp_lim (Iio_mem_nhds hpos)] with n hn
          rw [max_eq_right hn.le, sub_self, zero_pow two_ne_zero]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
      simpa using tendsto_integral_of_dominated_convergence
        (fun p => 4 * (Real.log |p.1 - p.2|) ^ 2) hm_n hdom_int hbound hlim_ae
    have hsqrt : Tendsto (fun n => √(‖liftC2 hx.le (Fn n) - κ_log‖ ^ 2)) atTop (𝓝 √0) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact hclosed.mem_of_tendsto htend (Eventually.of_forall fun n => hC (Fn n))

private lemma hsOp_log_symm {x : ℝ} (f g : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) x))) :
    let μx := volume.restrict (Icc (0 : ℝ) x)
    let κ_log := (memLp_log_abs_sub x).toLp (fun p => Real.log |p.1 - p.2|)
    inner ℝ (hsOp μx κ_log f) g = inner ℝ f (hsOp μx κ_log g) := by
  intro μx κ_log
  have hint : Integrable (fun p : ℝ × ℝ => (g p.1 * f p.2) * κ_log p) (μx.prod μx) :=
    (tensor_memLp μx g f).integrable_mul (Lp.memLp κ_log)
  have h1 : inner ℝ (hsOp μx κ_log f) g =
      ∫ p : ℝ × ℝ, (g p.1 * f p.2) * κ_log p ∂(μx.prod μx) := by
    rw [L2.inner_def]
    have hae : (fun t => inner ℝ (hsOp μx κ_log f t) (g t)) =ᵐ[μx]
        fun t => ∫ s, (g t * f s) * κ_log (t, s) ∂μx := by
      filter_upwards [(hsFn_memLp μx κ_log f).1.coeFn_toLp] with t ht
      have h_eq : hsOp μx κ_log f t = hsFn μx κ_log f t := ht
      rw [h_eq, real_inner_eq_re_inner, RCLike.inner_apply']
      simp only [hsFn, RCLike.conj_to_real]
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      ring
    rw [integral_congr_ae hae, integral_prod _ hint]
  have h2 : inner ℝ f (hsOp μx κ_log g) =
      ∫ p : ℝ × ℝ, (g p.1 * f p.2) * κ_log p ∂(μx.prod μx) := by
    rw [real_inner_comm, L2.inner_def]
    have hae : (fun s => inner ℝ (hsOp μx κ_log g s) (f s)) =ᵐ[μx]
        fun s => ∫ t, (g t * f s) * κ_log (t, s) ∂μx := by
      have hκ_symm : (fun p : ℝ × ℝ => κ_log p) =ᵐ[μx.prod μx] fun p => κ_log (p.2, p.1) := by
        have hk1 := (memLp_log_abs_sub x).coeFn_toLp
        have hk2 := (Measure.measurePreserving_swap (μ := μx) (ν := μx)).quasiMeasurePreserving.ae hk1
        filter_upwards [hk1, hk2] with p hp1 hp2
        dsimp only [Function.comp_def, Prod.swap] at hp2
        rw [hp1, hp2, abs_sub_comm]
      have hae2 := Measure.ae_ae_of_ae_prod hκ_symm
      filter_upwards [(hsFn_memLp μx κ_log g).1.coeFn_toLp, hae2] with s hs hs_symm
      have h_eq : hsOp μx κ_log g s = hsFn μx κ_log g s := hs
      rw [h_eq, real_inner_eq_re_inner, RCLike.inner_apply']
      simp only [hsFn, RCLike.conj_to_real]
      rw [← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [hs_symm] with t ht
      rw [← ht]
      ring
    rw [integral_congr_ae hae, ← integral_prod_symm _ hint]
  rw [h1, h2]

private lemma hsOp_log_inner_self {x : ℝ} (hx : 0 ≤ x)
    (f : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) x))) :
    let μx := volume.restrict (Icc (0 : ℝ) x)
    let κ_log := (memLp_log_abs_sub x).toLp (fun p => Real.log |p.1 - p.2|)
    inner ℝ (hsOp μx κ_log f) f = K x f := by
  intro μx κ_log
  rw [L2.inner_def, K]
  have hae_prod := Measure.ae_ae_of_ae_prod (memLp_log_abs_sub x).coeFn_toLp
  have hae : (fun t => inner ℝ (hsOp μx κ_log f t) (f t)) =ᵐ[μx]
      fun t => ∫ s in (0 : ℝ)..x, f t * f s * Real.log |t - s| := by
    filter_upwards [(hsFn_memLp μx κ_log f).1.coeFn_toLp, hae_prod] with t ht hprod
    have h_eq : hsOp μx κ_log f t = hsFn μx κ_log f t := ht
    rw [h_eq, real_inner_eq_re_inner, RCLike.inner_apply']
    simp only [hsFn, RCLike.conj_to_real]
    rw [← integral_mul_const]
    rw [intervalIntegral.integral_of_le hx, setIntegral_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hprod] with s hs
    have hs' : κ_log (t, s) = Real.log |t - s| := hs
    rw [hs']
    ring
  rw [integral_congr_ae hae, setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hx]


private lemma symm_opNorm_eq_sSup {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (hS : ∀ u v, inner ℝ (T u) v = inner ℝ u (T v))
    (hne : ∃ f : H, ‖f‖ = 1) :
    ‖T‖ = sSup {y : ℝ | ∃ f : H, ‖f‖ = 1 ∧ y = |inner ℝ (T f) f|} := by
  set S := {y : ℝ | ∃ f : H, ‖f‖ = 1 ∧ y = |inner ℝ (T f) f|}
  set M := sSup S
  have hS_ne : S.Nonempty := let ⟨f, hf⟩ := hne; ⟨_, f, hf, rfl⟩
  have hS_bdd : BddAbove S := ⟨‖T‖, by
    rintro y ⟨f, hf, rfl⟩
    calc |inner ℝ (T f) f| ≤ ‖T f‖ * ‖f‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖T‖ * ‖f‖) * ‖f‖ := mul_le_mul_of_nonneg_right (T.le_opNorm f) (norm_nonneg f)
      _ = ‖T‖ := by rw [hf]; ring⟩
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨y, ⟨f, hf, rfl⟩⟩ := hS_ne
    exact le_trans (abs_nonneg _) (le_csSup hS_bdd ⟨f, hf, rfl⟩)
  have hle : M ≤ ‖T‖ := csSup_le hS_ne fun y ⟨f, hf, hy⟩ => by
    rw [hy]
    calc |inner ℝ (T f) f| ≤ ‖T f‖ * ‖f‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖T‖ * ‖f‖) * ‖f‖ := mul_le_mul_of_nonneg_right (T.le_opNorm f) (norm_nonneg f)
      _ = ‖T‖ := by rw [hf]; ring
  have hquad : ∀ z : H, |inner ℝ (T z) z| ≤ M * ‖z‖ ^ 2 := fun z => by
    by_cases hz : z = 0
    · simp [hz]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      set u := (‖z‖⁻¹) • z
      have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hz_pos.ne']
      have hmem : |inner ℝ (T u) u| ≤ M := le_csSup hS_bdd ⟨u, hu, rfl⟩
      have hid : inner ℝ (T z) z = ‖z‖ ^ 2 * inner ℝ (T u) u := by
        simp only [u, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        field_simp [hz_pos.ne']
      rw [hid, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right hmem (sq_nonneg _)
  have hge : ‖T‖ ≤ M := ContinuousLinearMap.opNorm_le_bound T hM_nonneg fun u => by
    by_cases hTu : T u = 0
    · simp [hTu]; positivity
    · by_cases hu : u = 0
      · simp [hu]
      · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
        have hTu_pos : 0 < ‖T u‖ := norm_pos_iff.mpr hTu
        set v := (‖u‖ / ‖T u‖) • T u
        have hv : ‖v‖ = ‖u‖ := by
          simp [v, norm_smul, div_mul_cancel₀ _ hTu_pos.ne']
        have hpol : 4 * inner ℝ (T u) v =
            inner ℝ (T (u + v)) (u + v) - inner ℝ (T (u - v)) (u - v) := by
          simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
          have h1 : inner ℝ (T v) u = inner ℝ (T u) v := by
            rw [hS v u, real_inner_comm]
          linarith
        have hpol_abs : 4 * (‖u‖ * ‖T u‖) ≤ M * (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2) := by
          have hiv : inner ℝ (T u) v = ‖u‖ * ‖T u‖ := by
            simp only [v, inner_smul_right, real_inner_self_eq_norm_sq]
            field_simp [hTu_pos.ne']
          calc 4 * (‖u‖ * ‖T u‖) = 4 * inner ℝ (T u) v := by rw [hiv]
            _ ≤ |4 * inner ℝ (T u) v| := le_abs_self _
            _ = |inner ℝ (T (u + v)) (u + v) - inner ℝ (T (u - v)) (u - v)| := by rw [hpol]
            _ ≤ |inner ℝ (T (u + v)) (u + v)| + |inner ℝ (T (u - v)) (u - v)| := abs_sub _ _
            _ ≤ M * ‖u + v‖ ^ 2 + M * ‖u - v‖ ^ 2 := add_le_add (hquad _) (hquad _)
            _ = M * (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2) := by ring
        have hpara : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) :=
          parallelogram_law_with_norm ℝ u v
        rw [hpara, hv] at hpol_abs
        nlinarith
  exact le_antisymm hge hle

private lemma symm_eigen_of_inner_eq_opNorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) {g : H} (hg : ‖g‖ = 1) {μ : ℝ} (hμ_abs : |μ| = ‖T‖)
    (hinner : inner ℝ (T g) g = μ) : T g = μ • g := by
  have hsq : ‖T g - μ • g‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hg]
    have hcomm : inner ℝ g (T g) = μ := by rw [real_inner_comm, hinner]
    rw [hcomm, hinner]
    have hTg : ‖T g‖ ≤ ‖T‖ := by simpa [hg] using T.le_opNorm g
    have hTsq : ‖T g‖ ^ 2 ≤ μ ^ 2 := by
      calc ‖T g‖ ^ 2 ≤ ‖T‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hTg 2
        _ = |μ| ^ 2 := by rw [hμ_abs]
        _ = μ ^ 2 := sq_abs _
    nlinarith
  have hzero : ‖T g - μ • g‖ = 0 := by nlinarith [sq_nonneg ‖T g - μ • g‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private lemma symm_compact_attains_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : H →L[ℝ] H) (hK : IsCompactOperator T)
    (hS : ∀ u v, inner ℝ (T u) v = inner ℝ u (T v))
    (hM_pos : 0 < sSup {y : ℝ | ∃ f : H, ‖f‖ = 1 ∧ y = |inner ℝ (T f) f|}) :
    ∃ f : H, ‖f‖ = 1 ∧ |inner ℝ (T f) f| =
      sSup {y : ℝ | ∃ f : H, ‖f‖ = 1 ∧ y = |inner ℝ (T f) f|} := by
  set S := {y : ℝ | ∃ f : H, ‖f‖ = 1 ∧ y = |inner ℝ (T f) f|}
  set M := sSup S
  have hS_ne : S.Nonempty := by
    by_contra h
    dsimp [M] at hM_pos
    rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty] at hM_pos
    exact lt_irrefl 0 hM_pos
  have hne : ∃ f : H, ‖f‖ = 1 := let ⟨_, f, hf, _⟩ := hS_ne; ⟨f, hf⟩
  have hnormT : ‖T‖ = M := symm_opNorm_eq_sSup T hS hne
  have hS_bdd : BddAbove S := ⟨‖T‖, by
    rintro y ⟨f, hf, rfl⟩
    calc |inner ℝ (T f) f| ≤ ‖T f‖ * ‖f‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖T‖ * ‖f‖) * ‖f‖ := mul_le_mul_of_nonneg_right (T.le_opNorm f) (norm_nonneg f)
      _ = ‖T‖ := by rw [hf]; ring⟩
  have hex : ∀ n : ℕ, ∃ f : H, ‖f‖ = 1 ∧ M - 1 / ((n : ℝ) + 1) < |inner ℝ (T f) f| := by
    intro n
    have hlt : M - 1 / ((n : ℝ) + 1) < M := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨y, ⟨f, hf, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hS_ne hlt
    exact ⟨f, hf, hy⟩
  choose seq hseq_norm hseq_val using hex
  set sign : ℕ → ℝ := fun n => if 0 ≤ inner ℝ (T (seq n)) (seq n) then 1 else -1
  have hcomp_img : IsCompact (closure (T '' Metric.closedBall 0 1)) :=
    hK.isCompact_closure_image_closedBall 1
  have hcomp_prod : IsCompact (closure (T '' Metric.closedBall 0 1) ×ˢ ({1, -1} : Set ℝ)) :=
    hcomp_img.prod (Set.Finite.isCompact (by simp))
  have hmem : ∀ n, (T (seq n), sign n) ∈ closure (T '' Metric.closedBall 0 1) ×ˢ ({1, -1} : Set ℝ) := by
    intro n
    refine ⟨subset_closure ⟨seq n, by simp [hseq_norm n], rfl⟩, ?_⟩
    dsimp [sign]; split_ifs <;> simp
  obtain ⟨⟨y, σ⟩, ⟨_, hσ_mem⟩, φ, hφ_mono, hφ_lim⟩ :=
    hcomp_prod.isSeqCompact hmem
  have hT_lim : Tendsto (fun n => T (seq (φ n))) atTop (𝓝 y) :=
    (continuous_fst.tendsto _).comp hφ_lim
  have hsign_lim : Tendsto (fun n => sign (φ n)) atTop (𝓝 σ) :=
    (continuous_snd.tendsto _).comp hφ_lim
  have hσ_sq : σ ^ 2 = 1 := by
    rcases hσ_mem with rfl | rfl <;> norm_num
  have hsign_ev : ∀ᶠ n in atTop, sign (φ n) = σ := by
    have hball : Metric.ball σ 1 ∈ 𝓝 σ := Metric.ball_mem_nhds σ zero_lt_one
    filter_upwards [hsign_lim hball] with n hn
    change sign (φ n) ∈ Metric.ball σ 1 at hn
    rw [Metric.mem_ball, Real.dist_eq] at hn
    dsimp [sign] at hn ⊢
    rcases hσ_mem with rfl | rfl <;> split_ifs at hn ⊢ <;> linarith [abs_lt.mp hn]
  have habs_lim : Tendsto (fun n => |inner ℝ (T (seq (φ n))) (seq (φ n))|) atTop (𝓝 M) := by
    have hlim_sub : Tendsto (fun n => M - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 M) := by
      simpa using (tendsto_const_nhds (x := M)).sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ => (1 : ℝ) / (↑n + 1)) atTop (𝓝 0)).comp hφ_mono.tendsto_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_sub tendsto_const_nhds ?_ ?_
    · filter_upwards with n
      exact (hseq_val (φ n)).le
    · filter_upwards with n
      exact le_csSup hS_bdd ⟨seq (φ n), hseq_norm (φ n), rfl⟩
  set μ := σ * M
  have hμ_ne : μ ≠ 0 := by
    have hσ_ne : σ ≠ 0 := fun h => by simp [h] at hσ_sq
    exact mul_ne_zero hσ_ne hM_pos.ne'
  have hinner_lim : Tendsto (fun n => inner ℝ (T (seq (φ n))) (seq (φ n))) atTop (𝓝 μ) := by
    have hrel : ∀ᶠ n in atTop, inner ℝ (T (seq (φ n))) (seq (φ n)) =
        σ * |inner ℝ (T (seq (φ n))) (seq (φ n))| := by
      filter_upwards [hsign_ev] with n hn
      dsimp [sign] at hn
      rcases hσ_mem with rfl | rfl
      · split_ifs at hn with h
        · rw [abs_of_nonneg h, one_mul]
        · norm_num at hn
      · split_ifs at hn with h
        · norm_num at hn
        · rw [abs_of_neg (not_le.mp h)]; ring
    exact (tendsto_const_nhds.mul habs_lim).congr' (hrel.mono fun _ h => h.symm)
  have hdiff_lim : Tendsto (fun n => ‖T (seq (φ n)) - μ • seq (φ n)‖ ^ 2) atTop (𝓝 0) := by
    have hbound : ∀ n, ‖T (seq (φ n)) - μ • seq (φ n)‖ ^ 2 ≤
        M ^ 2 - 2 * μ * inner ℝ (T (seq (φ n))) (seq (φ n)) + M ^ 2 := by
      intro n
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hseq_norm]
      rw [real_inner_comm (seq (φ n)) _]
      have hTn : ‖T (seq (φ n))‖ ≤ M := by
        calc ‖T (seq (φ n))‖ ≤ ‖T‖ * ‖seq (φ n)‖ := T.le_opNorm _
          _ = M := by rw [hnormT, hseq_norm]; ring
      have hTnsq : ‖T (seq (φ n))‖ ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hTn 2
      have hμsq : μ ^ 2 = M ^ 2 := by dsimp [μ]; rw [mul_pow, hσ_sq, one_mul]
      nlinarith
    have hlim_rhs : Tendsto (fun n => M ^ 2 - 2 * μ * inner ℝ (T (seq (φ n))) (seq (φ n)) + M ^ 2)
        atTop (𝓝 0) := by
      have heq : M ^ 2 - 2 * μ * μ + M ^ 2 = 0 := by
        have hμsq : μ ^ 2 = M ^ 2 := by dsimp [μ]; rw [mul_pow, hσ_sq, one_mul]
        nlinarith
      rw [← heq]
      exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinner_lim)).add tendsto_const_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun n => sq_nonneg _) hbound
  have hdiff_zero : Tendsto (fun n => T (seq (φ n)) - μ • seq (φ n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt : Tendsto (fun n => √(‖T (seq (φ n)) - μ • seq (φ n)‖ ^ 2)) atTop (𝓝 √0) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hdiff_lim
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hseq_lim : Tendsto (fun n => seq (φ n)) atTop (𝓝 (μ⁻¹ • y)) := by
    have h1 : Tendsto (fun n => μ • seq (φ n)) atTop (𝓝 y) := by
      have : (fun n => μ • seq (φ n)) = fun n => T (seq (φ n)) - (T (seq (φ n)) - μ • seq (φ n)) := by
        ext n; simp
      rw [this, ← sub_zero y]
      exact hT_lim.sub hdiff_zero
    have h2 : Tendsto (fun n => μ⁻¹ • (μ • seq (φ n))) atTop (𝓝 (μ⁻¹ • y)) :=
      (continuous_const_smul μ⁻¹).continuousAt.tendsto.comp h1
    simpa [smul_smul, inv_mul_cancel₀ hμ_ne] using h2
  refine ⟨μ⁻¹ • y, ?_, ?_⟩
  · refine tendsto_nhds_unique (continuous_norm.continuousAt.tendsto.comp hseq_lim) ?_
    simp [Function.comp_def, hseq_norm]
  · have h_ev : Tendsto (fun n => |inner ℝ (T (seq (φ n))) (seq (φ n))|) atTop
        (𝓝 |inner ℝ (T (μ⁻¹ • y)) (μ⁻¹ • y)|) :=
      ((T.continuous.continuousAt.tendsto.comp hseq_lim).inner hseq_lim).abs
    exact tendsto_nhds_unique h_ev habs_lim

private lemma integral_mul_log_from_zero {b : ℝ} (hb : 0 ≤ b) :
    ∫ s in (0 : ℝ)..b, s * Real.log s = b ^ 2 / 2 * Real.log b - b ^ 2 / 4 := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  have hint : IntervalIntegrable (fun s => s * Real.log s) volume 0 b :=
    ContinuousOn.intervalIntegrable_of_Icc hb Real.continuous_mul_log.continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (f := fun s => s ^ 2 / 2 * Real.log s - s ^ 2 / 4)
    (fa := 0) (fb := b ^ 2 / 2 * Real.log b - b ^ 2 / 4) hb_pos]
  · ring
  · intro s ⟨hs0, _⟩
    have h1 := ((hasDerivAt_pow 2 s).div_const 2).mul (Real.hasDerivAt_log hs0.ne')
    have h2 := (hasDerivAt_pow 2 s).div_const 4
    have hd := h1.sub h2
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hd
    have hfn : ((fun x : ℝ => x ^ 2 / 2) * Real.log - fun x : ℝ => x ^ 2 / 4) =
        fun s => s ^ 2 / 2 * Real.log s - s ^ 2 / 4 := rfl
    rw [hfn] at hd
    refine hd.congr_deriv ?_
    field_simp [hs0.ne']
    ring
  · exact hint
  · have hlim1 : Tendsto (fun s : ℝ => s ^ 2 / 2 * Real.log s) (𝓝[>] 0) (𝓝 0) := by
      have h0 := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 2)
      have h1 : (fun s : ℝ => s ^ 2 / 2 * Real.log s) =ᶠ[𝓝[>] 0]
          fun s : ℝ => (1 / 2 : ℝ) * (Real.log s * s ^ (2 : ℕ)) := by
        filter_upwards [self_mem_nhdsWithin] with s _
        ring
      have h0' : Tendsto (fun s : ℝ => Real.log s * s ^ (2 : ℕ)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.rpow_natCast] using h0
      simpa using (tendsto_const_nhds.mul h0').congr' h1.symm
    have hlim2 : Tendsto (fun s : ℝ => s ^ 2 / 4) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa using (ContinuousAt.tendsto (by fun_prop : ContinuousAt (fun s : ℝ => s ^ 2 / 4) 0)))
    simpa using hlim1.sub hlim2
  · exact tendsto_nhdsWithin_of_tendsto_nhds
      (ContinuousAt.tendsto (by fun_prop (disch := exact hb_pos.ne')))

private lemma int_log_sq_diag {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in (0 : ℝ)..a, ∫ s in (0 : ℝ)..a, Real.log |t - s| =
      a ^ 2 * Real.log a - 3 / 2 * a ^ 2 := by
  have hint_fn : ∀ t ∈ Icc (0 : ℝ) a,
      ∫ s in (0 : ℝ)..a, Real.log |t - s| =
        (t * Real.log t - t) + ((a - t) * Real.log (a - t) - (a - t)) := by
    intro t ht
    have hi1 : IntervalIntegrable (fun s => Real.log |t - s|) volume 0 t := by
      have h1 : IntervalIntegrable (fun u => Real.log u) volume 0 t := intervalIntegral.intervalIntegrable_log'
      have h2 := (h1.comp_sub_left t).symm
      simp only [sub_zero, sub_self] at h2
      refine h2.congr ?_
      intro s hs
      rw [Set.uIoc_of_le ht.1] at hs
      simp [abs_of_nonneg (sub_nonneg.mpr hs.2)]
    have hi2 : IntervalIntegrable (fun s => Real.log |t - s|) volume t a := by
      have h1 : IntervalIntegrable (fun u => Real.log u) volume 0 (a - t) := intervalIntegral.intervalIntegrable_log'
      have h2 := h1.comp_sub_right t
      rw [zero_add, sub_add_cancel] at h2
      refine h2.congr ?_
      intro s hs
      rw [Set.uIoc_of_le ht.2] at hs
      dsimp only
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hs.1)]
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have v1 : ∫ s in (0 : ℝ)..t, Real.log |t - s| = t * Real.log t - t := by
      have hc : ∫ s in (0 : ℝ)..t, Real.log |t - s| = ∫ s in (0 : ℝ)..t, Real.log (t - s) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
        rw [Set.uIoc_of_le ht.1] at hs
        rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
      rw [hc, intervalIntegral.integral_comp_sub_left Real.log t, sub_self, sub_zero,
        integral_log]
      simp
    have v2 : ∫ s in t..a, Real.log |t - s| = (a - t) * Real.log (a - t) - (a - t) := by
      have hc : ∫ s in t..a, Real.log |t - s| = ∫ s in t..a, Real.log (s - t) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
        rw [Set.uIoc_of_le ht.2] at hs
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hs.1)]
      rw [hc, intervalIntegral.integral_comp_sub_right Real.log t, sub_self, integral_log]
      simp
    rw [v1, v2]
  have hcongr : ∫ t in (0 : ℝ)..a, ∫ s in (0 : ℝ)..a, Real.log |t - s| =
      ∫ t in (0 : ℝ)..a, ((t * Real.log t - t) + ((a - t) * Real.log (a - t) - (a - t))) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
    rw [Set.uIoc_of_le ha] at ht
    exact hint_fn t ⟨ht.1.le, ht.2⟩
  rw [hcongr]
  have hi_t : IntervalIntegrable (fun t => t * Real.log t - t) volume 0 a :=
    ContinuousOn.intervalIntegrable_of_Icc ha (Real.continuous_mul_log.sub continuous_id).continuousOn
  have hi_at : IntervalIntegrable (fun t => (a - t) * Real.log (a - t) - (a - t)) volume 0 a := by
    have h := (hi_t.comp_sub_left a).symm
    simpa [sub_zero, sub_self] using h
  rw [intervalIntegral.integral_add hi_t hi_at]
  have hsymm : ∫ t in (0 : ℝ)..a, ((a - t) * Real.log (a - t) - (a - t)) =
      ∫ t in (0 : ℝ)..a, (t * Real.log t - t) := by
    rw [intervalIntegral.integral_comp_sub_left (fun u => u * Real.log u - u) a, sub_self, sub_zero]
  rw [hsymm, ← two_mul]
  have hi1 : IntervalIntegrable (fun t => t * Real.log t) volume 0 a :=
    ContinuousOn.intervalIntegrable_of_Icc ha Real.continuous_mul_log.continuousOn
  have hi2 : IntervalIntegrable (fun t : ℝ => t) volume 0 a :=
    continuous_id.intervalIntegrable 0 a
  rw [intervalIntegral.integral_sub hi1 hi2, integral_mul_log_from_zero ha, integral_id]
  ring

private lemma int_log_sq_off {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in (0 : ℝ)..a, ∫ s in a..(2 * a), Real.log |t - s| =
      2 * a ^ 2 * Real.log (2 * a) - a ^ 2 * Real.log a - 3 / 2 * a ^ 2 := by
  have hcongr : ∫ t in (0 : ℝ)..a, ∫ s in a..(2 * a), Real.log |t - s| =
      ∫ t in (0 : ℝ)..a, (((2 * a - t) * Real.log (2 * a - t) - (2 * a - t)) -
        ((a - t) * Real.log (a - t) - (a - t))) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
    rw [Set.uIoc_of_le ha] at ht
    have hc : ∫ s in a..(2 * a), Real.log |t - s| = ∫ s in a..(2 * a), Real.log (s - t) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
      rw [Set.uIoc_of_le (by linarith)] at hs
      rw [abs_sub_comm, abs_of_pos (by linarith [ht.2, hs.1])]
    rw [hc, intervalIntegral.integral_comp_sub_right Real.log t, integral_log]
    ring
  rw [hcongr]
  have hi_sub : ∀ c : ℝ, IntervalIntegrable (fun t => (c - t) * Real.log (c - t) - (c - t)) volume 0 a := by
    intro c
    exact ContinuousOn.intervalIntegrable_of_Icc ha
      ((Real.continuous_mul_log.sub continuous_id).comp (continuous_const.sub continuous_id)).continuousOn
  rw [intervalIntegral.integral_sub (hi_sub (2 * a)) (hi_sub a)]
  have h1 : ∫ t in (0 : ℝ)..a, ((2 * a - t) * Real.log (2 * a - t) - (2 * a - t)) =
      (∫ u in (0 : ℝ)..(2 * a), (u * Real.log u - u)) - ∫ u in (0 : ℝ)..a, (u * Real.log u - u) := by
    rw [intervalIntegral.integral_comp_sub_left (fun u => u * Real.log u - u) (2 * a)]
    have h2 : 2 * a - a = a := by ring
    rw [sub_zero, h2]
    have hi2a : IntervalIntegrable (fun u => u * Real.log u - u) volume 0 (2 * a) :=
      ContinuousOn.intervalIntegrable_of_Icc (by linarith) (Real.continuous_mul_log.sub continuous_id).continuousOn
    have hia : IntervalIntegrable (fun u => u * Real.log u - u) volume 0 a :=
      hi2a.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨ha, by linarith⟩))
    have hia2 : IntervalIntegrable (fun u => u * Real.log u - u) volume a (2 * a) :=
      hi2a.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨ha, by linarith⟩) Set.right_mem_uIcc)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hia hia2
    linarith
  have h2 : ∫ t in (0 : ℝ)..a, ((a - t) * Real.log (a - t) - (a - t)) =
      ∫ u in (0 : ℝ)..a, (u * Real.log u - u) := by
    rw [intervalIntegral.integral_comp_sub_left (fun u => u * Real.log u - u) a, sub_self, sub_zero]
  have eval_mul_log : ∀ b : ℝ, 0 ≤ b →
      ∫ u in (0 : ℝ)..b, (u * Real.log u - u) = b ^ 2 / 2 * Real.log b - 3 / 4 * b ^ 2 := by
    intro b hb
    have hi1 : IntervalIntegrable (fun u => u * Real.log u) volume 0 b :=
      ContinuousOn.intervalIntegrable_of_Icc hb Real.continuous_mul_log.continuousOn
    have hi2 : IntervalIntegrable (fun u : ℝ => u) volume 0 b := continuous_id.intervalIntegrable 0 b
    rw [intervalIntegral.integral_sub hi1 hi2, integral_mul_log_from_zero hb, integral_id]
    ring
  rw [h1, h2, eval_mul_log (2 * a) (by linarith), eval_mul_log a ha]
  ring

private lemma psi_pos {x : ℝ} (hx : 0 < x) : 0 < Psi x := by
  let μx := volume.restrict (Icc (0 : ℝ) x)
  let gfn : ℝ → ℝ := fun t => if t ≤ x / 2 then 1 else -1
  have hg_mem : MemLp gfn 2 μx :=
    MemLp.of_bound (Measurable.aestronglyMeasurable
      (Measurable.ite measurableSet_Iic measurable_const measurable_const))
      1 (ae_of_all _ fun t => by dsimp [gfn]; split_ifs <;> simp)
  let g : Lp ℝ 2 μx := hg_mem.toLp gfn
  have hg_norm : ‖g‖ = √x := by
    have hsq : ‖g‖ ^ 2 = x := by
      rw [lp_norm_sq_eq_integral]
      have hae : (fun t => (g t) ^ 2) =ᵐ[μx] (fun _ => (1 : ℝ)) := by
        filter_upwards [hg_mem.coeFn_toLp] with t ht
        rw [ht]
        dsimp [gfn]
        split_ifs <;> norm_num
      rw [integral_congr_ae hae, integral_const]
      simp [μx, Measure.real, Real.volume_Icc, hx.le, smul_eq_mul]
    rw [← Real.sqrt_sq (norm_nonneg g), hsq]
  let f : Lp ℝ 2 μx := (√x)⁻¹ • g
  have hf_norm : ‖f‖ = 1 := by
    have hsq_pos : 0 < √x := Real.sqrt_pos.mpr hx
    rw [show ‖f‖ = |(√x)⁻¹| * ‖g‖ by simp [f, norm_smul, Real.norm_eq_abs]]
    rw [hg_norm, abs_inv, abs_of_pos hsq_pos, inv_mul_cancel₀ hsq_pos.ne']
  have hKg : K x g = -x ^ 2 * Real.log 2 := by
    let a := x / 2
    have ha : 0 < a := by positivity
    have h2a : 2 * a = x := by dsimp [a]; ring
    let κ_log := (memLp_log_abs_sub x).toLp (fun p : ℝ × ℝ => Real.log |p.1 - p.2|)
    have hint_all : Integrable (fun p : ℝ × ℝ => (gfn p.1 * gfn p.2) * Real.log |p.1 - p.2|) (μx.prod μx) := by
      have hg_all : MemLp (fun p : ℝ × ℝ => gfn p.1 * gfn p.2) 2 (μx.prod μx) :=
        MemLp.of_bound (Measurable.aestronglyMeasurable
          ((Measurable.ite measurableSet_Iic measurable_const measurable_const).comp measurable_fst |>.mul
           ((Measurable.ite measurableSet_Iic measurable_const measurable_const).comp measurable_snd)))
          1 (ae_of_all _ fun p => by dsimp [gfn]; split_ifs <;> norm_num)
      exact (hg_all.integrable_mul (memLp_log_abs_sub x))
    have hK_eq_prod : K x g =
        ∫ p : ℝ × ℝ, (gfn p.1 * gfn p.2) * Real.log |p.1 - p.2| ∂(μx.prod μx) := by
      rw [← hsOp_log_inner_self hx.le g, L2.inner_def]
      have hae : (fun t => inner ℝ (hsOp μx κ_log g t) (g t)) =ᵐ[μx]
          fun t => ∫ s, (gfn t * gfn s) * Real.log |t - s| ∂μx := by
        have hfst := Measure.ae_ae_of_ae_prod (memLp_log_abs_sub x).coeFn_toLp
        filter_upwards [(hsFn_memLp μx κ_log g).1.coeFn_toLp, hg_mem.coeFn_toLp, hfst] with t ht hgt hprod
        have h_eq : hsOp μx κ_log g t = hsFn μx κ_log g t := ht
        rw [h_eq, real_inner_eq_re_inner, RCLike.inner_apply']
        simp only [hsFn, RCLike.conj_to_real]
        rw [← integral_mul_const]
        refine integral_congr_ae ?_
        filter_upwards [hg_mem.coeFn_toLp, hprod] with s hgs hκs
        have hκs' : κ_log (t, s) = Real.log |t - s| := hκs
        rw [hgt, hgs, hκs']
        ring
      rw [integral_congr_ae hae, integral_prod _ hint_all]
    have hprod_split :
        ∫ p : ℝ × ℝ, (gfn p.1 * gfn p.2) * Real.log |p.1 - p.2| ∂(μx.prod μx) =
        (∫ t in (0 : ℝ)..a, ∫ s in (0 : ℝ)..a, Real.log |t - s|) +
        (∫ t in a..x, ∫ s in a..x, Real.log |t - s|) -
        (∫ t in (0 : ℝ)..a, ∫ s in a..x, Real.log |t - s|) -
        (∫ t in a..x, ∫ s in (0 : ℝ)..a, Real.log |t - s|) := by
      have hsub_int : ∀ (u₁ v₁ u₂ v₂ : ℝ), 0 ≤ u₁ → u₁ ≤ v₁ → v₁ ≤ x → 0 ≤ u₂ → u₂ ≤ v₂ → v₂ ≤ x →
          IntegrableOn (fun p : ℝ × ℝ => Real.log |p.1 - p.2|) (Ioc u₁ v₁ ×ˢ Ioc u₂ v₂) (volume.prod volume) := by
        intro u₁ v₁ u₂ v₂ hu1 huv1 hv1 hu2 huv2 hv2
        refine ((memLp_log_abs_sub x).integrable one_le_two).mono_measure ?_
        rw [Measure.prod_restrict]
        exact Measure.restrict_mono (Set.prod_mono
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc hu1 hv1))
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc hu2 hv2))) le_rfl
      have hi11 := hsub_int 0 a 0 a le_rfl ha.le (by linarith) le_rfl ha.le (by linarith)
      have hi12 := hsub_int 0 a a x le_rfl ha.le (by linarith) ha.le (by linarith) le_rfl
      have hi21 := hsub_int a x 0 a ha.le (by linarith) le_rfl le_rfl ha.le (by linarith)
      have hi22 := hsub_int a x a x ha.le (by linarith) le_rfl ha.le (by linarith) le_rfl
      have hμx_ioc : μx = volume.restrict (Ioc 0 x) := Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
      rw [hμx_ioc, Measure.prod_restrict, ← Ioc_union_Ioc_eq_Ioc ha.le (by linarith : a ≤ x)]
      have hint_ioc : IntegrableOn (fun p : ℝ × ℝ => (gfn p.1 * gfn p.2) * Real.log |p.1 - p.2|)
          ((Ioc 0 a ∪ Ioc a x) ×ˢ (Ioc 0 a ∪ Ioc a x)) (volume.prod volume) := by
        rw [Ioc_union_Ioc_eq_Ioc ha.le (by linarith : a ≤ x), IntegrableOn, ← Measure.prod_restrict, ← hμx_ioc]
        exact hint_all
      simp_rw [Set.union_prod, Set.prod_union] at hint_ioc ⊢
      have hd_row : Disjoint ((Ioc 0 a ×ˢ Ioc 0 a) ∪ (Ioc 0 a ×ˢ Ioc a x))
          ((Ioc a x ×ˢ Ioc 0 a) ∪ (Ioc a x ×ˢ Ioc a x)) := by
        rw [← Set.prod_union, ← Set.prod_union]
        exact Set.disjoint_prod.mpr (Or.inl (Ioc_disjoint_Ioc_of_le (le_refl a)))
      have hd1 : Disjoint (Ioc 0 a ×ˢ Ioc 0 a) (Ioc 0 a ×ˢ Ioc a x) :=
        Set.disjoint_prod.mpr (Or.inr (Ioc_disjoint_Ioc_of_le (le_refl a)))
      have hd2 : Disjoint (Ioc a x ×ˢ Ioc 0 a) (Ioc a x ×ˢ Ioc a x) :=
        Set.disjoint_prod.mpr (Or.inr (Ioc_disjoint_Ioc_of_le (le_refl a)))
      have hm_11 : MeasurableSet (Ioc 0 a ×ˢ Ioc 0 a) := measurableSet_Ioc.prod measurableSet_Ioc
      have hm_12 : MeasurableSet (Ioc 0 a ×ˢ Ioc a x) := measurableSet_Ioc.prod measurableSet_Ioc
      have hm_21 : MeasurableSet (Ioc a x ×ˢ Ioc 0 a) := measurableSet_Ioc.prod measurableSet_Ioc
      have hm_22 : MeasurableSet (Ioc a x ×ˢ Ioc a x) := measurableSet_Ioc.prod measurableSet_Ioc
      rw [setIntegral_union hd_row (hm_21.union hm_22)
        (hint_ioc.mono_set Set.subset_union_left) (hint_ioc.mono_set Set.subset_union_right),
        setIntegral_union hd1 hm_12
        (hint_ioc.mono_set (Set.subset_union_left.trans Set.subset_union_left))
        (hint_ioc.mono_set (Set.subset_union_right.trans Set.subset_union_left)),
        setIntegral_union hd2 hm_22
        (hint_ioc.mono_set (Set.subset_union_left.trans Set.subset_union_right))
        (hint_ioc.mono_set (Set.subset_union_right.trans Set.subset_union_right))]
      have e11 : ∫ p in Ioc 0 a ×ˢ Ioc 0 a, (gfn p.1 * gfn p.2) * Real.log |p.1 - p.2| ∂(volume.prod volume) =
          ∫ t in (0 : ℝ)..a, ∫ s in (0 : ℝ)..a, Real.log |t - s| := by
        have hfun : EqOn (fun p : ℝ × ℝ => (gfn p.1 * gfn p.2) * Real.log |p.1 - p.2|)
            (fun p => Real.log |p.1 - p.2|) (Ioc 0 a ×ˢ Ioc 0 a) := fun p hp => by
          dsimp only [gfn]; rw [if_pos hp.1.2, if_pos hp.2.2]; ring
        rw [setIntegral_congr_fun hm_11 hfun, setIntegral_prod _ hi11, intervalIntegral.integral_of_le ha.le]
        simp_rw [intervalIntegral.integral_of_le ha.le]
      have e12 : ∫ p in Ioc 0 a ×ˢ Ioc a x, (gfn p.1 * gfn p.2) * Real.log |p.1 - p.2| ∂(volume.prod volume) =
          -∫ t in (0 : ℝ)..a, ∫ s in a..x, Real.log |t - s| := by
        have hfun : EqOn (fun p : ℝ × ℝ => (gfn p.1 * gfn p.2) * Real.log |p.1 - p.2|)
            (fun p => -Real.log |p.1 - p.2|) (Ioc 0 a ×ˢ Ioc a x) := fun p hp => by
          dsimp only [gfn]; rw [if_pos hp.1.2, if_neg (not_le.mpr hp.2.1)]; ring
        rw [setIntegral_congr_fun hm_12 hfun, integral_neg, setIntegral_prod _ hi12,
          intervalIntegral.integral_of_le ha.le]
        simp_rw [intervalIntegral.integral_of_le (by linarith : a ≤ x)]
      have e21 : ∫ p in Ioc a x ×ˢ Ioc 0 a, (gfn p.1 * gfn p.2) * Real.log |p.1 - p.2| ∂(volume.prod volume) =
          -∫ t in a..x, ∫ s in (0 : ℝ)..a, Real.log |t - s| := by
        have hfun : EqOn (fun p : ℝ × ℝ => (gfn p.1 * gfn p.2) * Real.log |p.1 - p.2|)
            (fun p => -Real.log |p.1 - p.2|) (Ioc a x ×ˢ Ioc 0 a) := fun p hp => by
          dsimp only [gfn]; rw [if_neg (not_le.mpr hp.1.1), if_pos hp.2.2]; ring
        rw [setIntegral_congr_fun hm_21 hfun, integral_neg, setIntegral_prod _ hi21,
          intervalIntegral.integral_of_le (by linarith : a ≤ x)]
        simp_rw [intervalIntegral.integral_of_le ha.le]
      have e22 : ∫ p in Ioc a x ×ˢ Ioc a x, (gfn p.1 * gfn p.2) * Real.log |p.1 - p.2| ∂(volume.prod volume) =
          ∫ t in a..x, ∫ s in a..x, Real.log |t - s| := by
        have hfun : EqOn (fun p : ℝ × ℝ => (gfn p.1 * gfn p.2) * Real.log |p.1 - p.2|)
            (fun p => Real.log |p.1 - p.2|) (Ioc a x ×ˢ Ioc a x) := fun p hp => by
          dsimp only [gfn]; rw [if_neg (not_le.mpr hp.1.1), if_neg (not_le.mpr hp.2.1)]; ring
        rw [setIntegral_congr_fun hm_22 hfun, setIntegral_prod _ hi22,
          intervalIntegral.integral_of_le (by linarith : a ≤ x)]
        simp_rw [intervalIntegral.integral_of_le (by linarith : a ≤ x)]
      rw [e11, e12, e21, e22]
      ring
    have hsplit : K x g =
        (∫ t in (0 : ℝ)..a, ∫ s in (0 : ℝ)..a, Real.log |t - s|) +
        (∫ t in a..x, ∫ s in a..x, Real.log |t - s|) -
        (∫ t in (0 : ℝ)..a, ∫ s in a..x, Real.log |t - s|) -
        (∫ t in a..x, ∫ s in (0 : ℝ)..a, Real.log |t - s|) :=
      hK_eq_prod.trans hprod_split
    have h11 := int_log_sq_diag ha.le
    have h12 : ∫ t in (0 : ℝ)..a, ∫ s in a..x, Real.log |t - s| =
        2 * a ^ 2 * Real.log (2 * a) - a ^ 2 * Real.log a - 3 / 2 * a ^ 2 := by
      rw [← h2a]; exact int_log_sq_off ha.le
    have h22 : ∫ t in a..x, ∫ s in a..x, Real.log |t - s| = a ^ 2 * Real.log a - 3 / 2 * a ^ 2 := by
      have hc : ∫ t in a..x, ∫ s in a..x, Real.log |t - s| =
          ∫ t in (0 : ℝ)..a, ∫ s in (0 : ℝ)..a, Real.log |t - s| := by
        have hcomp : ∀ t, ∫ s in a..x, Real.log |t - s| = ∫ s in (0 : ℝ)..a, Real.log |(t - a) - s| := by
          intro t
          have heq_f : (fun s => Real.log |t - s|) = (fun s => Real.log |(t - a) - (s - a)|) := by
            ext s; ring_nf
          rw [heq_f, intervalIntegral.integral_comp_sub_right (fun u => Real.log |(t - a) - u|) a,
            sub_self, show x - a = a by dsimp [a]; ring]
        simp_rw [hcomp]
        rw [intervalIntegral.integral_comp_sub_right (fun t => ∫ s in (0 : ℝ)..a, Real.log |t - s|) a,
          sub_self, show x - a = a by dsimp [a]; ring]
      rw [hc, h11]
    have h21 : ∫ t in a..x, ∫ s in (0 : ℝ)..a, Real.log |t - s| =
        2 * a ^ 2 * Real.log (2 * a) - a ^ 2 * Real.log a - 3 / 2 * a ^ 2 := by
      have hc : ∫ t in a..x, ∫ s in (0 : ℝ)..a, Real.log |t - s| =
          ∫ t in (0 : ℝ)..a, ∫ s in a..x, Real.log |t - s| := by
        rw [← h2a]
        have hint_a : IntegrableOn (fun p : ℝ × ℝ => Real.log |p.1 - p.2|)
            (Ioc a (2 * a) ×ˢ Ioc 0 a) (volume.prod volume) := by
          have := (memLp_log_abs_sub x).integrable one_le_two
          rw [← h2a] at this
          refine this.mono_measure ?_
          rw [Measure.prod_restrict]
          exact Measure.restrict_mono (Set.prod_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ha.le))
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith)))) le_rfl
        have ha2a : a ≤ 2 * a := by linarith
        rw [intervalIntegral.integral_of_le ha2a, intervalIntegral.integral_of_le ha.le]
        simp_rw [intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_of_le ha2a]
        rw [← setIntegral_prod _ hint_a, ← Measure.prod_restrict,
          integral_prod_symm _ (by rw [Measure.prod_restrict]; exact hint_a)]
        refine setIntegral_congr_fun measurableSet_Ioc (fun s _ => ?_)
        refine setIntegral_congr_fun measurableSet_Ioc (fun t _ => ?_)
        dsimp only
        rw [abs_sub_comm]
      rw [hc, h12]
    rw [hsplit, h11, h22, h12, h21, Real.log_mul two_ne_zero ha.ne']
    dsimp [a]
    ring
  have hKf : |K x f| = x * Real.log 2 := by
    have hscale : K x f = (√x)⁻¹ ^ 2 * K x g := by
      rw [← hsOp_log_inner_self hx.le f, ← hsOp_log_inner_self hx.le g]
      simp only [f, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    rw [hscale, hKg, inv_pow, Real.sq_sqrt hx.le, abs_mul, abs_mul, abs_neg,
      abs_of_pos (inv_pos.mpr hx), abs_of_pos (pow_pos hx 2),
      abs_of_pos (Real.log_pos one_lt_two)]
    field_simp [hx.ne']
  have hS_bdd : BddAbove {y : ℝ | ∃ f : Lp ℝ 2 μx, ‖f‖ = 1 ∧ y = |K x f|} := by
    let T := hsOp μx ((memLp_log_abs_sub x).toLp (fun p => Real.log |p.1 - p.2|))
    refine ⟨‖T‖, ?_⟩
    rintro y ⟨h, hh, rfl⟩
    rw [← hsOp_log_inner_self hx.le h]
    calc |inner ℝ (T h) h| ≤ ‖T h‖ * ‖h‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖T‖ * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right (T.le_opNorm h) (norm_nonneg h)
      _ = ‖T‖ := by rw [hh]; ring
  have hle_Psi : x * Real.log 2 ≤ Psi x := by
    rw [← hKf]
    exact le_csSup hS_bdd ⟨f, hf_norm, rfl⟩
  have hpos : 0 < x * Real.log 2 := mul_pos hx (Real.log_pos one_lt_two)
  exact lt_of_lt_of_le hpos hle_Psi


private lemma lp_integrableOn_Icc {x : ℝ} (f : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) x))) :
    IntegrableOn (f : ℝ → ℝ) (Icc 0 x) volume :=
  (Lp.memLp f).integrable one_le_two

private lemma lp_integrableOn_Ioc {x : ℝ} (f : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) x))) :
    IntegrableOn (f : ℝ → ℝ) (Ioc 0 x) volume :=
  (lp_integrableOn_Icc f).mono_set Ioc_subset_Icc_self

private lemma g_hasFPowerSeriesOnBall {x : ℝ} (hx : 0 < x)
    (f : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) x))) {z₀ : ℝ} (hz₀ : x < z₀) :
    let g := fun z => ∫ t in (0 : ℝ)..x, f t * Real.log (z - t)
    let c : ℕ → ℝ := fun n => match n with
      | 0 => ∫ t in (0 : ℝ)..x, f t * Real.log (z₀ - t)
      | m + 1 => (-1 : ℝ) ^ m / ((m : ℝ) + 1) * ∫ t in (0 : ℝ)..x, f t / (z₀ - t) ^ (m + 1)
    HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℝ c) z₀ (ENNReal.ofReal (z₀ - x)) := by
  intro g c
  have hf_icc : IntegrableOn (f : ℝ → ℝ) (Icc 0 x) volume := lp_integrableOn_Icc f
  have hf_int : IntegrableOn (f : ℝ → ℝ) (Ioc 0 x) volume := lp_integrableOn_Ioc f
  have hr₀ : 0 < z₀ - x := sub_pos.mpr hz₀
  set L1 := ∫ t in Ioc 0 x, ‖f t‖
  have hc_bound : ∀ m : ℕ, |c (m + 1)| ≤ L1 / (z₀ - x) ^ (m + 1) := by
    intro m
    dsimp [c]
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := div_le_self zero_le_one (by linarith)
    have h2 : |∫ t in (0 : ℝ)..x, f t / (z₀ - t) ^ (m + 1)| ≤ L1 / (z₀ - x) ^ (m + 1) := by
      rw [intervalIntegral.integral_of_le hx.le, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hint_bound : ∫ t in Ioc 0 x, ‖f t / (z₀ - t) ^ (m + 1)‖ ≤
          ∫ t in Ioc 0 x, ‖f t‖ * ((z₀ - x) ^ (m + 1))⁻¹ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (hf_int.norm.mul_const (((z₀ - x) ^ (m + 1))⁻¹)) ?_
        refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
        dsimp only
        rw [norm_div, norm_pow, Real.norm_of_nonneg (by linarith [ht.2, hz₀] : 0 ≤ z₀ - t),
          Real.norm_eq_abs, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (pow_pos hr₀ _) (pow_le_pow_left₀ hr₀.le (by linarith [ht.2]) _))
          (abs_nonneg _)
      refine hint_bound.trans_eq ?_
      rw [integral_mul_const, div_eq_mul_inv]
    calc (1 : ℝ) / ((m : ℝ) + 1) * |∫ t in (0 : ℝ)..x, f t / (z₀ - t) ^ (m + 1)|
        ≤ 1 * (L1 / (z₀ - x) ^ (m + 1)) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = L1 / (z₀ - x) ^ (m + 1) := one_mul _
  refine ⟨?_, by simp [hr₀], ?_⟩
  · refine ENNReal.le_of_forall_nnreal_lt fun r' hr' => ?_
    refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hr₀] at hr'
    have hq_lt : (r' : ℝ) / (z₀ - x) < 1 := (div_lt_one hr₀).mpr hr'
    have hsum_geom : Summable (fun m : ℕ => L1 * ((r' : ℝ) / (z₀ - x)) ^ (m + 1)) :=
      ((summable_geometric_of_lt_one (by positivity) hq_lt).comp_injective Nat.succ_injective).mul_left L1
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (by positivity)) (fun m => ?_) hsum_geom
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
    calc |c (m + 1)| * (r' : ℝ) ^ (m + 1)
        ≤ (L1 / (z₀ - x) ^ (m + 1)) * (r' : ℝ) ^ (m + 1) := by gcongr; exact hc_bound m
      _ = L1 * ((r' : ℝ) / (z₀ - x)) ^ (m + 1) := by rw [div_pow]; ring
  · intro w hw
    rw [Metric.mem_eball, edist_zero_right] at hw
    have hw_lt : |w| < z₀ - x := by
      have h1 : ENNReal.ofReal |w| < ENNReal.ofReal (z₀ - x) := by
        simpa [Real.enorm_eq_ofReal_abs] using hw
      exact (ENNReal.ofReal_lt_ofReal_iff hr₀).mp h1
    have hc0_int : IntervalIntegrable (fun t => f t * Real.log (z₀ - t)) volume 0 x := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
      have hcont : ContinuousOn (fun t => Real.log (z₀ - t)) (Icc 0 x) := fun t ht =>
        (Real.continuousAt_log (by linarith [ht.2, hz₀])).comp_continuousWithinAt
          (continuous_const.sub continuous_id).continuousWithinAt
      exact (hf_icc.mul_continuousOn hcont isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hzw_int : IntervalIntegrable (fun t => f t * Real.log (z₀ + w - t)) volume 0 x := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
      have hcont : ContinuousOn (fun t => Real.log (z₀ + w - t)) (Icc 0 x) := fun t ht =>
        (Real.continuousAt_log (by linarith [ht.2, hz₀, (abs_lt.mp hw_lt).1])).comp_continuousWithinAt
          (continuous_const.sub continuous_id).continuousWithinAt
      exact (hf_icc.mul_continuousOn hcont isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hdiff : g (z₀ + w) - c 0 = ∫ t in (0 : ℝ)..x, f t * Real.log (1 + w / (z₀ - t)) := by
      dsimp [g, c]
      rw [← intervalIntegral.integral_sub hzw_int hc0_int]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
      rw [Set.uIoc_of_le hx.le] at ht
      have hzt : 0 < z₀ - t := by linarith [ht.2, hz₀]
      have hzwt : 0 < z₀ + w - t := by linarith [ht.2, hz₀, (abs_lt.mp hw_lt).1]
      have harg : 1 + w / (z₀ - t) = (z₀ + w - t) / (z₀ - t) := by field_simp [hzt.ne']; ring
      rw [harg, Real.log_div hzwt.ne' hzt.ne']
      ring
    have hq_lt : |w| / (z₀ - x) < 1 := (div_lt_one hr₀).mpr hw_lt
    have hsum_F : HasSum (fun m : ℕ => c (m + 1) * w ^ (m + 1)) (g (z₀ + w) - c 0) := by
      rw [hdiff]
      let F : ℕ → ℝ → ℝ := fun m t =>
        f t * ((-1 : ℝ) ^ m / (((m : ℝ) + 1) * (z₀ - t) ^ (m + 1)) * w ^ (m + 1))
      let bound : ℕ → ℝ → ℝ := fun m t => ‖f t‖ * (|w| / (z₀ - x)) ^ (m + 1)
      have hF_eq : ∀ m : ℕ, ∫ t in (0 : ℝ)..x, F m t = c (m + 1) * w ^ (m + 1) := by
        intro m
        have : (fun t => F m t) = fun t =>
            ((-1 : ℝ) ^ m / ((m : ℝ) + 1) * w ^ (m + 1)) * (f t / (z₀ - t) ^ (m + 1)) := by
          ext t; dsimp [F]; simp only [div_eq_mul_inv, mul_inv]; ring
        rw [this, intervalIntegral.integral_const_mul]
        dsimp [c]; ring
      simp_rw [← hF_eq]
      refine intervalIntegral.hasSum_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_ ?_
      · intro m
        rw [Set.uIoc_of_le hx.le]
        have hcont : ContinuousOn
            (fun t => (-1 : ℝ) ^ m / (((m : ℝ) + 1) * (z₀ - t) ^ (m + 1)) * w ^ (m + 1)) (Icc 0 x) := by
          intro t ht
          have hzt : z₀ - t ≠ 0 := by linarith [ht.2, hz₀]
          exact ContinuousAt.continuousWithinAt
            (by fun_prop (disch := exact mul_ne_zero (by positivity) (pow_ne_zero _ hzt)))
        exact (hf_icc.mul_continuousOn hcont isCompact_Icc).mono_set Ioc_subset_Icc_self |>.1
      · intro m
        filter_upwards with t ht
        rw [Set.uIoc_of_le hx.le] at ht
        have hzt : 0 < z₀ - t := by linarith [ht.2, hz₀]
        have hzr : z₀ - x ≤ z₀ - t := by linarith [ht.2]
        dsimp [F, bound]
        rw [abs_mul, abs_mul, abs_div, abs_mul, abs_pow, abs_pow, abs_pow,
          abs_neg, abs_one, one_pow,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1),
          abs_of_nonneg hzt.le]
        have h1 : 1 / (((m : ℝ) + 1) * (z₀ - t) ^ (m + 1)) ≤ 1 / (z₀ - x) ^ (m + 1) := by
          refine div_le_div_of_nonneg_left zero_le_one (pow_pos hr₀ _) ?_
          calc (z₀ - x) ^ (m + 1) = 1 * (z₀ - x) ^ (m + 1) := (one_mul _).symm
            _ ≤ ((m : ℝ) + 1) * (z₀ - t) ^ (m + 1) :=
                mul_le_mul (by linarith) (pow_le_pow_left₀ hr₀.le hzr _) (pow_nonneg hr₀.le _) (by positivity)
        calc |f t| * (1 / (((m : ℝ) + 1) * (z₀ - t) ^ (m + 1)) * |w| ^ (m + 1))
            ≤ |f t| * (1 / (z₀ - x) ^ (m + 1) * |w| ^ (m + 1)) := by gcongr
          _ = ‖f t‖ * (|w| / (z₀ - x)) ^ (m + 1) := by rw [Real.norm_eq_abs, div_pow]; ring
      · filter_upwards with t _
        exact ((summable_geometric_of_lt_one (by positivity) hq_lt).comp_injective Nat.succ_injective).mul_left _
      · have hts : (fun t => ∑' m : ℕ, bound m t) =
            fun t => ‖f t‖ * ∑' m : ℕ, (|w| / (z₀ - x)) ^ (m + 1) := by
          ext t; exact tsum_mul_left
        rw [hts, intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
        exact hf_int.norm.mul_const _
      · filter_upwards with t ht
        rw [Set.uIoc_of_le hx.le] at ht
        have hzt : 0 < z₀ - t := by linarith [ht.2, hz₀]
        have hzr : z₀ - x ≤ z₀ - t := by linarith [ht.2]
        have habs : |-(w / (z₀ - t))| < 1 := by
          rw [abs_neg, abs_div, abs_of_pos hzt]
          exact (div_le_div_of_nonneg_left (abs_nonneg w) hr₀ hzr).trans_lt hq_lt
        have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one habs).neg
        have hlog' : HasSum (fun m : ℕ => (-1 : ℝ) ^ m / (((m : ℝ) + 1) * (z₀ - t) ^ (m + 1)) * w ^ (m + 1))
            (Real.log (1 + w / (z₀ - t))) := by
          have hsub : 1 - (-(w / (z₀ - t))) = 1 + w / (z₀ - t) := by ring
          rw [hsub, neg_neg] at hlog
          refine hlog.congr_fun fun m => ?_
          rw [neg_eq_neg_one_mul (w / (z₀ - t)), mul_pow, div_pow, pow_succ (-1 : ℝ) m]
          field_simp [hzt.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]
        simpa [F] using hlog'.mul_left (f t)
    have hsum_full : HasSum (fun n : ℕ => c n * w ^ n) (g (z₀ + w)) := by
      rw [← hasSum_nat_add_iff' 1]
      simpa using hsum_F
    exact hsum_full.congr_fun fun n => by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

private lemma contradiction_of_log_vanishes_on_Ioo {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (f : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) x))) (hf_norm : ‖f‖ = 1)
    (hvan : ∀ᵐ s ∂volume, s ∈ Ioo x y → ∫ t in (0 : ℝ)..x, f t * Real.log (s - t) = 0) :
    False := by
  have hf_icc : IntegrableOn (f : ℝ → ℝ) (Icc 0 x) volume := lp_integrableOn_Icc f
  have hf_int : IntegrableOn (f : ℝ → ℝ) (Ioc 0 x) volume := lp_integrableOn_Ioc f
  let g : ℝ → ℝ := fun z => ∫ t in (0 : ℝ)..x, f t * Real.log (z - t)
  have hg_an : AnalyticOnNhd ℝ g (Ioi x) := fun z₀ hz₀ =>
    (g_hasFPowerSeriesOnBall hx f hz₀).analyticAt
  have hg_Ioo : ∀ s ∈ Ioo x y, g s = 0 := by
    intro s hs
    by_contra hs_ne
    have hcont_at : ContinuousAt g s := (hg_an s hs.1).continuousAt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hcont_at.eventually_ne hs_ne)
    let a := max x (s - δ)
    let b := min y (s + δ)
    have hab : a < b := by
      refine max_lt (lt_min hxy (by linarith [hs.1, hδ_pos]))
        (lt_min (by linarith [hs.2, hδ_pos]) (by linarith [hδ_pos]))
    have hsub : Ioo a b ⊆ Ioo x y := fun z hz => ⟨lt_of_le_of_lt (le_max_left _ _) hz.1,
      lt_of_lt_of_le hz.2 (min_le_left _ _)⟩
    have hpos : 0 < volume (Ioo a b) := by rw [Real.volume_Ioo]; simp [hab]
    have hnull : volume (Ioo a b) = 0 := by
      refine measure_mono_null (fun z hz => ?_) hvan
      simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp]
      refine ⟨hsub hz, hδ (by
        rw [Real.dist_eq, abs_lt]
        have h1 : s - δ < z := lt_of_le_of_lt (le_max_right _ _) hz.1
        have h2 : z < s + δ := lt_of_lt_of_le hz.2 (min_le_right _ _)
        constructor <;> linarith)⟩
    exact hpos.ne' hnull
  have hg_Ioi : EqOn g 0 (Ioi x) := by
    have hmid : (x + y) / 2 ∈ Ioi x := by simp only [mem_Ioi]; linarith
    have hev : g =ᶠ[𝓝 ((x + y) / 2)] 0 := by
      filter_upwards [Ioo_mem_nhds (by linarith : x < (x + y) / 2) (by linarith : (x + y) / 2 < y)] with z hz
      exact hg_Ioo z hz
    exact hg_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Ioi hmid hev
  have hcauchy : ∀ z₀ : ℝ, x < z₀ → ∫ t in (0 : ℝ)..x, f t / (z₀ - t) = 0 := by
    intro z₀ hz₀
    have hfps := (g_hasFPowerSeriesOnBall hx f hz₀).hasFPowerSeriesAt
    have hev : g =ᶠ[𝓝 z₀] 0 := by
      filter_upwards [Ioi_mem_nhds hz₀] with z hz
      exact hg_Ioi hz
    have hser := hfps.eq_zero_of_eventually hev
    have h1 := congrArg (fun p => FormalMultilinearSeries.coeff p 1) hser
    simp only [FormalMultilinearSeries.coeff] at h1
    simpa using h1
  let a : ℕ → ℝ := fun n => match n with
    | 0 => 0
    | m + 1 => ∫ t in (0 : ℝ)..x, f t * t ^ m
  let h : ℝ → ℝ := fun w => ∑' n : ℕ, a n * w ^ n
  let R : ℝ := 1 / (2 * x)
  have hR : 0 < R := by positivity
  set L1 := ∫ t in Ioc 0 x, ‖f t‖
  have h_fps : HasFPowerSeriesOnBall h (FormalMultilinearSeries.ofScalars ℝ a) 0 (ENNReal.ofReal R) := by
    have ha_bound : ∀ m : ℕ, |a (m + 1)| ≤ L1 * x ^ m := by
      intro m
      dsimp [a]
      rw [intervalIntegral.integral_of_le hx.le, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hint_bound : ∫ t in Ioc 0 x, ‖f t * t ^ m‖ ≤ ∫ t in Ioc 0 x, ‖f t‖ * x ^ m := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (hf_int.norm.mul_const (x ^ m)) ?_
        refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
        dsimp only
        rw [norm_mul, norm_pow, Real.norm_of_nonneg ht.1.le]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 _) (norm_nonneg _)
      refine hint_bound.trans_eq ?_
      rw [integral_mul_const]
    refine ⟨?_, by simp [hR], ?_⟩
    · refine ENNReal.le_of_forall_nnreal_lt fun r' hr' => ?_
      refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR] at hr'
      have hq_lt : (r' : ℝ) * x < 1 := by
        calc (r' : ℝ) * x < R * x := mul_lt_mul_of_pos_right hr' hx
          _ = 1 / 2 := by dsimp [R]; field_simp [hx.ne']
          _ < 1 := by norm_num
      have hsum_geom : Summable (fun m : ℕ => (L1 * r') * ((r' : ℝ) * x) ^ m) :=
        (summable_geometric_of_lt_one (by positivity) hq_lt).mul_left _
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (by positivity)) (fun m => ?_) hsum_geom
      rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
      calc |a (m + 1)| * (r' : ℝ) ^ (m + 1)
          ≤ (L1 * x ^ m) * (r' : ℝ) ^ (m + 1) := by gcongr; exact ha_bound m
        _ = (L1 * r') * ((r' : ℝ) * x) ^ m := by rw [mul_pow, pow_succ]; ring
    · intro w hw
      rw [Metric.mem_eball, edist_zero_right] at hw
      have hw_lt : |w| < R := by
        have h1 : ENNReal.ofReal |w| < ENNReal.ofReal R := by
          simpa [Real.enorm_eq_ofReal_abs] using hw
        exact (ENNReal.ofReal_lt_ofReal_iff hR).mp h1
      have hsum_a : Summable (fun n : ℕ => a n * w ^ n) := by
        rw [← summable_nat_add_iff 1]
        have hq_lt : |w| * x < 1 := by
          calc |w| * x < R * x := mul_lt_mul_of_pos_right hw_lt hx
            _ = 1 / 2 := by dsimp [R]; field_simp [hx.ne']
            _ < 1 := by norm_num
        refine Summable.of_norm_bounded (g := fun m : ℕ => (L1 * |w|) * (|w| * x) ^ m)
          ((summable_geometric_of_lt_one (by positivity) hq_lt).mul_left _) fun m => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        calc |a (m + 1)| * |w| ^ (m + 1)
            ≤ (L1 * x ^ m) * |w| ^ (m + 1) := by gcongr; exact ha_bound m
          _ = (L1 * |w|) * (|w| * x) ^ m := by rw [mul_pow, pow_succ]; ring
      simpa [h, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm, zero_add] using hsum_a.hasSum
  have hh_Ioo : ∀ w ∈ Ioo 0 R, h w = 0 := by
    intro w hw
    have hw_pos : 0 < w := hw.1
    have hz₀ : x < w⁻¹ := by
      have hw_lt : w < (2 * x)⁻¹ := by simpa [R, one_div] using hw.2
      have h1 : 2 * x < w⁻¹ := lt_inv_of_lt_inv₀ hw_pos hw_lt
      linarith
    have h0 := hcauchy w⁻¹ hz₀
    have hwx : x * w < 1 / 2 := by
      calc x * w < x * (1 / (2 * x)) := mul_lt_mul_of_pos_left hw.2 hx
        _ = 1 / 2 := by field_simp [hx.ne']
    let F : ℕ → ℝ → ℝ := fun m t => (f t * t ^ m) * w ^ (m + 1)
    let bound : ℕ → ℝ → ℝ := fun m t => ‖f t‖ * w * (1 / 2 : ℝ) ^ m
    have hF_sum : HasSum (fun m : ℕ => ∫ t in (0 : ℝ)..x, F m t)
        (∫ t in (0 : ℝ)..x, f t / (w⁻¹ - t)) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_ ?_
      · intro m
        rw [Set.uIoc_of_le hx.le]
        have hcont : ContinuousOn (fun t : ℝ => t ^ m * w ^ (m + 1)) (Icc 0 x) := by fun_prop
        have hmul : AEStronglyMeasurable (fun t => f t * (t ^ m * w ^ (m + 1))) (volume.restrict (Ioc 0 x)) :=
          (hf_icc.mul_continuousOn hcont isCompact_Icc).mono_set Ioc_subset_Icc_self |>.1
        exact hmul.congr (ae_of_all _ fun t => by dsimp [F]; ring)
      · intro m
        filter_upwards with t ht
        rw [Set.uIoc_of_le hx.le] at ht
        dsimp [F, bound]
        rw [abs_mul, abs_mul, abs_pow, abs_pow,
          abs_of_nonneg ht.1.le, abs_of_pos hw_pos]
        have htw : t * w ≤ 1 / 2 := by
          calc t * w ≤ x * w := mul_le_mul_of_nonneg_right ht.2 hw_pos.le
            _ ≤ 1 / 2 := hwx.le
        calc |f t| * t ^ m * w ^ (m + 1)
            = |f t| * w * (t * w) ^ m := by rw [mul_pow, pow_succ]; ring
          _ ≤ ‖f t‖ * w * (1 / 2 : ℝ) ^ m := by
              rw [Real.norm_eq_abs]
              gcongr
              exact mul_nonneg ht.1.le hw_pos.le
      · filter_upwards with t _
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
      · have hts : (fun t => ∑' m : ℕ, bound m t) =
            fun t => ‖f t‖ * w * ∑' m : ℕ, (1 / 2 : ℝ) ^ m := by
          ext t; exact tsum_mul_left
        rw [hts, intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
        exact (hf_int.norm.mul_const _).mul_const _
      · filter_upwards with t ht
        rw [Set.uIoc_of_le hx.le] at ht
        have htw : ‖t * w‖ < 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1.le hw_pos.le)]
          calc t * w ≤ x * w := mul_le_mul_of_nonneg_right ht.2 hw_pos.le
            _ < 1 / 2 := hwx
            _ < 1 := by norm_num
        have hg := (hasSum_geometric_of_norm_lt_one htw).mul_left (f t * w)
        have heq_fn : (fun m : ℕ => f t * w * (t * w) ^ m) = fun m => F m t := by
          ext m; dsimp [F]; rw [mul_pow, pow_succ]; ring
        have heq_val : f t * w * (1 - t * w)⁻¹ = f t / (w⁻¹ - t) := by
          have h1 : 1 - t * w ≠ 0 := by linarith [show t * w ≤ x * w from mul_le_mul_of_nonneg_right ht.2 hw_pos.le, hwx]
          have h2 : w⁻¹ - t ≠ 0 := by linarith [ht.2, hz₀]
          field_simp [hw_pos.ne', h1, h2]
        rw [heq_fn, heq_val] at hg
        exact hg
    rw [h0] at hF_sum
    have hF_eq : ∀ m : ℕ, ∫ t in (0 : ℝ)..x, F m t = a (m + 1) * w ^ (m + 1) := by
      intro m
      dsimp [F, a]
      rw [intervalIntegral.integral_mul_const]
    have hsum1 : HasSum (fun m : ℕ => a (m + 1) * w ^ (m + 1)) 0 := by
      simpa [hF_eq] using hF_sum
    have hsum0 : HasSum (fun n : ℕ => a n * w ^ n) 0 := by
      rw [← hasSum_nat_add_iff' 1]
      simpa [a] using hsum1
    exact hsum0.tsum_eq
  have hh_zero : EqOn h 0 (Metric.ball 0 R) := by
    have hh_an : AnalyticOnNhd ℝ h (Metric.ball 0 R) := by
      intro w hw
      have hw_eb : w ∈ Metric.eball (0 : ℝ) (ENNReal.ofReal R) := by
        simpa [Metric.mem_eball, Metric.mem_ball, edist_zero_right, dist_zero_right,
          Real.enorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff hR] using hw
      exact h_fps.analyticAt_of_mem hw_eb
    have hfreq : ∃ᶠ w in 𝓝[({0}ᶜ : Set ℝ)] 0, h w = 0 := by
      rw [frequently_nhdsWithin_iff, Filter.frequently_iff]
      intro U hU
      obtain ⟨ε, hε, hU'⟩ := Metric.mem_nhds_iff.mp hU
      refine ⟨min (ε / 2) (R / 2), hU' ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min (by positivity) (by positivity))]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      · refine ⟨hh_Ioo _ ⟨lt_min (by positivity) (by positivity),
          lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩, ?_⟩
        exact (lt_min (by positivity) (by positivity)).ne'
    exact hh_an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      (convex_ball (0 : ℝ) R).isPreconnected (Metric.mem_ball_self hR) hfreq
  have hmom : ∀ m : ℕ, ∫ t in (0 : ℝ)..x, f t * t ^ m = 0 := by
    have hev : h =ᶠ[𝓝 0] 0 := by
      filter_upwards [Metric.ball_mem_nhds 0 hR] with w hw
      exact hh_zero hw
    have hser := h_fps.hasFPowerSeriesAt.eq_zero_of_eventually hev
    intro m
    have h1 := congrArg (fun p => FormalMultilinearSeries.coeff p (m + 1)) hser
    simp only [FormalMultilinearSeries.coeff] at h1
    simpa [a] using h1
  let μx := volume.restrict (Icc (0 : ℝ) x)
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have hpoly_int : ∀ P : Polynomial ℝ, ∫ t in Icc 0 x, f t * P.eval t = 0 := by
    intro P
    rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hx.le]
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add, mul_add]
      have hip : IntervalIntegrable (fun t => f t * p.eval t) volume 0 x := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
        exact (hf_icc.mul_continuousOn p.continuous.continuousOn isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hiq : IntervalIntegrable (fun t => f t * q.eval t) volume 0 x := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
        exact (hf_icc.mul_continuousOn q.continuous.continuousOn isCompact_Icc).mono_set Ioc_subset_Icc_self
      rw [intervalIntegral.integral_add hip hiq, hp, hq, add_zero]
    | monomial n c =>
      simp only [Polynomial.eval_monomial]
      have heq : (fun t => f t * (c * t ^ n)) = fun t => c * (f t * t ^ n) := by ext t; ring
      rw [heq, intervalIntegral.integral_const_mul, hmom n, mul_zero]
  have hcont_zero : ∀ b : BoundedContinuousFunction ℝ ℝ,
      inner ℝ f (BoundedContinuousFunction.toLp 2 μx ℝ b) = 0 := by
    intro b
    have hmem : b.toContinuousMap.restrict (Icc (0 : ℝ) x) ∈
        (polynomialFunctions (Icc (0 : ℝ) x)).topologicalClosure := by
      rw [polynomialFunctions_closure_eq_top]
      trivial
    obtain ⟨u, hu_mem, hu_tendsto⟩ := mem_closure_iff_seq_limit.mp hmem
    choose P hP using fun n => (polynomialFunctions_coe (Icc (0 : ℝ) x)).subset (hu_mem n)
    have hlim_int : Tendsto (fun n => ∫ t in Icc 0 x, f t * (P n).eval t) atTop
        (𝓝 (∫ t in Icc 0 x, f t * b t)) := by
      have hdom : ∀ n, ∫ t in Icc 0 x, ‖f t * (P n).eval t - f t * b t‖ ≤
          (∫ t in Icc 0 x, ‖f t‖) * ‖u n - b.toContinuousMap.restrict (Icc (0 : ℝ) x)‖ := by
        intro n
        have hle : ∫ t in Icc 0 x, ‖f t * (P n).eval t - f t * b t‖ ≤
            ∫ t in Icc 0 x, ‖f t‖ * ‖u n - b.toContinuousMap.restrict (Icc (0 : ℝ) x)‖ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (hf_icc.norm.mul_const _) ?_
          refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
          dsimp only
          have hPn : (P n).eval t = u n ⟨t, ht⟩ := by
            have := congrArg (fun (g : C(Icc (0 : ℝ) x, ℝ)) => g ⟨t, ht⟩) (hP n)
            simpa [Polynomial.toContinuousMapOnAlgHom_apply, Polynomial.toContinuousMapOn_apply] using this
          rw [← mul_sub, norm_mul, hPn]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hle_norm : ‖(u n - b.toContinuousMap.restrict (Icc (0 : ℝ) x)) ⟨t, ht⟩‖ ≤
              ‖u n - b.toContinuousMap.restrict (Icc (0 : ℝ) x)‖ :=
            ContinuousMap.norm_coe_le_norm _ _
          simpa using hle_norm
        exact hle.trans_eq (integral_mul_const _ _)
      have hdiff_zero : Tendsto (fun n => ∫ t in Icc 0 x, ‖f t * (P n).eval t - f t * b t‖)
          atTop (𝓝 0) := by
        have hnorm_zero : Tendsto (fun n => (∫ t in Icc 0 x, ‖f t‖) *
            ‖u n - b.toContinuousMap.restrict (Icc (0 : ℝ) x)‖) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n => ‖u n - b.toContinuousMap.restrict (Icc (0 : ℝ) x)‖) atTop (𝓝 0) :=
            tendsto_iff_norm_sub_tendsto_zero.mp hu_tendsto
          simpa using tendsto_const_nhds.mul h1
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_zero
          (fun _ => integral_nonneg fun _ => norm_nonneg _) hdom
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_zero
        (fun _ => norm_nonneg _) fun n => ?_
      have hi1 : IntegrableOn (fun t => f t * (P n).eval t) (Icc 0 x) volume :=
        hf_icc.mul_continuousOn (P n).continuous.continuousOn isCompact_Icc
      have hi2 : IntegrableOn (fun t => f t * b t) (Icc 0 x) volume :=
        hf_icc.mul_continuousOn b.continuous.continuousOn isCompact_Icc
      rw [← integral_sub hi1 hi2]
      exact norm_integral_le_integral_norm _
    have hzero : ∫ t in Icc 0 x, f t * b t = 0 :=
      tendsto_nhds_unique hlim_int (by simp [hpoly_int])
    rw [L2.inner_def]
    have hae : (fun t => inner ℝ (f t) ((BoundedContinuousFunction.toLp 2 μx ℝ b) t)) =ᵐ[μx]
        (fun t => f t * b t) := by
      filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 μx ℝ b] with t ht
      rw [ht, real_inner_eq_re_inner, RCLike.inner_apply']
      simp
    rw [integral_congr_ae hae, hzero]
  have hdense : DenseRange (BoundedContinuousFunction.toLp 2 μx ℝ) :=
    BoundedContinuousFunction.toLp_denseRange ℝ μx ℝ (by simp)
  have hall : ∀ h : Lp ℝ 2 μx, inner ℝ f h = 0 := by
    have hclosed : IsClosed {h : Lp ℝ 2 μx | inner ℝ f h = 0} :=
      isClosed_singleton.preimage (continuous_const.inner continuous_id)
    intro h
    have := hclosed.closure_subset_iff.mpr (Set.range_subset_iff.mpr hcont_zero)
    rw [hdense.closure_range] at this
    exact this (Set.mem_univ h)
  have hff := hall f
  rw [real_inner_self_eq_norm_sq, hf_norm] at hff
  norm_num at hff

private lemma psi_attained {x : ℝ} (hx : 0 < x) :
    ∃ f : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) x)), ‖f‖ = 1 ∧ |K x f| = Psi x := by
  let μx := volume.restrict (Icc (0 : ℝ) x)
  let κ_log := (memLp_log_abs_sub x).toLp (fun p : ℝ × ℝ => Real.log |p.1 - p.2|)
  let T := hsOp μx κ_log
  have hS : ∀ u v, inner ℝ (T u) v = inner ℝ u (T v) := fun u v => hsOp_log_symm u v
  have hK : IsCompactOperator T := isCompactOperator_hsOp_log hx
  have heq : ∀ f : Lp ℝ 2 μx, inner ℝ (T f) f = K x f := fun f => hsOp_log_inner_self hx.le f
  have hM_pos : 0 < sSup {y : ℝ | ∃ f : Lp ℝ 2 μx, ‖f‖ = 1 ∧ y = |inner ℝ (T f) f|} := by
    simpa [heq, Psi] using psi_pos hx
  obtain ⟨f, hf_norm, hf_val⟩ := symm_compact_attains_norm T hK hS hM_pos
  refine ⟨f, hf_norm, ?_⟩
  simpa [heq, Psi] using hf_val

private lemma psi_strictMono : StrictMonoOn Psi (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  have hx_pos : 0 < x := hx
  have hy_pos : 0 < y := hy
  let μx := volume.restrict (Icc (0 : ℝ) x)
  let μy := volume.restrict (Icc (0 : ℝ) y)
  obtain ⟨f, hf_norm, hf_val⟩ := psi_attained hx_pos
  let f_ext_fn : ℝ → ℝ := (Icc (0 : ℝ) x).indicator (f : ℝ → ℝ)
  have hf_ext_mem : MemLp f_ext_fn 2 μy := by
    have hsm : StronglyMeasurable f_ext_fn := (Lp.stronglyMeasurable f).indicator measurableSet_Icc
    rw [memLp_two_iff_integrable_sq hsm.aestronglyMeasurable]
    have hsq : (fun t => (f_ext_fn t) ^ 2) = (Icc (0 : ℝ) x).indicator (fun t => (f t) ^ 2) := by
      ext t; dsimp [f_ext_fn, Set.indicator]; split_ifs <;> simp
    rw [hsq, integrable_indicator_iff measurableSet_Icc]
    have hrestr : μy.restrict (Icc (0 : ℝ) x) = μx := by
      dsimp [μy, μx]
      rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr (Icc_subset_Icc_right hxy.le)]
    rw [IntegrableOn, hrestr]
    exact (memLp_two_iff_integrable_sq (Lp.stronglyMeasurable f).aestronglyMeasurable).mp (Lp.memLp f)
  let f_ext : Lp ℝ 2 μy := hf_ext_mem.toLp f_ext_fn
  have hf_ext_norm : ‖f_ext‖ = 1 := by
    have hsq : ‖f_ext‖ ^ 2 = 1 := by
      rw [lp_norm_sq_eq_integral]
      have hae : (fun t => (f_ext t) ^ 2) =ᵐ[μy] (Icc (0 : ℝ) x).indicator (fun t => (f t) ^ 2) := by
        filter_upwards [hf_ext_mem.coeFn_toLp] with t ht
        rw [ht]
        dsimp [f_ext_fn, Set.indicator]
        split_ifs <;> simp
      rw [integral_congr_ae hae, integral_indicator measurableSet_Icc]
      have hrestr : μy.restrict (Icc (0 : ℝ) x) = μx := by
        dsimp [μy, μx]
        rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr (Icc_subset_Icc_right hxy.le)]
      rw [hrestr, ← lp_norm_sq_eq_integral, hf_norm, one_pow]
    nlinarith [norm_nonneg f_ext]
  have hK_ext : K y f_ext = K x f := by
    let κ_log_y := (memLp_log_abs_sub y).toLp (fun p : ℝ × ℝ => Real.log |p.1 - p.2|)
    let κ_log_x := (memLp_log_abs_sub x).toLp (fun p : ℝ × ℝ => Real.log |p.1 - p.2|)
    have hint_y : Integrable (fun p : ℝ × ℝ => (f_ext p.1 * f_ext p.2) * κ_log_y p) (μy.prod μy) :=
      (tensor_memLp μy f_ext f_ext).integrable_mul (Lp.memLp κ_log_y)
    have hint_x : Integrable (fun p : ℝ × ℝ => (f p.1 * f p.2) * κ_log_x p) (μx.prod μx) :=
      (tensor_memLp μx f f).integrable_mul (Lp.memLp κ_log_x)
    have hKy : K y f_ext = ∫ p : ℝ × ℝ, (f_ext p.1 * f_ext p.2) * κ_log_y p ∂(μy.prod μy) := by
      rw [← hsOp_log_inner_self hy_pos.le f_ext, L2.inner_def]
      have hae : (fun t => inner ℝ (hsOp μy κ_log_y f_ext t) (f_ext t)) =ᵐ[μy]
          fun t => ∫ s, (f_ext t * f_ext s) * κ_log_y (t, s) ∂μy := by
        filter_upwards [(hsFn_memLp μy κ_log_y f_ext).1.coeFn_toLp] with t ht
        have h_eq : hsOp μy κ_log_y f_ext t = hsFn μy κ_log_y f_ext t := ht
        rw [h_eq, real_inner_eq_re_inner, RCLike.inner_apply']
        simp only [hsFn, RCLike.conj_to_real]
        rw [← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        ring
      rw [integral_congr_ae hae, integral_prod _ hint_y]
    have hKx : K x f = ∫ p : ℝ × ℝ, (f p.1 * f p.2) * κ_log_x p ∂(μx.prod μx) := by
      rw [← hsOp_log_inner_self hx_pos.le f, L2.inner_def]
      have hae : (fun t => inner ℝ (hsOp μx κ_log_x f t) (f t)) =ᵐ[μx]
          fun t => ∫ s, (f t * f s) * κ_log_x (t, s) ∂μx := by
        filter_upwards [(hsFn_memLp μx κ_log_x f).1.coeFn_toLp] with t ht
        have h_eq : hsOp μx κ_log_x f t = hsFn μx κ_log_x f t := ht
        rw [h_eq, real_inner_eq_re_inner, RCLike.inner_apply']
        simp only [hsFn, RCLike.conj_to_real]
        rw [← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        ring
      rw [integral_congr_ae hae, integral_prod _ hint_x]
    rw [hKy, hKx]
    have hae_y : (fun p : ℝ × ℝ => (f_ext p.1 * f_ext p.2) * κ_log_y p) =ᵐ[μy.prod μy]
        (Icc (0 : ℝ) x ×ˢ Icc (0 : ℝ) x).indicator (fun p => (f p.1 * f p.2) * Real.log |p.1 - p.2|) := by
      have h1 := Measure.quasiMeasurePreserving_fst (μ := μy) (ν := μy) |>.ae hf_ext_mem.coeFn_toLp
      have h2 := Measure.quasiMeasurePreserving_snd (μ := μy) (ν := μy) |>.ae hf_ext_mem.coeFn_toLp
      filter_upwards [h1, h2, (memLp_log_abs_sub y).coeFn_toLp] with p hp1 hp2 hlog
      have hp1' : f_ext p.1 = f_ext_fn p.1 := hp1
      have hp2' : f_ext p.2 = f_ext_fn p.2 := hp2
      have hlog' : κ_log_y p = Real.log |p.1 - p.2| := hlog
      rw [hp1', hp2', hlog']
      dsimp [f_ext_fn, Set.indicator]
      by_cases h1m : p.1 ∈ Icc (0 : ℝ) x <;> by_cases h2m : p.2 ∈ Icc (0 : ℝ) x
      · rw [if_pos h1m, if_pos h2m, if_pos (Set.mk_mem_prod h1m h2m)]
      · rw [if_pos h1m, if_neg h2m, if_neg (fun h : p ∈ Icc (0 : ℝ) x ×ˢ Icc (0 : ℝ) x => h2m h.2)]
        ring
      · rw [if_neg h1m, if_neg (fun h : p ∈ Icc (0 : ℝ) x ×ˢ Icc (0 : ℝ) x => h1m h.1)]
        ring
      · rw [if_neg h1m, if_neg h2m, if_neg (fun h : p ∈ Icc (0 : ℝ) x ×ˢ Icc (0 : ℝ) x => h1m h.1)]
        ring
    rw [integral_congr_ae hae_y, integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
    have hrestr_prod : (μy.prod μy).restrict (Icc (0 : ℝ) x ×ˢ Icc (0 : ℝ) x) = μx.prod μx := by
      dsimp [μy, μx]
      rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Icc.prod measurableSet_Icc),
        Set.prod_inter_prod, inter_eq_left.mpr (Icc_subset_Icc_right hxy.le),
        ← Measure.prod_restrict]
    rw [hrestr_prod]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_log_abs_sub x).coeFn_toLp] with p hp
    have hp' : κ_log_x p = Real.log |p.1 - p.2| := hp
    rw [hp']
  let κ_log_y := (memLp_log_abs_sub y).toLp (fun p : ℝ × ℝ => Real.log |p.1 - p.2|)
  let Ty := hsOp μy κ_log_y
  have hS_bdd_y : BddAbove {z : ℝ | ∃ h : Lp ℝ 2 μy, ‖h‖ = 1 ∧ z = |K y h|} := by
    refine ⟨‖Ty‖, ?_⟩
    rintro z ⟨h, hh, rfl⟩
    rw [← hsOp_log_inner_self hy_pos.le h]
    calc |inner ℝ (Ty h) h| ≤ ‖Ty h‖ * ‖h‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖Ty‖ * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right (Ty.le_opNorm h) (norm_nonneg h)
      _ = ‖Ty‖ := by rw [hh]; ring
  have hle : Psi x ≤ Psi y := by
    rw [← hf_val, ← hK_ext]
    exact le_csSup hS_bdd_y ⟨f_ext, hf_ext_norm, rfl⟩
  refine lt_of_le_of_ne hle ?_
  intro heq_psi
  have hTy_norm : ‖Ty‖ = Psi y := by
    have hS : ∀ u v, inner ℝ (Ty u) v = inner ℝ u (Ty v) := fun u v => hsOp_log_symm u v
    have heq_in : ∀ h : Lp ℝ 2 μy, inner ℝ (Ty h) h = K y h := fun h => hsOp_log_inner_self hy_pos.le h
    simpa [heq_in, Psi] using symm_opNorm_eq_sSup Ty hS ⟨f_ext, hf_ext_norm⟩
  let μ := K x f
  have hμ_abs : |μ| = ‖Ty‖ := by rw [hTy_norm, ← heq_psi, hf_val]
  have hinner_ext : inner ℝ (Ty f_ext) f_ext = μ := by
    rw [hsOp_log_inner_self hy_pos.le f_ext, hK_ext]
  have heig : Ty f_ext = μ • f_ext :=
    symm_eigen_of_inner_eq_opNorm Ty hf_ext_norm hμ_abs hinner_ext
  have hvan : ∀ᵐ s ∂volume, s ∈ Ioo x y → ∫ t in (0 : ℝ)..x, f t * Real.log (s - t) = 0 := by
    have hae_eq : (Ty f_ext : ℝ → ℝ) =ᵐ[μy] (μ • f_ext : Lp ℝ 2 μy) := Lp.ext_iff.mp heig
    have hae_s : ∀ᵐ s ∂μy,
        (∫ t in (0 : ℝ)..x, f t * Real.log |s - t|) = μ * f_ext_fn s := by
      have hae_prod := Measure.ae_ae_of_ae_prod (memLp_log_abs_sub y).coeFn_toLp
      filter_upwards [hae_eq, (hsFn_memLp μy κ_log_y f_ext).1.coeFn_toLp,
        Lp.coeFn_smul μ f_ext, hf_ext_mem.coeFn_toLp, hae_prod] with s hs1 hs2 hs3 hs4 hprod
      have h1 : (Ty f_ext) s = (μ • f_ext) s := hs1
      have h2 : (Ty f_ext) s = hsFn μy κ_log_y f_ext s := hs2
      have h3 : (μ • f_ext) s = μ * f_ext s := by rw [hs3, Pi.smul_apply, smul_eq_mul]
      have h4 : f_ext s = f_ext_fn s := hs4
      rw [← h4, ← h3, ← h1, h2]
      dsimp [hsFn]
      have hae_t : (fun t => κ_log_y (s, t) * f_ext t) =ᵐ[μy]
          (Icc (0 : ℝ) x).indicator (fun t => f t * Real.log |s - t|) := by
        filter_upwards [hprod, hf_ext_mem.coeFn_toLp] with t hpt hft
        have hpt' : κ_log_y (s, t) = Real.log |s - t| := hpt
        have hft' : f_ext t = f_ext_fn t := hft
        rw [hpt', hft']
        dsimp [f_ext_fn, Set.indicator]
        by_cases htm : t ∈ Icc (0 : ℝ) x <;> simp [htm, mul_comm]
      rw [integral_congr_ae hae_t, integral_indicator measurableSet_Icc]
      have hrestr : μy.restrict (Icc (0 : ℝ) x) = μx := by
        dsimp [μy, μx]
        rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr (Icc_subset_Icc_right hxy.le)]
      rw [hrestr, setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hx_pos.le]
    have hae_ioo : ∀ᵐ s ∂(volume.restrict (Ioo x y)),
        (∫ t in (0 : ℝ)..x, f t * Real.log |s - t|) = μ * f_ext_fn s := by
      dsimp only [μy] at hae_s
      exact ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hx_pos.le)) hae_s
    rw [ae_restrict_iff' measurableSet_Ioo] at hae_ioo
    refine hae_ioo.mono fun s hs hs_mem => ?_
    have hnot : s ∉ Icc (0 : ℝ) x := fun h => by linarith [hs_mem.1, h.2]
    have hf0 : f_ext_fn s = 0 := Set.indicator_of_notMem hnot _
    have hs_eq := hs hs_mem
    rw [hf0, mul_zero] at hs_eq
    refine Eq.trans ?_ hs_eq
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
    rw [Set.uIoc_of_le hx_pos.le] at ht
    rw [abs_of_pos (by linarith [ht.2, hs_mem.1])]
  exact contradiction_of_log_vanishes_on_Ioo hx_pos hxy f hf_norm hvan

end

theorem OMA.solution : type_of% @OMA.S_mo_221443.main :=
  ⟨fun _ hx => psi_attained hx, psi_strictMono, psi_strictMono.injOn⟩
