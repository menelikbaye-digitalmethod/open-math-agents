import OMAStatements.S_mo_1685

namespace OMA.P_mo_1685

open MeasureTheory OMA.S_mo_1685

private lemma iμ_finite : IsFiniteMeasure Iμ := by
  dsimp [Iμ]
  infer_instance

private lemma intervalIntegrable_of_mem_Ioc (v : Lp ℝ 2 Iμ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    IntervalIntegrable (v : ℝ → ℝ) volume 0 t := by
  have := iμ_finite
  have hv_on : IntegrableOn (v : ℝ → ℝ) (Set.Ioc (0 : ℝ) 1) volume :=
    (Lp.memLp v).integrable one_le_two
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2
    (hv_on.mono_set (Set.Ioc_subset_Ioc_right ht.2))

private lemma h1Antideriv_zero : ∀ᵐ t ∂Iμ, h1Antideriv 0 t = 0 := by
  have hz : ∀ᵐ s ∂volume, s ∈ Set.Ioc (0 : ℝ) 1 → ((0 : Lp ℝ 2 Iμ) : ℝ → ℝ) s = 0 :=
    (ae_restrict_iff' measurableSet_Ioc).1 (Lp.coeFn_zero ℝ 2 Iμ)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  dsimp [h1Antideriv]
  refine (intervalIntegral.integral_congr_ae (f := ((0 : Lp ℝ 2 Iμ) : ℝ → ℝ)) (g := 0) ?_).trans
    (by simp)
  filter_upwards [hz] with s hs hsu
  rw [Set.uIoc_of_le ht.1.le] at hsu
  exact hs ⟨hsu.1, hsu.2.trans ht.2⟩

private lemma h1Antideriv_add (v₁ v₂ : Lp ℝ 2 Iμ) :
    ∀ᵐ t ∂Iμ, h1Antideriv (v₁ + v₂) t = h1Antideriv v₁ t + h1Antideriv v₂ t := by
  have hadd : ∀ᵐ s ∂volume, s ∈ Set.Ioc (0 : ℝ) 1 →
      ((v₁ + v₂ : Lp ℝ 2 Iμ) : ℝ → ℝ) s = (v₁ : ℝ → ℝ) s + (v₂ : ℝ → ℝ) s :=
    (ae_restrict_iff' measurableSet_Ioc).1 (Lp.coeFn_add v₁ v₂)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  dsimp [h1Antideriv]
  refine (intervalIntegral.integral_congr_ae
    (f := ((v₁ + v₂ : Lp ℝ 2 Iμ) : ℝ → ℝ))
    (g := fun s => (v₁ : ℝ → ℝ) s + (v₂ : ℝ → ℝ) s) ?_).trans ?_
  · filter_upwards [hadd] with s hs hsu
    rw [Set.uIoc_of_le ht.1.le] at hsu
    exact hs ⟨hsu.1, hsu.2.trans ht.2⟩
  · exact intervalIntegral.integral_add
      (intervalIntegrable_of_mem_Ioc v₁ ht) (intervalIntegrable_of_mem_Ioc v₂ ht)

private lemma h1Antideriv_smul (r : ℝ) (v : Lp ℝ 2 Iμ) :
    ∀ᵐ t ∂Iμ, h1Antideriv (r • v) t = r * h1Antideriv v t := by
  have hsmul : ∀ᵐ s ∂volume, s ∈ Set.Ioc (0 : ℝ) 1 →
      ((r • v : Lp ℝ 2 Iμ) : ℝ → ℝ) s = r * (v : ℝ → ℝ) s :=
    (ae_restrict_iff' measurableSet_Ioc).1 (Lp.coeFn_smul r v)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  dsimp [h1Antideriv]
  refine (intervalIntegral.integral_congr_ae
    (f := ((r • v : Lp ℝ 2 Iμ) : ℝ → ℝ))
    (g := fun s => r • (v : ℝ → ℝ) s) ?_).trans ?_
  · filter_upwards [hsmul] with s hs hsu
    rw [Set.uIoc_of_le ht.1.le] at hsu
    simp [smul_eq_mul, hs ⟨hsu.1, hsu.2.trans ht.2⟩]
  · simp only [smul_eq_mul]
    exact intervalIntegral.integral_smul r (v : ℝ → ℝ) (a := 0) (b := t)

private lemma iμ_univ_real : Iμ.real Set.univ = 1 := by
  dsimp [Iμ, Measure.real]
  rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal zero_le_one]

private noncomputable def oneLp : Lp ℝ 2 Iμ :=
  have := iμ_finite
  MemLp.toLp (fun _ : ℝ => (1 : ℝ)) (memLp_const 1)

private lemma oneLp_ae : (oneLp : ℝ → ℝ) =ᵐ[Iμ] fun _ => 1 := by
  have := iμ_finite
  exact MemLp.coeFn_toLp (memLp_const (1 : ℝ))

private lemma oneLp_norm : ‖oneLp‖ = 1 := by
  have := iμ_finite
  have hsq : ‖oneLp‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : (fun a => inner ℝ (oneLp a) (oneLp a)) =ᵐ[Iμ] fun _ => (1 : ℝ) := by
      filter_upwards [oneLp_ae] with a ha
      rw [ha, real_inner_self_eq_norm_sq, norm_one, one_pow]
    rw [integral_congr_ae hcongr, integral_const, smul_eq_mul, iμ_univ_real, mul_one]
  nlinarith [norm_nonneg oneLp]

private lemma norm_integral_le_l2_norm (f : Lp ℝ 2 Iμ) :
    ‖∫ t, (f : ℝ → ℝ) t ∂Iμ‖ ≤ ‖f‖ := by
  have := iμ_finite
  have hcongr : (fun t => (f : ℝ → ℝ) t) =ᵐ[Iμ] fun t => inner ℝ (oneLp t) (f t) := by
    filter_upwards [oneLp_ae] with t ht
    rw [ht, real_inner_eq_re_inner]
    simp
  have heq : ∫ t, (f : ℝ → ℝ) t ∂Iμ = inner ℝ oneLp f := by
    rw [integral_congr_ae hcongr, ← L2.inner_def]
  rw [heq]
  have hcs := abs_real_inner_le_norm oneLp f
  rw [Real.norm_eq_abs]
  simpa [oneLp_norm] using hcs

private lemma integral_abs_le_l2_norm (f : Lp ℝ 2 Iμ) :
    ∫ t, |(f : ℝ → ℝ) t| ∂Iμ ≤ ‖f‖ := by
  have := iμ_finite
  let af : Lp ℝ 2 Iμ := MemLp.toLp (fun t => |(f : ℝ → ℝ) t|) (Lp.memLp f).abs
  have haf : (af : ℝ → ℝ) =ᵐ[Iμ] fun t => |(f : ℝ → ℝ) t| := MemLp.coeFn_toLp (Lp.memLp f).abs
  have hnorm : ‖af‖ ≤ ‖f‖ := by
    have hsq : ‖af‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine le_of_eq (integral_congr_ae ?_)
      filter_upwards [haf] with t ht
      rw [ht, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      simp [sq_abs]
    nlinarith [norm_nonneg af, norm_nonneg f]
  have heq : ∫ t, |(f : ℝ → ℝ) t| ∂Iμ = inner ℝ oneLp af := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [oneLp_ae, haf] with t ht1 ht2
    rw [ht1, ht2]
    simp
  rw [heq]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm oneLp af).trans (by
    simpa [oneLp_norm] using hnorm))

private lemma h1Antideriv_bound (v : Lp ℝ 2 Iμ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    |h1Antideriv v t| ≤ ‖v‖ := by
  have := iμ_finite
  dsimp [h1Antideriv]
  rw [← Real.norm_eq_abs]
  have h1 : ‖∫ s in (0 : ℝ)..t, (v : ℝ → ℝ) s‖ ≤ ∫ s in (0 : ℝ)..t, ‖(v : ℝ → ℝ) s‖ :=
    intervalIntegral.norm_integral_le_integral_norm ht.1.le
  have h2 : ∫ x in (0 : ℝ)..t, ‖(v : ℝ → ℝ) x‖ ≤ ∫ x, |(v : ℝ → ℝ) x| ∂Iμ := by
    rw [intervalIntegral.integral_of_le ht.1.le]
    refine setIntegral_mono_set ?_ (ae_of_all _ fun _ => abs_nonneg _)
      (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc_right ht.2))
    exact ((Lp.memLp v).integrable one_le_two).norm
  simpa [Real.norm_eq_abs] using h1.trans (h2.trans (integral_abs_le_l2_norm v))

private lemma h1Antideriv_memLp (v : Lp ℝ 2 Iμ) : MemLp (h1Antideriv v) 2 Iμ := by
  have := iμ_finite
  let g : ℝ → ℝ := Set.indicator (Set.Ioc (0 : ℝ) 1) (v : ℝ → ℝ)
  have hg_int : Integrable g volume := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (Lp.memLp v).integrable one_le_two
  let G : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g s
  have hG_cont : Continuous G :=
    intervalIntegral.continuous_primitive (fun _ _ => hg_int.intervalIntegrable) 0
  have hG_eq : h1Antideriv v =ᵐ[Iμ] G := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    dsimp [h1Antideriv, G]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hsu
    rw [Set.uIoc_of_le ht.1.le] at hsu
    simp [g, Set.Ioc_subset_Ioc_right ht.2 hsu]
  have h_meas : AEStronglyMeasurable (h1Antideriv v) Iμ :=
    hG_cont.aestronglyMeasurable.congr hG_eq.symm
  refine MemLp.of_bound h_meas ‖v‖ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs]
  exact h1Antideriv_bound v ht

private noncomputable def antiderivMap : Lp ℝ 2 Iμ →L[ℝ] Lp ℝ 2 Iμ :=
  LinearMap.mkContinuous
    { toFun := fun v => MemLp.toLp (h1Antideriv v) (h1Antideriv_memLp v)
      map_add' := fun v₁ v₂ => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (h1Antideriv_memLp (v₁ + v₂)),
          Lp.coeFn_add (MemLp.toLp (h1Antideriv v₁) (h1Antideriv_memLp v₁))
            (MemLp.toLp (h1Antideriv v₂) (h1Antideriv_memLp v₂)),
          MemLp.coeFn_toLp (h1Antideriv_memLp v₁),
          MemLp.coeFn_toLp (h1Antideriv_memLp v₂),
          h1Antideriv_add v₁ v₂] with t h12 hadd h1 h2 ha
        rw [h12, hadd, Pi.add_apply, h1, h2, ha]
      map_smul' := fun r v => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (h1Antideriv_memLp (r • v)),
          Lp.coeFn_smul r (MemLp.toLp (h1Antideriv v) (h1Antideriv_memLp v)),
          MemLp.coeFn_toLp (h1Antideriv_memLp v),
          h1Antideriv_smul r v] with t hrv hsmul hv ha
        rw [hrv, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hv, ha] }
    1
    (fun v => by
      have := iμ_finite
      let av : Lp ℝ 2 Iμ := MemLp.toLp (h1Antideriv v) (h1Antideriv_memLp v)
      change ‖av‖ ≤ 1 * ‖v‖
      rw [one_mul]
      have hsq : ‖av‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hle : ∫ a, inner ℝ (av a) (av a) ∂Iμ ≤ ∫ _ : ℝ, ‖v‖ ^ 2 ∂Iμ := by
          refine integral_mono_ae ?_ (integrable_const _) ?_
          · refine ((Lp.memLp av).integrable_mul (Lp.memLp av)).congr (ae_of_all _ fun a => ?_)
            simp [sq]
          · filter_upwards [MemLp.coeFn_toLp (h1Antideriv_memLp v),
              ae_restrict_mem measurableSet_Ioc] with t ht hti
            change (av : ℝ → ℝ) t = h1Antideriv v t at ht
            rw [ht, real_inner_self_eq_norm_sq, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (h1Antideriv_bound v hti) 2
        rw [integral_const, smul_eq_mul, iμ_univ_real, one_mul] at hle
        exact hle
      nlinarith [norm_nonneg av, norm_nonneg v])

private noncomputable def meanMap : Lp ℝ 2 Iμ →L[ℝ] Lp ℝ 2 Iμ :=
  LinearMap.mkContinuous
    { toFun := fun f => (∫ t, (f : ℝ → ℝ) t ∂Iμ) • oneLp
      map_add' := fun f₁ f₂ => by
        have := iμ_finite
        have hcongr : ∫ t, ((f₁ + f₂ : Lp ℝ 2 Iμ) : ℝ → ℝ) t ∂Iμ =
            ∫ t, ((f₁ : ℝ → ℝ) t + (f₂ : ℝ → ℝ) t) ∂Iμ :=
          integral_congr_ae (Lp.coeFn_add f₁ f₂)
        rw [hcongr, integral_add ((Lp.memLp f₁).integrable one_le_two)
          ((Lp.memLp f₂).integrable one_le_two), add_smul]
      map_smul' := fun r f => by
        have hcongr : ∫ t, ((r • f : Lp ℝ 2 Iμ) : ℝ → ℝ) t ∂Iμ =
            ∫ t, r • (f : ℝ → ℝ) t ∂Iμ :=
          integral_congr_ae (Lp.coeFn_smul r f)
        rw [hcongr, integral_smul, RingHom.id_apply, smul_eq_mul, mul_smul] }
    1
    (fun f => by
      change ‖(∫ t, (f : ℝ → ℝ) t ∂Iμ) • oneLp‖ ≤ 1 * ‖f‖
      rw [one_mul, norm_smul, oneLp_norm, mul_one]
      exact norm_integral_le_l2_norm f)

private noncomputable def h1DefectMap :
    WithLp 2 (Lp ℝ 2 Iμ × Lp ℝ 2 Iμ) →L[ℝ] Lp ℝ 2 Iμ :=
  let eqv := WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 Iμ) (Lp ℝ 2 Iμ)
  let fstL : WithLp 2 (Lp ℝ 2 Iμ × Lp ℝ 2 Iμ) →L[ℝ] Lp ℝ 2 Iμ :=
    (ContinuousLinearMap.fst ℝ (Lp ℝ 2 Iμ) (Lp ℝ 2 Iμ)).comp eqv.toContinuousLinearMap
  let sndL : WithLp 2 (Lp ℝ 2 Iμ × Lp ℝ 2 Iμ) →L[ℝ] Lp ℝ 2 Iμ :=
    (ContinuousLinearMap.snd ℝ (Lp ℝ 2 Iμ) (Lp ℝ 2 Iμ)).comp eqv.toContinuousLinearMap
  let diffL := fstL - antiderivMap.comp sndL
  diffL - meanMap.comp diffL

private lemma h1Submodule_isClosed :
    IsClosed (h1Submodule : Set (WithLp 2 (Lp ℝ 2 Iμ × Lp ℝ 2 Iμ))) := by
  have := iμ_finite
  have hker : (h1Submodule : Set (WithLp 2 (Lp ℝ 2 Iμ × Lp ℝ 2 Iμ))) =
      (h1DefectMap ⁻¹' {0}) := by
    ext p
    simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_singleton_iff]
    change (∃ c : ℝ, ((WithLp.ofLp p).fst : ℝ → ℝ) =ᵐ[Iμ]
        fun t => c + h1Antideriv (WithLp.ofLp p).snd t) ↔ h1DefectMap p = 0
    let diff : Lp ℝ 2 Iμ :=
      (WithLp.ofLp p).fst - antiderivMap (WithLp.ofLp p).snd
    have hTp : h1DefectMap p = diff - meanMap diff := rfl
    have hdiff_ae : (diff : ℝ → ℝ) =ᵐ[Iμ] fun t =>
        ((WithLp.ofLp p).fst : ℝ → ℝ) t - h1Antideriv (WithLp.ofLp p).snd t := by
      filter_upwards [Lp.coeFn_sub (WithLp.ofLp p).fst (antiderivMap (WithLp.ofLp p).snd),
        MemLp.coeFn_toLp (h1Antideriv_memLp (WithLp.ofLp p).snd)] with t hs ht
      change (antiderivMap (WithLp.ofLp p).snd : ℝ → ℝ) t = h1Antideriv (WithLp.ofLp p).snd t at ht
      rw [hs, Pi.sub_apply, ht]
    rw [hTp, sub_eq_zero]
    constructor
    · rintro ⟨c, hc⟩
      have hdc : diff = c • oneLp := by
        apply Lp.ext
        filter_upwards [hdiff_ae, hc, Lp.coeFn_smul c oneLp, oneLp_ae] with t hd hct hs h1
        rw [hd, hct, hs, Pi.smul_apply, smul_eq_mul, h1, mul_one]
        ring
      have hmean : meanMap diff = c • oneLp := by
        dsimp [meanMap]
        rw [hdc]
        have hci : ∫ t, ((c • oneLp : Lp ℝ 2 Iμ) : ℝ → ℝ) t ∂Iμ = c := by
          have hcg : (fun t => ((c • oneLp : Lp ℝ 2 Iμ) : ℝ → ℝ) t) =ᵐ[Iμ] fun _ => c := by
            filter_upwards [Lp.coeFn_smul c oneLp, oneLp_ae] with t hs h1
            rw [hs, Pi.smul_apply, smul_eq_mul, h1, mul_one]
          rw [integral_congr_ae hcg, integral_const, smul_eq_mul, iμ_univ_real, one_mul]
        rw [hci]
      exact hdc.trans hmean.symm
    · intro h
      refine ⟨∫ t, (diff : ℝ → ℝ) t ∂Iμ, ?_⟩
      have hdiff_eq : (diff : ℝ → ℝ) =ᵐ[Iμ] (meanMap diff : ℝ → ℝ) := by rw [← h]
      filter_upwards [hdiff_ae, hdiff_eq,
        Lp.coeFn_smul (∫ t, (diff : ℝ → ℝ) t ∂Iμ) oneLp, oneLp_ae] with t hd he hs h1
      dsimp [meanMap] at he
      rw [he, hs, Pi.smul_apply, smul_eq_mul, h1, mul_one] at hd
      linarith
  rw [hker]
  exact isClosed_singleton.preimage h1DefectMap.continuous

private lemma h1_complete : CompleteSpace H1 :=
  h1Submodule_isClosed.completeSpace_coe

private noncomputable def h1Fst (x : H1) : Lp ℝ 2 Iμ := (WithLp.ofLp x.1).fst
private noncomputable def h1Snd (x : H1) : Lp ℝ 2 Iμ := (WithLp.ofLp x.1).snd

private lemma h1_inner_eq (x y : H1) :
    inner ℝ x y =
      ∫ t, ((h1Fst x : ℝ → ℝ) t * (h1Fst y : ℝ → ℝ) t +
        (h1Snd x : ℝ → ℝ) t * (h1Snd y : ℝ → ℝ) t) ∂Iμ := by
  have := iμ_finite
  change inner ℝ x.1 y.1 = _
  rw [WithLp.prod_inner_apply]
  have hf : Integrable (fun t => (h1Fst x : ℝ → ℝ) t * (h1Fst y : ℝ → ℝ) t) Iμ :=
    (Lp.memLp (h1Fst x)).integrable_mul (Lp.memLp (h1Fst y))
  have hs : Integrable (fun t => (h1Snd x : ℝ → ℝ) t * (h1Snd y : ℝ → ℝ) t) Iμ :=
    (Lp.memLp (h1Snd x)).integrable_mul (Lp.memLp (h1Snd y))
  have h1 : inner ℝ (WithLp.ofLp x.1).fst (WithLp.ofLp y.1).fst =
      ∫ t, (h1Fst x : ℝ → ℝ) t * (h1Fst y : ℝ → ℝ) t ∂Iμ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards with t
    simp [h1Fst, mul_comm]
  have h2 : inner ℝ (WithLp.ofLp x.1).snd (WithLp.ofLp y.1).snd =
      ∫ t, (h1Snd x : ℝ → ℝ) t * (h1Snd y : ℝ → ℝ) t ∂Iμ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards with t
    simp [h1Snd, mul_comm]
  rw [h1, h2, ← integral_add hf hs]

private lemma h1Fst_norm_le (x : H1) : ‖h1Fst x‖ ≤ ‖x‖ := by
  change ‖x.1.fst‖ ≤ ‖x.1‖
  have hsq : ‖x.1.fst‖ ^ 2 ≤ ‖x.1‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    linarith [sq_nonneg ‖x.1.snd‖]
  nlinarith [norm_nonneg x.1.fst, norm_nonneg x.1]

private lemma h1Snd_norm_le (x : H1) : ‖h1Snd x‖ ≤ ‖x‖ := by
  change ‖x.1.snd‖ ≤ ‖x.1‖
  have hsq : ‖x.1.snd‖ ^ 2 ≤ ‖x.1‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    linarith [sq_nonneg ‖x.1.fst‖]
  nlinarith [norm_nonneg x.1.snd, norm_nonneg x.1]

private lemma h1Fst_add (x y : H1) :
    (h1Fst (x + y) : ℝ → ℝ) =ᵐ[Iμ] fun t => (h1Fst x : ℝ → ℝ) t + (h1Fst y : ℝ → ℝ) t :=
  Lp.coeFn_add (h1Fst x) (h1Fst y)

private lemma h1Fst_smul (r : ℝ) (x : H1) :
    (h1Fst (r • x) : ℝ → ℝ) =ᵐ[Iμ] fun t => r * (h1Fst x : ℝ → ℝ) t := by
  filter_upwards [Lp.coeFn_smul r (h1Fst x)] with t ht
  change ((r • h1Fst x : Lp ℝ 2 Iμ) : ℝ → ℝ) t = r * (h1Fst x : ℝ → ℝ) t
  simpa [smul_eq_mul] using ht

private lemma h1Snd_add (x y : H1) :
    (h1Snd (x + y) : ℝ → ℝ) =ᵐ[Iμ] fun t => (h1Snd x : ℝ → ℝ) t + (h1Snd y : ℝ → ℝ) t :=
  Lp.coeFn_add (h1Snd x) (h1Snd y)

private lemma h1Snd_smul (r : ℝ) (x : H1) :
    (h1Snd (r • x) : ℝ → ℝ) =ᵐ[Iμ] fun t => r * (h1Snd x : ℝ → ℝ) t := by
  filter_upwards [Lp.coeFn_smul r (h1Snd x)] with t ht
  change ((r • h1Snd x : Lp ℝ 2 Iμ) : ℝ → ℝ) t = r * (h1Snd x : ℝ → ℝ) t
  simpa [smul_eq_mul] using ht

private noncomputable def gForm (ρ : ℝ → ℝ) (x y : H1) : ℝ :=
  ∫ t, ((h1Snd x : ℝ → ℝ) t * (h1Snd y : ℝ → ℝ) t -
    ρ t * (h1Fst x : ℝ → ℝ) t * (h1Fst y : ℝ → ℝ) t) ∂Iμ

private lemma gForm_integrable (ρ : ℝ → ℝ) (hρ_meas : AEStronglyMeasurable ρ Iμ)
    {M : ℝ} (hρ_bdd : ∀ᵐ t ∂Iμ, |ρ t| ≤ M) (x y : H1) :
    Integrable (fun t => (h1Snd x : ℝ → ℝ) t * (h1Snd y : ℝ → ℝ) t -
      ρ t * (h1Fst x : ℝ → ℝ) t * (h1Fst y : ℝ → ℝ) t) Iμ := by
  have hs : Integrable (fun t => (h1Snd x : ℝ → ℝ) t * (h1Snd y : ℝ → ℝ) t) Iμ :=
    (Lp.memLp (h1Snd x)).integrable_mul (Lp.memLp (h1Snd y))
  have hf_abs : Integrable (fun t => M * |(h1Fst x : ℝ → ℝ) t * (h1Fst y : ℝ → ℝ) t|) Iμ :=
    (((Lp.memLp (h1Fst x)).integrable_mul (Lp.memLp (h1Fst y))).norm).const_mul M
  have hf : Integrable (fun t => ρ t * (h1Fst x : ℝ → ℝ) t * (h1Fst y : ℝ → ℝ) t) Iμ := by
    refine Integrable.mono' hf_abs
      ((hρ_meas.mul (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [hρ_bdd] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc, ← abs_mul ((h1Fst x : ℝ → ℝ) t)]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  exact hs.sub hf

private lemma abs_gForm_le (ρ : ℝ → ℝ) (hρ_meas : AEStronglyMeasurable ρ Iμ)
    {M : ℝ} (hM : 0 ≤ M) (hρ_bdd : ∀ᵐ t ∂Iμ, |ρ t| ≤ M) (x y : H1) :
    |gForm ρ x y| ≤ (1 + M) * ‖x‖ * ‖y‖ := by
  have hs_int : Integrable (fun t => (h1Snd x : ℝ → ℝ) t * (h1Snd y : ℝ → ℝ) t) Iμ :=
    (Lp.memLp (h1Snd x)).integrable_mul (Lp.memLp (h1Snd y))
  have hf_int : Integrable (fun t => ρ t * (h1Fst x : ℝ → ℝ) t * (h1Fst y : ℝ → ℝ) t) Iμ := by
    have hf_abs : Integrable (fun t => M * |(h1Fst x : ℝ → ℝ) t * (h1Fst y : ℝ → ℝ) t|) Iμ :=
      (((Lp.memLp (h1Fst x)).integrable_mul (Lp.memLp (h1Fst y))).norm).const_mul M
    refine Integrable.mono' hf_abs
      ((hρ_meas.mul (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [hρ_bdd] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc, ← abs_mul ((h1Fst x : ℝ → ℝ) t)]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  dsimp [gForm]
  rw [integral_sub hs_int hf_int]
  have hs_bound : |∫ t, (h1Snd x : ℝ → ℝ) t * (h1Snd y : ℝ → ℝ) t ∂Iμ| ≤ ‖x‖ * ‖y‖ := by
    have heq : ∫ t, (h1Snd x : ℝ → ℝ) t * (h1Snd y : ℝ → ℝ) t ∂Iμ =
        inner ℝ (h1Snd x) (h1Snd y) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards with t
      simp [mul_comm]
    rw [heq]
    exact (abs_real_inner_le_norm (h1Snd x) (h1Snd y)).trans
      (mul_le_mul (h1Snd_norm_le x) (h1Snd_norm_le y) (norm_nonneg _) (norm_nonneg _))
  have hf_bound : |∫ t, ρ t * (h1Fst x : ℝ → ℝ) t * (h1Fst y : ℝ → ℝ) t ∂Iμ| ≤
      M * ‖x‖ * ‖y‖ := by
    let ax : Lp ℝ 2 Iμ := MemLp.toLp (fun t => |(h1Fst x : ℝ → ℝ) t|) (Lp.memLp (h1Fst x)).abs
    let ay : Lp ℝ 2 Iμ := MemLp.toLp (fun t => |(h1Fst y : ℝ → ℝ) t|) (Lp.memLp (h1Fst y)).abs
    have hax : (ax : ℝ → ℝ) =ᵐ[Iμ] fun t => |(h1Fst x : ℝ → ℝ) t| :=
      MemLp.coeFn_toLp (Lp.memLp (h1Fst x)).abs
    have hay : (ay : ℝ → ℝ) =ᵐ[Iμ] fun t => |(h1Fst y : ℝ → ℝ) t| :=
      MemLp.coeFn_toLp (Lp.memLp (h1Fst y)).abs
    have hnx : ‖ax‖ ≤ ‖h1Fst x‖ := by
      have hsq : ‖ax‖ ^ 2 ≤ ‖h1Fst x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← real_inner_self_eq_norm_sq, L2.inner_def]
        refine le_of_eq (integral_congr_ae ?_)
        filter_upwards [hax] with t ht
        rw [ht, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        simp [sq_abs]
      nlinarith [norm_nonneg ax, norm_nonneg (h1Fst x)]
    have hny : ‖ay‖ ≤ ‖h1Fst y‖ := by
      have hsq : ‖ay‖ ^ 2 ≤ ‖h1Fst y‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← real_inner_self_eq_norm_sq, L2.inner_def]
        refine le_of_eq (integral_congr_ae ?_)
        filter_upwards [hay] with t ht
        rw [ht, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        simp [sq_abs]
      nlinarith [norm_nonneg ay, norm_nonneg (h1Fst y)]
    have h1 : |∫ t, ρ t * (h1Fst x : ℝ → ℝ) t * (h1Fst y : ℝ → ℝ) t ∂Iμ| ≤
        ∫ t, M * ((ax : ℝ → ℝ) t * (ay : ℝ → ℝ) t) ∂Iμ := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hf_int.norm ?_ ?_)
      · exact ((Lp.memLp ax).integrable_mul (Lp.memLp ay)).const_mul M
      · filter_upwards [hρ_bdd, hax, hay] with t ht htx hty
        rw [Real.norm_eq_abs, abs_mul, abs_mul, htx, hty, mul_assoc]
        exact mul_le_mul_of_nonneg_right ht (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have h2 : ∫ t, M * ((ax : ℝ → ℝ) t * (ay : ℝ → ℝ) t) ∂Iμ = M * inner ℝ ax ay := by
      rw [integral_const_mul, L2.inner_def]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards with t
      simp [mul_comm]
    rw [h2] at h1
    have h3 : M * inner ℝ ax ay ≤ M * (‖ax‖ * ‖ay‖) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm ax ay)) hM
    have h4 : M * (‖ax‖ * ‖ay‖) ≤ M * ‖x‖ * ‖y‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hnx.trans (h1Fst_norm_le x)) (hny.trans (h1Fst_norm_le y))
          (norm_nonneg _) (norm_nonneg _)) hM
    exact h1.trans (h3.trans h4)
  calc
    |∫ t, (h1Snd x : ℝ → ℝ) t * (h1Snd y : ℝ → ℝ) t ∂Iμ -
        ∫ t, ρ t * (h1Fst x : ℝ → ℝ) t * (h1Fst y : ℝ → ℝ) t ∂Iμ|
      ≤ |∫ t, (h1Snd x : ℝ → ℝ) t * (h1Snd y : ℝ → ℝ) t ∂Iμ| +
          |∫ t, ρ t * (h1Fst x : ℝ → ℝ) t * (h1Fst y : ℝ → ℝ) t ∂Iμ| := abs_sub _ _
    _ ≤ ‖x‖ * ‖y‖ + M * ‖x‖ * ‖y‖ := add_le_add hs_bound hf_bound
    _ = (1 + M) * ‖x‖ * ‖y‖ := by ring

private lemma gForm_add_right (ρ : ℝ → ℝ) (hρ_meas : AEStronglyMeasurable ρ Iμ)
    {M : ℝ} (hρ_bdd : ∀ᵐ t ∂Iμ, |ρ t| ≤ M) (x y₁ y₂ : H1) :
    gForm ρ x (y₁ + y₂) = gForm ρ x y₁ + gForm ρ x y₂ := by
  dsimp [gForm]
  rw [← integral_add (gForm_integrable ρ hρ_meas hρ_bdd x y₁)
    (gForm_integrable ρ hρ_meas hρ_bdd x y₂)]
  refine integral_congr_ae ?_
  filter_upwards [h1Snd_add y₁ y₂, h1Fst_add y₁ y₂] with t hs hf
  rw [hs, hf]
  ring

private lemma gForm_smul_right (ρ : ℝ → ℝ) (r : ℝ) (x y : H1) :
    gForm ρ x (r • y) = r * gForm ρ x y := by
  dsimp [gForm]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h1Snd_smul r y, h1Fst_smul r y] with t hs hf
  rw [hs, hf]
  ring

private lemma gForm_add_left (ρ : ℝ → ℝ) (hρ_meas : AEStronglyMeasurable ρ Iμ)
    {M : ℝ} (hρ_bdd : ∀ᵐ t ∂Iμ, |ρ t| ≤ M) (x₁ x₂ y : H1) :
    gForm ρ (x₁ + x₂) y = gForm ρ x₁ y + gForm ρ x₂ y := by
  dsimp [gForm]
  rw [← integral_add (gForm_integrable ρ hρ_meas hρ_bdd x₁ y)
    (gForm_integrable ρ hρ_meas hρ_bdd x₂ y)]
  refine integral_congr_ae ?_
  filter_upwards [h1Snd_add x₁ x₂, h1Fst_add x₁ x₂] with t hs hf
  rw [hs, hf]
  ring

private lemma gForm_smul_left (ρ : ℝ → ℝ) (r : ℝ) (x y : H1) :
    gForm ρ (r • x) y = r * gForm ρ x y := by
  dsimp [gForm]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h1Snd_smul r x, h1Fst_smul r x] with t hs hf
  rw [hs, hf]
  ring

private lemma gForm_symm (ρ : ℝ → ℝ) (x y : H1) : gForm ρ x y = gForm ρ y x := by
  dsimp [gForm]
  refine integral_congr_ae ?_
  filter_upwards with t
  ring

end OMA.P_mo_1685

open MeasureTheory OMA.S_mo_1685 OMA.P_mo_1685 in
theorem OMA.solution : type_of% @OMA.S_mo_1685.main := by
  have : CompleteSpace H1 := h1_complete
  refine ⟨h1_complete, ?_⟩
  intro ρ hρ_meas ⟨M, hρ_bdd⟩ hρ_neg hρ_int
  have hM_nonneg : 0 ≤ max M 0 := le_max_right M 0
  have hρ_bdd' : ∀ᵐ t ∂Iμ, |ρ t| ≤ max M 0 := by
    filter_upwards [hρ_bdd] with t ht
    exact ht.trans (le_max_left M 0)
  let gDual : H1 → StrongDual ℝ H1 := fun x =>
    LinearMap.mkContinuous
      { toFun := fun y => gForm ρ x y
        map_add' := fun y₁ y₂ => gForm_add_right ρ hρ_meas hρ_bdd' x y₁ y₂
        map_smul' := fun r y => by simpa [smul_eq_mul] using gForm_smul_right ρ r x y }
      ((1 + max M 0) * ‖x‖)
      (fun y => by
        rw [Real.norm_eq_abs]
        exact abs_gForm_le ρ hρ_meas hM_nonneg hρ_bdd' x y)
  let Afun : H1 → H1 := fun x => (InnerProductSpace.toDual ℝ H1).symm (gDual x)
  have hA_inner : ∀ x y : H1, inner ℝ (Afun x) y = gForm ρ x y := fun x y =>
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H1) (x := y) (y := gDual x)
  let A : H1 →L[ℝ] H1 :=
    LinearMap.mkContinuous
      { toFun := Afun
        map_add' := fun x₁ x₂ => by
          apply ext_inner_right ℝ
          intro y
          rw [inner_add_left, hA_inner, hA_inner, hA_inner,
            gForm_add_left ρ hρ_meas hρ_bdd' x₁ x₂ y]
        map_smul' := fun r x => by
          apply ext_inner_right ℝ
          intro y
          rw [RingHom.id_apply, inner_smul_left, starRingEnd_apply, star_trivial,
            hA_inner, hA_inner, gForm_smul_left ρ r x y] }
      (1 + max M 0)
      (fun x => by
        change ‖Afun x‖ ≤ (1 + max M 0) * ‖x‖
        by_cases hx : Afun x = 0
        · rw [hx, norm_zero]
          exact mul_nonneg (by linarith) (norm_nonneg x)
        · have hpos : 0 < ‖Afun x‖ := norm_pos_iff.mpr hx
          have hsq : ‖Afun x‖ * ‖Afun x‖ ≤ ((1 + max M 0) * ‖x‖) * ‖Afun x‖ := by
            calc
              ‖Afun x‖ * ‖Afun x‖ = inner ℝ (Afun x) (Afun x) := by
                rw [real_inner_self_eq_norm_sq, sq]
              _ = gForm ρ x (Afun x) := hA_inner x (Afun x)
              _ ≤ |gForm ρ x (Afun x)| := le_abs_self _
              _ ≤ (1 + max M 0) * ‖x‖ * ‖Afun x‖ :=
                abs_gForm_le ρ hρ_meas hM_nonneg hρ_bdd' x (Afun x)
          exact le_of_mul_le_mul_right hsq hpos)
  have hA_prop : ∀ x y : H1, inner ℝ (A x) y = gForm ρ x y := hA_inner
  have hA_dense : DenseRange A := by
    have hcl : (LinearMap.range (A : H1 →ₗ[ℝ] H1)).topologicalClosure = ⊤ := by
      rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
      intro y hy
      rw [Submodule.mem_orthogonal] at hy
      have hAy_zero : A y = 0 := by
        have h0 : inner ℝ (A y) (A y) = 0 := by
          calc
            inner ℝ (A y) (A y) = gForm ρ y (A y) := hA_prop y (A y)
            _ = gForm ρ (A y) y := gForm_symm ρ y (A y)
            _ = inner ℝ (A (A y)) y := (hA_prop (A y) y).symm
            _ = 0 := hy (A (A y)) ⟨A y, rfl⟩
        rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
      have hdiag : ∫ t, ((h1Snd y : ℝ → ℝ) t ^ 2 + (-ρ t) * (h1Fst y : ℝ → ℝ) t ^ 2) ∂Iμ = 0 := by
        have h0 : inner ℝ (A y) y = 0 := by rw [hAy_zero, inner_zero_left]
        rw [hA_prop y y] at h0
        dsimp [gForm] at h0
        convert h0 using 1
        refine integral_congr_ae ?_
        filter_upwards with t
        ring
      have hnonneg : ∀ᵐ t ∂Iμ,
          0 ≤ (h1Snd y : ℝ → ℝ) t ^ 2 + (-ρ t) * (h1Fst y : ℝ → ℝ) t ^ 2 := by
        filter_upwards [hρ_neg] with t ht
        exact add_nonneg (sq_nonneg _) (mul_nonneg (neg_nonneg.mpr ht) (sq_nonneg _))
      have hint : Integrable
          (fun t => (h1Snd y : ℝ → ℝ) t ^ 2 + (-ρ t) * (h1Fst y : ℝ → ℝ) t ^ 2) Iμ := by
        convert gForm_integrable ρ hρ_meas hρ_bdd' y y using 1
        ext t
        ring
      have hae_zero :
          (fun t => (h1Snd y : ℝ → ℝ) t ^ 2 + (-ρ t) * (h1Fst y : ℝ → ℝ) t ^ 2) =ᵐ[Iμ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).1 hdiag
      have hsnd_zero : h1Snd y = 0 := by
        apply Lp.ext
        filter_upwards [hae_zero, hρ_neg, Lp.coeFn_zero ℝ 2 Iμ] with t ht hρt hz
        have h1 : 0 ≤ (h1Snd y : ℝ → ℝ) t ^ 2 := sq_nonneg _
        have h2 : 0 ≤ (-ρ t) * (h1Fst y : ℝ → ℝ) t ^ 2 :=
          mul_nonneg (neg_nonneg.mpr hρt) (sq_nonneg _)
        rw [Pi.zero_apply] at ht
        have hsq : (h1Snd y : ℝ → ℝ) t ^ 2 = 0 := by linarith [ht]
        rw [hz, Pi.zero_apply]
        exact sq_eq_zero_iff.mp hsq
      rcases y.2 with ⟨c, hc⟩
      have hfst_const : (h1Fst y : ℝ → ℝ) =ᵐ[Iμ] fun _ => c := by
        filter_upwards [hc, h1Antideriv_zero] with t ht h0
        change (h1Fst y : ℝ → ℝ) t = c + h1Antideriv (h1Snd y) t at ht
        rw [hsnd_zero, h0, add_zero] at ht
        exact ht
      have hrho_c : (fun t => (-ρ t) * c ^ 2) =ᵐ[Iμ] 0 := by
        filter_upwards [hae_zero, hρ_neg, hfst_const] with t ht hρt hfc
        have h1 : 0 ≤ (h1Snd y : ℝ → ℝ) t ^ 2 := sq_nonneg _
        have h2 : 0 ≤ (-ρ t) * (h1Fst y : ℝ → ℝ) t ^ 2 :=
          mul_nonneg (neg_nonneg.mpr hρt) (sq_nonneg _)
        rw [Pi.zero_apply] at ht
        have hsq : (-ρ t) * (h1Fst y : ℝ → ℝ) t ^ 2 = 0 := by linarith [ht]
        rw [hfc] at hsq
        exact hsq
      have hint_c : ∫ t, (-ρ t) * c ^ 2 ∂Iμ = 0 := by
        rw [integral_congr_ae hrho_c]
        simp
      rw [integral_mul_const, integral_neg, mul_eq_zero] at hint_c
      have hc0 : c = 0 := by
        rcases hint_c with hneg | hcsq
        · linarith
        · exact sq_eq_zero_iff.mp hcsq
      have hfst_zero : h1Fst y = 0 := by
        apply Lp.ext
        filter_upwards [hfst_const, Lp.coeFn_zero ℝ 2 Iμ] with t ht hz
        rw [hz, Pi.zero_apply, ht, hc0]
      rw [Submodule.mem_bot]
      apply Subtype.ext
      apply WithLp.ofLp_injective
      ext1
      · exact hfst_zero
      · exact hsnd_zero
    rw [DenseRange, Dense]
    intro x
    have hx : x ∈ ((LinearMap.range (A : H1 →ₗ[ℝ] H1)).topologicalClosure : Set H1) := by
      rw [hcl]
      trivial
    rwa [Submodule.topologicalClosure_coe] at hx
  refine ⟨A, ⟨hA_prop, hA_dense⟩, ?_⟩
  rintro A' ⟨hA'_prop, -⟩
  exact ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => by
    rw [hA'_prop x y, hA_prop x y]
    rfl
