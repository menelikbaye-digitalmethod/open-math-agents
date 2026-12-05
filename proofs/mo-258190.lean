import OMAStatements.S_mo_258190

open MeasureTheory FourierTransform Complex Filter Set Metric Topology
open scoped ENNReal Real InnerProductSpace ComplexConjugate

namespace OMA.P_mo_258190

open OMA.S_mo_258190

private abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

private noncomputable abbrev μ (d : ℕ) : Measure (Rd d) := volume

private noncomputable def w {d : ℕ} (ξ : Rd d) : ℝ := 1 + ‖ξ‖ ^ 2

private lemma w_ge_one {d : ℕ} (ξ : Rd d) : 1 ≤ w ξ := by
  unfold w; linarith [sq_nonneg ‖ξ‖]

private lemma w_pos {d : ℕ} (ξ : Rd d) : 0 < w ξ :=
  lt_of_lt_of_le zero_lt_one (w_ge_one ξ)

private lemma log_w_nonneg {d : ℕ} (ξ : Rd d) : 0 ≤ Real.log (w ξ) :=
  Real.log_nonneg (w_ge_one ξ)

private lemma w_le_of_mem_closedBall {d : ℕ} {R : ℝ} {ξ : Rd d}
    (hξ : ξ ∈ closedBall (0 : Rd d) R) : w ξ ≤ 1 + R ^ 2 := by
  unfold w
  have h1 : ‖ξ‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hξ
  have h2 : 0 ≤ ‖ξ‖ := norm_nonneg ξ
  nlinarith

private noncomputable def wpow {d : ℕ} (z : ℂ) (ξ : Rd d) : ℂ :=
  Complex.exp (z * (Real.log (w ξ) : ℂ))

private lemma wpow_ofReal {d : ℕ} (t : ℝ) (ξ : Rd d) :
    wpow (t : ℂ) ξ = ((w ξ ^ t : ℝ) : ℂ) := by
  unfold wpow
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos (w_pos ξ), mul_comm]

private lemma norm_wpow {d : ℕ} (z : ℂ) (ξ : Rd d) :
    ‖wpow z ξ‖ = w ξ ^ z.re := by
  unfold wpow
  rw [Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
    Real.rpow_def_of_pos (w_pos ξ), mul_comm]

private lemma wpow_add {d : ℕ} (z₁ z₂ : ℂ) (ξ : Rd d) :
    wpow (z₁ + z₂) ξ = wpow z₁ ξ * wpow z₂ ξ := by
  unfold wpow
  rw [add_mul, Complex.exp_add]

private lemma wpow_zero {d : ℕ} (ξ : Rd d) : wpow 0 ξ = 1 := by
  simp [wpow]

private lemma continuous_w {d : ℕ} : Continuous (w (d := d)) := by
  unfold w; fun_prop

private lemma continuous_wpow {d : ℕ} (z : ℂ) : Continuous (wpow (d := d) z) := by
  unfold wpow
  refine Complex.continuous_exp.comp (continuous_const.mul ?_)
  exact Complex.continuous_ofReal.comp (continuous_w.log (fun ξ => (w_pos ξ).ne'))

/-- Frequency-side Sobolev membership `w^{s/2} u ∈ L²`. -/
private def MemW {d : ℕ} (s : ℝ) (u : L2Rd d) : Prop :=
  MemLp (fun ξ : Rd d => (w ξ ^ (s / 2) : ℝ) • u ξ) 2 (μ d)

/-- Frequency-side Sobolev norm `‖w^{s/2} u‖_{L²}`. -/
private noncomputable def normW {d : ℕ} (s : ℝ) (u : L2Rd d) : ℝ :=
  (eLpNorm (fun ξ : Rd d => (w ξ ^ (s / 2) : ℝ) • u ξ) 2 (μ d)).toReal

private lemma normW_nonneg {d : ℕ} (s : ℝ) (u : L2Rd d) : 0 ≤ normW s u :=
  ENNReal.toReal_nonneg

private lemma memW_mono {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) {u : L2Rd d} (hu : MemW s₂ u) :
    MemW s₁ u := by
  refine hu.mono ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · exact (continuous_w.rpow_const (fun ξ => Or.inl (w_pos ξ).ne')).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable u)
  · simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (w_pos ξ).le _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (w_ge_one ξ) (by linarith)) (norm_nonneg _)

private lemma normW_mono {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) {u : L2Rd d} (hu : MemW s₂ u) :
    normW s₁ u ≤ normW s₂ u := by
  unfold normW
  refine ENNReal.toReal_mono hu.eLpNorm_ne_top (eLpNorm_mono_ae (Filter.Eventually.of_forall fun ξ => ?_))
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (w_pos ξ).le _)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (w_ge_one ξ) (by linarith)) (norm_nonneg _)

private lemma norm_le_normW {d : ℕ} {s : ℝ} (hs : 0 ≤ s) {u : L2Rd d} (hu : MemW s u) :
    ‖u‖ ≤ normW s u := by
  rw [Lp.norm_def]
  refine ENNReal.toReal_mono hu.eLpNorm_ne_top (eLpNorm_mono_ae (Filter.Eventually.of_forall fun ξ => ?_))
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (w_pos ξ).le _)]
  have h1 : (1 : ℝ) ≤ w ξ ^ (s / 2) := Real.one_le_rpow (w_ge_one ξ) (by linarith)
  nlinarith [norm_nonneg (u ξ)]

/-- Pointwise multiplication by a bounded measurable function on `L2Rd d`. -/
private lemma memLp_mulBdd {d : ℕ} (m : Rd d → ℂ) (hm : AEStronglyMeasurable m (μ d))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ ξ, ‖m ξ‖ ≤ C) (f : L2Rd d) :
    MemLp (fun ξ => m ξ * f ξ) 2 (μ d) := by
  refine ((Lp.memLp f).const_smul C).mono (hm.mul (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [Pi.smul_apply, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC0]
  exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _)

private noncomputable def mulBdd {d : ℕ} (m : Rd d → ℂ) (hm : AEStronglyMeasurable m (μ d))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ ξ, ‖m ξ‖ ≤ C) (f : L2Rd d) : L2Rd d :=
  (memLp_mulBdd m hm hC0 hC f).toLp _

private lemma mulBdd_coeFn {d : ℕ} (m : Rd d → ℂ) (hm : AEStronglyMeasurable m (μ d))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ ξ, ‖m ξ‖ ≤ C) (f : L2Rd d) :
    (mulBdd m hm hC0 hC f : Rd d → ℂ) =ᵐ[μ d] fun ξ => m ξ * f ξ :=
  MemLp.coeFn_toLp _

private lemma norm_mulBdd_le {d : ℕ} (m : Rd d → ℂ) (hm : AEStronglyMeasurable m (μ d))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ ξ, ‖m ξ‖ ≤ C) (f : L2Rd d) :
    ‖mulBdd m hm hC0 hC f‖ ≤ C * ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  have h1 : eLpNorm (mulBdd m hm hC0 hC f) 2 (μ d) ≤
      eLpNorm (C • (f : Rd d → ℂ)) 2 (μ d) := by
    refine (eLpNorm_congr_ae (mulBdd_coeFn m hm hC0 hC f)).le.trans ?_
    refine eLpNorm_mono_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [Pi.smul_apply, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC0]
    exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _)
  have h2 : eLpNorm (C • (f : Rd d → ℂ)) 2 (μ d) = ENNReal.ofReal C * eLpNorm f 2 (μ d) := by
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hC0]
  rw [h2] at h1
  have htop : ENNReal.ofReal C * eLpNorm f 2 (μ d) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)
  calc
    (eLpNorm (mulBdd m hm hC0 hC f) 2 (μ d)).toReal
        ≤ (ENNReal.ofReal C * eLpNorm f 2 (μ d)).toReal := ENNReal.toReal_mono htop h1
    _ = C * (eLpNorm f 2 (μ d)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0]

private noncomputable def mulBddCLM {d : ℕ} (m : Rd d → ℂ) (hm : AEStronglyMeasurable m (μ d))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ ξ, ‖m ξ‖ ≤ C) : L2Rd d →L[ℂ] L2Rd d :=
  LinearMap.mkContinuous
    { toFun := mulBdd m hm hC0 hC
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [mulBdd_coeFn m hm hC0 hC (f + g), mulBdd_coeFn m hm hC0 hC f,
          mulBdd_coeFn m hm hC0 hC g, Lp.coeFn_add f g,
          Lp.coeFn_add (mulBdd m hm hC0 hC f) (mulBdd m hm hC0 hC g)] with ξ h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h4 h5 ⊢
        rw [h1, h4, h5, h2, h3, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [mulBdd_coeFn m hm hC0 hC (c • f), mulBdd_coeFn m hm hC0 hC f,
          Lp.coeFn_smul c f, Lp.coeFn_smul c (mulBdd m hm hC0 hC f)] with ξ h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h3 h4 ⊢
        rw [h1, h3, h4, h2]; ring }
    C (norm_mulBdd_le m hm hC0 hC)

private lemma mulBddCLM_coeFn {d : ℕ} (m : Rd d → ℂ) (hm : AEStronglyMeasurable m (μ d))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ ξ, ‖m ξ‖ ≤ C) (f : L2Rd d) :
    (mulBddCLM m hm hC0 hC f : Rd d → ℂ) =ᵐ[μ d] fun ξ => m ξ * f ξ :=
  mulBdd_coeFn m hm hC0 hC f

/-- Pointwise complex conjugation on `L2Rd d`. -/
private noncomputable def conjL2 {d : ℕ} (f : L2Rd d) : L2Rd d :=
  ((Lp.memLp f).mono
    (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun ξ => by simp)).toLp _

private lemma conjL2_coeFn {d : ℕ} (f : L2Rd d) :
    (conjL2 f : Rd d → ℂ) =ᵐ[μ d] fun ξ => star (f ξ) :=
  MemLp.coeFn_toLp _

private lemma norm_conjL2 {d : ℕ} (f : L2Rd d) : ‖conjL2 f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine (eLpNorm_congr_ae (conjL2_coeFn f)).trans ?_
  exact eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun ξ => by simp)

private lemma conjL2_add {d : ℕ} (f g : L2Rd d) : conjL2 (f + g) = conjL2 f + conjL2 g := by
  apply Lp.ext
  filter_upwards [conjL2_coeFn (f + g), conjL2_coeFn f, conjL2_coeFn g,
    Lp.coeFn_add f g, Lp.coeFn_add (conjL2 f) (conjL2 g)] with ξ h1 h2 h3 h4 h5
  simp only [Pi.add_apply] at h4 h5 ⊢
  rw [h1, h4, h5, h2, h3, star_add]

private lemma conjL2_smul {d : ℕ} (c : ℂ) (f : L2Rd d) :
    conjL2 (c • f) = star c • conjL2 f := by
  apply Lp.ext
  filter_upwards [conjL2_coeFn (c • f), conjL2_coeFn f,
    Lp.coeFn_smul c f, Lp.coeFn_smul (star c) (conjL2 f)] with ξ h1 h2 h3 h4
  simp only [Pi.smul_apply, smul_eq_mul] at h3 h4 ⊢
  rw [h1, h3, h4, h2, star_mul']

/-- Continuous `ℂ`-bilinear pairing `(a, b) ↦ ∫ a(ξ) b(ξ) dξ = ⟪conj a, b⟫`. -/
private noncomputable def pairBCLM {d : ℕ} : L2Rd d →L[ℂ] L2Rd d →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun a b : L2Rd d => ⟪conjL2 a, b⟫_ℂ)
      (fun a₁ a₂ b => by rw [conjL2_add, inner_add_left])
      (fun c a b => by rw [conjL2_smul, inner_smul_left]; simp)
      (fun a b₁ b₂ => inner_add_right _ _ _)
      (fun c a b => inner_smul_right _ _ _))
    1
    (fun a b => by
      simp only [LinearMap.mk₂_apply, one_mul]
      calc ‖⟪conjL2 a, b⟫_ℂ‖ ≤ ‖conjL2 a‖ * ‖b‖ := norm_inner_le_norm _ _
        _ = ‖a‖ * ‖b‖ := by rw [norm_conjL2])

private lemma pairBCLM_eq_integral {d : ℕ} (a b : L2Rd d) :
    pairBCLM a b = ∫ ξ : Rd d, a ξ * b ξ ∂(μ d) := by
  change ⟪conjL2 a, b⟫_ℂ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [conjL2_coeFn a] with ξ hξ
  rw [hξ, RCLike.inner_apply]
  simp [mul_comm]

private lemma norm_pairBCLM_le {d : ℕ} (a b : L2Rd d) :
    ‖pairBCLM a b‖ ≤ ‖a‖ * ‖b‖ := by
  change ‖⟪conjL2 a, b⟫_ℂ‖ ≤ _
  calc ‖⟪conjL2 a, b⟫_ℂ‖ ≤ ‖conjL2 a‖ * ‖b‖ := norm_inner_le_norm _ _
    _ = ‖a‖ * ‖b‖ := by rw [norm_conjL2]

/-- Frequency cutoff projection onto `closedBall 0 R`. -/
private lemma aestronglyMeasurable_indicator_closedBall {d : ℕ} (R : ℝ) {f : Rd d → ℂ}
    (hf : Continuous f) :
    AEStronglyMeasurable (Set.indicator (closedBall (0 : Rd d) R) f) (μ d) :=
  (hf.measurable.indicator measurableSet_closedBall).aestronglyMeasurable

private noncomputable def projBall {d : ℕ} (R : ℝ) : L2Rd d →L[ℂ] L2Rd d :=
  mulBddCLM (Set.indicator (closedBall (0 : Rd d) R) (fun _ => (1 : ℂ)))
    (aestronglyMeasurable_indicator_closedBall R continuous_const)
    zero_le_one
    (fun ξ => by
      by_cases h : ξ ∈ closedBall (0 : Rd d) R <;> simp [Set.indicator, h])

private lemma projBall_coeFn {d : ℕ} (R : ℝ) (u : L2Rd d) :
    (projBall R u : Rd d → ℂ) =ᵐ[μ d]
      fun ξ => Set.indicator (closedBall (0 : Rd d) R) (fun _ => (1 : ℂ)) ξ * u ξ :=
  mulBddCLM_coeFn _ _ _ _ u

private lemma norm_projBall_le {d : ℕ} (R : ℝ) (u : L2Rd d) : ‖projBall R u‖ ≤ ‖u‖ := by
  unfold projBall mulBddCLM
  simpa using norm_mulBdd_le _ (aestronglyMeasurable_indicator_closedBall R continuous_const)
    zero_le_one
    (fun ξ => by by_cases h : ξ ∈ closedBall (0 : Rd d) R <;> simp [Set.indicator, h]) u

/-- Truncated weighted operator `u ↦ 1_{B_M} * w^{s/2} * u`. -/
private noncomputable def truncWeight {d : ℕ} (M s : ℝ) (hs : 0 ≤ s) : L2Rd d →L[ℂ] L2Rd d :=
  mulBddCLM
    (Set.indicator (closedBall (0 : Rd d) M) (fun ξ => ((w ξ ^ (s / 2) : ℝ) : ℂ)))
    (aestronglyMeasurable_indicator_closedBall M
      (Complex.continuous_ofReal.comp
        (continuous_w.rpow_const (fun ξ => Or.inl (w_pos ξ).ne'))))
    (C := (1 + M ^ 2) ^ (s / 2))
    (Real.rpow_nonneg (by linarith [sq_nonneg M]) (s / 2))
    (fun ξ => by
      by_cases h : ξ ∈ closedBall (0 : Rd d) M
      · simp only [Set.indicator_of_mem h, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (w_pos ξ).le _)]
        exact Real.rpow_le_rpow (w_pos ξ).le (w_le_of_mem_closedBall h) (by linarith)
      · simp only [Set.indicator_of_notMem h, norm_zero]
        exact Real.rpow_nonneg (by linarith [sq_nonneg M]) (s / 2))

private lemma truncWeight_coeFn {d : ℕ} (M s : ℝ) (hs : 0 ≤ s) (u : L2Rd d) :
    (truncWeight M s hs u : Rd d → ℂ) =ᵐ[μ d]
      fun ξ => Set.indicator (closedBall (0 : Rd d) M) (fun ξ => ((w ξ ^ (s / 2) : ℝ) : ℂ)) ξ * u ξ :=
  mulBddCLM_coeFn _ _ _ _ u

/-- Complex exponential multiplier family `z ↦ 1_{B_R} * w^{α z + β} * u` in `L2Rd d`. -/
private lemma norm_indicator_wpow_le {d : ℕ} (R : ℝ) (z : ℂ) (ξ : Rd d) :
    ‖Set.indicator (closedBall (0 : Rd d) R) (wpow z) ξ‖ ≤ (1 + R ^ 2) ^ |z.re| := by
  have hR : 1 ≤ 1 + R ^ 2 := by linarith [sq_nonneg R]
  by_cases h : ξ ∈ closedBall (0 : Rd d) R
  · rw [Set.indicator_of_mem h, norm_wpow]
    calc
      w ξ ^ z.re ≤ w ξ ^ |z.re| := Real.rpow_le_rpow_of_exponent_le (w_ge_one ξ) (le_abs_self _)
      _ ≤ (1 + R ^ 2) ^ |z.re| := Real.rpow_le_rpow (w_pos ξ).le (w_le_of_mem_closedBall h) (abs_nonneg _)
  · rw [Set.indicator_of_notMem h, norm_zero]
    exact Real.rpow_nonneg (by linarith) _

private noncomputable def expFamily {d : ℕ} (R α β : ℝ) (u : L2Rd d) (z : ℂ) : L2Rd d :=
  mulBdd
    (Set.indicator (closedBall (0 : Rd d) R) (wpow ((α : ℂ) * z + (β : ℂ))))
    (aestronglyMeasurable_indicator_closedBall R (continuous_wpow _))
    (Real.rpow_nonneg (by linarith [sq_nonneg R]) _)
    (norm_indicator_wpow_le R _)
    u

private noncomputable def expFamilyDeriv {d : ℕ} (R α β : ℝ) (u : L2Rd d) (z : ℂ) : L2Rd d :=
  mulBdd
    (Set.indicator (closedBall (0 : Rd d) R)
      (fun ξ => ((α * Real.log (w ξ) : ℝ) : ℂ) * wpow ((α : ℂ) * z + (β : ℂ)) ξ))
    (aestronglyMeasurable_indicator_closedBall R
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_w.log (fun ξ => (w_pos ξ).ne')))).mul
        (continuous_wpow _)))
    (C := |α| * Real.log (1 + R ^ 2) * (1 + R ^ 2) ^ |((α : ℂ) * z + (β : ℂ)).re|)
    (mul_nonneg (mul_nonneg (abs_nonneg α) (Real.log_nonneg (by linarith [sq_nonneg R])))
      (Real.rpow_nonneg (by linarith [sq_nonneg R]) _))
    (fun ξ => by
      have hR : 1 ≤ 1 + R ^ 2 := by linarith [sq_nonneg R]
      by_cases h : ξ ∈ closedBall (0 : Rd d) R
      · rw [Set.indicator_of_mem h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (log_w_nonneg ξ)]
        have hlog : Real.log (w ξ) ≤ Real.log (1 + R ^ 2) :=
          Real.log_le_log (w_pos ξ) (w_le_of_mem_closedBall h)
        have hw : ‖wpow ((α : ℂ) * z + (β : ℂ)) ξ‖ ≤ (1 + R ^ 2) ^ |((α : ℂ) * z + (β : ℂ)).re| := by
          simpa [Set.indicator_of_mem h] using norm_indicator_wpow_le R ((α : ℂ) * z + (β : ℂ)) ξ
        exact mul_le_mul (mul_le_mul_of_nonneg_left hlog (abs_nonneg α)) hw (norm_nonneg _)
          (mul_nonneg (abs_nonneg α) (Real.log_nonneg hR))
      · rw [Set.indicator_of_notMem h, norm_zero]
        exact mul_nonneg (mul_nonneg (abs_nonneg α) (Real.log_nonneg hR))
          (Real.rpow_nonneg (by linarith) _))
    u

private lemma expFamily_coeFn {d : ℕ} (R α β : ℝ) (u : L2Rd d) (z : ℂ) :
    (expFamily R α β u z : Rd d → ℂ) =ᵐ[μ d]
      fun ξ => Set.indicator (closedBall (0 : Rd d) R) (wpow ((α : ℂ) * z + (β : ℂ))) ξ * u ξ :=
  mulBdd_coeFn _ _ _ _ u

private lemma expFamilyDeriv_coeFn {d : ℕ} (R α β : ℝ) (u : L2Rd d) (z : ℂ) :
    (expFamilyDeriv R α β u z : Rd d → ℂ) =ᵐ[μ d]
      fun ξ => Set.indicator (closedBall (0 : Rd d) R)
        (fun ξ => ((α * Real.log (w ξ) : ℝ) : ℂ) * wpow ((α : ℂ) * z + (β : ℂ)) ξ) ξ * u ξ :=
  mulBdd_coeFn _ _ _ _ u

private lemma hasDerivAt_expFamily {d : ℕ} (R α β : ℝ) (u : L2Rd d) (z : ℂ) :
    HasDerivAt (expFamily R α β u) (expFamilyDeriv R α β u z) z := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  set M : ℝ := |α| * Real.log (1 + R ^ 2)
  have hR1 : 1 ≤ 1 + R ^ 2 := by linarith [sq_nonneg R]
  have hM0 : 0 ≤ M := mul_nonneg (abs_nonneg α) (Real.log_nonneg hR1)
  set K : ℝ := (1 + R ^ 2) ^ |((α : ℂ) * z + (β : ℂ)).re|
  have hK0 : 0 ≤ K := Real.rpow_nonneg (by linarith) _
  have hbound : ∀ᶠ h : ℂ in 𝓝 0,
      ‖expFamily R α β u (z + h) - expFamily R α β u z - h • expFamilyDeriv R α β u z‖ ≤
        (K * M ^ 2 * ‖u‖) * ‖h‖ ^ 2 := by
    have hball : Metric.ball (0 : ℂ) (1 / (M + 1)) ∈ 𝓝 (0 : ℂ) :=
      Metric.ball_mem_nhds 0 (by positivity)
    filter_upwards [hball] with h hh
    have hh_lt : ‖h‖ < 1 / (M + 1) := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have hM_le : ‖h‖ * M ≤ 1 := by
      have h1 : ‖h‖ * (M + 1) < 1 := (lt_div_iff₀ (by linarith)).1 hh_lt
      nlinarith [norm_nonneg h]
    let diff : L2Rd d :=
      expFamily R α β u (z + h) - expFamily R α β u z - h • expFamilyDeriv R α β u z
    have hcoe : (diff : Rd d → ℂ) =ᵐ[μ d] fun ξ =>
        Set.indicator (closedBall (0 : Rd d) R)
          (fun ξ => (wpow ((α : ℂ) * (z + h) + (β : ℂ)) ξ - wpow ((α : ℂ) * z + (β : ℂ)) ξ -
            h * (((α * Real.log (w ξ) : ℝ) : ℂ) * wpow ((α : ℂ) * z + (β : ℂ)) ξ))) ξ * u ξ := by
      filter_upwards [Lp.coeFn_sub (expFamily R α β u (z + h) - expFamily R α β u z)
          (h • expFamilyDeriv R α β u z),
        Lp.coeFn_sub (expFamily R α β u (z + h)) (expFamily R α β u z),
        Lp.coeFn_smul h (expFamilyDeriv R α β u z),
        expFamily_coeFn R α β u (z + h), expFamily_coeFn R α β u z,
        expFamilyDeriv_coeFn R α β u z]
        with ξ h1 h2 h3 h4 h5 h6
      simp only [diff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
      rw [h1, h2, h3, h4, h5, h6]
      by_cases hmem : ξ ∈ closedBall (0 : Rd d) R
      · simp only [Set.indicator_of_mem hmem]; ring
      · simp only [Set.indicator_of_notMem hmem]; ring
    have hpt : ∀ ξ : Rd d,
        ‖Set.indicator (closedBall (0 : Rd d) R)
          (fun ξ => (wpow ((α : ℂ) * (z + h) + (β : ℂ)) ξ - wpow ((α : ℂ) * z + (β : ℂ)) ξ -
            h * (((α * Real.log (w ξ) : ℝ) : ℂ) * wpow ((α : ℂ) * z + (β : ℂ)) ξ))) ξ‖ ≤
          K * M ^ 2 * ‖h‖ ^ 2 := by
      intro ξ
      by_cases hmem : ξ ∈ closedBall (0 : Rd d) R
      · rw [Set.indicator_of_mem hmem]
        set x : ℂ := ((α : ℂ) * z + (β : ℂ)) * (Real.log (w ξ) : ℂ)
        set δ : ℂ := h * ((α * Real.log (w ξ) : ℝ) : ℂ)
        have hδ_norm : ‖δ‖ ≤ ‖h‖ * M := by
          simp only [δ, M, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (log_w_nonneg ξ)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.log_le_log (w_pos ξ) (w_le_of_mem_closedBall hmem))
              (abs_nonneg α)) (norm_nonneg h)
        have hδ1 : ‖δ‖ ≤ 1 := hδ_norm.trans hM_le
        have hrew : wpow ((α : ℂ) * (z + h) + (β : ℂ)) ξ - wpow ((α : ℂ) * z + (β : ℂ)) ξ -
            h * (((α * Real.log (w ξ) : ℝ) : ℂ) * wpow ((α : ℂ) * z + (β : ℂ)) ξ) =
            Complex.exp (x + δ) - Complex.exp x - δ • Complex.exp x := by
          simp only [wpow, x, δ, smul_eq_mul, Complex.ofReal_mul]
          congr 1; · congr 1; congr 1; ring
          · ring
        rw [hrew]
        have hexp_le : ‖Complex.exp x‖ ≤ K := by
          have : Complex.exp x = wpow ((α : ℂ) * z + (β : ℂ)) ξ := rfl
          rw [this]
          simpa [K, Set.indicator_of_mem hmem] using norm_indicator_wpow_le R ((α : ℂ) * z + (β : ℂ)) ξ
        calc
          ‖Complex.exp (x + δ) - Complex.exp x - δ • Complex.exp x‖
              ≤ ‖Complex.exp x‖ * ‖δ‖ ^ 2 := Complex.exp_bound_sq x δ hδ1
          _ ≤ K * (‖h‖ * M) ^ 2 :=
              mul_le_mul hexp_le (pow_le_pow_left₀ (norm_nonneg _) hδ_norm 2) (sq_nonneg _) hK0
          _ = K * M ^ 2 * ‖h‖ ^ 2 := by ring
      · rw [Set.indicator_of_notMem hmem, norm_zero]
        positivity
    change ‖diff‖ ≤ _
    rw [Lp.norm_def, Lp.norm_def]
    have hC0 : 0 ≤ K * M ^ 2 * ‖h‖ ^ 2 := by positivity
    have h1 : eLpNorm diff 2 (μ d) ≤ eLpNorm ((K * M ^ 2 * ‖h‖ ^ 2) • (u : Rd d → ℂ)) 2 (μ d) := by
      refine (eLpNorm_congr_ae hcoe).le.trans ?_
      refine eLpNorm_mono_ae (Filter.Eventually.of_forall fun ξ => ?_)
      rw [Pi.smul_apply, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC0]
      exact mul_le_mul_of_nonneg_right (hpt ξ) (norm_nonneg _)
    have h2 : eLpNorm ((K * M ^ 2 * ‖h‖ ^ 2) • (u : Rd d → ℂ)) 2 (μ d) =
        ENNReal.ofReal (K * M ^ 2 * ‖h‖ ^ 2) * eLpNorm u 2 (μ d) := by
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hC0]
    rw [h2] at h1
    have htop : ENNReal.ofReal (K * M ^ 2 * ‖h‖ ^ 2) * eLpNorm u 2 (μ d) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)
    calc
      (eLpNorm diff 2 (μ d)).toReal
          ≤ (ENNReal.ofReal (K * M ^ 2 * ‖h‖ ^ 2) * eLpNorm u 2 (μ d)).toReal :=
          ENNReal.toReal_mono htop h1
      _ = K * M ^ 2 * ‖h‖ ^ 2 * (eLpNorm u 2 (μ d)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0]
      _ = (K * M ^ 2 * (eLpNorm u 2 (μ d)).toReal) * ‖h‖ ^ 2 := by ring
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set A : ℝ := K * M ^ 2 * ‖u‖
  have hA0 : 0 ≤ A := by positivity
  have hball2 : Metric.ball (0 : ℂ) (c / (A + 1)) ∈ 𝓝 (0 : ℂ) :=
    Metric.ball_mem_nhds 0 (by positivity)
  filter_upwards [hbound, hball2] with h hb1 hb2
  have hh_lt : ‖h‖ < c / (A + 1) := by simpa [Metric.mem_ball, dist_zero_right] using hb2
  have hAh : A * ‖h‖ ≤ c := by
    have h1 : ‖h‖ * (A + 1) < c := (lt_div_iff₀ (by linarith)).1 hh_lt
    nlinarith [norm_nonneg h]
  calc
    ‖expFamily R α β u (z + h) - expFamily R α β u z - h • expFamilyDeriv R α β u z‖
        ≤ A * ‖h‖ ^ 2 := hb1
    _ = (A * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hAh (norm_nonneg h)

private lemma differentiable_expFamily {d : ℕ} (R α β : ℝ) (u : L2Rd d) :
    Differentiable ℂ (expFamily R α β u) :=
  fun z => (hasDerivAt_expFamily R α β u z).differentiableAt

/-- `projBall R` fixes `expFamily R α β u z`. -/
private lemma projBall_expFamily {d : ℕ} (R α β : ℝ) (u : L2Rd d) (z : ℂ) :
    projBall R (expFamily R α β u z) = expFamily R α β u z := by
  apply Lp.ext
  filter_upwards [projBall_coeFn R (expFamily R α β u z),
    expFamily_coeFn R α β u z] with ξ h1 h2
  rw [h1, h2]
  by_cases hmem : ξ ∈ closedBall (0 : Rd d) R
  · simp [Set.indicator_of_mem hmem]
  · simp [Set.indicator_of_notMem hmem]

/-- `projBall R u` belongs to `MemW s` for every `s ≥ 0`, with bound `(1 + R^2)^(s/2) * ‖u‖`. -/
private lemma memW_projBall {d : ℕ} (R s : ℝ) (hs : 0 ≤ s) (u : L2Rd d) :
    MemW s (projBall R u) ∧ normW s (projBall R u) ≤ (1 + R ^ 2) ^ (s / 2) * ‖u‖ := by
  have hR0 : 0 ≤ (1 + R ^ 2) ^ (s / 2) := Real.rpow_nonneg (by linarith [sq_nonneg R]) _
  have hmeas : AEStronglyMeasurable (fun ξ : Rd d => (w ξ ^ (s / 2) : ℝ) • projBall R u ξ) (μ d) :=
    (continuous_w.rpow_const (fun ξ => Or.inl (w_pos ξ).ne')).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable _)
  have hae : ∀ᵐ ξ ∂(μ d),
      ‖(w ξ ^ (s / 2) : ℝ) • projBall R u ξ‖ ≤ ‖(((1 + R ^ 2) ^ (s / 2) : ℝ) • (u : Rd d → ℂ)) ξ‖ := by
    filter_upwards [projBall_coeFn R u] with ξ hξ
    rw [hξ]
    by_cases hmem : ξ ∈ closedBall (0 : Rd d) R
    · simp only [Pi.smul_apply, Set.indicator_of_mem hmem, one_mul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (w_pos ξ).le _), abs_of_nonneg hR0]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (w_pos ξ).le (w_le_of_mem_closedBall hmem) (by linarith))
        (norm_nonneg _)
    · simp only [Pi.smul_apply, Set.indicator_of_notMem hmem, zero_mul, smul_zero, norm_zero]
      exact norm_nonneg _
  have hmemW : MemW s (projBall R u) := ((Lp.memLp u).const_smul ((1 + R ^ 2) ^ (s / 2))).mono hmeas hae
  refine ⟨hmemW, ?_⟩
  unfold normW
  rw [Lp.norm_def]
  have h1 : eLpNorm (fun ξ : Rd d => (w ξ ^ (s / 2) : ℝ) • projBall R u ξ) 2 (μ d) ≤
      ENNReal.ofReal ((1 + R ^ 2) ^ (s / 2)) * eLpNorm u 2 (μ d) := by
    calc
      eLpNorm (fun ξ : Rd d => (w ξ ^ (s / 2) : ℝ) • projBall R u ξ) 2 (μ d)
          ≤ eLpNorm (((1 + R ^ 2) ^ (s / 2) : ℝ) • (u : Rd d → ℂ)) 2 (μ d) :=
          eLpNorm_mono_ae hae
      _ = ENNReal.ofReal ((1 + R ^ 2) ^ (s / 2)) * eLpNorm u 2 (μ d) := by
          rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hR0]
  have htop : ENNReal.ofReal ((1 + R ^ 2) ^ (s / 2)) * eLpNorm u 2 (μ d) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)
  calc
    (eLpNorm (fun ξ : Rd d => (w ξ ^ (s / 2) : ℝ) • projBall R u ξ) 2 (μ d)).toReal
        ≤ (ENNReal.ofReal ((1 + R ^ 2) ^ (s / 2)) * eLpNorm u 2 (μ d)).toReal :=
        ENNReal.toReal_mono htop h1
    _ = (1 + R ^ 2) ^ (s / 2) * (eLpNorm u 2 (μ d)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR0]

/-- When `Re(α z + β) = -s / 2`, `expFamily R α β u z` has `s`-Sobolev norm at most `‖u‖`. -/
private lemma memW_expFamily_of_re_eq {d : ℕ} (R α β s : ℝ) (u : L2Rd d) (z : ℂ)
    (hre : ((α : ℂ) * z + (β : ℂ)).re = -(s / 2)) :
    MemW s (expFamily R α β u z) ∧ normW s (expFamily R α β u z) ≤ ‖u‖ := by
  have hmeas : AEStronglyMeasurable
      (fun ξ : Rd d => (w ξ ^ (s / 2) : ℝ) • expFamily R α β u z ξ) (μ d) :=
    (continuous_w.rpow_const (fun ξ => Or.inl (w_pos ξ).ne')).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable _)
  have hae : ∀ᵐ ξ ∂(μ d),
      ‖(w ξ ^ (s / 2) : ℝ) • expFamily R α β u z ξ‖ ≤ ‖u ξ‖ := by
    filter_upwards [expFamily_coeFn R α β u z] with ξ hξ
    rw [hξ]
    by_cases hmem : ξ ∈ closedBall (0 : Rd d) R
    · rw [Set.indicator_of_mem hmem, norm_smul, norm_mul, norm_wpow, hre,
        Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (w_pos ξ).le _), ← mul_assoc,
        ← Real.rpow_add (w_pos ξ), add_neg_cancel, Real.rpow_zero, one_mul]
    · simp [Set.indicator_of_notMem hmem]
  refine ⟨(Lp.memLp u).mono hmeas hae, ?_⟩
  unfold normW
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_mono_ae hae)

/-- On the boundary where `Re(α z + β) = s / 2`, the bilinear pairing against `g ∈ MemW s`
is bounded by `‖v‖ * normW s g`. -/
private lemma norm_pairBCLM_expFamily_le {d : ℕ} (R α β s : ℝ) (v g : L2Rd d)
    (hg : MemW s g) (z : ℂ) (hre : ((α : ℂ) * z + (β : ℂ)).re = s / 2) :
    ‖pairBCLM (expFamily R α β (conjL2 v) z) g‖ ≤ ‖v‖ * normW s g := by
  let t : ℝ := ((α : ℂ) * z + (β : ℂ)).im
  let phase : L2Rd d := mulBdd
    (Set.indicator (closedBall (0 : Rd d) R) (wpow ((t : ℂ) * Complex.I)))
    (aestronglyMeasurable_indicator_closedBall R (continuous_wpow _))
    zero_le_one
    (fun ξ => by
      by_cases hmem : ξ ∈ closedBall (0 : Rd d) R
      · rw [Set.indicator_of_mem hmem, norm_wpow]
        simp [Real.rpow_zero]
      · simp [Set.indicator_of_notMem hmem])
    (conjL2 v)
  have hphase_coe : (phase : Rd d → ℂ) =ᵐ[μ d]
      fun ξ => Set.indicator (closedBall (0 : Rd d) R) (wpow ((t : ℂ) * Complex.I)) ξ * (conjL2 v) ξ :=
    mulBdd_coeFn _ _ _ _ (conjL2 v)
  let wg : L2Rd d := hg.toLp _
  have heq : pairBCLM (expFamily R α β (conjL2 v) z) g = pairBCLM phase wg := by
    rw [pairBCLM_eq_integral, pairBCLM_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [expFamily_coeFn R α β (conjL2 v) z, hphase_coe,
      MemLp.coeFn_toLp hg] with ξ h1 h2 h3
    rw [h1, h2, h3]
    by_cases hmem : ξ ∈ closedBall (0 : Rd d) R
    · simp only [Set.indicator_of_mem hmem, Complex.real_smul]
      have hz_split : (α : ℂ) * z + (β : ℂ) = ((s / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
        apply Complex.ext
        · simp [hre]
        · simp [t]
      rw [hz_split, wpow_add, wpow_ofReal]
      ring
    · simp [Set.indicator_of_notMem hmem]
  rw [heq]
  have hphase : ‖phase‖ ≤ ‖v‖ := by
    have h1 : ‖phase‖ ≤ 1 * ‖conjL2 v‖ := norm_mulBdd_le _ _ _ _ (conjL2 v)
    simpa [norm_conjL2] using h1
  have hwg : ‖wg‖ = normW s g := by
    rw [Lp.norm_def]
    unfold normW
    congr 1
    exact eLpNorm_congr_ae (MemLp.coeFn_toLp hg)
  calc
    ‖pairBCLM phase wg‖ ≤ ‖phase‖ * ‖wg‖ := norm_pairBCLM_le phase wg
    _ ≤ ‖v‖ * normW s g := by rw [hwg]; exact mul_le_mul_of_nonneg_right hphase (normW_nonneg s g)

/-- Core Phragmén-Lindelöf interpolation step on frequency-truncated functions for `C₁, C₂ > 0`. -/
private lemma truncated_interp_bound {d : ℕ} {r₁ r₂ p₁ p₂ θ C₁ C₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (S : L2Rd d →ₗ[ℂ] L2Rd d)
    (hS1 : ∀ u : L2Rd d, MemW r₁ u → MemW r₂ (S u) ∧ normW r₂ (S u) ≤ C₁ * normW r₁ u)
    (hS2 : ∀ u : L2Rd d, MemW p₁ u → MemW p₂ (S u) ∧ normW p₂ (S u) ≤ C₂ * normW p₁ u)
    (R : ℝ) (u v : L2Rd d) :
    ‖pairBCLM (expFamily R ((r₂ - p₂) / 2) (p₂ / 2) (conjL2 v) (θ : ℂ))
        (S (expFamily R (-(r₁ - p₁) / 2) (-p₁ / 2) u (θ : ℂ)))‖ ≤
      C₁ ^ θ * C₂ ^ (1 - θ) * ‖u‖ * ‖v‖ := by
  -- `S ∘ projBall R` is continuous on `L2Rd d` because `projBall R` maps boundedly into `H^{r₁}`.
  let S_R : L2Rd d →L[ℂ] L2Rd d :=
    LinearMap.mkContinuous (S.comp (projBall R).toLinearMap) (C₁ * (1 + R ^ 2) ^ (r₁ / 2))
      (fun f => by
        simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply]
        have hpr := memW_projBall R r₁ hr₁ f
        have hS := hS1 (projBall R f) hpr.1
        calc
          ‖S (projBall R f)‖ ≤ normW r₂ (S (projBall R f)) := norm_le_normW hr₂ hS.1
          _ ≤ C₁ * normW r₁ (projBall R f) := hS.2
          _ ≤ C₁ * ((1 + R ^ 2) ^ (r₁ / 2) * ‖f‖) :=
              mul_le_mul_of_nonneg_left hpr.2 hC₁.le
          _ = C₁ * (1 + R ^ 2) ^ (r₁ / 2) * ‖f‖ := by ring)
  let U : ℂ → L2Rd d := expFamily R (-(r₁ - p₁) / 2) (-p₁ / 2) u
  let V : ℂ → L2Rd d := expFamily R ((r₂ - p₂) / 2) (p₂ / 2) (conjL2 v)
  have hSU : ∀ z : ℂ, S_R (U z) = S (U z) := fun z => by
    change S (projBall R (U z)) = S (U z)
    rw [projBall_expFamily]
  let cscale : ℂ → ℂ := fun z =>
    Complex.exp (-z * (Real.log C₁ : ℂ) - (1 - z) * (Real.log C₂ : ℂ))
  let Φ : ℂ → ℂ := fun z => cscale z * pairBCLM (V z) (S_R (U z))
  have hcscale_norm : ∀ z : ℂ, ‖cscale z‖ = C₁ ^ (-z.re) * C₂ ^ (-(1 - z.re)) := fun z => by
    simp only [cscale, Complex.norm_exp, sub_re, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero,
      sub_zero, one_re, Real.rpow_def_of_pos hC₁, Real.rpow_def_of_pos hC₂, ← Real.exp_add]
    congr 1; ring
  have hΦ_diff : Differentiable ℂ Φ := by
    have h1 : Differentiable ℂ cscale := by
      unfold cscale
      fun_prop
    have h2 : Differentiable ℂ (fun z => pairBCLM (V z)) :=
      pairBCLM.differentiable.comp (differentiable_expFamily R ((r₂ - p₂) / 2) (p₂ / 2) (conjL2 v))
    have h3 : Differentiable ℂ (fun z => S_R (U z)) :=
      S_R.differentiable.comp (differentiable_expFamily R (-(r₁ - p₁) / 2) (-p₁ / 2) u)
    exact h1.mul (h2.clm_apply h3)
  -- Uniform bound on the strip `0 ≤ Re z ≤ 1` for Phragmén-Lindelöf growth condition.
  have hstrip_bdd : ∃ B₀ : ℝ, ∀ z : ℂ, z.re ∈ Set.Ioo (0 : ℝ) 1 → ‖Φ z‖ ≤ B₀ := by
    let B1 : ℝ := max 1 C₁⁻¹ * max 1 C₂⁻¹
    let B2 : ℝ := (1 + R ^ 2) ^ (max r₂ p₂ / 2) * ‖v‖
    let B3 : ℝ := ‖S_R‖ * ((1 + R ^ 2) ^ (max r₁ p₁ / 2) * ‖u‖)
    refine ⟨B1 * (B2 * B3), fun z hz => ?_⟩
    have hR1 : 1 ≤ 1 + R ^ 2 := by linarith [sq_nonneg R]
    have hc1 : C₁ ^ (-z.re) ≤ max 1 C₁⁻¹ := by
      rw [Real.rpow_neg hC₁.le]
      by_cases hle : 1 ≤ C₁
      · exact (inv_le_one_of_one_le₀ (Real.one_le_rpow hle hz.1.le)).trans (le_max_left _ _)
      · push Not at hle
        have hinv : 1 ≤ C₁⁻¹ := one_le_inv₀ hC₁ |>.2 hle.le
        rw [← Real.inv_rpow hC₁.le]
        exact (Real.rpow_le_rpow_of_exponent_le hinv hz.2.le).trans (by simp)
    have hc2 : C₂ ^ (-(1 - z.re)) ≤ max 1 C₂⁻¹ := by
      rw [Real.rpow_neg hC₂.le]
      by_cases hle : 1 ≤ C₂
      · exact (inv_le_one_of_one_le₀ (Real.one_le_rpow hle (by linarith [hz.2]))).trans
          (le_max_left _ _)
      · push Not at hle
        have hinv : 1 ≤ C₂⁻¹ := one_le_inv₀ hC₂ |>.2 hle.le
        rw [← Real.inv_rpow hC₂.le]
        exact (Real.rpow_le_rpow_of_exponent_le hinv (show 1 - z.re ≤ 1 by linarith [hz.1])).trans
          (by simp)
    have hcs : ‖cscale z‖ ≤ B1 := by
      rw [hcscale_norm]
      exact mul_le_mul hc1 hc2 (Real.rpow_nonneg hC₂.le _)
        (le_trans zero_le_one (le_max_left _ _))
    have hV_re : |(((r₂ - p₂) / 2 : ℝ) * z + ((p₂ / 2 : ℝ) : ℂ)).re| ≤ max r₂ p₂ / 2 := by
      have hval : (((r₂ - p₂) / 2 : ℝ) * z + ((p₂ / 2 : ℝ) : ℂ)).re =
          (z.re * r₂ + (1 - z.re) * p₂) / 2 := by simp; ring
      rw [hval, abs_of_nonneg (by nlinarith [hz.1, hz.2, hr₂, hp₂])]
      have h1 : z.re * r₂ ≤ z.re * max r₂ p₂ :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hz.1.le
      have h2 : (1 - z.re) * p₂ ≤ (1 - z.re) * max r₂ p₂ :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith [hz.2])
      linarith
    have hU_re : |(((-(r₁ - p₁) / 2 : ℝ) : ℂ) * z + ((-p₁ / 2 : ℝ) : ℂ)).re| ≤ max r₁ p₁ / 2 := by
      have hval : (((-(r₁ - p₁) / 2 : ℝ) : ℂ) * z + ((-p₁ / 2 : ℝ) : ℂ)).re =
          -((z.re * r₁ + (1 - z.re) * p₁) / 2) := by simp; ring
      rw [hval, abs_neg, abs_of_nonneg (by nlinarith [hz.1, hz.2, hr₁, hp₁])]
      have h1 : z.re * r₁ ≤ z.re * max r₁ p₁ :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hz.1.le
      have h2 : (1 - z.re) * p₁ ≤ (1 - z.re) * max r₁ p₁ :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith [hz.2])
      linarith
    have hVn : ‖V z‖ ≤ B2 := by
      calc ‖V z‖ ≤ (1 + R ^ 2) ^ |(((r₂ - p₂) / 2 : ℝ) * z + ((p₂ / 2 : ℝ) : ℂ)).re| * ‖conjL2 v‖ :=
            norm_mulBdd_le _ _ _ _ (conjL2 v)
        _ = (1 + R ^ 2) ^ |(((r₂ - p₂) / 2 : ℝ) * z + ((p₂ / 2 : ℝ) : ℂ)).re| * ‖v‖ := by
            rw [norm_conjL2]
        _ ≤ (1 + R ^ 2) ^ (max r₂ p₂ / 2) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hR1 hV_re) (norm_nonneg v)
    have hUn : ‖U z‖ ≤ (1 + R ^ 2) ^ (max r₁ p₁ / 2) * ‖u‖ := by
      calc ‖U z‖ ≤ (1 + R ^ 2) ^ |(((-(r₁ - p₁) / 2 : ℝ) : ℂ) * z + ((-p₁ / 2 : ℝ) : ℂ)).re| * ‖u‖ :=
            norm_mulBdd_le _ _ _ _ u
        _ ≤ (1 + R ^ 2) ^ (max r₁ p₁ / 2) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hR1 hU_re) (norm_nonneg u)
    have hSUn : ‖S_R (U z)‖ ≤ B3 :=
      (S_R.le_opNorm (U z)).trans (mul_le_mul_of_nonneg_left hUn (norm_nonneg S_R))
    calc
      ‖Φ z‖ = ‖cscale z‖ * ‖pairBCLM (V z) (S_R (U z))‖ := norm_mul _ _
      _ ≤ B1 * (‖V z‖ * ‖S_R (U z)‖) :=
          mul_le_mul hcs (norm_pairBCLM_le _ _) (norm_nonneg _)
            (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
              (le_trans zero_le_one (le_max_left _ _)))
      _ ≤ B1 * (B2 * B3) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hVn hSUn (norm_nonneg _)
              (mul_nonneg (Real.rpow_nonneg (by linarith) _) (norm_nonneg v)))
            (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
              (le_trans zero_le_one (le_max_left _ _)))
  have hB : ∃ c < π / (1 - 0), ∃ B : ℝ,
      Φ =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (0 : ℝ) 1)]
        fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
    obtain ⟨B₀, hB₀⟩ := hstrip_bdd
    refine ⟨0, by simp [Real.pi_pos], 0, ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨max B₀ 0, ?_⟩
    filter_upwards [Filter.eventually_inf_principal.2 (Filter.Eventually.of_forall fun z hz => hB₀ z hz)]
      with z hz
    simpa using hz.trans (le_max_left B₀ 0)
  -- Boundary bound on `Re z = 0`.
  have hle_0 : ∀ z : ℂ, z.re = 0 → ‖Φ z‖ ≤ ‖u‖ * ‖v‖ := by
    intro z hz
    have hU_re : (((-(r₁ - p₁) / 2 : ℝ) : ℂ) * z + ((-p₁ / 2 : ℝ) : ℂ)).re = -(p₁ / 2) := by
      simp [hz]; ring
    have hV_re : (((r₂ - p₂) / 2 : ℝ) * z + ((p₂ / 2 : ℝ) : ℂ)).re = p₂ / 2 := by
      simp [hz]
    have hUm := memW_expFamily_of_re_eq R (-(r₁ - p₁) / 2) (-p₁ / 2) p₁ u z hU_re
    have hS := hS2 (U z) hUm.1
    have hpair := norm_pairBCLM_expFamily_le R ((r₂ - p₂) / 2) (p₂ / 2) p₂ v (S (U z)) hS.1 z hV_re
    have hcs : ‖cscale z‖ = C₂⁻¹ := by
      rw [hcscale_norm, hz]; simp [Real.rpow_neg_one]
    calc
      ‖Φ z‖ = ‖cscale z‖ * ‖pairBCLM (V z) (S (U z))‖ := by rw [norm_mul, hSU]
      _ ≤ C₂⁻¹ * (‖v‖ * normW p₂ (S (U z))) := by
          rw [hcs]; exact mul_le_mul_of_nonneg_left hpair (inv_nonneg.2 hC₂.le)
      _ ≤ C₂⁻¹ * (‖v‖ * (C₂ * normW p₁ (U z))) := by
          gcongr; exact hS.2
      _ ≤ C₂⁻¹ * (‖v‖ * (C₂ * ‖u‖)) := by
          gcongr; exact hUm.2
      _ = ‖u‖ * ‖v‖ := by field_simp [hC₂.ne']
  -- Boundary bound on `Re z = 1`.
  have hle_1 : ∀ z : ℂ, z.re = 1 → ‖Φ z‖ ≤ ‖u‖ * ‖v‖ := by
    intro z hz
    have hU_re : (((-(r₁ - p₁) / 2 : ℝ) : ℂ) * z + ((-p₁ / 2 : ℝ) : ℂ)).re = -(r₁ / 2) := by
      simp [hz]; ring
    have hV_re : (((r₂ - p₂) / 2 : ℝ) * z + ((p₂ / 2 : ℝ) : ℂ)).re = r₂ / 2 := by
      simp [hz]; ring
    have hUm := memW_expFamily_of_re_eq R (-(r₁ - p₁) / 2) (-p₁ / 2) r₁ u z hU_re
    have hS := hS1 (U z) hUm.1
    have hpair := norm_pairBCLM_expFamily_le R ((r₂ - p₂) / 2) (p₂ / 2) r₂ v (S (U z)) hS.1 z hV_re
    have hcs : ‖cscale z‖ = C₁⁻¹ := by
      rw [hcscale_norm, hz]; simp [Real.rpow_neg_one]
    calc
      ‖Φ z‖ = ‖cscale z‖ * ‖pairBCLM (V z) (S (U z))‖ := by rw [norm_mul, hSU]
      _ ≤ C₁⁻¹ * (‖v‖ * normW r₂ (S (U z))) := by
          rw [hcs]; exact mul_le_mul_of_nonneg_left hpair (inv_nonneg.2 hC₁.le)
      _ ≤ C₁⁻¹ * (‖v‖ * (C₁ * normW r₁ (U z))) := by
          gcongr; exact hS.2
      _ ≤ C₁⁻¹ * (‖v‖ * (C₁ * ‖u‖)) := by
          gcongr; exact hUm.2
      _ = ‖u‖ * ‖v‖ := by field_simp [hC₁.ne']
  -- Apply Phragmén-Lindelöf at `z = θ`.
  have hPL := PhragmenLindelof.vertical_strip (a := 0) (b := 1) (z := (θ : ℂ))
    hΦ_diff.diffContOnCl hB hle_0 hle_1 (by simpa using hθ0) (by simpa using hθ1)
  have hcsθ : ‖cscale (θ : ℂ)‖ = (C₁ ^ θ * C₂ ^ (1 - θ))⁻¹ := by
    rw [hcscale_norm, ofReal_re, Real.rpow_neg hC₁.le, Real.rpow_neg hC₂.le, mul_inv]
  have hpos : 0 < C₁ ^ θ * C₂ ^ (1 - θ) :=
    mul_pos (Real.rpow_pos_of_pos hC₁ _) (Real.rpow_pos_of_pos hC₂ _)
  have hPL' : (C₁ ^ θ * C₂ ^ (1 - θ))⁻¹ * ‖pairBCLM (V (θ : ℂ)) (S (U (θ : ℂ)))‖ ≤ ‖u‖ * ‖v‖ := by
    simpa [Φ, norm_mul, hSU, hcsθ] using hPL
  calc
    ‖pairBCLM (V (θ : ℂ)) (S (U (θ : ℂ)))‖
        = (C₁ ^ θ * C₂ ^ (1 - θ)) *
            ((C₁ ^ θ * C₂ ^ (1 - θ))⁻¹ * ‖pairBCLM (V (θ : ℂ)) (S (U (θ : ℂ)))‖) := by
            field_simp [hpos.ne']
    _ ≤ (C₁ ^ θ * C₂ ^ (1 - θ)) * (‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left hPL' hpos.le
    _ = C₁ ^ θ * C₂ ^ (1 - θ) * ‖u‖ * ‖v‖ := by ring

/-- `projBall n g → g` in the `s`-Sobolev norm as `n → ∞`. -/
private lemma tendsto_normW_sub_projBall {d : ℕ} (s : ℝ) (g : L2Rd d) (hg : MemW s g) :
    Tendsto (fun n : ℕ => normW s (g - projBall (n : ℝ) g)) atTop (𝓝 0) := by
  let wg : L2Rd d := hg.toLp _
  have hle : ∀ n : ℕ, normW s (g - projBall (n : ℝ) g) =
      ‖wg - projBall (n : ℝ) wg‖ := fun n => by
    unfold normW
    rw [Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub g (projBall (n : ℝ) g), projBall_coeFn (n : ℝ) g,
      Lp.coeFn_sub wg (projBall (n : ℝ) wg), projBall_coeFn (n : ℝ) wg,
      MemLp.coeFn_toLp hg] with ξ h1 h2 h3 h4 h5
    simp only [Pi.sub_apply] at h1 h3 ⊢
    rw [h1, h2, h3, h4, h5]
    by_cases hmem : ξ ∈ closedBall (0 : Rd d) (n : ℝ)
    · simp [Set.indicator_of_mem hmem]
    · simp [Set.indicator_of_notMem hmem]
  simp_rw [hle]
  have hsq : Tendsto (fun n : ℕ => ∫ ξ : Rd d, ‖wg ξ - projBall (n : ℝ) wg ξ‖ ^ 2 ∂(μ d))
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ξ : Rd d, (0 : ℝ) ∂(μ d) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun ξ => ‖wg ξ‖ ^ 2) ?_ ?_ ?_ ?_
    · intro n
      exact (((Lp.aestronglyMeasurable wg).sub
        (Lp.aestronglyMeasurable (projBall (n : ℝ) wg))).norm.pow 2)
    · exact (Lp.memLp wg).integrable_norm_pow (by norm_num)
    · intro n
      filter_upwards [projBall_coeFn (n : ℝ) wg] with ξ hξ
      rw [hξ, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hmem : ξ ∈ closedBall (0 : Rd d) (n : ℝ)
      · simp [Set.indicator_of_mem hmem]
      · simp [Set.indicator_of_notMem hmem]
    · have hall : ∀ᵐ ξ ∂(μ d), ∀ n : ℕ,
          projBall (n : ℝ) wg ξ =
            Set.indicator (closedBall (0 : Rd d) (n : ℝ)) (fun _ => (1 : ℂ)) ξ * wg ξ :=
        ae_all_iff.2 (fun n => projBall_coeFn (n : ℝ) wg)
      filter_upwards [hall] with ξ hξ
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖ξ‖) fun n hn => ?_
      have hmem : ξ ∈ closedBall (0 : Rd d) (n : ℝ) := by
        rw [mem_closedBall, dist_zero_right]
        exact (Nat.le_ceil ‖ξ‖).trans (by exact_mod_cast hn)
      rw [hξ n, Set.indicator_of_mem hmem, one_mul, sub_self, norm_zero, zero_pow two_ne_zero]
  have hrew : ∀ n : ℕ,
      ‖wg - projBall (n : ℝ) wg‖ =
        Real.sqrt (∫ ξ : Rd d, ‖wg ξ - projBall (n : ℝ) wg ξ‖ ^ 2 ∂(μ d)) := by
    intro n
    have hsq_eq : ∫ ξ : Rd d, ‖wg ξ - projBall (n : ℝ) wg ξ‖ ^ 2 ∂(μ d) =
        ‖wg - projBall (n : ℝ) wg‖ ^ 2 := by
      let d' : L2Rd d := wg - projBall (n : ℝ) wg
      have hre : Complex.re ⟪d', d'⟫_ℂ = ‖d'‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        change ((‖d'‖ : ℂ) ^ 2).re = ‖d'‖ ^ 2
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      rw [← hre, L2.inner_def, ← Complex.reCLM_apply,
        ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner d' d')]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub wg (projBall (n : ℝ) wg)] with ξ hξ
      have h2 : Complex.re ⟪d' ξ, d' ξ⟫_ℂ = ‖d' ξ‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        change ((‖d' ξ‖ : ℂ) ^ 2).re = ‖d' ξ‖ ^ 2
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      rw [Complex.reCLM_apply, h2, hξ, Pi.sub_apply]
    rw [hsq_eq, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [hrew]
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq

/-- Frequency-side complex interpolation for `0 < C₁`, `0 < C₂`. -/
private lemma freq_interp_pos {d : ℕ} {r₁ r₂ p₁ p₂ θ C₁ C₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (S : L2Rd d →ₗ[ℂ] L2Rd d)
    (hS1 : ∀ u : L2Rd d, MemW r₁ u → MemW r₂ (S u) ∧ normW r₂ (S u) ≤ C₁ * normW r₁ u)
    (hS2 : ∀ u : L2Rd d, MemW p₁ u → MemW p₂ (S u) ∧ normW p₂ (S u) ≤ C₂ * normW p₁ u)
    (g : L2Rd d) (hg : MemW (θ * r₁ + (1 - θ) * p₁) g) :
    MemW (θ * r₂ + (1 - θ) * p₂) (S g) ∧
      normW (θ * r₂ + (1 - θ) * p₂) (S g) ≤
        C₁ ^ θ * C₂ ^ (1 - θ) * normW (θ * r₁ + (1 - θ) * p₁) g := by
  set s₁ : ℝ := θ * r₁ + (1 - θ) * p₁
  set s₂ : ℝ := θ * r₂ + (1 - θ) * p₂
  have hs₂ : 0 ≤ s₂ := by nlinarith
  set K : ℝ := C₁ ^ θ * C₂ ^ (1 - θ) * normW s₁ g
  have hK0 : 0 ≤ K :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hC₁.le _) (Real.rpow_nonneg hC₂.le _)) (normW_nonneg s₁ g)
  -- Step 1: For fixed `M : ℕ` and any `n ≥ M`, `‖truncWeight M s₂ (S (projBall n g))‖ ≤ K`.
  have htrunc_n : ∀ (M n : ℕ), M ≤ n →
      ‖truncWeight (M : ℝ) s₂ hs₂ (S (projBall (n : ℝ) g))‖ ≤ K := by
    intro M n hMn
    let R : ℝ := (n : ℝ)
    let u : L2Rd d := projBall R (hg.toLp _)
    let v : L2Rd d := truncWeight (M : ℝ) s₂ hs₂ (S (projBall R g))
    have hu_norm : ‖u‖ ≤ normW s₁ g := by
      calc ‖u‖ ≤ ‖hg.toLp _‖ := norm_projBall_le R _
        _ = normW s₁ g := by
            rw [Lp.norm_def]; unfold normW; congr 1; exact eLpNorm_congr_ae (MemLp.coeFn_toLp hg)
    have hUθ : expFamily R (-(r₁ - p₁) / 2) (-p₁ / 2) u (θ : ℂ) = projBall R g := by
      apply Lp.ext
      filter_upwards [expFamily_coeFn R (-(r₁ - p₁) / 2) (-p₁ / 2) u (θ : ℂ),
        projBall_coeFn R (hg.toLp _), MemLp.coeFn_toLp hg, projBall_coeFn R g] with ξ h1 h2 h3 h4
      rw [h1, h2, h3, h4]
      by_cases hmem : ξ ∈ closedBall (0 : Rd d) R
      · simp only [Set.indicator_of_mem hmem, one_mul, Complex.real_smul]
        have hexp : ((-(r₁ - p₁) / 2 : ℝ) : ℂ) * (θ : ℂ) + ((-p₁ / 2 : ℝ) : ℂ) =
            ((-(s₁ / 2) : ℝ) : ℂ) := by
          simp only [s₁]; push_cast; ring
        rw [hexp, wpow_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (w_pos ξ),
          neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]
      · simp [Set.indicator_of_notMem hmem]
    have hpair_eq : pairBCLM (expFamily R ((r₂ - p₂) / 2) (p₂ / 2) (conjL2 v) (θ : ℂ))
        (S (projBall R g)) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      have hv2 : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), Complex.ofReal_pow]; rfl
      rw [pairBCLM_eq_integral, hv2, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [expFamily_coeFn R ((r₂ - p₂) / 2) (p₂ / 2) (conjL2 v) (θ : ℂ),
        conjL2_coeFn v, truncWeight_coeFn (M : ℝ) s₂ hs₂ (S (projBall R g))] with ξ h1 h2 h3
      rw [h1, h2, RCLike.inner_apply]
      by_cases hM : ξ ∈ closedBall (0 : Rd d) (M : ℝ)
      · have hR : ξ ∈ closedBall (0 : Rd d) R :=
          closedBall_subset_closedBall (show (M : ℝ) ≤ R by dsimp only [R]; exact_mod_cast hMn) hM
        simp only [Set.indicator_of_mem hR]
        have hexp : (((r₂ - p₂) / 2 : ℝ) : ℂ) * (θ : ℂ) + ((p₂ / 2 : ℝ) : ℂ) =
            ((s₂ / 2 : ℝ) : ℂ) := by
          simp only [s₂]; push_cast; ring
        rw [hexp, wpow_ofReal]
        have hvξ : v ξ = ((w ξ ^ (s₂ / 2) : ℝ) : ℂ) * (S (projBall R g)) ξ := by
          simpa [Set.indicator_of_mem hM] using h3
        rw [hvξ]; simp only [RCLike.star_def, map_mul, Complex.conj_ofReal]; ring
      · have hv0 : v ξ = 0 := by simpa [Set.indicator_of_notMem hM] using h3
        simp [hv0]
    have hPL := truncated_interp_bound hr₁ hr₂ hp₁ hp₂ hθ0 hθ1 hC₁ hC₂ S hS1 hS2 R u v
    rw [hUθ, hpair_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hPL
    have hPL2 : ‖v‖ * ‖v‖ ≤ K * ‖v‖ := by
      calc ‖v‖ * ‖v‖ = ‖v‖ ^ 2 := (sq _).symm
        _ ≤ C₁ ^ θ * C₂ ^ (1 - θ) * ‖u‖ * ‖v‖ := hPL
        _ ≤ C₁ ^ θ * C₂ ^ (1 - θ) * normW s₁ g * ‖v‖ := by
            gcongr
        _ = K * ‖v‖ := rfl
    by_cases hv0 : ‖v‖ = 0
    · rw [hv0]; exact hK0
    · exact le_of_mul_le_mul_right hPL2 (lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0))
  -- Step 2: `S (projBall n g) → S g` in `L²`, so `‖truncWeight M s₂ (S g)‖ ≤ K` for every `M : ℕ`.
  have hS_tend : Tendsto (fun n : ℕ => S (projBall (n : ℝ) g)) atTop (𝓝 (S g)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    by_cases hrp : r₁ ≤ p₁
    · have hr₁_le : r₁ ≤ s₁ := by simp only [s₁]; nlinarith
      have ht := tendsto_normW_sub_projBall r₁ g (memW_mono hr₁_le hg)
      have hlt : ∀ᶠ n : ℕ in atTop, normW r₁ (g - projBall (n : ℝ) g) < ε / C₁ :=
        ht.eventually (gt_mem_nhds (div_pos hε hC₁))
      filter_upwards [hlt] with n hn
      rw [dist_eq_norm, norm_sub_rev, ← map_sub]
      have hdiff : MemW r₁ (g - projBall (n : ℝ) g) := by
        have h1 := memW_mono hr₁_le hg
        have h2 := (memW_projBall (n : ℝ) r₁ hr₁ g).1
        refine (h1.sub h2).ae_eq ?_
        filter_upwards [Lp.coeFn_sub g (projBall (n : ℝ) g)] with ξ hξ
        simp only [Pi.sub_apply] at hξ ⊢
        rw [hξ, smul_sub]
      have hS := hS1 (g - projBall (n : ℝ) g) hdiff
      calc
        ‖S (g - projBall (n : ℝ) g)‖ ≤ normW r₂ (S (g - projBall (n : ℝ) g)) :=
          norm_le_normW hr₂ hS.1
        _ ≤ C₁ * normW r₁ (g - projBall (n : ℝ) g) := hS.2
        _ < C₁ * (ε / C₁) := mul_lt_mul_of_pos_left hn hC₁
        _ = ε := mul_div_cancel₀ ε hC₁.ne'
    · push Not at hrp
      have hp₁_le : p₁ ≤ s₁ := by simp only [s₁]; nlinarith
      have ht := tendsto_normW_sub_projBall p₁ g (memW_mono hp₁_le hg)
      have hlt : ∀ᶠ n : ℕ in atTop, normW p₁ (g - projBall (n : ℝ) g) < ε / C₂ :=
        ht.eventually (gt_mem_nhds (div_pos hε hC₂))
      filter_upwards [hlt] with n hn
      rw [dist_eq_norm, norm_sub_rev, ← map_sub]
      have hdiff : MemW p₁ (g - projBall (n : ℝ) g) := by
        have h1 := memW_mono hp₁_le hg
        have h2 := (memW_projBall (n : ℝ) p₁ hp₁ g).1
        refine (h1.sub h2).ae_eq ?_
        filter_upwards [Lp.coeFn_sub g (projBall (n : ℝ) g)] with ξ hξ
        simp only [Pi.sub_apply] at hξ ⊢
        rw [hξ, smul_sub]
      have hS := hS2 (g - projBall (n : ℝ) g) hdiff
      calc
        ‖S (g - projBall (n : ℝ) g)‖ ≤ normW p₂ (S (g - projBall (n : ℝ) g)) :=
          norm_le_normW hp₂ hS.1
        _ ≤ C₂ * normW p₁ (g - projBall (n : ℝ) g) := hS.2
        _ < C₂ * (ε / C₂) := mul_lt_mul_of_pos_left hn hC₂
        _ = ε := mul_div_cancel₀ ε hC₂.ne'
  have htrunc_M : ∀ M : ℕ, ‖truncWeight (M : ℝ) s₂ hs₂ (S g)‖ ≤ K := fun M => by
    have ht : Tendsto (fun n : ℕ => ‖truncWeight (M : ℝ) s₂ hs₂ (S (projBall (n : ℝ) g))‖)
        atTop (𝓝 ‖truncWeight (M : ℝ) s₂ hs₂ (S g)‖) :=
      ((truncWeight (M : ℝ) s₂ hs₂).continuous.tendsto (S g) |>.comp hS_tend).norm
    exact le_of_tendsto ht (eventually_atTop.2 ⟨M, fun n hn => htrunc_n M n hn⟩)
  -- Step 3: Monotone Convergence as `M → ∞`.
  let F : Rd d → ℝ≥0∞ := fun ξ => ‖(w ξ ^ (s₂ / 2) : ℝ) • (S g) ξ‖ₑ ^ (2 : ℝ)
  let FM : ℕ → Rd d → ℝ≥0∞ := fun M => Set.indicator (closedBall (0 : Rd d) (M : ℝ)) F
  have hF_meas : AEStronglyMeasurable (fun ξ : Rd d => (w ξ ^ (s₂ / 2) : ℝ) • (S g) ξ) (μ d) :=
    (continuous_w.rpow_const (fun ξ => Or.inl (w_pos ξ).ne')).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable (S g))
  have hFM_meas : ∀ M : ℕ, AEMeasurable (FM M) (μ d) := fun M =>
    (hF_meas.enorm.pow_const (2 : ℝ)).indicator measurableSet_closedBall
  have hFM_mono : ∀ᵐ ξ ∂(μ d), Monotone (fun M => FM M ξ) := by
    refine Filter.Eventually.of_forall fun ξ M₁ M₂ hM => ?_
    by_cases h1 : ξ ∈ closedBall (0 : Rd d) (M₁ : ℝ)
    · have h2 : ξ ∈ closedBall (0 : Rd d) (M₂ : ℝ) :=
        closedBall_subset_closedBall (by exact_mod_cast hM) h1
      simp [FM, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · simp [FM, Set.indicator_of_notMem h1]
  have hFM_sup : ∀ ξ : Rd d, (⨆ M : ℕ, FM M ξ) = F ξ := fun ξ => by
    refine le_antisymm (iSup_le fun M => ?_) ?_
    · by_cases h : ξ ∈ closedBall (0 : Rd d) (M : ℝ)
      · simp [FM, Set.indicator_of_mem h]
      · simp [FM, Set.indicator_of_notMem h]
    · refine le_iSup_of_le (Nat.ceil ‖ξ‖) ?_
      have hmem : ξ ∈ closedBall (0 : Rd d) ((Nat.ceil ‖ξ‖ : ℕ) : ℝ) := by
        rw [mem_closedBall, dist_zero_right]
        exact Nat.le_ceil ‖ξ‖
      simp [FM, Set.indicator_of_mem hmem]
  have hlint_M : ∀ M : ℕ, ∫⁻ ξ, FM M ξ ∂(μ d) ≤ (ENNReal.ofReal K) ^ (2 : ℝ) := fun M => by
    have h1 : eLpNorm (truncWeight (M : ℝ) s₂ hs₂ (S g)) 2 (μ d) ≤ ENNReal.ofReal K := by
      have hle := htrunc_M M
      rw [Lp.norm_def] at hle
      rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (truncWeight (M : ℝ) s₂ hs₂ (S g)))]
      exact ENNReal.ofReal_le_ofReal hle
    have h2 : ∫⁻ ξ, FM M ξ ∂(μ d) =
        (eLpNorm (truncWeight (M : ℝ) s₂ hs₂ (S g)) 2 (μ d)) ^ (2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top]
      have htwo : ((2 : ℝ≥0∞).toReal) = 2 := by norm_num
      rw [htwo, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
      refine lintegral_congr_ae ?_
      filter_upwards [truncWeight_coeFn (M : ℝ) s₂ hs₂ (S g)] with ξ hξ
      rw [hξ]
      by_cases hmem : ξ ∈ closedBall (0 : Rd d) (M : ℝ)
      · simp [FM, F, Set.indicator_of_mem hmem, Complex.real_smul]
      · simp [FM, Set.indicator_of_notMem hmem]
    rw [h2]
    exact ENNReal.rpow_le_rpow h1 zero_le_two
  have hlint_F : ∫⁻ ξ, F ξ ∂(μ d) ≤ (ENNReal.ofReal K) ^ (2 : ℝ) := by
    calc
      ∫⁻ ξ, F ξ ∂(μ d) = ∫⁻ ξ, (⨆ M : ℕ, FM M ξ) ∂(μ d) := by simp_rw [hFM_sup]
      _ = ⨆ M : ℕ, ∫⁻ ξ, FM M ξ ∂(μ d) := lintegral_iSup' hFM_meas hFM_mono
      _ ≤ (ENNReal.ofReal K) ^ (2 : ℝ) := iSup_le hlint_M
  have heLp_le : eLpNorm (fun ξ : Rd d => (w ξ ^ (s₂ / 2) : ℝ) • (S g) ξ) 2 (μ d) ≤
      ENNReal.ofReal K := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top]
    have htwo : ((2 : ℝ≥0∞).toReal) = 2 := by norm_num
    rw [htwo]
    calc
      (∫⁻ ξ, F ξ ∂(μ d)) ^ (1 / (2 : ℝ))
          ≤ ((ENNReal.ofReal K) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow hlint_F (by norm_num)
      _ = ENNReal.ofReal K := by
          rw [← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]
  refine ⟨⟨hF_meas, heLp_le.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  unfold normW
  calc
    (eLpNorm (fun ξ : Rd d => (w ξ ^ (s₂ / 2) : ℝ) • (S g) ξ) 2 (μ d)).toReal
        ≤ (ENNReal.ofReal K).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le
    _ = K := ENNReal.toReal_ofReal hK0

end OMA.P_mo_258190

open MeasureTheory FourierTransform Filter Topology
open OMA.S_mo_258190 OMA.P_mo_258190

theorem OMA.solution : type_of% @OMA.S_mo_258190.main := by
  intro d r₁ r₂ p₁ p₂ θ C₁ C₂ hr₁ hr₂ hp₁ hp₂ hθ0 hθ1 hC₁ hC₂ T hT1 hT2 f hf
  -- Handle boundary values `θ = 0` and `θ = 1` directly.
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · simpa using hT2 f (by simpa using hf)
  rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt
  · simpa using hT1 f (by simpa using hf)
  -- Pass to frequency space via Plancherel (`Lp.fourierTransformₗᵢ`).
  let Fₗᵢ := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
  let S : L2Rd d →ₗ[ℂ] L2Rd d :=
    Fₗᵢ.toLinearMap.comp (T.comp Fₗᵢ.symm.toLinearMap)
  have hS_eq : ∀ h : L2Rd d, S (𝓕 h : L2Rd d) = (𝓕 (T h) : L2Rd d) := fun h => by
    change Fₗᵢ (T (Fₗᵢ.symm (Fₗᵢ h))) = Fₗᵢ (T h)
    rw [Fₗᵢ.symm_apply_apply]
  have hS1 : ∀ u : L2Rd d, MemW r₁ u → MemW r₂ (S u) ∧ normW r₂ (S u) ≤ C₁ * normW r₁ u := by
    intro u hu
    have hfu : (𝓕 (Fₗᵢ.symm u) : L2Rd d) = u := Fₗᵢ.apply_symm_apply u
    have hFT : (𝓕 (T (Fₗᵢ.symm u)) : L2Rd d) = S u := rfl
    have h1 := hT1 (Fₗᵢ.symm u) (by
      change MemW r₁ (𝓕 (Fₗᵢ.symm u) : L2Rd d)
      rwa [hfu])
    change MemW r₂ (𝓕 (T (Fₗᵢ.symm u)) : L2Rd d) ∧
      normW r₂ (𝓕 (T (Fₗᵢ.symm u)) : L2Rd d) ≤ C₁ * normW r₁ (𝓕 (Fₗᵢ.symm u) : L2Rd d) at h1
    rwa [hfu, hFT] at h1
  have hS2 : ∀ u : L2Rd d, MemW p₁ u → MemW p₂ (S u) ∧ normW p₂ (S u) ≤ C₂ * normW p₁ u := by
    intro u hu
    have hfu : (𝓕 (Fₗᵢ.symm u) : L2Rd d) = u := Fₗᵢ.apply_symm_apply u
    have hFT : (𝓕 (T (Fₗᵢ.symm u)) : L2Rd d) = S u := rfl
    have h2 := hT2 (Fₗᵢ.symm u) (by
      change MemW p₁ (𝓕 (Fₗᵢ.symm u) : L2Rd d)
      rwa [hfu])
    change MemW p₂ (𝓕 (T (Fₗᵢ.symm u)) : L2Rd d) ∧
      normW p₂ (𝓕 (T (Fₗᵢ.symm u)) : L2Rd d) ≤ C₂ * normW p₁ (𝓕 (Fₗᵢ.symm u) : L2Rd d) at h2
    rwa [hfu, hFT] at h2
  -- For `ε > 0`, apply `freq_interp_pos` with `C₁ + ε > 0` and `C₂ + ε > 0`, then let `ε → 0⁺`.
  have hε_bound : ∀ ε : ℝ, 0 < ε →
      MemW (θ * r₂ + (1 - θ) * p₂) (S (𝓕 f : L2Rd d)) ∧
        normW (θ * r₂ + (1 - θ) * p₂) (S (𝓕 f : L2Rd d)) ≤
          (C₁ + ε) ^ θ * (C₂ + ε) ^ (1 - θ) * normW (θ * r₁ + (1 - θ) * p₁) (𝓕 f : L2Rd d) := by
    intro ε hε
    refine freq_interp_pos hr₁ hr₂ hp₁ hp₂ hθ0 hθ1 (by linarith) (by linarith) S
      (fun u hu => ⟨(hS1 u hu).1, (hS1 u hu).2.trans
        (mul_le_mul_of_nonneg_right (by linarith) (normW_nonneg r₁ u))⟩)
      (fun u hu => ⟨(hS2 u hu).1, (hS2 u hu).2.trans
        (mul_le_mul_of_nonneg_right (by linarith) (normW_nonneg p₁ u))⟩)
      (𝓕 f : L2Rd d) hf
  refine ⟨?_, ?_⟩
  · have hmem := (hε_bound 1 zero_lt_one).1
    rw [hS_eq] at hmem
    exact hmem
  · have htend : Tendsto (fun ε : ℝ =>
        (C₁ + ε) ^ θ * (C₂ + ε) ^ (1 - θ) * normW (θ * r₁ + (1 - θ) * p₁) (𝓕 f : L2Rd d))
        (𝓝[>] (0 : ℝ))
        (𝓝 (C₁ ^ θ * C₂ ^ (1 - θ) * normW (θ * r₁ + (1 - θ) * p₁) (𝓕 f : L2Rd d))) := by
      have hcont : Continuous (fun ε : ℝ =>
          (C₁ + ε) ^ θ * (C₂ + ε) ^ (1 - θ) * normW (θ * r₁ + (1 - θ) * p₁) (𝓕 f : L2Rd d)) :=
        (((Real.continuous_rpow_const hθ0).comp (continuous_const.add continuous_id)).mul
          ((Real.continuous_rpow_const (by linarith)).comp (continuous_const.add continuous_id))).mul
          continuous_const
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hle : normW (θ * r₂ + (1 - θ) * p₂) (S (𝓕 f : L2Rd d)) ≤
        C₁ ^ θ * C₂ ^ (1 - θ) * normW (θ * r₁ + (1 - θ) * p₁) (𝓕 f : L2Rd d) :=
      ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε => (hε_bound ε hε).2)
    rw [hS_eq] at hle
    exact hle
