import OMAStatements.S_mo_368030

open MeasureTheory Filter Topology AddCircle
open scoped ENNReal ComplexConjugate
open OMA.S_mo_368030

namespace OMA.P_mo_368030

/-! ### Section 1: Elementary unit-disk and Herglotz kernel identities -/

private lemma norm_lt_one_of_mem_unitDisk {z : ℂ} (hz : z ∈ unitDisk) : ‖z‖ < 1 := by
  simpa [unitDisk, Metric.mem_ball, dist_zero_right] using hz

private lemma mem_unitDisk_iff {z : ℂ} : z ∈ unitDisk ↔ ‖z‖ < 1 := by
  simp [unitDisk, Metric.mem_ball, dist_zero_right]

private lemma norm_exp_I_mul_ofReal (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma exp_I_sub_ne_zero {z : ℂ} (hz : z ∈ unitDisk) (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) - z ≠ 0 := by
  intro h
  have heq : Complex.exp (Complex.I * (θ : ℂ)) = z := sub_eq_zero.mp h
  have h1 : ‖z‖ = 1 := by rw [← heq, norm_exp_I_mul_ofReal]
  linarith [norm_lt_one_of_mem_unitDisk hz]

private lemma herglotz_re_eq {w z : ℂ} (hw : ‖w‖ = 1) :
    ((w + z) / (w - z)).re = (1 - ‖z‖ ^ 2) / ‖w - z‖ ^ 2 := by
  rw [Complex.div_re]
  have hnum : (w + z).re * (w - z).re + (w + z).im * (w - z).im = 1 - ‖z‖ ^ 2 := by
    have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq w
      rw [Complex.normSq_apply, hw, one_pow] at h
      nlinarith
    have hz_sq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      have h := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply] at h
      nlinarith
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]
    nlinarith
  have hden : Complex.normSq (w - z) = ‖w - z‖ ^ 2 := Complex.normSq_eq_norm_sq (w - z)
  rw [hden, ← add_div, hnum]

private lemma one_sub_div_one_add_re {z : ℂ} :
    ((1 - z) / (1 + z)).re = (1 - ‖z‖ ^ 2) / ‖1 + z‖ ^ 2 := by
  have h := herglotz_re_eq (w := (1 : ℂ)) (z := -z) (by simp)
  simpa [sub_neg_eq_add, ← sub_eq_add_neg, norm_neg] using h

private def herglotzCoeff (n : ℕ) : ℂ :=
  if n = 0 then 1 else 2

private lemma hasSum_herglotz_kernel {z : ℂ} (hz : z ∈ unitDisk) (θ : ℝ) :
    HasSum
      (fun n : ℕ => herglotzCoeff n * z ^ n * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))
      ((Complex.exp (Complex.I * (θ : ℂ)) + z) / (Complex.exp (Complex.I * (θ : ℂ)) - z)) := by
  let u : ℂ := z * Complex.exp (-(Complex.I * (θ : ℂ)))
  have hu_norm : ‖u‖ < 1 := by
    have h1 : ‖Complex.exp (-(Complex.I * (θ : ℂ)))‖ = 1 := by
      have : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, h1, mul_one]
    exact norm_lt_one_of_mem_unitDisk hz
  have hgeom : HasSum (fun n : ℕ => 2 * u ^ n) (2 * (1 - u)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hu_norm).mul_left 2
  have hgeom_shift : HasSum (fun n : ℕ => 2 * u ^ (n + 1)) (2 * (1 - u)⁻¹ - 2) := by
    have h := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => 2 * u ^ n)).mpr hgeom
    simpa using h
  have htarget : 1 + (2 * (1 - u)⁻¹ - 2) =
      (Complex.exp (Complex.I * (θ : ℂ)) + z) / (Complex.exp (Complex.I * (θ : ℂ)) - z) := by
    have h1mu : 1 - u ≠ 0 := by
      intro h0
      have : u = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one] at hu_norm
      exact lt_irrefl 1 hu_norm
    have hu_eq : 1 - u = (Complex.exp (Complex.I * (θ : ℂ)) - z) *
        Complex.exp (-(Complex.I * (θ : ℂ))) := by
      simp only [u, sub_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hu_add : 1 + u = (Complex.exp (Complex.I * (θ : ℂ)) + z) *
        Complex.exp (-(Complex.I * (θ : ℂ))) := by
      simp only [u, add_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have h1 : 1 + (2 * (1 - u)⁻¹ - 2) = (1 + u) / (1 - u) := by
      field_simp [h1mu]
      ring
    rw [h1, hu_add, hu_eq, mul_div_mul_right _ _ (Complex.exp_ne_zero _)]
  rw [← htarget, ← hasSum_nat_add_iff' 1]
  have h0 : Finset.sum (Finset.range 1)
      (fun n => herglotzCoeff n * z ^ n * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) = 1 := by
    simp [herglotzCoeff]
  rw [h0, add_sub_cancel_left]
  have hfn : (fun n : ℕ =>
        herglotzCoeff (n + 1) * z ^ (n + 1) * Complex.exp (-Complex.I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ))) =
      fun n : ℕ => 2 * u ^ (n + 1) := by
    ext n
    simp only [herglotzCoeff, Nat.succ_ne_zero, ↓reduceIte, u, mul_pow, ← Complex.exp_nat_mul]
    rw [mul_assoc]
    congr 2
    congr 1
    push_cast
    ring
  rwa [hfn]

/-! ### Section 2: Singular inner function `h_a(z) = exp(-a (1 - z) / (1 + z))` (Part 1) -/

private noncomputable def singularInner (a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(a : ℂ) * ((1 - z) / (1 + z)))

private lemma one_add_ne_zero_of_mem_unitDisk {z : ℂ} (hz : z ∈ unitDisk) : 1 + z ≠ 0 := by
  intro h
  have : z = -1 := eq_neg_of_add_eq_zero_right h
  rw [mem_unitDisk_iff, this, norm_neg, norm_one] at hz
  exact lt_irrefl 1 hz

private lemma singularInner_norm_eq (a : ℝ) (z : ℂ) :
    ‖singularInner a z‖ = Real.exp (-a * (1 - ‖z‖ ^ 2) / ‖1 + z‖ ^ 2) := by
  unfold singularInner
  rw [Complex.norm_exp]
  congr 1
  have hre : (-(a : ℂ) * ((1 - z) / (1 + z))).re = -a * ((1 - z) / (1 + z)).re := by
    have : -(a : ℂ) = ((-a : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]
  rw [hre, one_sub_div_one_add_re]
  ring

private lemma singularInner_norm_le_one (a : ℝ) (ha : 0 < a) {z : ℂ} (hz : z ∈ unitDisk) :
    ‖singularInner a z‖ ≤ 1 := by
  rw [singularInner_norm_eq a z]
  apply Real.exp_le_one_iff.mpr
  have hz1 : ‖z‖ < 1 := norm_lt_one_of_mem_unitDisk hz
  have hnum : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hden : 0 ≤ ‖1 + z‖ ^ 2 := sq_nonneg _
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden

private lemma singularInner_isInHInfty (a : ℝ) (ha : 0 < a) :
    IsInHInfty (singularInner a) := by
  refine ⟨?_, ?_⟩
  · intro z hz
    have hne : 1 + z ≠ 0 := one_add_ne_zero_of_mem_unitDisk hz
    have hd : DifferentiableAt ℂ (singularInner a) z := by
      unfold singularInner
      exact ((differentiableAt_const _).mul
        (((differentiableAt_const 1).sub differentiableAt_id).div
          ((differentiableAt_const 1).add differentiableAt_id) hne)).cexp
    exact hd.differentiableWithinAt
  · refine ⟨1, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    exact singularInner_norm_le_one a ha hz

private lemma exp_I_add_one_ne_zero {θ : ℝ} (h0 : 0 < θ) (h2pi : θ ≤ 2 * Real.pi)
    (hpi : θ ≠ Real.pi) : Complex.exp (Complex.I * (θ : ℂ)) + 1 ≠ 0 := by
  intro h
  have heq : Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp (Complex.I * (Real.pi : ℂ)) := by
    rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    exact eq_neg_of_add_eq_zero_left h
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨k, hk⟩ := heq
  have hreal : (θ : ℂ) = (Real.pi : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ)) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    apply mul_left_cancel₀ hI
    calc Complex.I * (θ : ℂ) = Complex.I * (Real.pi : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = Complex.I * ((Real.pi : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ))) := by ring
  have hθ : θ = Real.pi + (k : ℝ) * (2 * Real.pi) := by
    exact_mod_cast hreal
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hk_lt : (k : ℝ) < 1 := by nlinarith
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith
  have hk_int_lt : k < 1 := by exact_mod_cast hk_lt
  have hk_int_gt : -1 < k := by exact_mod_cast hk_gt
  have hk0 : k = 0 := by omega
  subst hk0
  simp at hθ
  exact hpi hθ

private lemma continuousOn_herglotz_kernel {z : ℂ} (hz : z ∈ unitDisk) :
    ContinuousOn
      (fun θ : ℝ => (Complex.exp (Complex.I * (θ : ℂ)) + z) /
        (Complex.exp (Complex.I * (θ : ℂ)) - z)) (Set.uIcc 0 (2 * Real.pi)) := by
  have hexp : Continuous (fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ))) := by fun_prop
  intro θ _
  exact ((hexp.continuousAt.add continuousAt_const).div
    (hexp.continuousAt.sub continuousAt_const) (exp_I_sub_ne_zero hz θ)).continuousWithinAt

private lemma intervalIntegrable_ofReal {G : ℝ → ℝ} {a b : ℝ}
    (hG : IntervalIntegrable G volume a b) :
    IntervalIntegrable (fun θ : ℝ => (G θ : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hG.1, Complex.ofRealCLM.integrable_comp hG.2⟩

private lemma singularInner_not_isOuter (a : ℝ) (ha : 0 < a) :
    ¬ IsOuter (singularInner a) := by
  rintro ⟨α, G, hα, hG, hrep⟩
  let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hr_pos : ∀ n : ℕ, 0 < r n := by
    intro n
    simp only [r]
    have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hr_lt : ∀ n : ℕ, r n < 1 := by
    intro n
    simp only [r]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hr_tendsto : Tendsto r atTop (nhds 1) := by
    have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hlog_eq : ∀ n : ℕ,
      -a * (1 + r n) = (2 * Real.pi)⁻¹ *
        ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ((1 - r n) ^ 2 * (1 + r n) / ‖Complex.exp (Complex.I * (θ : ℂ)) + (r n : ℂ)‖ ^ 2) *
            G θ := by
    intro n
    let z : ℂ := -(r n : ℂ)
    have hz : z ∈ unitDisk := by
      rw [mem_unitDisk_iff]
      simp only [z, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr_pos n)]
      exact hr_lt n
    have hnorm_z : ‖z‖ = r n := by
      simp [z, abs_of_pos (hr_pos n)]
    have hnorm_1pz : ‖1 + z‖ = 1 - r n := by
      have : 1 + z = ((1 - r n : ℝ) : ℂ) := by simp [z, sub_eq_add_neg]
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hr_lt n])]
    have hrepr := congrArg (fun w : ℂ => Real.log ‖w‖) (hrep z hz)
    rw [singularInner_norm_eq a z, Real.log_exp, norm_mul, hα, one_mul,
        Complex.norm_exp, Real.log_exp] at hrepr
    have hint_kern : IntervalIntegrable
        (fun θ : ℝ => ((Complex.exp (Complex.I * (θ : ℂ)) + z) /
          (Complex.exp (Complex.I * (θ : ℂ)) - z)) * (G θ : ℂ)) volume 0 (2 * Real.pi) :=
      (intervalIntegrable_ofReal hG).continuousOn_mul (continuousOn_herglotz_kernel hz)
    have hre_rhs : ((2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((Complex.exp (Complex.I * (θ : ℂ)) + z) /
            (Complex.exp (Complex.I * (θ : ℂ)) - z)) * (G θ : ℂ)).re =
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((1 - (r n) ^ 2) / ‖Complex.exp (Complex.I * (θ : ℂ)) + (r n : ℂ)‖ ^ 2) * G θ := by
      have hcast : (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.re_ofReal_mul]
      congr 1
      have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint_kern
      simp only [Complex.reCLM_apply] at hcomm
      rw [← hcomm]
      apply intervalIntegral.integral_congr
      intro θ _
      dsimp only
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          herglotz_re_eq (norm_exp_I_mul_ofReal θ), hnorm_z]
      simp [z]
    rw [hre_rhs, hnorm_z, hnorm_1pz] at hrepr
    have h1mr : 1 - r n ≠ 0 := by linarith [hr_lt n]
    have hmul := congrArg (fun t => (1 - r n) * t) hrepr
    have hlhs : (1 - r n) * (-a * (1 - r n ^ 2) / (1 - r n) ^ 2) = -a * (1 + r n) := by
      field_simp [h1mr]
      ring
    rw [hlhs, ← mul_assoc, mul_comm (1 - r n) (2 * Real.pi)⁻¹, mul_assoc,
        ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hmul
    rw [hmul]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro θ _
    ring
  let F : ℕ → ℝ → ℝ := fun n θ =>
    ((1 - r n) ^ 2 * (1 + r n) / ‖Complex.exp (Complex.I * (θ : ℂ)) + (r n : ℂ)‖ ^ 2) * G θ
  have hG_int : IntegrableOn G (Set.Ioc 0 (2 * Real.pi)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hG
  have hbound_int : Integrable (fun θ => 2 * ‖G θ‖) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    hG_int.norm.const_mul 2
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    intro n
    have hcont : Continuous (fun θ : ℝ =>
        (1 - r n) ^ 2 * (1 + r n) / ‖Complex.exp (Complex.I * (θ : ℂ)) + (r n : ℂ)‖ ^ 2) := by
      refine continuous_const.div ?_ (fun θ => ?_)
      · exact ((by fun_prop : Continuous fun θ : ℝ =>
          Complex.exp (Complex.I * (θ : ℂ)) + (r n : ℂ)).norm).pow 2
      · have hz : -(r n : ℂ) ∈ unitDisk := by
          rw [mem_unitDisk_iff, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (hr_pos n)]
          exact hr_lt n
        have hne : Complex.exp (Complex.I * (θ : ℂ)) + (r n : ℂ) ≠ 0 := by
          simpa [sub_neg_eq_add] using exp_I_sub_ne_zero hz θ
        positivity
    exact hcont.aestronglyMeasurable.mul hG_int.aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))),
      ‖F n θ‖ ≤ 2 * ‖G θ‖ := by
    intro n
    refine Filter.Eventually.of_forall fun θ => ?_
    simp only [F, norm_mul]
    have hden_ge : 1 - r n ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) + (r n : ℂ)‖ := by
      have htri := norm_add_le (Complex.exp (Complex.I * (θ : ℂ)) + (r n : ℂ)) (-(r n : ℂ))
      simp only [add_neg_cancel_right, norm_exp_I_mul_ofReal, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (hr_pos n)] at htri
      linarith
    have hden_sq : (1 - r n) ^ 2 ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) + (r n : ℂ)‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith [hr_lt n]) hden_ge 2
    have hkern_nn : 0 ≤ (1 - r n) ^ 2 * (1 + r n) /
        ‖Complex.exp (Complex.I * (θ : ℂ)) + (r n : ℂ)‖ ^ 2 := by
      have h1 : 0 ≤ 1 + r n := by linarith [hr_pos n]
      positivity
    have hkern_le : (1 - r n) ^ 2 * (1 + r n) /
        ‖Complex.exp (Complex.I * (θ : ℂ)) + (r n : ℂ)‖ ^ 2 ≤ 2 := by
      have hpos : 0 < (1 - r n) ^ 2 := sq_pos_of_pos (by linarith [hr_lt n])
      calc (1 - r n) ^ 2 * (1 + r n) / ‖Complex.exp (Complex.I * (θ : ℂ)) + (r n : ℂ)‖ ^ 2
          ≤ (1 - r n) ^ 2 * (1 + r n) / (1 - r n) ^ 2 :=
            div_le_div_of_nonneg_left (mul_nonneg hpos.le (by linarith [hr_pos n])) hpos hden_sq
        _ = 1 + r n := mul_div_cancel_left₀ _ hpos.ne'
        _ ≤ 2 := by linarith [hr_lt n]
    rw [Real.norm_of_nonneg hkern_nn]
    exact mul_le_mul_of_nonneg_right hkern_le (norm_nonneg _)
  have hF_lim : ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))),
      Tendsto (fun n => F n θ) atTop (nhds 0) := by
    have hnotpi : ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))), θ ≠ Real.pi := by
      rw [ae_iff]
      have hmeas0 : volume ({Real.pi} : Set ℝ) = 0 := Real.volume_singleton
      have hle : volume.restrict (Set.Ioc 0 (2 * Real.pi)) {θ | ¬ θ ≠ Real.pi} ≤
          volume ({Real.pi} : Set ℝ) := by
        simp only [not_not]
        exact Measure.restrict_apply_le _ _
      exact le_antisymm (hle.trans hmeas0.le) bot_le
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hnotpi] with θ hθ hne_pi
    have hden_ne : Complex.exp (Complex.I * (θ : ℂ)) + 1 ≠ 0 :=
      exp_I_add_one_ne_zero hθ.1 hθ.2 hne_pi
    have hnum_t : Tendsto (fun n => (1 - r n) ^ 2 * (1 + r n)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n => 1 - r n) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr_tendsto
      have h2 : Tendsto (fun n => 1 + r n) atTop (nhds 2) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).add hr_tendsto
        norm_num at h
        exact h
      simpa using (h1.pow 2).mul h2
    have hden_t : Tendsto (fun n => ‖Complex.exp (Complex.I * (θ : ℂ)) + (r n : ℂ)‖ ^ 2)
        atTop (nhds (‖Complex.exp (Complex.I * (θ : ℂ)) + 1‖ ^ 2)) := by
      have h1 : Tendsto (fun n => Complex.exp (Complex.I * (θ : ℂ)) + (r n : ℂ))
          atTop (nhds (Complex.exp (Complex.I * (θ : ℂ)) + 1)) := by
        simpa using (tendsto_const_nhds (x := Complex.exp (Complex.I * (θ : ℂ)))).add
          (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tendsto)
      exact (h1.norm).pow 2
    have hdiv_t : Tendsto (fun n =>
        (1 - r n) ^ 2 * (1 + r n) / ‖Complex.exp (Complex.I * (θ : ℂ)) + (r n : ℂ)‖ ^ 2)
        atTop (nhds 0) := by
      have hne0 : ‖Complex.exp (Complex.I * (θ : ℂ)) + 1‖ ^ 2 ≠ 0 := by positivity
      have hd := hnum_t.div hden_t hne0
      rw [zero_div] at hd
      exact hd
    simpa [F] using hdiv_t.mul_const (G θ)
  have hdom := tendsto_integral_of_dominated_convergence
    (fun θ => 2 * ‖G θ‖) hF_meas hbound_int hF_bound hF_lim
  have hrhs_tend : Tendsto (fun n => (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), F n θ)
      atTop (nhds 0) := by
    simpa using hdom.const_mul (2 * Real.pi)⁻¹
  have hlhs_tend : Tendsto (fun n => -a * (1 + r n)) atTop (nhds (-2 * a)) := by
    have h1 : Tendsto (fun n => 1 + r n) atTop (nhds 2) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add hr_tendsto
      norm_num at h
      exact h
    have h2 := h1.const_mul (-a)
    have hval : -a * 2 = -2 * a := by ring
    rwa [hval] at h2
  have heq_fn : (fun n => -a * (1 + r n)) =
      (fun n => (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), F n θ) :=
    funext hlog_eq
  rw [heq_fn] at hlhs_tend
  have hzero : -2 * a = 0 := tendsto_nhds_unique hlhs_tend hrhs_tend
  linarith

private lemma continuous_singularInner_circle (a : ℝ) (ha : 0 < a) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (fun θ : ℝ => singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
  let γ : ℝ → ℂ := fun θ => (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hγ : Continuous γ := by fun_prop
  rw [continuous_iff_continuousAt]
  intro θ
  have hz : γ θ ∈ unitDisk := by
    rw [mem_unitDisk_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
        norm_exp_I_mul_ofReal, mul_one]
    exact hr.2
  have h1 := ((singularInner_isInHInfty a ha).1.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).continuousAt
  exact h1.comp (hγ.continuousAt)

private lemma l2_mean_one_sub_singularInner_le (a : ℝ) (ha : 0 < a) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖1 - singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 ≤
      2 * (1 - Real.exp (-a)) := by
  have hdiff : DiffContOnCl ℂ (singularInner a) (Metric.ball (0 : ℂ) |r|) := by
    have hsub : closure (Metric.ball (0 : ℂ) |r|) ⊆ unitDisk := by
      rw [abs_of_pos hr.1]
      exact Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hr.2)
    exact ((singularInner_isInHInfty a ha).1.mono hsub).diffContOnCl
  have havg : Real.circleAverage (singularInner a) 0 r = singularInner a 0 :=
    hdiff.circleAverage
  have h0 : singularInner a 0 = Complex.exp (-(a : ℂ)) := by
    simp [singularInner]
  rw [h0] at havg
  have hcont_c := continuous_singularInner_circle a ha hr
  have havg_re : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re = Real.exp (-a) := by
    have hcircle : Real.circleAverage (singularInner a) 0 r =
        (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi),
          singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
      rw [Real.circleAverage_def]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simp only [circleMap, zero_add, mul_comm Complex.I]
    rw [hcircle] at havg
    have hint : IntervalIntegrable
        (fun θ : ℝ => singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
        volume 0 (2 * Real.pi) := hcont_c.intervalIntegrable 0 (2 * Real.pi)
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint
    simp only [Complex.reCLM_apply] at hcomm
    have hre := congrArg Complex.re havg
    simp only [Complex.real_smul, Complex.re_ofReal_mul] at hre
    rw [← hcomm] at hre
    have hexp_re : (Complex.exp (-(a : ℂ))).re = Real.exp (-a) := by
      have : -(a : ℂ) = ((-a : ℝ) : ℂ) := by push_cast; ring
      rw [this, ← Complex.ofReal_exp, Complex.ofReal_re]
    rw [hexp_re] at hre
    exact hre
  have hpt : ∀ θ : ℝ,
      ‖1 - singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 ≤
        2 - 2 * (singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re := by
    intro θ
    set w := singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    have hz : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ unitDisk := by
      rw [mem_unitDisk_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
          norm_exp_I_mul_ofReal, mul_one]
      exact hr.2
    have hw : ‖w‖ ≤ 1 := singularInner_norm_le_one a ha hz
    have hsq : ‖1 - w‖ ^ 2 = 1 - 2 * w.re + ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
      ring
    nlinarith [norm_nonneg w]
  have hint_lhs : IntervalIntegrable
      (fun θ : ℝ => ‖1 - singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2)
      volume 0 (2 * Real.pi) :=
    (((continuous_const.sub hcont_c).norm).pow 2).intervalIntegrable 0 (2 * Real.pi)
  have hint_re : IntervalIntegrable
      (fun θ : ℝ => (singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re)
      volume 0 (2 * Real.pi) :=
    (Complex.continuous_re.comp hcont_c).intervalIntegrable 0 (2 * Real.pi)
  have hint_rhs : IntervalIntegrable
      (fun θ : ℝ => 2 - 2 * (singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re)
      volume 0 (2 * Real.pi) :=
    intervalIntegrable_const.sub (hint_re.const_mul 2)
  have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    hint_lhs hint_rhs (fun θ _ => hpt θ)
  have hrhs_eval : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (2 - 2 * (singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re) =
      2 * (1 - Real.exp (-a)) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hint_re.const_mul 2),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    simp only [sub_zero, smul_eq_mul]
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    calc (2 * Real.pi)⁻¹ * (2 * Real.pi * 2 - 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re)
        = 2 - 2 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re) := by
          field_simp [hpi_ne]
      _ = 2 - 2 * Real.exp (-a) := by rw [havg_re]
      _ = 2 * (1 - Real.exp (-a)) := by ring
  calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖1 - singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2
      ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (2 - 2 * (singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = 2 * (1 - Real.exp (-a)) := hrhs_eval

private lemma hardyNorm_one_sub_singularInner_le (p : ℝ) (hp : 0 < p) (a : ℝ) (ha : 0 < a) :
    hardyNorm p (fun z => 1 - singularInner a z) ≤
      if 2 ≤ p then (2 ^ (p - 1) * (1 - Real.exp (-a))) ^ (1 / p)
      else Real.sqrt (2 * (1 - Real.exp (-a))) := by
  unfold hardyNorm
  have hne : {y : ℝ | ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      y = ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖1 - singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p) ^ (1 / p)}.Nonempty :=
    ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  apply csSup_le hne
  rintro y ⟨r, hr, rfl⟩
  have hdelta_pos : 0 < 2 * (1 - Real.exp (-a)) := by
    have hlt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hl2 := l2_mean_one_sub_singularInner_le a ha hr
  have hcont_c := continuous_singularInner_circle a ha hr
  have hint_p : IntervalIntegrable
      (fun θ : ℝ => ‖1 - singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p)
      volume 0 (2 * Real.pi) :=
    (((continuous_const.sub hcont_c).norm).rpow_const (fun _ => Or.inr hp.le)).intervalIntegrable
      0 (2 * Real.pi)
  have hint_2 : IntervalIntegrable
      (fun θ : ℝ => ‖1 - singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2)
      volume 0 (2 * Real.pi) :=
    (((continuous_const.sub hcont_c).norm).pow 2).intervalIntegrable 0 (2 * Real.pi)
  have hint_nn : 0 ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖1 - singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p := by
    apply mul_nonneg (by positivity)
    exact intervalIntegral.integral_nonneg (by positivity) fun θ _ =>
      Real.rpow_nonneg (norm_nonneg _) p
  split_ifs with hp2
  · have hpt : ∀ θ : ℝ,
        ‖1 - singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p ≤
          2 ^ (p - 2) * ‖1 - singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 := by
      intro θ
      set u := ‖1 - singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖
      have hu_nn : 0 ≤ u := norm_nonneg _
      have hz : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ unitDisk := by
        rw [mem_unitDisk_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
            norm_exp_I_mul_ofReal, mul_one]
        exact hr.2
      have hu_le2 : u ≤ 2 := by
        calc u ≤ ‖(1 : ℂ)‖ + ‖singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ :=
              norm_sub_le _ _
          _ ≤ 1 + 1 := by simpa using singularInner_norm_le_one a ha hz
          _ = 2 := by norm_num
      rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
      · rw [← hu0, Real.zero_rpow hp.ne']; positivity
      · have hsplit : u ^ p = u ^ (p - 2) * u ^ 2 := by
          rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu_pos]
          congr 1; norm_num
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hu_nn hu_le2 (by linarith)) (sq_nonneg u)
    have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      hint_p (hint_2.const_mul (2 ^ (p - 2))) (fun θ _ => hpt θ)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hinner : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖1 - singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p ≤
        2 ^ (p - 1) * (1 - Real.exp (-a)) := by
      calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖1 - singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p
          ≤ (2 * Real.pi)⁻¹ * (2 ^ (p - 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖1 - singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = 2 ^ (p - 2) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖1 - singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) := by ring
        _ ≤ 2 ^ (p - 2) * (2 * (1 - Real.exp (-a))) :=
            mul_le_mul_of_nonneg_left hl2 (by positivity)
        _ = 2 ^ (p - 1) * (1 - Real.exp (-a)) := by
            have h2p : (2 : ℝ) ^ (p - 2) * 2 = 2 ^ (p - 1) := by
              conv_lhs => arg 2; rw [← Real.rpow_one (2 : ℝ)]
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1; ring
            rw [← mul_assoc, h2p]
    exact Real.rpow_le_rpow hint_nn hinner (by positivity)
  · push Not at hp2
    let δ : ℝ := 2 * (1 - Real.exp (-a))
    have hδ : 0 < δ := hdelta_pos
    have hpt : ∀ θ : ℝ,
        ‖1 - singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p ≤
          δ ^ (p / 2) * ((p / 2) *
            (‖1 - singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 / δ) +
            (1 - p / 2)) := by
      intro θ
      set u := ‖1 - singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖
      have hu_nn : 0 ≤ u := norm_nonneg _
      have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := p / 2) (w₂ := 1 - p / 2)
        (p₁ := u ^ 2 / δ) (p₂ := 1) (by linarith) (by linarith) (by positivity) (by norm_num) (by ring)
      rw [Real.one_rpow, mul_one, mul_one] at hgm
      have hlhs_eq : u ^ p = δ ^ (p / 2) * (u ^ 2 / δ) ^ (p / 2) := by
        rw [Real.div_rpow (sq_nonneg u) hδ.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hδ _).ne',
            ← Real.rpow_natCast u 2, ← Real.rpow_mul hu_nn]
        congr 1; push_cast; ring
      rw [hlhs_eq]
      exact mul_le_mul_of_nonneg_left hgm (by positivity)
    have hint_rhs : IntervalIntegrable
        (fun θ : ℝ => δ ^ (p / 2) * ((p / 2) *
          (‖1 - singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 / δ) +
          (1 - p / 2))) volume 0 (2 * Real.pi) :=
      (((hint_2.div_const δ).const_mul (p / 2)).add intervalIntegrable_const).const_mul _
    have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      hint_p hint_rhs (fun θ _ => hpt θ)
    have hinner : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖1 - singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p ≤
        δ ^ (p / 2) := by
      calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖1 - singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p
          ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              δ ^ (p / 2) * ((p / 2) *
                (‖1 - singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 / δ) +
                (1 - p / 2)) := mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = δ ^ (p / 2) * ((p / 2) *
              (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
                ‖1 - singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) / δ) +
              (1 - p / 2)) := by
            rw [intervalIntegral.integral_const_mul,
                intervalIntegral.integral_add ((hint_2.div_const δ).const_mul (p / 2))
                  intervalIntegrable_const,
                intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
                intervalIntegral.integral_const]
            simp only [sub_zero, smul_eq_mul]
            have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
            field_simp [hpi_ne, hδ.ne']
        _ ≤ δ ^ (p / 2) * ((p / 2) * (δ / δ) + (1 - p / 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hdiv : ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
                ‖1 - singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) / δ ≤
                δ / δ := div_le_div_of_nonneg_right hl2 hδ.le
            nlinarith
        _ = δ ^ (p / 2) := by rw [div_self hδ.ne']; ring
    calc ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖1 - singularInner a ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p) ^ (1 / p)
        ≤ (δ ^ (p / 2)) ^ (1 / p) := Real.rpow_le_rpow hint_nn hinner (by positivity)
      _ = δ ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_mul hδ.le]
          congr 1; field_simp
      _ = Real.sqrt δ := (Real.sqrt_eq_rpow δ).symm

private lemma part1_proof (p : ℝ) (hp : 0 < p) (ε : ℝ) (hε : 0 < ε) :
    ∃ h : ℂ → ℂ, IsInHInfty h ∧ ¬ IsOuter h ∧ hardyNorm p (fun z => 1 - h z) < ε := by
  have h1 : Tendsto (fun a : ℝ => 1 - Real.exp (-a)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have ht : Tendsto (fun a : ℝ => 1 - Real.exp (-a)) (nhds 0) (nhds (1 - Real.exp (-0))) :=
      (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousAt.tendsto
    simp only [neg_zero, Real.exp_zero, sub_self] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  by_cases hp2 : 2 ≤ p
  · have ht : Tendsto (fun a : ℝ => (2 ^ (p - 1) * (1 - Real.exp (-a))) ^ (1 / p))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hmul : Tendsto (fun a : ℝ => 2 ^ (p - 1) * (1 - Real.exp (-a)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using h1.const_mul (2 ^ (p - 1))
      have hrp := (Real.continuousAt_rpow_const (0 : ℝ) (1 / p) (Or.inr (by positivity))).tendsto.comp hmul
      rw [Real.zero_rpow (by positivity : (1 / p : ℝ) ≠ 0)] at hrp
      exact hrp
    have hev := (ht.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin
    obtain ⟨a, ha_lt, ha_pos⟩ := hev.exists
    refine ⟨singularInner a, singularInner_isInHInfty a ha_pos,
      singularInner_not_isOuter a ha_pos, ?_⟩
    have hle := hardyNorm_one_sub_singularInner_le p hp a ha_pos
    rw [if_pos hp2] at hle
    exact lt_of_le_of_lt hle ha_lt
  · have ht : Tendsto (fun a : ℝ => Real.sqrt (2 * (1 - Real.exp (-a))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hmul : Tendsto (fun a : ℝ => 2 * (1 - Real.exp (-a)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using h1.const_mul 2
      have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hmul
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt
    have hev := (ht.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin
    obtain ⟨a, ha_lt, ha_pos⟩ := hev.exists
    refine ⟨singularInner a, singularInner_isInHInfty a ha_pos,
      singularInner_not_isOuter a ha_pos, ?_⟩
    have hle := hardyNorm_one_sub_singularInner_le p hp a ha_pos
    rw [if_neg hp2] at hle
    exact lt_of_le_of_lt hle ha_lt

/-! ### Section 3: Master Lemma (`∑ ‖c n‖^2 < ∞ → exp(∑ c n z^n)` is outer) -/

private lemma fourier_two_pi_coe (k : ℤ) (θ : ℝ) :
    @fourier (2 * Real.pi) k (θ : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  push_cast
  field_simp [hpi]

private lemma summable_mul_pow_of_sq_summable {c : ℕ → ℂ} (hc : Summable (fun n => ‖c n‖ ^ 2))
    {z : ℂ} (hz : z ∈ unitDisk) : Summable (fun n => c n * z ^ n) := by
  have hz_lt : ‖z‖ < 1 := norm_lt_one_of_mem_unitDisk hz
  have hgeom : Summable (fun n : ℕ => ‖z‖ ^ (2 * n)) := by
    have : (fun n : ℕ => ‖z‖ ^ (2 * n)) = fun n => (‖z‖ ^ 2) ^ n := by
      ext n; rw [pow_mul]
    rw [this]
    exact summable_geometric_of_lt_one (sq_nonneg _) (by nlinarith [norm_nonneg z])
  have hnorm : Summable (fun n : ℕ => ‖c n * z ^ n‖) := by
    refine (hc.add hgeom).of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_
    rw [norm_mul, norm_pow]
    have h2 : ‖z‖ ^ (2 * n) = (‖z‖ ^ n) ^ 2 := by rw [pow_mul', sq]
    rw [h2]
    nlinarith [sq_nonneg (‖c n‖ - ‖z‖ ^ n)]
  exact hnorm.of_norm

private lemma l2_exp_isOuter {c : ℕ → ℂ} (hc : Summable (fun n => ‖c n‖ ^ 2)) :
    IsOuter (fun z => Complex.exp (∑' n : ℕ, c n * z ^ n)) := by
  have hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let a : ℤ → ℂ := fun k => if 0 ≤ k then c k.toNat else 0
  have ha_sq : Summable (fun k : ℤ => ‖a k‖ ^ 2) := by
    have hinj : Function.Injective (fun n : ℕ => (n : ℤ)) := Int.ofNat_injective
    rw [← Function.Injective.summable_iff hinj (fun k hk => by
      simp only [Set.mem_range, not_exists] at hk
      have hneg : ¬ (0 ≤ k) := by
        intro h0
        exact hk k.toNat (Int.toNat_of_nonneg h0)
      simp [a, hneg])]
    simpa [Function.comp_def, a] using hc
  have ha_mem : Memℓp a 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa using ha_sq
  let a_lp : lp (fun _ : ℤ => ℂ) 2 := ⟨a, ha_mem⟩
  let L_star : Lp ℂ 2 (@haarAddCircle (2 * Real.pi) hT) := fourierBasis.repr.symm a_lp
  have hcoeff : ∀ k : ℤ, fourierCoeff (L_star : AddCircle (2 * Real.pi) → ℂ) k = a k := by
    intro k
    rw [← fourierBasis_repr]
    simp [L_star, a_lp]
  let G_circ : AddCircle (2 * Real.pi) → ℝ := fun t => (L_star t).re
  let G : ℝ → ℝ := fun θ => G_circ (θ : AddCircle (2 * Real.pi))
  have hL_int : Integrable (L_star : AddCircle (2 * Real.pi) → ℂ) (@haarAddCircle (2 * Real.pi) hT) :=
    (Lp.memLp L_star).integrable one_le_two
  have hG_circ_int : Integrable G_circ (@haarAddCircle (2 * Real.pi) hT) :=
    hL_int.re
  have hG_circ_vol : Integrable G_circ (volume : Measure (AddCircle (2 * Real.pi))) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact hG_circ_int.smul_measure ENNReal.ofReal_ne_top
  have hG_int : IntervalIntegrable G volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hmp := AddCircle.measurePreserving_mk (2 * Real.pi) 0
    have hmap : Integrable G_circ (Measure.map ((↑) : ℝ → AddCircle (2 * Real.pi))
        (volume.restrict (Set.Ioc 0 (0 + 2 * Real.pi)))) := by
      rwa [hmp.map_eq]
    have hcomp := (integrable_map_measure hmap.aestronglyMeasurable
      hmp.measurable.aemeasurable).mp hmap
    rw [zero_add] at hcomp
    exact hcomp
  have hG_coeff : ∀ n : ℕ,
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * (G θ : ℂ) =
      if n = 0 then ((c 0).re : ℂ) else c n / 2 := by
    intro n
    have hfc := fourierCoeff_eq_intervalIntegral (T := 2 * Real.pi)
      (fun t => (G_circ t : ℂ)) (n : ℤ) 0
    simp only [zero_add, one_div, smul_eq_mul] at hfc
    have hfc_eq : fourierCoeff (T := 2 * Real.pi) (fun t => (G_circ t : ℂ)) (n : ℤ) =
        (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * (G θ : ℂ) := by
      rw [hfc, Complex.real_smul]
      congr 1
      · push_cast; rfl
      · apply intervalIntegral.integral_congr
        intro θ _
        dsimp only
        rw [fourier_two_pi_coe]
        congr 2
        push_cast; ring
    rw [← hfc_eq]
    have hre_split : (fun t : AddCircle (2 * Real.pi) => (G_circ t : ℂ)) =
        fun t => (1 / 2 : ℂ) * ((L_star : AddCircle (2 * Real.pi) → ℂ) +
          fun s => conj (L_star s)) t := by
      ext t
      simp only [G_circ, Pi.add_apply]
      rw [Complex.add_conj]
      push_cast
      ring
    have hconj_int : Integrable (fun t : AddCircle (2 * Real.pi) => conj (L_star t))
        (@haarAddCircle (2 * Real.pi) hT) :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hL_int
    have hfc_conj : fourierCoeff (T := 2 * Real.pi)
        (fun t : AddCircle (2 * Real.pi) => conj (L_star t)) (n : ℤ) =
        conj (fourierCoeff (T := 2 * Real.pi) (L_star : AddCircle (2 * Real.pi) → ℂ) (-(n : ℤ))) := by
      unfold fourierCoeff
      simp only [smul_eq_mul, neg_neg]
      rw [← integral_conj]
      congr 1; ext t
      rw [map_mul, ← fourier_neg]
    rw [hre_split, fourierCoeff.const_mul, fourierCoeff.add hL_int hconj_int,
        Pi.add_apply, hfc_conj, hcoeff (n : ℤ), hcoeff (-(n : ℤ))]
    cases n with
    | zero =>
        simp only [a, Int.natCast_zero, neg_zero, le_refl, ↓reduceIte, Int.toNat_zero]
        rw [Complex.add_conj]
        push_cast
        ring
    | succ m =>
        have hpos : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
        have hneg : ¬ ((0 : ℤ) ≤ -((m + 1 : ℕ) : ℤ)) := by omega
        simp only [a, hpos, hneg, ↓reduceIte, Int.toNat_natCast, map_zero, add_zero,
          Nat.succ_ne_zero]
        ring
  refine ⟨Complex.exp (Complex.I * ((c 0).im : ℂ)), G, ?_, hG_int, ?_⟩
  · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  · intro z hz
    have hG_ioc : IntegrableOn G (Set.Ioc 0 (2 * Real.pi)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hG_int
    let term : ℕ → ℝ → ℂ := fun n θ =>
      herglotzCoeff n * z ^ n * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * (G θ : ℂ)
    have hterm_int : ∀ n : ℕ, Integrable (term n) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
      intro n
      have hcont : Continuous (fun θ : ℝ =>
          herglotzCoeff n * z ^ n * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) := by
        fun_prop
      have hbdd : ∀ θ : ℝ, ‖herglotzCoeff n * z ^ n * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))‖ ≤
          2 * ‖z‖ ^ n := by
        intro θ
        have hexp : ‖Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
          have : -Complex.I * (n : ℂ) * (θ : ℂ) = ((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, norm_mul, norm_pow, hexp, mul_one]
        have hhc : ‖herglotzCoeff n‖ ≤ 2 := by
          unfold herglotzCoeff; split_ifs <;> norm_num
        exact mul_le_mul_of_nonneg_right hhc (pow_nonneg (norm_nonneg z) n)
      exact hG_ioc.ofReal.bdd_mul hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbdd)
    have hterm_summ_lint : ∑' n : ℕ, ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖term n θ‖ₑ ≠ ⊤ := by
      have hle : ∀ n : ℕ, ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖term n θ‖ₑ ≤
          ENNReal.ofReal (2 * ‖z‖ ^ n) * ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖G θ‖ₑ := by
        intro n
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun θ => ?_
        have hexp : ‖Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
          have : -Complex.I * (n : ℂ) * (θ : ℂ) = ((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        have hhc : ‖herglotzCoeff n‖ ≤ 2 := by
          unfold herglotzCoeff; split_ifs <;> norm_num
        have hnorm_le : ‖term n θ‖ ≤ (2 * ‖z‖ ^ n) * ‖G θ‖ := by
          simp only [term, norm_mul, norm_pow, hexp, mul_one, Complex.norm_real]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hhc (pow_nonneg (norm_nonneg z) n)) (norm_nonneg _)
        rw [← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hnorm_le
      have hG_fin : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖G θ‖ₑ < ⊤ := hG_ioc.2
      have hgeom : ∑' n : ℕ, ENNReal.ofReal (2 * ‖z‖ ^ n) ≠ ⊤ := by
        have hs : Summable (fun n : ℕ => 2 * ‖z‖ ^ n) :=
          (summable_geometric_of_lt_one (norm_nonneg z) (norm_lt_one_of_mem_unitDisk hz)).mul_left 2
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
        exact ENNReal.ofReal_ne_top
      have htot : ∑' n : ℕ, ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖term n θ‖ₑ ≤
          (∑' n : ℕ, ENNReal.ofReal (2 * ‖z‖ ^ n)) *
            ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖G θ‖ₑ := by
        rw [← ENNReal.tsum_mul_right]
        exact ENNReal.tsum_le_tsum hle
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hgeom hG_fin.ne) htot
    have hswap := integral_tsum (fun n => (hterm_int n).aestronglyMeasurable) hterm_summ_lint
    have hpt_sum : ∀ θ : ℝ,
        ∑' n : ℕ, term n θ =
          ((Complex.exp (Complex.I * (θ : ℂ)) + z) /
            (Complex.exp (Complex.I * (θ : ℂ)) - z)) * (G θ : ℂ) := by
      intro θ
      exact ((hasSum_herglotz_kernel hz θ).mul_right (G θ : ℂ)).tsum_eq
    have hint_eq : (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((Complex.exp (Complex.I * (θ : ℂ)) + z) /
            (Complex.exp (Complex.I * (θ : ℂ)) - z)) * (G θ : ℂ) =
        (∑' n : ℕ, c n * z ^ n) - Complex.I * ((c 0).im : ℂ) := by
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      simp_rw [← hpt_sum, hswap, ← tsum_mul_left]
      have hterm_eval : ∀ n : ℕ,
          (2 * Real.pi : ℂ)⁻¹ * ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), term n θ =
            if n = 0 then ((c 0).re : ℂ) else c n * z ^ n := by
        intro n
        have hpull : ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), term n θ =
            herglotzCoeff n * z ^ n * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * (G θ : ℂ) := by
          rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
              ← integral_const_mul]
          congr 1; ext θ; simp only [term]; ring
        rw [hpull]
        calc (2 * Real.pi : ℂ)⁻¹ * (herglotzCoeff n * z ^ n *
                ∫ θ in (0 : ℝ)..(2 * Real.pi),
                  Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * (G θ : ℂ))
            = herglotzCoeff n * z ^ n * ((2 * Real.pi : ℂ)⁻¹ *
                ∫ θ in (0 : ℝ)..(2 * Real.pi),
                  Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * (G θ : ℂ)) := by ring
          _ = herglotzCoeff n * z ^ n * (if n = 0 then ((c 0).re : ℂ) else c n / 2) := by
              rw [hG_coeff n]
          _ = if n = 0 then ((c 0).re : ℂ) else c n * z ^ n := by
              cases n with
              | zero => simp [herglotzCoeff]
              | succ m =>
                  simp only [herglotzCoeff, Nat.succ_ne_zero, ↓reduceIte]
                  ring
      simp_rw [hterm_eval]
      have hs1 : Summable (fun n : ℕ => c n * z ^ n) := summable_mul_pow_of_sq_summable hc hz
      have hs2 : Summable (fun n : ℕ => if n = 0 then ((c 0).re : ℂ) else c n * z ^ n) := by
        rw [← summable_nat_add_iff 1]
        have hs1' := (summable_nat_add_iff 1).mpr hs1
        simpa using hs1'
      rw [hs2.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
      simp only [↓reduceIte, Nat.succ_ne_zero, pow_zero, mul_one]
      linear_combination Complex.re_add_im (c 0)
    dsimp only
    rw [hint_eq, ← Complex.exp_add]
    congr 1
    ring

/-! ### Section 4: Group properties of `IsOuter`, `‖1 - f‖_∞ < 1 → IsOuter f`, polynomials, Part 2 -/

private lemma isOuter_congr {g₁ g₂ : ℂ → ℂ} (h₁ : IsOuter g₁)
    (heq : ∀ z ∈ unitDisk, g₁ z = g₂ z) : IsOuter g₂ := by
  obtain ⟨α, G, hα, hG, hrep⟩ := h₁
  exact ⟨α, G, hα, hG, fun z hz => by rw [← heq z hz, hrep z hz]⟩

private lemma isOuter_ne_zero {g : ℂ → ℂ} (hg : IsOuter g) {z : ℂ} (hz : z ∈ unitDisk) :
    g z ≠ 0 := by
  obtain ⟨α, G, hα, _, hrep⟩ := hg
  rw [hrep z hz]
  have hα0 : α ≠ 0 := by intro h0; rw [h0, norm_zero] at hα; norm_num at hα
  exact mul_ne_zero hα0 (Complex.exp_ne_zero _)

private lemma isOuter_const {a : ℂ} (ha : a ≠ 0) : IsOuter (fun _ => a) := by
  let c : ℕ → ℂ := fun n => if n = 0 then Complex.log a else 0
  have hc : Summable (fun n => ‖c n‖ ^ 2) := by
    refine summable_of_ne_finset_zero (s := {0}) ?_
    intro n hn
    simp only [Finset.mem_singleton] at hn
    simp [c, hn]
  have hout := l2_exp_isOuter hc
  refine isOuter_congr hout ?_
  intro z _
  have hsum : ∑' n : ℕ, c n * z ^ n = Complex.log a := by
    rw [tsum_eq_single 0]
    · simp [c]
    · intro n hn; simp [c, hn]
  rw [hsum, Complex.exp_log ha]

private lemma isOuter_mul {g₁ g₂ : ℂ → ℂ} (h₁ : IsOuter g₁) (h₂ : IsOuter g₂) :
    IsOuter (fun z => g₁ z * g₂ z) := by
  obtain ⟨α₁, G₁, hα₁, hG₁, hrep₁⟩ := h₁
  obtain ⟨α₂, G₂, hα₂, hG₂, hrep₂⟩ := h₂
  refine ⟨α₁ * α₂, fun θ => G₁ θ + G₂ θ, by rw [norm_mul, hα₁, hα₂, mul_one], hG₁.add hG₂, ?_⟩
  intro z hz
  have hcont := continuousOn_herglotz_kernel hz
  have hi1 := (intervalIntegrable_ofReal hG₁).continuousOn_mul hcont
  have hi2 := (intervalIntegrable_ofReal hG₂).continuousOn_mul hcont
  have hadd_int : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((Complex.exp (Complex.I * (θ : ℂ)) + z) /
          (Complex.exp (Complex.I * (θ : ℂ)) - z)) * ((G₁ θ + G₂ θ : ℝ) : ℂ) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((Complex.exp (Complex.I * (θ : ℂ)) + z) /
          (Complex.exp (Complex.I * (θ : ℂ)) - z)) * (G₁ θ : ℂ)) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((Complex.exp (Complex.I * (θ : ℂ)) + z) /
          (Complex.exp (Complex.I * (θ : ℂ)) - z)) * (G₂ θ : ℂ)) := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    apply intervalIntegral.integral_congr
    intro θ _; push_cast; ring
  dsimp only
  rw [hrep₁ z hz, hrep₂ z hz, hadd_int, mul_add, Complex.exp_add]
  ring

private lemma isOuter_inv {g : ℂ → ℂ} (hg : IsOuter g) : IsOuter (fun z => (g z)⁻¹) := by
  obtain ⟨α, G, hα, hG, hrep⟩ := hg
  refine ⟨α⁻¹, fun θ => -G θ, by rw [norm_inv, hα, inv_one], hG.neg, ?_⟩
  intro z hz
  have hneg_int : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((Complex.exp (Complex.I * (θ : ℂ)) + z) /
          (Complex.exp (Complex.I * (θ : ℂ)) - z)) * ((-G θ : ℝ) : ℂ) =
      -(∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((Complex.exp (Complex.I * (θ : ℂ)) + z) /
          (Complex.exp (Complex.I * (θ : ℂ)) - z)) * (G θ : ℂ)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro θ _; push_cast; ring
  dsimp only
  rw [hrep z hz, hneg_int, mul_neg, Complex.exp_neg, mul_inv]

private lemma isOuter_sub_const {ζ : ℂ} (hζ : 1 ≤ ‖ζ‖) : IsOuter (fun z => z - ζ) := by
  have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ; linarith
  let c : ℕ → ℂ := fun n => if n = 0 then 0 else -((ζ⁻¹) ^ n / (n : ℂ))
  have hc : Summable (fun n : ℕ => ‖c n‖ ^ 2) := by
    have hp2 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
      simp
    refine hp2.of_nonneg_of_le (fun n => sq_nonneg _) fun n => ?_
    cases n with
    | zero => simp [c]
    | succ m =>
        simp only [c, Nat.succ_ne_zero, ↓reduceIte, norm_neg, norm_div, norm_pow, norm_inv,
          Complex.norm_natCast]
        have hinv_le : ‖ζ‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hζ
        have hpow_le : (‖ζ‖⁻¹) ^ (m + 1) ≤ 1 := pow_le_one₀ (by positivity) hinv_le
        rw [div_pow]
        exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg (inv_nonneg.mpr (norm_nonneg ζ)) (m + 1)])
          (sq_nonneg _)
  have hout1 := l2_exp_isOuter hc
  have hout2 : IsOuter (fun z => 1 - z / ζ) := by
    refine isOuter_congr hout1 ?_
    intro z hz
    have hw : ‖z / ζ‖ < 1 := by
      rw [norm_div]
      exact (div_lt_one (by linarith)).mpr (lt_of_lt_of_le (norm_lt_one_of_mem_unitDisk hz) hζ)
    have hlog := (Complex.hasSum_taylorSeries_neg_log hw).neg
    have hsum_eq : ∑' n : ℕ, c n * z ^ n = Complex.log (1 - z / ζ) := by
      have hfn : (fun n : ℕ => c n * z ^ n) = fun n : ℕ => -((z / ζ) ^ n / (n : ℂ)) := by
        ext n
        cases n with
        | zero => simp [c]
        | succ m =>
            simp only [c, Nat.succ_ne_zero, ↓reduceIte, div_eq_mul_inv, mul_pow]
            ring
      rw [hfn, hlog.tsum_eq, neg_neg]
    rw [hsum_eq, Complex.exp_log]
    intro h0
    have : z / ζ = 1 := (sub_eq_zero.mp h0).symm
    rw [this, norm_one] at hw
    exact lt_irrefl 1 hw
  have hout3 := isOuter_mul (isOuter_const (neg_ne_zero.mpr hζ_ne)) hout2
  refine isOuter_congr hout3 ?_
  intro z _
  field_simp [hζ_ne]
  ring

private lemma isOuter_polynomial_of_ne_zero :
    ∀ (d : ℕ) (P : Polynomial ℂ), P.natDegree ≤ d →
      (∀ z ∈ unitDisk, P.eval z ≠ 0) → IsOuter (fun z => P.eval z)
  | 0, P, hd, hne => by
      have hdeg0 : P.natDegree = 0 := Nat.le_zero.mp hd
      have hP : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : P.coeff 0 ≠ 0 := by
        have h0 := hne 0 (by simp [unitDisk])
        conv_lhs at h0 => rw [hP]
        simpa using h0
      refine isOuter_congr (isOuter_const hc0) ?_
      intro z _
      conv_rhs => rw [hP]
      simp
  | d + 1, P, hd, hne => by
      by_cases hdeg0 : P.natDegree = 0
      · exact isOuter_polynomial_of_ne_zero 0 P (by omega) hne
      · have hdeg_ne : P.degree ≠ 0 := by
          intro h0
          apply hdeg0
          rw [Polynomial.natDegree, h0]
          rfl
        obtain ⟨ζ, hζ_root⟩ := IsAlgClosed.exists_root P hdeg_ne
        have hζ_ge : 1 ≤ ‖ζ‖ := by
          by_contra hlt
          push Not at hlt
          exact hne ζ (mem_unitDisk_iff.mpr hlt) hζ_root
        obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hζ_root
        have hP_ne : P ≠ 0 := by
          intro h0; exact hne 0 (by simp [unitDisk]) (by simp [h0])
        have hQ_ne : Q ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hPQ; exact hP_ne hPQ
        have hQ_deg : Q.natDegree ≤ d := by
          have hmul_deg := congrArg Polynomial.natDegree hPQ
          rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero ζ) hQ_ne,
              Polynomial.natDegree_X_sub_C] at hmul_deg
          omega
        have hQ_ne_disk : ∀ z ∈ unitDisk, Q.eval z ≠ 0 := by
          intro z hz hQz
          apply hne z hz
          rw [hPQ, Polynomial.eval_mul, hQz, mul_zero]
        have hout_Q := isOuter_polynomial_of_ne_zero d Q hQ_deg hQ_ne_disk
        have hout_lin := isOuter_sub_const hζ_ge
        refine isOuter_congr (isOuter_mul hout_lin hout_Q) ?_
        intro z _
        rw [hPQ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

private lemma taylor_coeff_sq_summable_of_bounded {L : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ L unitDisk) {M : ℝ}
    (hbdd : ∀ z ∈ unitDisk, ‖L z‖ ≤ M) :
    Summable (fun n : ℕ => ‖(Nat.factorial n : ℂ)⁻¹ * iteratedDeriv n L 0‖ ^ 2) := by
  let c : ℕ → ℂ := fun n => (Nat.factorial n : ℂ)⁻¹ * iteratedDeriv n L 0
  have hfin_le : ∀ F : Finset ℕ, ∑ n ∈ F, ‖c n‖ ^ 2 ≤ M ^ 2 := by
    intro F
    have htend : Tendsto (fun r : ℝ => ∑ n ∈ F, ‖c n‖ ^ 2 * r ^ (2 * n))
        (nhdsWithin 1 (Set.Ioo 0 1)) (nhds (∑ n ∈ F, ‖c n‖ ^ 2)) := by
      have hc_cont : Continuous (fun r : ℝ => ∑ n ∈ F, ‖c n‖ ^ 2 * r ^ (2 * n)) := by
        fun_prop
      have h1 := hc_cont.continuousAt.tendsto (x := (1 : ℝ))
      simp only [one_pow, mul_one] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hne : (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact ⟨by norm_num, le_rfl⟩
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr_pos : 0 < r := hr.1
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    let f_r : ℝ → ℂ := fun θ => L ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    have hf_cont : Continuous f_r := by
      let γ : ℝ → ℂ := fun θ => (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      have hγ : Continuous γ := by fun_prop
      rw [continuous_iff_continuousAt]
      intro θ
      have hz : γ θ ∈ unitDisk := by
        rw [mem_unitDisk_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
            norm_exp_I_mul_ofReal, mul_one]
        exact hr.2
      exact (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).continuousAt.comp
        hγ.continuousAt
    have hf_L2 : MemLp f_r 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
      refine MemLp.of_bound hf_cont.aestronglyMeasurable M (Filter.Eventually.of_forall fun θ => ?_)
      have hz : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ unitDisk := by
        rw [mem_unitDisk_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
            norm_exp_I_mul_ofReal, mul_one]
        exact hr.2
      exact hbdd _ hz
    have hparseval := hasSum_sq_fourierCoeffOn h2pi_pos hf_L2
    have hfc_eq : ∀ n : ℕ, fourierCoeffOn h2pi_pos f_r (n : ℤ) = c n * (r : ℂ) ^ n := by
      intro n
      rw [fourierCoeffOn_eq_integral]
      simp only [sub_zero, smul_eq_mul]
      have hr' : r < (r + 1) / 2 := by linarith [hr.2]
      have hr'_lt : (r + 1) / 2 < 1 := by linarith [hr.2]
      have hr'_pos : 0 < (r + 1) / 2 := by linarith [hr_pos]
      have hs_r' : Summable (fun k : ℕ => c k * (((r + 1) / 2 : ℝ) : ℂ) ^ k) := by
        have hts := Complex.hasSum_taylorSeries_on_ball (c := (0 : ℂ)) (r := 1) hdiff
          (z := (((r + 1) / 2 : ℝ) : ℂ)) (by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos hr'_pos]
            exact hr'_lt)
        have heq : (fun k : ℕ => c k * (((r + 1) / 2 : ℝ) : ℂ) ^ k) =
            fun k => (Nat.factorial k : ℂ)⁻¹ • ((((r + 1) / 2 : ℝ) : ℂ) - 0) ^ k • iteratedDeriv k L 0 := by
          ext k; simp only [c, sub_zero, smul_eq_mul]; ring
        rw [heq]
        exact hts.summable
      have hcr_summ : Summable (fun k : ℕ => ‖c k‖ * r ^ k) := by
        have ht0 : Tendsto (fun k : ℕ => ‖c k * (((r + 1) / 2 : ℝ) : ℂ) ^ k‖) atTop (nhds 0) := by
          simpa using hs_r'.tendsto_atTop_zero.norm
        obtain ⟨B, hB⟩ := ht0.bddAbove_range
        have hB_nn : 0 ≤ B := le_trans (norm_nonneg _) (hB ⟨0, rfl⟩)
        have hratio : r / ((r + 1) / 2) < 1 := (div_lt_one hr'_pos).mpr hr'
        have hgeom : Summable (fun k : ℕ => B * (r / ((r + 1) / 2)) ^ k) :=
          (summable_geometric_of_lt_one (by positivity) hratio).mul_left B
        refine hgeom.of_nonneg_of_le (fun k => by positivity) fun k => ?_
        have hnorm_r' : ‖(((r + 1) / 2 : ℝ) : ℂ)‖ = (r + 1) / 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'_pos]
        have hbk : ‖c k‖ * ((r + 1) / 2) ^ k ≤ B := by
          have hk := hB ⟨k, rfl⟩
          dsimp only at hk
          rw [norm_mul, norm_pow, hnorm_r'] at hk
          exact hk
        have hrew : ‖c k‖ * r ^ k = (‖c k‖ * ((r + 1) / 2) ^ k) * (r / ((r + 1) / 2)) ^ k := by
          rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hr'_pos.ne']
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hbk (by positivity)
      let term : ℕ → ℝ → ℂ := fun k θ =>
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ) / (2 * Real.pi)) *
          (c k * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k)
      have hterm_pt : ∀ θ : ℝ,
          ∑' k : ℕ, term k θ =
            Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ) / (2 * Real.pi)) * f_r θ := by
        intro θ
        have hz : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ unitDisk := by
          rw [mem_unitDisk_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
              norm_exp_I_mul_ofReal, mul_one]
          exact hr.2
        have hts := Complex.taylorSeries_eq_on_ball' hz hdiff
        simp only [sub_zero] at hts
        rw [tsum_mul_left]
        congr 1
      have hterm_norm : ∀ k θ, ‖term k θ‖ = ‖c k‖ * r ^ k := by
        intro k θ
        have h1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ) / (2 * Real.pi))‖ = 1 := by
          have harg : -2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ) / (2 * Real.pi) =
              ((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
            have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi_pos.ne'
            push_cast; field_simp [hpi]
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        simp only [term, norm_mul, h1, one_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr_pos, norm_exp_I_mul_ofReal, mul_one]
      have hterm_lint : ∑' k : ℕ, ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖term k θ‖ₑ ≠ ⊤ := by
        have heval : ∀ k : ℕ, ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖term k θ‖ₑ =
            ENNReal.ofReal (‖c k‖ * r ^ k) * ENNReal.ofReal (2 * Real.pi) := by
          intro k
          simp_rw [← ofReal_norm, hterm_norm]
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
        simp_rw [heval, ENNReal.tsum_mul_right]
        refine ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hcr_summ]
        exact ENNReal.ofReal_ne_top
      have hterm_meas : ∀ k : ℕ, AEStronglyMeasurable (term k)
          (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := fun k =>
        (by fun_prop : Continuous (term k)).aestronglyMeasurable
      have hswap := integral_tsum hterm_meas hterm_lint
      rw [intervalIntegral.integral_of_le h2pi_pos.le, one_div]
      trans (2 * Real.pi : ℝ)⁻¹ • ∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi), ∑' k : ℕ, term k x
      · congr 1
        apply setIntegral_congr_fun measurableSet_Ioc
        intro θ _
        dsimp only
        rw [hterm_pt θ, fourier_coe_apply]
        congr 2
        push_cast; ring
      rw [hswap]
      have hortho : ∀ k : ℕ,
          (2 * Real.pi : ℝ)⁻¹ • ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), term k θ =
            if k = n then c n * (r : ℂ) ^ n else 0 := by
        intro k
        have hrew : ∀ θ : ℝ, term k θ =
            (c k * (r : ℂ) ^ k) * Complex.exp (Complex.I * (((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
          intro θ
          simp only [term, mul_pow, ← Complex.exp_nat_mul]
          have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi_pos.ne'
          calc Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ) / (2 * Real.pi)) *
                  (c k * ((r : ℂ) ^ k * Complex.exp ((k : ℕ) * (Complex.I * (θ : ℂ)))))
              = (c k * (r : ℂ) ^ k) *
                  (Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ) / (2 * Real.pi)) *
                    Complex.exp ((k : ℕ) * (Complex.I * (θ : ℂ)))) := by ring
            _ = (c k * (r : ℂ) ^ k) *
                  Complex.exp (Complex.I * (((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
                rw [← Complex.exp_add]
                congr 2
                push_cast
                field_simp [hpi]
                ring
        simp_rw [hrew]
        rw [integral_const_mul, ← intervalIntegral.integral_of_le h2pi_pos.le]
        by_cases hkn : k = n
        · subst hkn
          simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
            intervalIntegral.integral_const, sub_zero, mul_one, ↓reduceIte,
            Complex.real_smul]
          have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi_pos.ne'
          push_cast
          field_simp [hpi]
        · simp only [hkn, ↓reduceIte]
          have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (Complex.I * (((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) = 0 := by
            let m : ℤ := (k : ℤ) - (n : ℤ)
            have hm_int : m ≠ 0 := by simp only [m]; omega
            have hm : (Complex.I * (m : ℂ)) ≠ 0 :=
              mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm_int)
            let G0 : ℝ → ℂ := fun θ =>
              Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) / (Complex.I * (m : ℂ))
            have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
                HasDerivAt G0 (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) θ := by
              intro θ _
              have hlin : HasDerivAt (fun t : ℝ => Complex.I * (m : ℂ) * (t : ℂ))
                  (Complex.I * (m : ℂ)) θ := by
                simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (m : ℂ))
              have h1 := hlin.cexp.div_const (Complex.I * (m : ℂ))
              have h2 : Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) * (Complex.I * (m : ℂ)) /
                  (Complex.I * (m : ℂ)) = Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) :=
                mul_div_cancel_right₀ _ hm
              rwa [h2] at h1
            have hint' : IntervalIntegrable
                (fun θ : ℝ => Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) volume 0 (2 * Real.pi) :=
              (by fun_prop : Continuous _).intervalIntegrable _ _
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint']
            simp only [G0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
            have h2pi_exp : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
              have : Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
                  (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
              rw [this, Complex.exp_int_mul_two_pi_mul_I]
            rw [h2pi_exp, sub_self]
          rw [hint0, mul_zero, smul_zero]
      rw [Complex.real_smul, ← tsum_mul_left]
      simp_rw [← Complex.real_smul, hortho]
      simp
    have hsum_F_le : ∑ n ∈ F, ‖c n‖ ^ 2 * r ^ (2 * n) ≤
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f_r θ‖ ^ 2 := by
      have hinj : Function.Injective (fun n : ℕ => (n : ℤ)) := Int.ofNat_injective
      have hfin_int : ∑ n ∈ F, ‖fourierCoeffOn h2pi_pos f_r (n : ℤ)‖ ^ 2 ≤
          ∑' k : ℤ, ‖fourierCoeffOn h2pi_pos f_r k‖ ^ 2 := by
        have hmap : ∑ n ∈ F, ‖fourierCoeffOn h2pi_pos f_r (n : ℤ)‖ ^ 2 =
            ∑ k ∈ F.image (fun n : ℕ => (n : ℤ)), ‖fourierCoeffOn h2pi_pos f_r k‖ ^ 2 := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        rw [hmap]
        exact hparseval.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)
      rw [hparseval.tsum_eq, sub_zero, smul_eq_mul] at hfin_int
      have hrew : ∑ n ∈ F, ‖c n‖ ^ 2 * r ^ (2 * n) =
          ∑ n ∈ F, ‖fourierCoeffOn h2pi_pos f_r (n : ℤ)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro n _
        rw [hfc_eq n]
        conv_rhs =>
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos hr_pos, mul_pow, ← pow_mul, mul_comm n 2]
      rw [hrew]
      exact hfin_int
    have havg_le : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f_r θ‖ ^ 2 ≤ M ^ 2 := by
      have hmono := intervalIntegral.integral_mono_on h2pi_pos.le
        ((hf_cont.norm.pow 2).intervalIntegrable 0 (2 * Real.pi))
        (intervalIntegrable_const (μ := volume) (c := M ^ 2)) (fun θ _ => by
          have hz : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ unitDisk := by
            rw [mem_unitDisk_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
                norm_exp_I_mul_ofReal, mul_one]
            exact hr.2
          exact pow_le_pow_left₀ (norm_nonneg _) (hbdd _ hz) 2)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f_r θ‖ ^ 2
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * M ^ 2) := mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = M ^ 2 := by field_simp [h2pi_pos.ne']
    exact le_trans hsum_F_le havg_le
  exact summable_of_sum_le (fun n => sq_nonneg _) hfin_le

private lemma isOuter_of_hInftyNorm_one_sub_lt_one {f : ℂ → ℂ}
    (hf : IsInHInfty f) (hlt : hInftyNorm (fun z => 1 - f z) < 1) : IsOuter f := by
  let ρ : ℝ := hInftyNorm (fun z => 1 - f z)
  have hbdd_sub : BddAbove ((fun z => ‖1 - f z‖) '' unitDisk) := by
    obtain ⟨B, hB⟩ := hf.2
    refine ⟨1 + max B 0, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    have hfz : ‖f z‖ ≤ B := hB ⟨z, hz, rfl⟩
    calc ‖1 - f z‖ ≤ ‖(1 : ℂ)‖ + ‖f z‖ := norm_sub_le _ _
      _ ≤ 1 + max B 0 := by simpa using le_trans hfz (le_max_left B 0)
  have hsub_le : ∀ z ∈ unitDisk, ‖1 - f z‖ ≤ ρ := fun z hz =>
    le_csSup hbdd_sub ⟨z, hz, rfl⟩
  have hρ_nn : 0 ≤ ρ := le_trans (norm_nonneg _) (hsub_le 0 (by simp [unitDisk]))
  have hρ_lt : ρ < 1 := hlt
  have hf_re_pos : ∀ z ∈ unitDisk, 1 - ρ ≤ (f z).re := by
    intro z hz
    have h1 : (1 - f z).re ≤ ‖1 - f z‖ := Complex.re_le_norm _
    have h2 : (1 - f z).re = 1 - (f z).re := by simp
    linarith [hsub_le z hz]
  have hf_slit : ∀ z ∈ unitDisk, f z ∈ Complex.slitPlane := by
    intro z hz
    left
    linarith [hf_re_pos z hz]
  have hf_norm_lo : ∀ z ∈ unitDisk, 1 - ρ ≤ ‖f z‖ := fun z hz =>
    le_trans (hf_re_pos z hz) (Complex.re_le_norm _)
  have hf_norm_hi : ∀ z ∈ unitDisk, ‖f z‖ ≤ 1 + ρ := by
    intro z hz
    calc ‖f z‖ = ‖(1 : ℂ) - (1 - f z)‖ := by ring_nf
      _ ≤ ‖(1 : ℂ)‖ + ‖1 - f z‖ := norm_sub_le _ _
      _ ≤ 1 + ρ := by simpa using hsub_le z hz
  let L : ℂ → ℂ := fun z => Complex.log (f z)
  have hL_diff : DifferentiableOn ℂ L unitDisk := fun z hz =>
    ((hf.1.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).clog (hf_slit z hz)).differentiableWithinAt
  let M : ℝ := max |Real.log (1 - ρ)| |Real.log (1 + ρ)| + Real.pi
  have hL_bdd : ∀ z ∈ unitDisk, ‖L z‖ ≤ M := by
    intro z hz
    have hlog_lo : Real.log (1 - ρ) ≤ Real.log ‖f z‖ :=
      Real.log_le_log (by linarith) (hf_norm_lo z hz)
    have hlog_hi : Real.log ‖f z‖ ≤ Real.log (1 + ρ) :=
      Real.log_le_log (by linarith [hf_norm_lo z hz]) (hf_norm_hi z hz)
    have habs_re : |(L z).re| ≤ max |Real.log (1 - ρ)| |Real.log (1 + ρ)| := by
      simp only [L, Complex.log_re]
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (Real.log (1 - ρ)), le_max_left |Real.log (1 - ρ)| |Real.log (1 + ρ)|]
      · linarith [le_abs_self (Real.log (1 + ρ)), le_max_right |Real.log (1 - ρ)| |Real.log (1 + ρ)|]
    have habs_im : |(L z).im| ≤ Real.pi := by
      simp only [L, Complex.log_im]
      exact Complex.abs_arg_le_pi _
    calc ‖L z‖ ≤ |(L z).re| + |(L z).im| := Complex.norm_le_abs_re_add_abs_im (L z)
      _ ≤ M := add_le_add habs_re habs_im
  have hc_sq := taylor_coeff_sq_summable_of_bounded hL_diff hL_bdd
  have hout := l2_exp_isOuter hc_sq
  refine isOuter_congr hout ?_
  intro z hz
  have hts := Complex.taylorSeries_eq_on_ball' hz hL_diff
  simp only [sub_zero] at hts
  rw [hts]
  have hf_ne : f z ≠ 0 := by
    intro h0
    have := hf_norm_lo z hz
    rw [h0, norm_zero] at this
    linarith
  exact Complex.exp_log hf_ne

private lemma isInHInfty_poly_mul {h : ℂ → ℂ} (hh : IsInHInfty h) (P : Polynomial ℂ) :
    IsInHInfty (fun z => P.eval z * h z) := by
  refine ⟨(P.differentiable.differentiableOn).mul hh.1, ?_⟩
  obtain ⟨Bh, hBh⟩ := hh.2
  have hP_bdd : ∃ Bp : ℝ, 0 ≤ Bp ∧ ∀ z ∈ unitDisk, ‖P.eval z‖ ≤ Bp := by
    have hcomp : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
    obtain ⟨Bp, hBp⟩ := (hcomp.image P.continuous).isBounded.subset_closedBall (0 : ℂ)
    refine ⟨max Bp 0, le_max_right _ _, fun z hz => ?_⟩
    have hmem : P.eval z ∈ Metric.closedBall (0 : ℂ) Bp :=
      hBp ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hmem
    exact le_trans hmem (le_max_left _ _)
  obtain ⟨Bp, hBp_nn, hBp⟩ := hP_bdd
  refine ⟨Bp * max Bh 0, ?_⟩
  rintro y ⟨z, hz, rfl⟩
  dsimp only
  rw [norm_mul]
  exact mul_le_mul (hBp z hz) (le_trans (hBh ⟨z, hz, rfl⟩) (le_max_left _ _))
    (norm_nonneg _) hBp_nn

private lemma part2_proof (h : ℂ → ℂ) (hh : IsInHInfty h) (hnot : ¬ IsOuter h)
    (P : Polynomial ℂ) : 1 ≤ hInftyNorm (fun z => 1 - P.eval z * h z) := by
  by_contra hlt
  push Not at hlt
  have hPh_in : IsInHInfty (fun z => P.eval z * h z) := isInHInfty_poly_mul hh P
  have hPh_out : IsOuter (fun z => P.eval z * h z) :=
    isOuter_of_hInftyNorm_one_sub_lt_one hPh_in hlt
  have hP_ne : ∀ z ∈ unitDisk, P.eval z ≠ 0 := by
    intro z hz hPz
    have := isOuter_ne_zero hPh_out hz
    simp [hPz] at this
  have hP_out : IsOuter (fun z => P.eval z) :=
    isOuter_polynomial_of_ne_zero P.natDegree P le_rfl hP_ne
  have hh_out : IsOuter h := by
    refine isOuter_congr (isOuter_mul hPh_out (isOuter_inv hP_out)) ?_
    intro z hz
    have hPz := hP_ne z hz
    field_simp [hPz]
  exact hnot hh_out

end OMA.P_mo_368030

theorem OMA.solution : type_of% @OMA.S_mo_368030.main :=
  ⟨OMA.P_mo_368030.part1_proof, OMA.P_mo_368030.part2_proof⟩
