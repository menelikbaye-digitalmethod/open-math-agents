import OMAStatements.S_mo_172278

open MeasureTheory Filter Topology Set Complex
open scoped Real Interval

namespace KholodenkoSilagadze

/-! ### Part 1: Elementary bounds and integrability of the Laplace-Gaussian kernel -/

noncomputable def kernel (b α : ℂ) (t s : ℝ) : ℂ :=
  Complex.exp (-(s : ℂ) ^ 2 / 2 + b * (t : ℂ) * (s : ℂ)) * (s : ℂ) ^ α

noncomputable def FInt (b α : ℂ) (t : ℝ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), kernel b α t s

noncomputable def FInt1 (b α : ℂ) (t : ℝ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), (b * (s : ℂ)) * kernel b α t s

noncomputable def FInt2 (b α : ℂ) (t : ℝ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), (b * (s : ℂ)) ^ 2 * kernel b α t s

lemma rpow_le_sum_quarter {s a : ℝ} (hs : 0 < s) (ha : |a| ≤ 1 / 4) :
    s ^ a ≤ s ^ (-(1 / 4 : ℝ)) + s ^ (1 / 4 : ℝ) := by
  have ha1 : -(1 / 4 : ℝ) ≤ a := (abs_le.mp ha).1
  have ha2 : a ≤ 1 / 4 := (abs_le.mp ha).2
  have hp1 : 0 ≤ s ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hs.le _
  have hp2 : 0 ≤ s ^ (1 / 4 : ℝ) := Real.rpow_nonneg hs.le _
  rcases le_total s 1 with h1 | h1
  · have := Real.rpow_le_rpow_of_exponent_ge hs h1 ha1
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h1 ha2
    linarith

lemma abs_log_le_four_rpow {s : ℝ} (hs : 0 < s) :
    |Real.log s| ≤ 4 * (s ^ (-(1 / 4 : ℝ)) + s ^ (1 / 4 : ℝ)) := by
  have hp1 : 0 ≤ s ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hs.le _
  have hp2 : 0 ≤ s ^ (1 / 4 : ℝ) := Real.rpow_nonneg hs.le _
  rcases le_total 1 s with h1 | h1
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hs (1 / 4 : ℝ))
    rw [Real.log_rpow hs] at hlog
    linarith
  · rw [abs_of_nonpos (Real.log_nonpos hs.le h1)]
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hs (-(1 / 4 : ℝ)))
    rw [Real.log_rpow hs] at hlog
    linarith

lemma integrableOn_exp_neg_mul_rpow {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * s ^ p) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := p + 1) (by linarith)
  simpa [add_sub_cancel_right] using h

lemma integrableOn_exp_neg_mul_rpow_scaled {c p : ℝ} (hc : 0 < c) (hp : -1 < p) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-c * s) * s ^ p) (Ioi 0) := by
  have h0i : Integrable ((Ioi (0 : ℝ)).indicator (fun s : ℝ ↦ Real.exp (-s) * s ^ p)) :=
    (integrableOn_exp_neg_mul_rpow hp).integrable_indicator measurableSet_Ioi
  have hcomp : IntegrableOn (fun s : ℝ ↦ Real.exp (-(c * s)) * (c * s) ^ p) (Ioi 0) := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine (h0i.comp_mul_left' hc.ne').congr (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    by_cases hs : 0 < s
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (mul_pos hc hs)), Set.indicator_of_mem (Set.mem_Ioi.mpr hs)]
    · have hcs : ¬ (0 < c * s) := fun h ↦ hs (pos_of_mul_pos_right h hc.le)
      rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using hcs),
        Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using hs)]
  have heq : EqOn (fun s : ℝ ↦ Real.exp (-c * s) * s ^ p)
      (fun s : ℝ ↦ c ^ (-p) * (Real.exp (-(c * s)) * (c * s) ^ p)) (Ioi 0) := by
    intro s hs
    have hs_pos : 0 < s := hs
    dsimp only
    rw [Real.mul_rpow hc.le hs_pos.le, neg_mul]
    have hc_mul : c ^ (-p) * c ^ p = 1 := by
      rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
    calc
      Real.exp (-(c * s)) * s ^ p
          = (c ^ (-p) * c ^ p) * (Real.exp (-(c * s)) * s ^ p) := by rw [hc_mul, one_mul]
      _ = c ^ (-p) * (Real.exp (-(c * s)) * (c ^ p * s ^ p)) := by ring
  exact IntegrableOn.congr_fun (hcomp.const_mul (c ^ (-p))) heq.symm measurableSet_Ioi

lemma integral_exp_neg_mul_rpow_one {c p : ℝ} (hc : 0 < c) (hp : -1 < p) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-c * s) * s ^ p = c ^ (-(p + 1)) * Real.Gamma (p + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := p) (b := c) zero_lt_one hp hc
  simp only [Real.rpow_one, div_one, mul_one] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ mul_comm _ _

lemma norm_kernel_eq {b α : ℂ} (hb : b.re = 1) (t : ℝ) {s : ℝ} (hs : 0 < s) :
    ‖kernel b α t s‖ = Real.exp (-s ^ 2 / 2 + t * s) * s ^ α.re := by
  unfold kernel
  rw [norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos hs]
  congr 2
  simp [sq, hb]

noncomputable def majorant (T : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  Real.exp ((T + 1) ^ 2 / 2) *
    (Real.exp (-s) * s ^ ((m : ℝ) - 1 / 4) + Real.exp (-s) * s ^ ((m : ℝ) + 1 / 4))

lemma norm_kernel_bound {b α : ℂ} (hb : b.re = 1) (hα : |α.re| ≤ 1 / 4)
    {T t : ℝ} (ht : |t| ≤ T) {s : ℝ} (hs : 0 < s) (m : ℕ) :
    s ^ m * ‖kernel b α t s‖ ≤ majorant T m s := by
  unfold majorant
  rw [norm_kernel_eq hb t hs]
  have hT : t ≤ T := (abs_le.mp ht).2
  have hexp_arg : -s ^ 2 / 2 + t * s ≤ (T + 1) ^ 2 / 2 - s := by
    have hts : t * s ≤ T * s := mul_le_mul_of_nonneg_right hT hs.le
    have hsq : 0 ≤ (s - (T + 1)) ^ 2 / 2 := by positivity
    linarith
  have hexp : Real.exp (-s ^ 2 / 2 + t * s) ≤ Real.exp ((T + 1) ^ 2 / 2) * Real.exp (-s) := by
    rw [← Real.exp_add, ← sub_eq_add_neg]
    exact Real.exp_le_exp.mpr hexp_arg
  have hrpow := rpow_le_sum_quarter hs hα
  have hpow_add1 : s ^ m * s ^ (-(1 / 4 : ℝ)) = s ^ ((m : ℝ) - 1 / 4) := by
    rw [← Real.rpow_natCast s m, ← Real.rpow_add hs, sub_eq_add_neg]
  have hpow_add2 : s ^ m * s ^ (1 / 4 : ℝ) = s ^ ((m : ℝ) + 1 / 4) := by
    rw [← Real.rpow_natCast s m, ← Real.rpow_add hs]
  have hsm_nn : 0 ≤ s ^ m := pow_nonneg hs.le m
  have hexp_nn : 0 ≤ Real.exp (-s ^ 2 / 2 + t * s) := (Real.exp_pos _).le
  have hrpow_nn : 0 ≤ s ^ α.re := Real.rpow_nonneg hs.le _
  calc
    s ^ m * (Real.exp (-s ^ 2 / 2 + t * s) * s ^ α.re)
        ≤ s ^ m * ((Real.exp ((T + 1) ^ 2 / 2) * Real.exp (-s)) *
            (s ^ (-(1 / 4 : ℝ)) + s ^ (1 / 4 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hexp hrpow hrpow_nn (by positivity)) hsm_nn
    _ = Real.exp ((T + 1) ^ 2 / 2) *
          (Real.exp (-s) * (s ^ m * s ^ (-(1 / 4 : ℝ))) +
           Real.exp (-s) * (s ^ m * s ^ (1 / 4 : ℝ))) := by ring
    _ = Real.exp ((T + 1) ^ 2 / 2) *
          (Real.exp (-s) * s ^ ((m : ℝ) - 1 / 4) + Real.exp (-s) * s ^ ((m : ℝ) + 1 / 4)) := by
          rw [hpow_add1, hpow_add2]

lemma integrableOn_majorant (T : ℝ) (m : ℕ) :
    IntegrableOn (majorant T m) (Ioi 0) := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h1 := integrableOn_exp_neg_mul_rpow (p := (m : ℝ) - 1 / 4) (by linarith)
  have h2 := integrableOn_exp_neg_mul_rpow (p := (m : ℝ) + 1 / 4) (by linarith)
  exact (h1.add h2).const_mul (Real.exp ((T + 1) ^ 2 / 2))

lemma continuousOn_kernel_s (b α : ℂ) (t : ℝ) :
    ContinuousOn (fun s : ℝ ↦ kernel b α t s) (Ioi 0) := by
  unfold kernel
  refine ContinuousOn.mul ?_ ?_
  · exact (Complex.continuous_exp.comp (((Complex.continuous_ofReal.pow 2).neg.div_const 2).add
      (continuous_const.mul Complex.continuous_ofReal))).continuousOn
  · intro s hs
    exact (Complex.continuousAt_ofReal_cpow_const s α (Or.inr (ne_of_gt hs))).continuousWithinAt

lemma integrableOn_pow_mul_kernel {b α : ℂ} (hb : b.re = 1) (hα : |α.re| ≤ 1 / 4)
    (t : ℝ) (m : ℕ) :
    IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ m * kernel b α t s) (Ioi 0) := by
  refine (integrableOn_majorant |t| m).mono' ?_ ?_
  · exact (((Complex.continuous_ofReal.pow m).continuousOn).mul
      (continuousOn_kernel_s b α t)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs)]
    exact norm_kernel_bound hb hα le_rfl hs m

lemma integrableOn_kernel {b α : ℂ} (hb : b.re = 1) (hα : |α.re| ≤ 1 / 4) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ kernel b α t s) (Ioi 0) := by
  simpa using integrableOn_pow_mul_kernel hb hα t 0

lemma integrableOn_kernel1 {b α : ℂ} (hb : b.re = 1) (hα : |α.re| ≤ 1 / 4) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ (b * (s : ℂ)) * kernel b α t s) (Ioi 0) := by
  have h : IntegrableOn (fun s : ℝ ↦ b * ((s : ℂ) ^ 1 * kernel b α t s)) (Ioi 0) :=
    (integrableOn_pow_mul_kernel hb hα t 1).const_mul b
  exact h.congr_fun (fun s _ ↦ by ring) measurableSet_Ioi

lemma integrableOn_kernel2 {b α : ℂ} (hb : b.re = 1) (hα : |α.re| ≤ 1 / 4) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ (b * (s : ℂ)) ^ 2 * kernel b α t s) (Ioi 0) := by
  have h : IntegrableOn (fun s : ℝ ↦ b ^ 2 * ((s : ℂ) ^ 2 * kernel b α t s)) (Ioi 0) :=
    (integrableOn_pow_mul_kernel hb hα t 2).const_mul (b ^ 2)
  exact h.congr_fun (fun s _ ↦ by ring) measurableSet_Ioi

lemma hasDerivAt_kernel_t (b α : ℂ) (t s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ kernel b α x s) ((b * (s : ℂ)) * kernel b α t s) t := by
  unfold kernel
  have hexp : HasDerivAt (fun x : ℝ ↦ -(s : ℂ) ^ 2 / 2 + b * (x : ℂ) * (s : ℂ)) (b * (s : ℂ)) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ ↦ b * (x : ℂ) * (s : ℂ)) (b * 1 * (s : ℂ)) t :=
      (h1.const_mul b).mul_const (s : ℂ)
    simpa [mul_one] using h2.const_add (-(s : ℂ) ^ 2 / 2)
  have h3 := (hexp.cexp).mul_const ((s : ℂ) ^ α)
  rw [show (b * (s : ℂ)) * (Complex.exp (-(s : ℂ) ^ 2 / 2 + b * (t : ℂ) * (s : ℂ)) * (s : ℂ) ^ α) =
      Complex.exp (-(s : ℂ) ^ 2 / 2 + b * (t : ℂ) * (s : ℂ)) * (b * (s : ℂ)) * (s : ℂ) ^ α by ring]
  exact h3

lemma hasDerivAt_FInt {b α : ℂ} (hb : b.re = 1) (hα : |α.re| ≤ 1 / 4) (t₀ : ℝ) :
    HasDerivAt (FInt b α) (FInt1 b α t₀) t₀ := by
  let T : ℝ := |t₀| + 1
  have hmem : Ioo (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun x s ↦ kernel b α x s) (F' := fun x s ↦ (b * (s : ℂ)) * kernel b α x s)
    (bound := fun s ↦ ‖b‖ * majorant T 1 s) hmem
    (Eventually.of_forall fun x ↦ (continuousOn_kernel_s b α x).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_kernel hb hα t₀)
    (integrableOn_kernel1 hb hα t₀).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs x hx
      have hxT : |x| ≤ T := by
        dsimp only [T]
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2, neg_abs_le t₀, le_abs_self t₀]
      have hnb := norm_kernel_bound hb hα hxT hs 1
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs), mul_assoc]
      have h1 : s * ‖kernel b α x s‖ ≤ majorant T 1 s := by
        simpa only [pow_one] using hnb
      exact mul_le_mul_of_nonneg_left h1 (norm_nonneg b))
    ((integrableOn_majorant T 1).const_mul ‖b‖)
    (Eventually.of_forall fun s x _ ↦ hasDerivAt_kernel_t b α x s)
  exact hres.2

lemma hasDerivAt_FInt1 {b α : ℂ} (hb : b.re = 1) (hα : |α.re| ≤ 1 / 4) (t₀ : ℝ) :
    HasDerivAt (FInt1 b α) (FInt2 b α t₀) t₀ := by
  let T : ℝ := |t₀| + 1
  have hmem : Ioo (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun x s ↦ (b * (s : ℂ)) * kernel b α x s)
    (F' := fun x s ↦ (b * (s : ℂ)) ^ 2 * kernel b α x s)
    (bound := fun s ↦ ‖b‖ ^ 2 * majorant T 2 s) hmem
    (Eventually.of_forall fun x ↦ (integrableOn_kernel1 hb hα x).aestronglyMeasurable)
    (integrableOn_kernel1 hb hα t₀)
    (integrableOn_kernel2 hb hα t₀).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs x hx
      have hxT : |x| ≤ T := by
        dsimp only [T]
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2, neg_abs_le t₀, le_abs_self t₀]
      have hnb := norm_kernel_bound hb hα hxT hs 2
      rw [norm_mul, norm_pow, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hs), mul_assoc]
      exact mul_le_mul_of_nonneg_left hnb (sq_nonneg ‖b‖))
    ((integrableOn_majorant T 2).const_mul (‖b‖ ^ 2))
    (Eventually.of_forall fun s x _ ↦ by
      have h := (hasDerivAt_kernel_t b α x s).const_mul (b * (s : ℂ))
      rw [show (b * (s : ℂ)) ^ 2 * kernel b α x s = (b * (s : ℂ)) * (b * (s : ℂ) * kernel b α x s) by ring]
      exact h)
  exact hres.2

lemma differentiableAt_FInt_alpha {b : ℂ} (hb : b.re = 1) {α₀ : ℂ} (hα₀ : ‖α₀‖ < 1 / 4) (t : ℝ) :
    DifferentiableAt ℂ (fun α ↦ FInt b α t) α₀ := by
  let r : ℝ := (1 / 4 - ‖α₀‖) / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  have hball_le : ∀ α ∈ Metric.ball α₀ r, |α.re| ≤ 1 / 4 := fun α hα ↦ by
    have hnorm : ‖α‖ ≤ 1 / 4 := by
      have hdist : ‖α - α₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hα
      have htri : ‖α‖ ≤ ‖α - α₀‖ + ‖α₀‖ := by simpa [sub_add_cancel] using norm_add_le (α - α₀) α₀
      dsimp only [r] at hdist; linarith
    exact (Complex.abs_re_le_norm α).trans hnorm
  let B : ℝ → ℝ := fun s ↦ 4 * Real.exp ((|t| + 1) ^ 2 / 2) *
    (Real.exp (-s) * s ^ (-(1 / 2 : ℝ)) + 2 * (Real.exp (-s) * s ^ (0 : ℝ)) +
      Real.exp (-s) * s ^ (1 / 2 : ℝ))
  have hB_int : IntegrableOn B (Ioi 0) := by
    have h1 := integrableOn_exp_neg_mul_rpow (p := -(1 / 2 : ℝ)) (by norm_num)
    have h2 : IntegrableOn (fun s : ℝ ↦ 2 * (Real.exp (-s) * s ^ (0 : ℝ))) (Ioi 0) :=
      (integrableOn_exp_neg_mul_rpow (p := (0 : ℝ)) (by norm_num)).const_mul 2
    have h3 := integrableOn_exp_neg_mul_rpow (p := (1 / 2 : ℝ)) (by norm_num)
    exact ((h1.add h2).add h3).const_mul _
  have hα₀_re : |α₀.re| ≤ 1 / 4 := hball_le α₀ (Metric.mem_ball_self hr)
  have hF'_meas : AEStronglyMeasurable
      (fun s : ℝ ↦ kernel b α₀ t s * Complex.log (s : ℂ)) (volume.restrict (Ioi 0)) := by
    have hcont : ContinuousOn (fun s : ℝ ↦ kernel b α₀ t s * Complex.log (s : ℂ)) (Ioi 0) := by
      refine (continuousOn_kernel_s b α₀ t).mul ?_
      intro s hs
      have hmem : (s : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hs)
      exact ((continuousAt_clog hmem).comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun α s ↦ kernel b α t s)
    (F' := fun α s ↦ kernel b α t s * Complex.log (s : ℂ))
    (bound := B) (Metric.ball_mem_nhds α₀ hr)
    (by
      filter_upwards [Metric.ball_mem_nhds α₀ hr] with α _
      exact (continuousOn_kernel_s b α t).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_kernel hb hα₀_re t) hF'_meas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs α hα
      have hs_pos : 0 < s := hs
      have hα_re := hball_le α hα
      rw [norm_mul, norm_kernel_eq hb t hs_pos, ← Complex.ofReal_log hs_pos.le, Complex.norm_real,
        Real.norm_eq_abs]
      have hexp_arg : -s ^ 2 / 2 + t * s ≤ (|t| + 1) ^ 2 / 2 - s := by
        have hts : t * s ≤ |t| * s := mul_le_mul_of_nonneg_right (le_abs_self t) hs_pos.le
        have hsq : 0 ≤ (s - (|t| + 1)) ^ 2 / 2 := by positivity
        linarith
      have hexp : Real.exp (-s ^ 2 / 2 + t * s) ≤ Real.exp ((|t| + 1) ^ 2 / 2) * Real.exp (-s) := by
        rw [← Real.exp_add, ← sub_eq_add_neg]
        exact Real.exp_le_exp.mpr hexp_arg
      have hrp := rpow_le_sum_quarter hs_pos hα_re
      have hlog := abs_log_le_four_rpow hs_pos
      have hprod : s ^ α.re * |Real.log s| ≤
          4 * (s ^ (-(1 / 2 : ℝ)) + 2 * s ^ (0 : ℝ) + s ^ (1 / 2 : ℝ)) := by
        have hsq : (s ^ (-(1 / 4 : ℝ)) + s ^ (1 / 4 : ℝ)) * (s ^ (-(1 / 4 : ℝ)) + s ^ (1 / 4 : ℝ)) =
            s ^ (-(1 / 2 : ℝ)) + 2 * s ^ (0 : ℝ) + s ^ (1 / 2 : ℝ) := by
          have h1 : s ^ (-(1 / 4 : ℝ)) * s ^ (-(1 / 4 : ℝ)) = s ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hs_pos]; norm_num
          have h2 : s ^ (-(1 / 4 : ℝ)) * s ^ (1 / 4 : ℝ) = s ^ (0 : ℝ) := by
            rw [← Real.rpow_add hs_pos]; norm_num
          have h3 : s ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) = s ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hs_pos]; norm_num
          linarith
        have hmul : s ^ α.re * |Real.log s| ≤
            (s ^ (-(1 / 4 : ℝ)) + s ^ (1 / 4 : ℝ)) * (4 * (s ^ (-(1 / 4 : ℝ)) + s ^ (1 / 4 : ℝ))) :=
          mul_le_mul hrp hlog (abs_nonneg _) (by positivity)
        linarith
      dsimp only [B]
      have hmul2 : Real.exp (-s ^ 2 / 2 + t * s) * (s ^ α.re * |Real.log s|) ≤
          (Real.exp ((|t| + 1) ^ 2 / 2) * Real.exp (-s)) *
            (4 * (s ^ (-(1 / 2 : ℝ)) + 2 * s ^ (0 : ℝ) + s ^ (1 / 2 : ℝ))) :=
        mul_le_mul hexp hprod (mul_nonneg (Real.rpow_nonneg hs_pos.le _) (abs_nonneg _)) (by positivity)
      linarith)
    hB_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs α _
      have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
      have hcpow : HasDerivAt (fun a : ℂ ↦ (s : ℂ) ^ a) ((s : ℂ) ^ α * Complex.log (s : ℂ)) α :=
        (Complex.hasStrictDerivAt_const_cpow (Or.inl hs_ne)).hasDerivAt
      have h := hcpow.const_mul (Complex.exp (-(s : ℂ) ^ 2 / 2 + b * (t : ℂ) * (s : ℂ)))
      unfold kernel
      have hmul_eq : Complex.exp (-(s : ℂ) ^ 2 / 2 + b * (t : ℂ) * (s : ℂ)) * (s : ℂ) ^ α * Complex.log (s : ℂ) =
          Complex.exp (-(s : ℂ) ^ 2 / 2 + b * (t : ℂ) * (s : ℂ)) * ((s : ℂ) ^ α * Complex.log (s : ℂ)) :=
        mul_assoc _ _ _
      rw [hmul_eq]
      exact h)
  exact hres.2.differentiableAt

lemma continuousOn_FInt_pair {b : ℂ} (hb : b.re = 1) (T : ℝ) :
    ContinuousOn (fun p : ℂ × ℝ ↦ FInt b p.1 p.2)
      (Metric.closedBall (0 : ℂ) (1 / 4) ×ˢ Icc (-T) T) := by
  refine continuousOn_of_dominated (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (p : ℂ × ℝ) (s : ℝ) ↦ kernel b p.1 p.2 s)
    (bound := majorant T 0)
    (fun p _ ↦ (continuousOn_kernel_s b p.1 p.2).aestronglyMeasurable measurableSet_Ioi)
    (fun p hp ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hα : |p.1.re| ≤ 1 / 4 := (Complex.abs_re_le_norm p.1).trans
        (by simpa using Metric.mem_closedBall.mp hp.1)
      have ht : |p.2| ≤ T := abs_le.mpr hp.2
      simpa only [pow_zero, one_mul] using norm_kernel_bound hb hα ht hs 0)
    (integrableOn_majorant T 0)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
      have hcont : Continuous (fun p : ℂ × ℝ ↦ kernel b p.1 p.2 s) := by
        unfold kernel
        refine Continuous.mul ?_ ?_
        · exact Complex.continuous_exp.comp (continuous_const.add
            ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul continuous_const))
        · exact (Continuous.const_cpow continuous_fst (Or.inl hs_ne))
      exact hcont.continuousOn)

lemma continuousOn_FInt1_pair {b : ℂ} (hb : b.re = 1) (T : ℝ) :
    ContinuousOn (fun p : ℂ × ℝ ↦ FInt1 b p.1 p.2)
      (Metric.closedBall (0 : ℂ) (1 / 4) ×ˢ Icc (-T) T) := by
  refine continuousOn_of_dominated (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (p : ℂ × ℝ) (s : ℝ) ↦ (b * (s : ℂ)) * kernel b p.1 p.2 s)
    (bound := fun s ↦ ‖b‖ * majorant T 1 s)
    (fun p hp ↦ by
      have hα : |p.1.re| ≤ 1 / 4 := (Complex.abs_re_le_norm p.1).trans
        (by simpa using Metric.mem_closedBall.mp hp.1)
      exact (integrableOn_kernel1 hb hα p.2).aestronglyMeasurable)
    (fun p hp ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hα : |p.1.re| ≤ 1 / 4 := (Complex.abs_re_le_norm p.1).trans
        (by simpa using Metric.mem_closedBall.mp hp.1)
      have ht : |p.2| ≤ T := abs_le.mpr hp.2
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs), mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa only [pow_one] using norm_kernel_bound hb hα ht hs 1) (norm_nonneg b))
    ((integrableOn_majorant T 1).const_mul ‖b‖)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
      have hcont : Continuous (fun p : ℂ × ℝ ↦ (b * (s : ℂ)) * kernel b p.1 p.2 s) := by
        unfold kernel
        refine continuous_const.mul (Continuous.mul ?_ ?_)
        · exact Complex.continuous_exp.comp (continuous_const.add
            ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul continuous_const))
        · exact (Continuous.const_cpow continuous_fst (Or.inl hs_ne))
      exact hcont.continuousOn)

/-! ### Part 2: Integration-by-parts ODE for `FInt` -/

lemma FInt_ode {b α : ℂ} (hb : b.re = 1) (hα : |α.re| ≤ 1 / 4) (t : ℝ) :
    -FInt2 b α t + b ^ 2 * (t : ℂ) * FInt1 b α t + b ^ 2 * (α + 1) * FInt b α t = 0 := by
  let g : ℝ → ℂ := fun s ↦ Complex.exp (-(s : ℂ) ^ 2 / 2 + b * (t : ℂ) * (s : ℂ)) * (s : ℂ) ^ (α + 1)
  let g' : ℝ → ℂ := fun s ↦ (-(s : ℂ) ^ 2 + b * (t : ℂ) * (s : ℂ) + (α + 1)) * kernel b α t s
  have hα1_pos : 0 < (α + 1).re := by
    have := (abs_le.mp hα).1
    simp; linarith
  have hα1_ne : α + 1 ≠ 0 := by
    intro h; rw [h] at hα1_pos; simp at hα1_pos
  have hg0 : g 0 = 0 := by
    dsimp only [g]; rw [Complex.ofReal_zero, Complex.zero_cpow hα1_ne, mul_zero]
  have hcont0 : ContinuousWithinAt g (Ici 0) 0 := by
    rw [ContinuousWithinAt, hg0, tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ᶠ s in 𝓝[≥] (0 : ℝ), ‖g s‖ =
        if s = 0 then 0 else Real.exp (-s ^ 2 / 2 + t * s) * s ^ (α.re + 1) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      by_cases hs0 : s = 0
      · subst hs0; simp [hg0]
      · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        rw [if_neg hs0]
        dsimp only [g]
        rw [norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos hs_pos]
        have hre1 : (α + 1).re = α.re + 1 := by simp
        rw [hre1]
        congr 2
        simp [sq, hb]
    have ht1 : Tendsto (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2 + t * s) * s ^ (α.re + 1))
        (𝓝[≥] 0) (𝓝 (Real.exp 0 * 0)) := by
      have he : Continuous (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2 + t * s)) :=
        Real.continuous_exp.comp (((continuous_id.pow 2).neg.div_const 2).add (continuous_const.mul continuous_id))
      have he' : Tendsto (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2 + t * s)) (𝓝[≥] 0) (𝓝 (Real.exp 0)) := by
        have h := (he.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ici (0 : ℝ)))
        simpa using h
      have hr : Tendsto (fun s : ℝ ↦ s ^ (α.re + 1)) (𝓝[≥] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun s : ℝ ↦ s ^ (α.re + 1)) 0 :=
          Real.continuousAt_rpow_const 0 (α.re + 1) (Or.inr (by linarith [(abs_le.mp hα).1]))
        have h0 : (0 : ℝ) ^ (α.re + 1) = 0 := Real.zero_rpow (by linarith [(abs_le.mp hα).1])
        have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ici (0 : ℝ)))
        simpa [h0] using h
      exact he'.mul hr
    rw [mul_zero] at ht1
    refine squeeze_zero_norm' (a := fun s ↦ Real.exp (-s ^ 2 / 2 + t * s) * s ^ (α.re + 1)) ?_ ht1
    filter_upwards [hnorm, self_mem_nhdsWithin] with s hns hs
    rw [Real.norm_of_nonneg (norm_nonneg _), hns]
    split_ifs with h0
    · positivity
    · exact le_rfl
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt g (g' s) s := by
    intro s hs
    have hs_pos : 0 < s := hs
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x : ℂ) ^ 2 / 2 + b * (t : ℂ) * (x : ℂ))
        (-(s : ℂ) + b * (t : ℂ)) s := by
      have hid : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      have hsq : HasDerivAt (fun x : ℝ ↦ -(x : ℂ) ^ 2 / 2) (-(2 * (s : ℂ) * 1) / 2) s := by
        simpa using ((hid.pow 2).neg).div_const 2
      have hlin : HasDerivAt (fun x : ℝ ↦ b * (t : ℂ) * (x : ℂ)) (b * (t : ℂ) * 1) s :=
        hid.const_mul (b * (t : ℂ))
      rw [show -(s : ℂ) + b * (t : ℂ) = -(2 * (s : ℂ) * 1) / 2 + b * (t : ℂ) * 1 by ring]
      exact hsq.add hlin
    have h2 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (α + 1)) ((α + 1) * (s : ℂ) ^ α) s := by
      have hs_slit : (s : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hs_pos)
      have hc : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (α + 1)) ((α + 1) * (s : ℂ) ^ (α + 1 - 1)) s :=
        (Complex.hasStrictDerivAt_cpow_const hs_slit).hasDerivAt.comp_ofReal
      simpa [add_sub_cancel_right] using hc
    have hmul := (h1.cexp).mul h2
    have hcpow_add : (s : ℂ) ^ (α + 1) = (s : ℂ) ^ α * (s : ℂ) := by
      rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hs_pos.ne'), Complex.cpow_one]
    have hg'_eq : g' s = Complex.exp (-(s : ℂ) ^ 2 / 2 + b * (t : ℂ) * (s : ℂ)) *
        (-(s : ℂ) + b * (t : ℂ)) * (s : ℂ) ^ (α + 1) +
        Complex.exp (-(s : ℂ) ^ 2 / 2 + b * (t : ℂ) * (s : ℂ)) * ((α + 1) * (s : ℂ) ^ α) := by
      dsimp only [g', kernel]
      rw [hcpow_add]
      ring
    rw [hg'_eq]
    exact hmul
  have hg'_int : IntegrableOn g' (Ioi 0) := by
    have h2 : IntegrableOn (fun s : ℝ ↦ -((s : ℂ) ^ 2 * kernel b α t s)) (Ioi 0) :=
      (integrableOn_pow_mul_kernel hb hα t 2).neg
    have h1 : IntegrableOn (fun s : ℝ ↦ (b * (t : ℂ)) * ((s : ℂ) * kernel b α t s)) (Ioi 0) := by
      have h : IntegrableOn (fun s : ℝ ↦ (b * (t : ℂ)) * ((s : ℂ) ^ 1 * kernel b α t s)) (Ioi 0) :=
        (integrableOn_pow_mul_kernel hb hα t 1).const_mul (b * (t : ℂ))
      exact h.congr_fun (fun s _ ↦ by ring) measurableSet_Ioi
    have h0 : IntegrableOn (fun s : ℝ ↦ (α + 1) * kernel b α t s) (Ioi 0) :=
      (integrableOn_kernel hb hα t).const_mul (α + 1)
    exact ((h2.add h1).add h0).congr_fun (fun s _ ↦ by
      simp only [Pi.add_apply]; dsimp only [g']; ring) measurableSet_Ioi
  have htop : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun s : ℝ ↦ Real.exp ((|t| + 1) ^ 2 / 2) *
        (s ^ (α.re + 1) * Real.exp (-s))) atTop (𝓝 0) := by
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (α.re + 1) 1 zero_lt_one
      simpa [one_mul] using h.const_mul (Real.exp ((|t| + 1) ^ 2 / 2))
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs
    have hs_pos : 0 < s := hs
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    dsimp only [g]
    rw [norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos hs_pos]
    have hre : (-(s : ℂ) ^ 2 / 2 + b * (t : ℂ) * (s : ℂ)).re = -s ^ 2 / 2 + t * s := by
      simp [sq, hb]
    rw [hre]
    have hexp_arg : -s ^ 2 / 2 + t * s ≤ (|t| + 1) ^ 2 / 2 - s := by
      have hts : t * s ≤ |t| * s := mul_le_mul_of_nonneg_right (le_abs_self t) hs_pos.le
      have hsq : 0 ≤ (s - (|t| + 1)) ^ 2 / 2 := by positivity
      linarith
    have hexp : Real.exp (-s ^ 2 / 2 + t * s) ≤ Real.exp ((|t| + 1) ^ 2 / 2) * Real.exp (-s) := by
      rw [← Real.exp_add, ← sub_eq_add_neg]; exact Real.exp_le_exp.mpr hexp_arg
    have hmul := mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hs_pos.le (α + 1).re)
    have hre1 : (α + 1).re = α.re + 1 := by simp
    rw [hre1] at hmul ⊢
    linarith
  have hint0 : ∫ s in Ioi (0 : ℝ), g' s = 0 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hg'_int htop, hg0, sub_self]
  have hmul0 : b ^ 2 * ∫ s in Ioi (0 : ℝ), g' s = 0 := by rw [hint0, mul_zero]
  have hsplit : ∫ s in Ioi (0 : ℝ), g' s =
      -(∫ s in Ioi (0 : ℝ), (s : ℂ) ^ 2 * kernel b α t s) +
        (b * (t : ℂ)) * (∫ s in Ioi (0 : ℝ), (s : ℂ) * kernel b α t s) +
        (α + 1) * FInt b α t := by
    have h2 : IntegrableOn (fun s : ℝ ↦ -((s : ℂ) ^ 2 * kernel b α t s)) (Ioi 0) :=
      (integrableOn_pow_mul_kernel hb hα t 2).neg
    have h1 : IntegrableOn (fun s : ℝ ↦ (b * (t : ℂ)) * ((s : ℂ) * kernel b α t s)) (Ioi 0) := by
      have h : IntegrableOn (fun s : ℝ ↦ (b * (t : ℂ)) * ((s : ℂ) ^ 1 * kernel b α t s)) (Ioi 0) :=
        (integrableOn_pow_mul_kernel hb hα t 1).const_mul (b * (t : ℂ))
      exact h.congr_fun (fun s _ ↦ by ring) measurableSet_Ioi
    have h21 : IntegrableOn (fun s : ℝ ↦ -((s : ℂ) ^ 2 * kernel b α t s) +
        (b * (t : ℂ)) * ((s : ℂ) * kernel b α t s)) (Ioi 0) := h2.add h1
    have h0 : IntegrableOn (fun s : ℝ ↦ (α + 1) * kernel b α t s) (Ioi 0) :=
      (integrableOn_kernel hb hα t).const_mul (α + 1)
    have hfun : EqOn g' (fun s ↦ -((s : ℂ) ^ 2 * kernel b α t s) +
        (b * (t : ℂ)) * ((s : ℂ) * kernel b α t s) + (α + 1) * kernel b α t s) (Ioi 0) := by
      intro s _; dsimp only [g']; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_add h21 h0,
      integral_add h2 h1, integral_neg, integral_const_mul, integral_const_mul]
    rfl
  have hF1 : FInt1 b α t = b * ∫ s in Ioi (0 : ℝ), (s : ℂ) * kernel b α t s := by
    unfold FInt1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
  have hF2 : FInt2 b α t = b ^ 2 * ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ 2 * kernel b α t s := by
    unfold FInt2
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
  rw [hsplit] at hmul0
  rw [hF1, hF2]
  linear_combination hmul0

/-! ### Part 3: Gamma evaluation at `t = 0`, Euler reflection, and generating-function ODEs -/

lemma integral_exp_neg_half_sq_mul_cpow {γ : ℂ} (hγ : 0 < γ.re) :
    ∫ s in Ioi (0 : ℝ), Complex.exp (-(s : ℂ) ^ 2 / 2) * (s : ℂ) ^ (2 * γ - 1) =
      (2 : ℂ) ^ (γ - 1) * Complex.Gamma γ := by
  have hstep1 : ∫ s in Ioi (0 : ℝ), Complex.exp (-(s : ℂ) ^ 2 / 2) * (s : ℂ) ^ (2 * γ - 1) =
      ∫ x in Ioi (0 : ℝ), (1 / 2 : ℝ) • ((x : ℂ) ^ (-(1 / 2 : ℝ) : ℂ) *
        (Complex.exp (-(x : ℂ) / 2) * ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ (2 * γ - 1))) := by
    rw [← integral_comp_rpow_Ioi (fun s : ℝ ↦ Complex.exp (-(s : ℂ) ^ 2 / 2) * (s : ℂ) ^ (2 * γ - 1))
      (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := hx
    have hsq : ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ 2 = (x : ℂ) := by
      rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
      norm_num
    have hcp : (x : ℂ) ^ (-(1 / 2 : ℝ) : ℂ) = ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hx_pos.le]; norm_num
    rw [hsq, hcp, Complex.real_smul, Complex.real_smul]
    push_cast
    have h12 : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [h12]
    ring
  have hstep2 : ∫ s in Ioi (0 : ℝ), Complex.exp (-(s : ℂ) ^ 2 / 2) * (s : ℂ) ^ (2 * γ - 1) =
      (1 / 2 : ℂ) * ∫ x in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) / 2) * (x : ℂ) ^ (γ - 1) := by
    rw [hstep1, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := hx
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    have hpow1 : ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ (2 * γ - 1) = (x : ℂ) ^ (γ - 1 / 2) := by
      rw [Complex.ofReal_cpow hx_pos.le, ← Complex.cpow_mul]
      · congr 1; push_cast; ring
      · rw [← Complex.ofReal_log hx_pos.le]; simp [Real.pi_pos]
      · rw [← Complex.ofReal_log hx_pos.le]; simp [Real.pi_pos.le]
    rw [hpow1, Complex.real_smul]
    push_cast
    have hmul_cpow : (x : ℂ) ^ (-(1 / 2 : ℂ)) * (x : ℂ) ^ (γ - 1 / 2) = (x : ℂ) ^ (γ - 1) := by
      rw [← Complex.cpow_add _ _ hx_ne]
      congr 1; ring
    calc
      (1 / 2 : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ)) * (Complex.exp (-(x : ℂ) / 2) * (x : ℂ) ^ (γ - 1 / 2)))
          = (1 / 2 : ℂ) * (Complex.exp (-(x : ℂ) / 2) * ((x : ℂ) ^ (-(1 / 2 : ℂ)) * (x : ℂ) ^ (γ - 1 / 2))) := by ring
      _ = (1 / 2 : ℂ) * (Complex.exp (-(x : ℂ) / 2) * (x : ℂ) ^ (γ - 1)) := by rw [hmul_cpow]
  rw [hstep2]
  have hscale : ∫ x in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) / 2) * (x : ℂ) ^ (γ - 1) =
      (2 : ℂ) ^ γ * Complex.Gamma γ := by
    rw [Complex.Gamma_eq_integral hγ, Complex.GammaIntegral]
    have hcomp := integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (γ - 1)) 0 (by norm_num : (0 : ℝ) < 1 / 2)
    simp only [mul_zero, inv_div, div_one] at hcomp
    have hmul : ∫ x in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) / 2) * (x : ℂ) ^ (γ - 1) =
        (2 : ℂ) ^ (γ - 1) * ∫ x in Ioi (0 : ℝ), Complex.exp (-(((1 / 2 : ℝ) * x : ℝ) : ℂ)) *
          (((1 / 2 : ℝ) * x : ℝ) : ℂ) ^ (γ - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx_pos : 0 < x := hx
      have h1 : (((1 / 2 : ℝ) * x : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) * (x : ℂ) := by push_cast; ring
      rw [h1]
      have hcp : (((1 / 2 : ℝ) : ℂ) * (x : ℂ)) ^ (γ - 1) =
          ((1 / 2 : ℝ) : ℂ) ^ (γ - 1) * (x : ℂ) ^ (γ - 1) :=
        Complex.mul_cpow_ofReal_nonneg (by norm_num) hx_pos.le (γ - 1)
      rw [hcp]
      have h2inv : (2 : ℂ) ^ (γ - 1) * ((1 / 2 : ℝ) : ℂ) ^ (γ - 1) = 1 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
          ← Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        norm_num
      have harg : -(((1 / 2 : ℝ) : ℂ) * (x : ℂ)) = -(x : ℂ) / 2 := by push_cast; ring
      rw [harg]
      calc
        Complex.exp (-(x : ℂ) / 2) * (x : ℂ) ^ (γ - 1)
            = ((2 : ℂ) ^ (γ - 1) * ((1 / 2 : ℝ) : ℂ) ^ (γ - 1)) *
                (Complex.exp (-(x : ℂ) / 2) * (x : ℂ) ^ (γ - 1)) := by rw [h2inv, one_mul]
        _ = (2 : ℂ) ^ (γ - 1) *
              (Complex.exp (-(x : ℂ) / 2) * (((1 / 2 : ℝ) : ℂ) ^ (γ - 1) * (x : ℂ) ^ (γ - 1))) := by ring
    rw [hmul, hcomp, Complex.real_smul]
    have hcast : ∀ x : ℝ, Complex.exp (-(x : ℂ)) = ((Real.exp (-x) : ℝ) : ℂ) := fun x ↦ by
      rw [Complex.ofReal_exp]; push_cast; rfl
    simp_rw [hcast]
    have h2pow : (2 : ℂ) ^ (γ - 1) * (2 : ℂ) = (2 : ℂ) ^ γ := by
      conv_lhs => arg 2; rw [← Complex.cpow_one (2 : ℂ)]
      rw [← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), sub_add_cancel]
    calc
      (2 : ℂ) ^ (γ - 1) * ((2 : ℂ) * ∫ x in Ioi (0 : ℝ), ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (γ - 1))
          = ((2 : ℂ) ^ (γ - 1) * (2 : ℂ)) * ∫ x in Ioi (0 : ℝ), ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (γ - 1) := by ring
      _ = (2 : ℂ) ^ γ * ∫ x in Ioi (0 : ℝ), ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (γ - 1) := by rw [h2pow]
  rw [hscale]
  have h2pow : (1 / 2 : ℂ) * (2 : ℂ) ^ γ = (2 : ℂ) ^ (γ - 1) := by
    rw [Complex.cpow_sub _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one]
    ring
  calc
    (1 / 2 : ℂ) * ((2 : ℂ) ^ γ * Complex.Gamma γ) = ((1 / 2 : ℂ) * (2 : ℂ) ^ γ) * Complex.Gamma γ := by ring
    _ = (2 : ℂ) ^ (γ - 1) * Complex.Gamma γ := by rw [h2pow]

noncomputable def Cfac (lam : ℂ) : ℂ :=
  (Complex.exp (Real.pi * lam / 4) - 1) / (Real.pi * Complex.exp (Real.pi * lam / 16))

noncomputable def Dfac (lam : ℂ) : ℂ := Cfac lam / lam

noncomputable def uFun (lam : ℂ) (t : ℝ) : ℂ := FInt (1 - I) (I * lam / 8) t
noncomputable def utFun (lam : ℂ) (t : ℝ) : ℂ := FInt (1 + I) (-I * lam / 8) t

noncomputable def wFun (lam : ℂ) (t : ℝ) : ℂ :=
  FInt1 (1 - I) (I * lam / 8) t + 2 * I * (t : ℂ) * uFun lam t

noncomputable def wtFun (lam : ℂ) (t : ℝ) : ℂ :=
  FInt1 (1 + I) (-I * lam / 8) t - 2 * I * (t : ℂ) * utFun lam t

noncomputable def GFun (lam : ℂ) (t : ℝ) : ℂ :=
  1 + Cfac lam * uFun lam t * utFun lam t

noncomputable def UFun (lam : ℂ) (t : ℝ) : ℂ :=
  Dfac lam * (wtFun lam t * uFun lam t + wFun lam t * utFun lam t)

noncomputable def VFun (lam : ℂ) (t : ℝ) : ℂ :=
  Dfac lam * I * (wtFun lam t * uFun lam t - wFun lam t * utFun lam t)

lemma alpha_re_le_quarter {lam : ℂ} (hlam : ‖lam‖ ≤ 1) :
    |(I * lam / 8).re| ≤ 1 / 4 ∧ |(-I * lam / 8).re| ≤ 1 / 4 := by
  have h1 : ‖I * lam / 8‖ ≤ 1 / 4 := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_ofNat]
    linarith
  have h2 : ‖-I * lam / 8‖ ≤ 1 / 4 := by
    rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_ofNat]
    linarith
  exact ⟨(Complex.abs_re_le_norm _).trans h1, (Complex.abs_re_le_norm _).trans h2⟩

lemma hasDerivAt_uFun {lam : ℂ} (hlam : ‖lam‖ ≤ 1) (t : ℝ) :
    HasDerivAt (uFun lam) (wFun lam t - 2 * I * (t : ℂ) * uFun lam t) t := by
  have h := hasDerivAt_FInt (b := 1 - I) (by simp) (alpha_re_le_quarter hlam).1 t
  rw [show wFun lam t - 2 * I * (t : ℂ) * uFun lam t = FInt1 (1 - I) (I * lam / 8) t by
    unfold wFun uFun; ring]
  exact h

lemma hasDerivAt_utFun {lam : ℂ} (hlam : ‖lam‖ ≤ 1) (t : ℝ) :
    HasDerivAt (utFun lam) (wtFun lam t + 2 * I * (t : ℂ) * utFun lam t) t := by
  have h := hasDerivAt_FInt (b := 1 + I) (by simp) (alpha_re_le_quarter hlam).2 t
  rw [show wtFun lam t + 2 * I * (t : ℂ) * utFun lam t = FInt1 (1 + I) (-I * lam / 8) t by
    unfold wtFun utFun; ring]
  exact h

lemma hasDerivAt_wFun {lam : ℂ} (hlam : ‖lam‖ ≤ 1) (t : ℝ) :
    HasDerivAt (wFun lam) (lam / 4 * uFun lam t) t := by
  have hα := (alpha_re_le_quarter hlam).1
  have h1 := hasDerivAt_FInt1 (b := 1 - I) (by simp) hα t
  have h2 := hasDerivAt_FInt (b := 1 - I) (by simp) hα t
  have hid : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hprod : HasDerivAt (fun x : ℝ ↦ 2 * I * (x : ℂ) * uFun lam x)
      ((2 * I * 1) * uFun lam t + 2 * I * (t : ℂ) * FInt1 (1 - I) (I * lam / 8) t) t :=
    (hid.const_mul (2 * I)).mul h2
  have hode := FInt_ode (b := 1 - I) (α := I * lam / 8) (by simp) hα t
  have hb2 : (1 - I) ^ 2 = -2 * I := by ring_nf; simp [Complex.I_sq]; ring
  rw [hb2] at hode
  have hderiv_eq : lam / 4 * uFun lam t =
      FInt2 (1 - I) (I * lam / 8) t +
        (2 * I * 1 * uFun lam t + 2 * I * (t : ℂ) * FInt1 (1 - I) (I * lam / 8) t) := by
    unfold uFun
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    linear_combination hode + (lam / 4 * FInt (1 - I) (I * lam / 8) t) * hI2
  rw [hderiv_eq]
  exact h1.add hprod

lemma hasDerivAt_wtFun {lam : ℂ} (hlam : ‖lam‖ ≤ 1) (t : ℝ) :
    HasDerivAt (wtFun lam) (lam / 4 * utFun lam t) t := by
  have hα := (alpha_re_le_quarter hlam).2
  have h1 := hasDerivAt_FInt1 (b := 1 + I) (by simp) hα t
  have h2 := hasDerivAt_FInt (b := 1 + I) (by simp) hα t
  have hid : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hprod : HasDerivAt (fun x : ℝ ↦ 2 * I * (x : ℂ) * utFun lam x)
      ((2 * I * 1) * utFun lam t + 2 * I * (t : ℂ) * FInt1 (1 + I) (-I * lam / 8) t) t :=
    (hid.const_mul (2 * I)).mul h2
  have hode := FInt_ode (b := 1 + I) (α := -I * lam / 8) (by simp) hα t
  have hb2 : (1 + I) ^ 2 = 2 * I := by ring_nf; simp [Complex.I_sq]
  rw [hb2] at hode
  have hderiv_eq : lam / 4 * utFun lam t =
      FInt2 (1 + I) (-I * lam / 8) t -
        (2 * I * 1 * utFun lam t + 2 * I * (t : ℂ) * FInt1 (1 + I) (-I * lam / 8) t) := by
    unfold utFun
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    linear_combination hode + (lam / 4 * FInt (1 + I) (-I * lam / 8) t) * hI2
  rw [hderiv_eq]
  exact h1.sub hprod

lemma K_invariant_const {lam : ℂ} (hlam : ‖lam‖ = 1) (t : ℝ) :
    wFun lam t * wtFun lam t - lam / 4 * (uFun lam t * utFun lam t) =
      wFun lam 0 * wtFun lam 0 - lam / 4 * (uFun lam 0 * utFun lam 0) := by
  let K : ℝ → ℂ := fun x ↦ wFun lam x * wtFun lam x - lam / 4 * (uFun lam x * utFun lam x)
  have hderiv : ∀ x : ℝ, HasDerivAt K 0 x := fun x ↦ by
    have h1 := (hasDerivAt_wFun hlam.le x).mul (hasDerivAt_wtFun hlam.le x)
    have h2 := ((hasDerivAt_uFun hlam.le x).mul (hasDerivAt_utFun hlam.le x)).const_mul (lam / 4)
    have h0 : (0 : ℂ) = (lam / 4 * uFun lam x * wtFun lam x + wFun lam x * (lam / 4 * utFun lam x)) -
        lam / 4 * ((wFun lam x - 2 * I * (x : ℂ) * uFun lam x) * utFun lam x +
          uFun lam x * (wtFun lam x + 2 * I * (x : ℂ) * utFun lam x)) := by ring
    rw [h0]
    exact h1.sub h2
  exact is_const_of_deriv_eq_zero (fun x ↦ (hderiv x).differentiableAt)
    (fun x ↦ (hderiv x).deriv) t 0

lemma sinh_ne_zero_of_norm_lt_pi {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < Real.pi) :
    Complex.sinh z ≠ 0 := by
  intro h
  rw [Complex.sinh, div_eq_zero_iff] at h
  rcases h with h1 | h2
  · have hexp : Complex.exp (2 * z) = 1 := by
      have : Complex.exp z = Complex.exp (-z) := sub_eq_zero.mp h1
      calc
        Complex.exp (2 * z) = Complex.exp z * Complex.exp z := by rw [← Complex.exp_add]; congr 1; ring
        _ = Complex.exp z * Complex.exp (-z) := by rw [this]
        _ = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [Complex.exp_eq_one_iff] at hexp
    obtain ⟨k, hk⟩ := hexp
    have hk_ne : k ≠ 0 := by
      intro h0; subst h0; simp at hk; exact hz0 hk
    have hnorm : 2 * ‖z‖ = |(k : ℝ)| * (2 * Real.pi) := by
      have h1' := congr_arg norm hk
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_intCast, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one] at h1'
      linarith
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
      exact_mod_cast this
    have hpi := Real.pi_pos
    nlinarith only [hnorm, hk1, hpi, hz]
  · norm_num at h2

lemma cosh_ne_zero_of_norm_lt_half_pi {z : ℂ} (hz : ‖z‖ < Real.pi / 2) :
    Complex.cosh z ≠ 0 := by
  intro h
  rw [Complex.cosh, div_eq_zero_iff] at h
  rcases h with h1 | h2
  · have hexp : Complex.exp (2 * z) = -1 := by
      have : Complex.exp z = -Complex.exp (-z) := eq_neg_of_add_eq_zero_left h1
      calc
        Complex.exp (2 * z) = Complex.exp z * Complex.exp z := by rw [← Complex.exp_add]; congr 1; ring
        _ = (-Complex.exp (-z)) * Complex.exp z := by rw [this]
        _ = -(Complex.exp (-z) * Complex.exp z) := by ring
        _ = -1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hexp2 : Complex.exp (2 * z - Real.pi * I) = 1 := by
      rw [Complex.exp_sub, hexp, Complex.exp_pi_mul_I, div_self (by norm_num)]
    rw [Complex.exp_eq_one_iff] at hexp2
    obtain ⟨k, hk⟩ := hexp2
    have h2z : 2 * z = ((2 * k + 1 : ℤ) : ℂ) * Real.pi * I := by
      push_cast; linear_combination hk
    have hnorm : 2 * ‖z‖ = |(2 * (k : ℝ) + 1)| * Real.pi := by
      have h1' := congr_arg norm h2z
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_intCast, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one] at h1'
      push_cast at h1'
      linarith
    have hk1 : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by
      have hne : (2 * k + 1 : ℤ) ≠ 0 := by omega
      have : (1 : ℤ) ≤ |2 * k + 1| := Int.one_le_abs hne
      exact_mod_cast this
    have hpi := Real.pi_pos
    nlinarith only [hnorm, hk1, hpi, hz]
  · norm_num at h2

lemma K_at_zero {lam : ℂ} (hlam : ‖lam‖ = 1) :
    2 * Dfac lam * (wFun lam 0 * wtFun lam 0 - lam / 4 * (uFun lam 0 * utFun lam 0)) = 1 := by
  have hlam_ne : lam ≠ 0 := by intro h; rw [h, norm_zero] at hlam; norm_num at hlam
  have hre_bound : |lam.im| ≤ 1 := by
    have := Complex.abs_im_le_norm lam; linarith
  have hγ1 : 0 < (1 / 2 + I * lam / 16 : ℂ).re := by
    simp; linarith [(abs_le.mp hre_bound).2]
  have hγ2 : 0 < (1 / 2 - I * lam / 16 : ℂ).re := by
    simp; linarith [(abs_le.mp hre_bound).1]
  have hγ3 : 0 < (1 + I * lam / 16 : ℂ).re := by
    simp; linarith [(abs_le.mp hre_bound).2]
  have hγ4 : 0 < (1 - I * lam / 16 : ℂ).re := by
    simp; linarith [(abs_le.mp hre_bound).1]
  have hu0 : uFun lam 0 = (2 : ℂ) ^ (I * lam / 16 - 1 / 2) * Complex.Gamma (1 / 2 + I * lam / 16) := by
    unfold uFun FInt kernel
    have h := integral_exp_neg_half_sq_mul_cpow hγ1
    have he1 : 2 * (1 / 2 + I * lam / 16) - 1 = I * lam / 8 := by ring
    have he2 : (1 / 2 + I * lam / 16) - 1 = I * lam / 16 - 1 / 2 := by ring
    rw [he1, he2] at h
    simpa using h
  have hut0 : utFun lam 0 = (2 : ℂ) ^ (-I * lam / 16 - 1 / 2) * Complex.Gamma (1 / 2 - I * lam / 16) := by
    unfold utFun FInt kernel
    have h := integral_exp_neg_half_sq_mul_cpow hγ2
    have he1 : 2 * (1 / 2 - I * lam / 16) - 1 = -I * lam / 8 := by ring
    have he2 : (1 / 2 - I * lam / 16) - 1 = -I * lam / 16 - 1 / 2 := by ring
    rw [he1, he2] at h
    simpa using h
  have hw0 : wFun lam 0 = (1 - I) * (2 : ℂ) ^ (I * lam / 16) * Complex.Gamma (1 + I * lam / 16) := by
    unfold wFun FInt1 kernel
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
    have h := integral_exp_neg_half_sq_mul_cpow hγ3
    have he1 : 2 * (1 + I * lam / 16) - 1 = 1 + I * lam / 8 := by ring
    have he2 : (1 + I * lam / 16) - 1 = I * lam / 16 := by ring
    rw [he1, he2] at h
    rw [mul_assoc, ← h, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
    rw [Complex.cpow_add _ _ hs_ne, Complex.cpow_one]
    ring
  have hwt0 : wtFun lam 0 = (1 + I) * (2 : ℂ) ^ (-I * lam / 16) * Complex.Gamma (1 - I * lam / 16) := by
    unfold wtFun FInt1 kernel
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, add_zero]
    have h := integral_exp_neg_half_sq_mul_cpow hγ4
    have he1 : 2 * (1 - I * lam / 16) - 1 = 1 + (-I * lam / 8) := by ring
    have he2 : (1 - I * lam / 16) - 1 = -I * lam / 16 := by ring
    rw [he1, he2] at h
    rw [mul_assoc, ← h, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
    rw [Complex.cpow_add _ _ hs_ne, Complex.cpow_one]
    ring
  set z : ℂ := Real.pi * lam / 16
  have hz_ne : z ≠ 0 := by
    dsimp only [z]
    exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') hlam_ne) (by norm_num)
  have hz_norm : ‖z‖ = Real.pi / 16 := by
    dsimp only [z]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, hlam,
      mul_one, Complex.norm_ofNat]
  have hsinh_ne : Complex.sinh z ≠ 0 :=
    sinh_ne_zero_of_norm_lt_pi hz_ne (by rw [hz_norm]; linarith [Real.pi_pos])
  have hcosh_ne : Complex.cosh z ≠ 0 :=
    cosh_ne_zero_of_norm_lt_half_pi (by rw [hz_norm]; linarith [Real.pi_pos])
  have huu : uFun lam 0 * utFun lam 0 = (Real.pi : ℂ) / (2 * Complex.cosh z) := by
    rw [hu0, hut0]
    have h2mul : (2 : ℂ) ^ (I * lam / 16 - 1 / 2) * (2 : ℂ) ^ (-I * lam / 16 - 1 / 2) = (2 : ℂ)⁻¹ := by
      rw [← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
      have : (I * lam / 16 - 1 / 2) + (-I * lam / 16 - 1 / 2) = -1 := by ring
      rw [this, Complex.cpow_neg_one]
    have hrefl := Complex.Gamma_mul_Gamma_one_sub (1 / 2 + I * lam / 16)
    have h1sub : 1 - (1 / 2 + I * lam / 16) = 1 / 2 - I * lam / 16 := by ring
    rw [h1sub] at hrefl
    have hsin : Complex.sin (Real.pi * (1 / 2 + I * lam / 16)) = Complex.cosh z := by
      have : (Real.pi : ℂ) * (1 / 2 + I * lam / 16) = (z * I) + Real.pi / 2 := by
        dsimp only [z]; ring
      rw [this, Complex.sin_add_pi_div_two, Complex.cos_mul_I]
    rw [hsin] at hrefl
    calc
      (2 : ℂ) ^ (I * lam / 16 - 1 / 2) * Complex.Gamma (1 / 2 + I * lam / 16) *
          ((2 : ℂ) ^ (-I * lam / 16 - 1 / 2) * Complex.Gamma (1 / 2 - I * lam / 16))
          = ((2 : ℂ) ^ (I * lam / 16 - 1 / 2) * (2 : ℂ) ^ (-I * lam / 16 - 1 / 2)) *
              (Complex.Gamma (1 / 2 + I * lam / 16) * Complex.Gamma (1 / 2 - I * lam / 16)) := by ring
      _ = (2 : ℂ)⁻¹ * ((Real.pi : ℂ) / Complex.cosh z) := by rw [h2mul, hrefl]
      _ = (Real.pi : ℂ) / (2 * Complex.cosh z) := by ring
  have hww : wFun lam 0 * wtFun lam 0 = 2 * z / Complex.sinh z := by
    rw [hw0, hwt0]
    have h2mul : (2 : ℂ) ^ (I * lam / 16) * (2 : ℂ) ^ (-I * lam / 16) = 1 := by
      rw [← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
      have : I * lam / 16 + (-I * lam / 16) = 0 := by ring
      rw [this, Complex.cpow_zero]
    have h1I : (1 - I) * (1 + I) = 2 := by ring_nf; simp [Complex.I_sq]; norm_num
    have hgam1 : Complex.Gamma (1 + I * lam / 16) = (I * lam / 16) * Complex.Gamma (I * lam / 16) := by
      rw [add_comm, Complex.Gamma_add_one]
      exact div_ne_zero (mul_ne_zero Complex.I_ne_zero hlam_ne) (by norm_num)
    have hrefl := Complex.Gamma_mul_Gamma_one_sub (I * lam / 16)
    have hsin : Complex.sin (Real.pi * (I * lam / 16)) = Complex.sinh z * I := by
      have : (Real.pi : ℂ) * (I * lam / 16) = z * I := by dsimp only [z]; ring
      rw [this, Complex.sin_mul_I]
    rw [hsin] at hrefl
    calc
      (1 - I) * (2 : ℂ) ^ (I * lam / 16) * Complex.Gamma (1 + I * lam / 16) *
          ((1 + I) * (2 : ℂ) ^ (-I * lam / 16) * Complex.Gamma (1 - I * lam / 16))
          = ((1 - I) * (1 + I)) * ((2 : ℂ) ^ (I * lam / 16) * (2 : ℂ) ^ (-I * lam / 16)) *
              (I * lam / 16) * (Complex.Gamma (I * lam / 16) * Complex.Gamma (1 - I * lam / 16)) := by
            rw [hgam1]; ring
      _ = 2 * 1 * (I * lam / 16) * ((Real.pi : ℂ) / (Complex.sinh z * I)) := by
            rw [h1I, h2mul, hrefl]
      _ = 2 * z / Complex.sinh z := by
            dsimp only [z]; field_simp [Complex.I_ne_zero, hsinh_ne]
  rw [hww, huu]
  unfold Dfac Cfac
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hexp_ne : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
  have h4z : (Real.pi : ℂ) * lam / 4 = 4 * z := by dsimp only [z]; ring
  have h16z : (Real.pi : ℂ) * lam / 16 = z := rfl
  rw [h4z, h16z]
  have hlam_eq : (Real.pi : ℂ) * lam = 16 * z := by dsimp only [z]; ring
  unfold Complex.sinh at hsinh_ne ⊢
  unfold Complex.cosh at hcosh_ne ⊢
  have hexp4 : Complex.exp (4 * z) = Complex.exp z ^ 4 := by
    simpa [Nat.cast_ofNat] using Complex.exp_nat_mul z 4
  have hexpn : Complex.exp (-z) = (Complex.exp z)⁻¹ := Complex.exp_neg z
  rw [hexp4, hexpn]
  have hden1 : Complex.exp z - (Complex.exp z)⁻¹ ≠ 0 := by
    intro h; apply hsinh_ne; rw [hexpn, h, zero_div]
  have hden2 : Complex.exp z + (Complex.exp z)⁻¹ ≠ 0 := by
    intro h; apply hcosh_ne; rw [hexpn, h, zero_div]
  have hm1 : (-1 : ℂ) + Complex.exp z ^ 2 ≠ 0 := by
    intro h; apply hden1
    have h1 : Complex.exp z ^ 2 = 1 := by linear_combination h
    field_simp [hexp_ne]; linear_combination h1
  have hp1 : (1 : ℂ) + Complex.exp z ^ 2 ≠ 0 := by
    intro h; apply hden2
    have h1 : Complex.exp z ^ 2 = -1 := by linear_combination h
    field_simp [hexp_ne]; linear_combination h1
  have hsub : Complex.exp z - (Complex.exp z)⁻¹ = (-1 + Complex.exp z ^ 2) / Complex.exp z := by
    field_simp [hexp_ne]; ring
  have hadd : Complex.exp z + (Complex.exp z)⁻¹ = (1 + Complex.exp z ^ 2) / Complex.exp z := by
    field_simp [hexp_ne]; ring
  have hlam_z : lam = 16 * z / (Real.pi : ℂ) := by
    dsimp only [z]; field_simp [hpi_ne]
  rw [hsub, hadd, hlam_z]
  field_simp [hpi_ne, hz_ne, hexp_ne, hm1, hp1]
  ring

lemma K_eq_inv_two_Dfac {lam : ℂ} (hlam : ‖lam‖ = 1) (t : ℝ) :
    2 * Dfac lam * (wFun lam t * wtFun lam t - lam / 4 * (uFun lam t * utFun lam t)) = 1 := by
  rw [K_invariant_const hlam t]
  exact K_at_zero hlam

lemma hasDerivAt_GFun {lam : ℂ} (hlam : ‖lam‖ = 1) (t : ℝ) :
    HasDerivAt (GFun lam) (lam * UFun lam t) t := by
  have hlam_ne : lam ≠ 0 := by intro h; rw [h, norm_zero] at hlam; norm_num at hlam
  have h := (((hasDerivAt_uFun hlam.le t).mul (hasDerivAt_utFun hlam.le t)).const_mul (Cfac lam)).const_add 1
  have hfun : GFun lam = fun x ↦ 1 + Cfac lam * (uFun lam x * utFun lam x) := by
    ext x; unfold GFun; ring
  have hder : lam * UFun lam t = Cfac lam *
      ((wFun lam t - 2 * I * (t : ℂ) * uFun lam t) * utFun lam t +
        uFun lam t * (wtFun lam t + 2 * I * (t : ℂ) * utFun lam t)) := by
    unfold UFun Dfac; field_simp [hlam_ne]; ring
  rw [hfun, hder]
  exact h

lemma hasDerivAt_UFun {lam : ℂ} (hlam : ‖lam‖ = 1) (t : ℝ) :
    HasDerivAt (UFun lam) (GFun lam t - 2 * (t : ℂ) * VFun lam t) t := by
  have hlam_ne : lam ≠ 0 := by intro h; rw [h, norm_zero] at hlam; norm_num at hlam
  have h1 := (hasDerivAt_wtFun hlam.le t).mul (hasDerivAt_uFun hlam.le t)
  have h2 := (hasDerivAt_wFun hlam.le t).mul (hasDerivAt_utFun hlam.le t)
  have h := (h1.add h2).const_mul (Dfac lam)
  have hK := K_eq_inv_two_Dfac hlam t
  have hC : Cfac lam = lam * Dfac lam := by unfold Dfac; field_simp [hlam_ne]
  have hder : GFun lam t - 2 * (t : ℂ) * VFun lam t =
      Dfac lam * ((lam / 4 * utFun lam t * uFun lam t +
          wtFun lam t * (wFun lam t - 2 * I * (t : ℂ) * uFun lam t)) +
        (lam / 4 * uFun lam t * utFun lam t +
          wFun lam t * (wtFun lam t + 2 * I * (t : ℂ) * utFun lam t))) := by
    unfold GFun VFun
    rw [hC]
    linear_combination -hK
  rw [hder]
  exact h

lemma hasDerivAt_VFun {lam : ℂ} (hlam : ‖lam‖ = 1) (t : ℝ) :
    HasDerivAt (VFun lam) (2 * (t : ℂ) * UFun lam t) t := by
  have h1 := (hasDerivAt_wtFun hlam.le t).mul (hasDerivAt_uFun hlam.le t)
  have h2 := (hasDerivAt_wFun hlam.le t).mul (hasDerivAt_utFun hlam.le t)
  have h := (h1.sub h2).const_mul (Dfac lam * I)
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  have hder : 2 * (t : ℂ) * UFun lam t =
      Dfac lam * I * ((lam / 4 * utFun lam t * uFun lam t +
          wtFun lam t * (wFun lam t - 2 * I * (t : ℂ) * uFun lam t)) -
        (lam / 4 * uFun lam t * utFun lam t +
          wFun lam t * (wtFun lam t + 2 * I * (t : ℂ) * utFun lam t))) := by
    unfold UFun
    linear_combination (2 * (t : ℂ) * Dfac lam * (wtFun lam t * uFun lam t + wFun lam t * utFun lam t)) * hI2
  rw [hder]
  exact h

/-! ### Part 4: Uniform decay as `t → -∞` -/

lemma norm_FInt_le_neg {b α : ℂ} (hb : b.re = 1) (hα : |α.re| ≤ 1 / 4) {t : ℝ} (ht : t ≤ -1) :
    ‖FInt b α t‖ ≤ (Real.Gamma (3 / 4) + Real.Gamma (5 / 4)) * (-t) ^ (-(3 / 4 : ℝ)) := by
  have hnt : 1 ≤ -t := by linarith
  have hnt_pos : 0 < -t := by linarith
  have hbd : ∀ s ∈ Ioi (0 : ℝ), ‖kernel b α t s‖ ≤
      Real.exp (-(-t) * s) * s ^ (-(1 / 4 : ℝ)) + Real.exp (-(-t) * s) * s ^ (1 / 4 : ℝ) := by
    intro s hs
    rw [norm_kernel_eq hb t hs]
    have hexp : Real.exp (-s ^ 2 / 2 + t * s) ≤ Real.exp (-(-t) * s) := by
      refine Real.exp_le_exp.mpr ?_
      have : 0 ≤ s ^ 2 / 2 := by positivity
      linarith
    have hrp := rpow_le_sum_quarter hs hα
    have hmul := mul_le_mul hexp hrp (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le
    linarith
  have hi1 := integrableOn_exp_neg_mul_rpow_scaled hnt_pos (p := -(1 / 4 : ℝ)) (by norm_num)
  have hi2 := integrableOn_exp_neg_mul_rpow_scaled hnt_pos (p := (1 / 4 : ℝ)) (by norm_num)
  calc
    ‖FInt b α t‖ ≤ ∫ s in Ioi (0 : ℝ), ‖kernel b α t s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioi (0 : ℝ), (Real.exp (-(-t) * s) * s ^ (-(1 / 4 : ℝ)) +
          Real.exp (-(-t) * s) * s ^ (1 / 4 : ℝ)) := by
        refine setIntegral_mono_on (integrableOn_kernel hb hα t).norm (hi1.add hi2) measurableSet_Ioi hbd
    _ = (∫ s in Ioi (0 : ℝ), Real.exp (-(-t) * s) * s ^ (-(1 / 4 : ℝ))) +
        (∫ s in Ioi (0 : ℝ), Real.exp (-(-t) * s) * s ^ (1 / 4 : ℝ)) := integral_add hi1 hi2
    _ = (-t) ^ (-(3 / 4 : ℝ)) * Real.Gamma (3 / 4) + (-t) ^ (-(5 / 4 : ℝ)) * Real.Gamma (5 / 4) := by
        rw [integral_exp_neg_mul_rpow_one hnt_pos (by norm_num),
          integral_exp_neg_mul_rpow_one hnt_pos (by norm_num)]
        norm_num
    _ ≤ (Real.Gamma (3 / 4) + Real.Gamma (5 / 4)) * (-t) ^ (-(3 / 4 : ℝ)) := by
        have hpow : (-t) ^ (-(5 / 4 : ℝ)) ≤ (-t) ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hnt (by norm_num)
        have hg5 : 0 ≤ Real.Gamma (5 / 4) := (Real.Gamma_pos_of_pos (by norm_num)).le
        nlinarith only [hpow, hg5]

lemma norm_FInt1_le_neg {b α : ℂ} (hb : b.re = 1) (hα : |α.re| ≤ 1 / 4) {t : ℝ} (ht : t ≤ -1) :
    ‖FInt1 b α t‖ ≤ ‖b‖ * (Real.Gamma (7 / 4) + Real.Gamma (9 / 4)) * (-t) ^ (-(7 / 4 : ℝ)) := by
  have hnt : 1 ≤ -t := by linarith
  have hnt_pos : 0 < -t := by linarith
  have hbd : ∀ s ∈ Ioi (0 : ℝ), ‖(b * (s : ℂ)) * kernel b α t s‖ ≤
      ‖b‖ * (Real.exp (-(-t) * s) * s ^ (3 / 4 : ℝ) + Real.exp (-(-t) * s) * s ^ (5 / 4 : ℝ)) := by
    intro s hs
    have hs_pos : 0 < s := hs
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, norm_kernel_eq hb t hs_pos]
    have hexp : Real.exp (-s ^ 2 / 2 + t * s) ≤ Real.exp (-(-t) * s) := by
      refine Real.exp_le_exp.mpr ?_
      have : 0 ≤ s ^ 2 / 2 := by positivity
      linarith
    have hrp := rpow_le_sum_quarter hs_pos hα
    have hs1 : s * s ^ (-(1 / 4 : ℝ)) = s ^ (3 / 4 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one s]
      rw [← Real.rpow_add hs_pos]; norm_num
    have hs2 : s * s ^ (1 / 4 : ℝ) = s ^ (5 / 4 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one s]
      rw [← Real.rpow_add hs_pos]; norm_num
    have hmul : s * (Real.exp (-s ^ 2 / 2 + t * s) * s ^ α.re) ≤
        Real.exp (-(-t) * s) * s ^ (3 / 4 : ℝ) + Real.exp (-(-t) * s) * s ^ (5 / 4 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul hexp hrp (Real.rpow_nonneg hs_pos.le _) (Real.exp_pos _).le) hs_pos.le
      calc
        s * (Real.exp (-s ^ 2 / 2 + t * s) * s ^ α.re)
            ≤ s * (Real.exp (-(-t) * s) * (s ^ (-(1 / 4 : ℝ)) + s ^ (1 / 4 : ℝ))) := h1
        _ = Real.exp (-(-t) * s) * (s * s ^ (-(1 / 4 : ℝ))) +
              Real.exp (-(-t) * s) * (s * s ^ (1 / 4 : ℝ)) := by ring
        _ = Real.exp (-(-t) * s) * s ^ (3 / 4 : ℝ) + Real.exp (-(-t) * s) * s ^ (5 / 4 : ℝ) := by
              rw [hs1, hs2]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hmul (norm_nonneg b)
  have hi1 := integrableOn_exp_neg_mul_rpow_scaled hnt_pos (p := (3 / 4 : ℝ)) (by norm_num)
  have hi2 := integrableOn_exp_neg_mul_rpow_scaled hnt_pos (p := (5 / 4 : ℝ)) (by norm_num)
  calc
    ‖FInt1 b α t‖ ≤ ∫ s in Ioi (0 : ℝ), ‖(b * (s : ℂ)) * kernel b α t s‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioi (0 : ℝ), ‖b‖ * (Real.exp (-(-t) * s) * s ^ (3 / 4 : ℝ) +
          Real.exp (-(-t) * s) * s ^ (5 / 4 : ℝ)) :=
        setIntegral_mono_on (integrableOn_kernel1 hb hα t).norm ((hi1.add hi2).const_mul ‖b‖)
          measurableSet_Ioi hbd
    _ = ‖b‖ * ((∫ s in Ioi (0 : ℝ), Real.exp (-(-t) * s) * s ^ (3 / 4 : ℝ)) +
        (∫ s in Ioi (0 : ℝ), Real.exp (-(-t) * s) * s ^ (5 / 4 : ℝ))) := by
        rw [integral_const_mul, integral_add hi1 hi2]
    _ = ‖b‖ * ((-t) ^ (-(7 / 4 : ℝ)) * Real.Gamma (7 / 4) +
        (-t) ^ (-(9 / 4 : ℝ)) * Real.Gamma (9 / 4)) := by
        rw [integral_exp_neg_mul_rpow_one hnt_pos (by norm_num),
          integral_exp_neg_mul_rpow_one hnt_pos (by norm_num)]
        norm_num
    _ ≤ ‖b‖ * (Real.Gamma (7 / 4) + Real.Gamma (9 / 4)) * (-t) ^ (-(7 / 4 : ℝ)) := by
        have hpow : (-t) ^ (-(9 / 4 : ℝ)) ≤ (-t) ^ (-(7 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hnt (by norm_num)
        have hg9 : 0 ≤ Real.Gamma (9 / 4) := (Real.Gamma_pos_of_pos (by norm_num)).le
        have hinner : (-t) ^ (-(7 / 4 : ℝ)) * Real.Gamma (7 / 4) +
            (-t) ^ (-(9 / 4 : ℝ)) * Real.Gamma (9 / 4) ≤
            (Real.Gamma (7 / 4) + Real.Gamma (9 / 4)) * (-t) ^ (-(7 / 4 : ℝ)) := by
          nlinarith only [hpow, hg9]
        have hmul := mul_le_mul_of_nonneg_left hinner (norm_nonneg b)
        linarith

lemma uniform_decay_neg_infty :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ lam : ℂ, ‖lam‖ = 1 → ∀ t : ℝ, t ≤ -1 →
      ‖uFun lam t * utFun lam t‖ ≤ M * (-t) ^ (-(1 / 2 : ℝ)) ∧
      ‖wtFun lam t * uFun lam t‖ ≤ M * (-t) ^ (-(1 / 2 : ℝ)) ∧
      ‖wFun lam t * utFun lam t‖ ≤ M * (-t) ^ (-(1 / 2 : ℝ)) := by
  let A : ℝ := Real.Gamma (3 / 4) + Real.Gamma (5 / 4)
  let B : ℝ := 2 * (Real.Gamma (7 / 4) + Real.Gamma (9 / 4))
  have hA : 0 ≤ A := add_nonneg (Real.Gamma_pos_of_pos (by norm_num)).le
    (Real.Gamma_pos_of_pos (by norm_num)).le
  have hB : 0 ≤ B := by
    have h1 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 7 / 4)).le
    have h2 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 9 / 4)).le
    dsimp only [B]; linarith
  refine ⟨A * A + (B + 2 * A) * A, by positivity, fun lam hlam t ht ↦ ?_⟩
  have hnt : 1 ≤ -t := by linarith
  have hnt_pos : 0 < -t := by linarith
  have hα := alpha_re_le_quarter hlam.le
  have hu := norm_FInt_le_neg (b := 1 - I) (by simp) hα.1 ht
  have hut := norm_FInt_le_neg (b := 1 + I) (by simp) hα.2 ht
  have hu1 := norm_FInt1_le_neg (b := 1 - I) (by simp) hα.1 ht
  have hut1 := norm_FInt1_le_neg (b := 1 + I) (by simp) hα.2 ht
  have hb1 : ‖(1 - I : ℂ)‖ ≤ 2 := by
    calc ‖(1 - I : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖I‖ := norm_sub_le _ _
    _ = 2 := by norm_num
  have hb2 : ‖(1 + I : ℂ)‖ ≤ 2 := by
    calc ‖(1 + I : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖I‖ := norm_add_le _ _
    _ = 2 := by norm_num
  have hnt_neg_m1 : (-t) ^ (-(7 / 4 : ℝ)) ≤ (-t) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hnt (by norm_num)
  have hnt_1 : (-t) * (-t) ^ (-(3 / 4 : ℝ)) = (-t) ^ (1 / 4 : ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (-t)]
    rw [← Real.rpow_add hnt_pos]; norm_num
  have hw : ‖wFun lam t‖ ≤ (B + 2 * A) * (-t) ^ (1 / 4 : ℝ) := by
    unfold wFun uFun
    calc
      ‖FInt1 (1 - I) (I * lam / 8) t + 2 * I * (t : ℂ) * FInt (1 - I) (I * lam / 8) t‖
          ≤ ‖FInt1 (1 - I) (I * lam / 8) t‖ + ‖2 * I * (t : ℂ) * FInt (1 - I) (I * lam / 8) t‖ :=
        norm_add_le _ _
      _ ≤ 2 * (Real.Gamma (7 / 4) + Real.Gamma (9 / 4)) * (-t) ^ (-(7 / 4 : ℝ)) +
            2 * (-t) * (A * (-t) ^ (-(3 / 4 : ℝ))) := by
        refine add_le_add ?_ ?_
        · have hnn : 0 ≤ (Real.Gamma (7 / 4) + Real.Gamma (9 / 4)) * (-t) ^ (-(7 / 4 : ℝ)) := by
            have := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 7 / 4)).le
            have := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 9 / 4)).le
            have := Real.rpow_nonneg hnt_pos.le (-(7 / 4 : ℝ))
            positivity
          calc ‖FInt1 (1 - I) (I * lam / 8) t‖
              ≤ ‖(1 - I : ℂ)‖ * ((Real.Gamma (7 / 4) + Real.Gamma (9 / 4)) * (-t) ^ (-(7 / 4 : ℝ))) := by
                linarith
            _ ≤ 2 * ((Real.Gamma (7 / 4) + Real.Gamma (9 / 4)) * (-t) ^ (-(7 / 4 : ℝ))) :=
                mul_le_mul_of_nonneg_right hb1 hnn
            _ = _ := by ring
        · rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
          exact mul_le_mul_of_nonneg_left hu (by linarith)
      _ ≤ B * (-t) ^ (1 / 4 : ℝ) + 2 * A * (-t) ^ (1 / 4 : ℝ) := by
        have h1 : B * (-t) ^ (-(7 / 4 : ℝ)) ≤ B * (-t) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hnt_neg_m1 hB
        have h2 : 2 * (-t) * (A * (-t) ^ (-(3 / 4 : ℝ))) = 2 * A * (-t) ^ (1 / 4 : ℝ) := by
          calc 2 * (-t) * (A * (-t) ^ (-(3 / 4 : ℝ)))
              = 2 * A * ((-t) * (-t) ^ (-(3 / 4 : ℝ))) := by ring
            _ = 2 * A * (-t) ^ (1 / 4 : ℝ) := by rw [hnt_1]
        dsimp only [B] at h1 ⊢
        linarith
      _ = (B + 2 * A) * (-t) ^ (1 / 4 : ℝ) := by ring
  have hwt : ‖wtFun lam t‖ ≤ (B + 2 * A) * (-t) ^ (1 / 4 : ℝ) := by
    unfold wtFun utFun
    calc
      ‖FInt1 (1 + I) (-I * lam / 8) t - 2 * I * (t : ℂ) * FInt (1 + I) (-I * lam / 8) t‖
          ≤ ‖FInt1 (1 + I) (-I * lam / 8) t‖ + ‖2 * I * (t : ℂ) * FInt (1 + I) (-I * lam / 8) t‖ :=
        norm_sub_le _ _
      _ ≤ 2 * (Real.Gamma (7 / 4) + Real.Gamma (9 / 4)) * (-t) ^ (-(7 / 4 : ℝ)) +
            2 * (-t) * (A * (-t) ^ (-(3 / 4 : ℝ))) := by
        refine add_le_add ?_ ?_
        · have hnn : 0 ≤ (Real.Gamma (7 / 4) + Real.Gamma (9 / 4)) * (-t) ^ (-(7 / 4 : ℝ)) := by
            have := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 7 / 4)).le
            have := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 9 / 4)).le
            have := Real.rpow_nonneg hnt_pos.le (-(7 / 4 : ℝ))
            positivity
          calc ‖FInt1 (1 + I) (-I * lam / 8) t‖
              ≤ ‖(1 + I : ℂ)‖ * ((Real.Gamma (7 / 4) + Real.Gamma (9 / 4)) * (-t) ^ (-(7 / 4 : ℝ))) := by
                linarith
            _ ≤ 2 * ((Real.Gamma (7 / 4) + Real.Gamma (9 / 4)) * (-t) ^ (-(7 / 4 : ℝ))) :=
                mul_le_mul_of_nonneg_right hb2 hnn
            _ = _ := by ring
        · rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
          exact mul_le_mul_of_nonneg_left hut (by linarith)
      _ ≤ B * (-t) ^ (1 / 4 : ℝ) + 2 * A * (-t) ^ (1 / 4 : ℝ) := by
        have h1 : B * (-t) ^ (-(7 / 4 : ℝ)) ≤ B * (-t) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hnt_neg_m1 hB
        have h2 : 2 * (-t) * (A * (-t) ^ (-(3 / 4 : ℝ))) = 2 * A * (-t) ^ (1 / 4 : ℝ) := by
          calc 2 * (-t) * (A * (-t) ^ (-(3 / 4 : ℝ)))
              = 2 * A * ((-t) * (-t) ^ (-(3 / 4 : ℝ))) := by ring
            _ = 2 * A * (-t) ^ (1 / 4 : ℝ) := by rw [hnt_1]
        dsimp only [B] at h1 ⊢
        linarith
      _ = (B + 2 * A) * (-t) ^ (1 / 4 : ℝ) := by ring
  have hp1 : (-t) ^ (-(3 / 4 : ℝ)) * (-t) ^ (-(3 / 4 : ℝ)) ≤ (-t) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hnt_pos]
    exact Real.rpow_le_rpow_of_exponent_le hnt (by norm_num)
  have hp2 : (-t) ^ (1 / 4 : ℝ) * (-t) ^ (-(3 / 4 : ℝ)) = (-t) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hnt_pos]; norm_num
  have hp_nn : 0 ≤ (-t) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hnt_pos.le _
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul]
    calc ‖uFun lam t‖ * ‖utFun lam t‖
        ≤ (A * (-t) ^ (-(3 / 4 : ℝ))) * (A * (-t) ^ (-(3 / 4 : ℝ))) :=
          mul_le_mul hu hut (norm_nonneg _) (by positivity)
      _ = A * A * ((-t) ^ (-(3 / 4 : ℝ)) * (-t) ^ (-(3 / 4 : ℝ))) := by ring
      _ ≤ A * A * (-t) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hp1 (by positivity)
      _ ≤ (A * A + (B + 2 * A) * A) * (-t) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hA, hB]) hp_nn
  · rw [norm_mul]
    calc ‖wtFun lam t‖ * ‖uFun lam t‖
        ≤ ((B + 2 * A) * (-t) ^ (1 / 4 : ℝ)) * (A * (-t) ^ (-(3 / 4 : ℝ))) :=
          mul_le_mul hwt hu (norm_nonneg _) (by positivity)
      _ = (B + 2 * A) * A * ((-t) ^ (1 / 4 : ℝ) * (-t) ^ (-(3 / 4 : ℝ))) := by ring
      _ = (B + 2 * A) * A * (-t) ^ (-(1 / 2 : ℝ)) := by rw [hp2]
      _ ≤ (A * A + (B + 2 * A) * A) * (-t) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hA, hB]) hp_nn
  · rw [norm_mul]
    calc ‖wFun lam t‖ * ‖utFun lam t‖
        ≤ ((B + 2 * A) * (-t) ^ (1 / 4 : ℝ)) * (A * (-t) ^ (-(3 / 4 : ℝ))) :=
          mul_le_mul hw hut (norm_nonneg _) (by positivity)
      _ = (B + 2 * A) * A * ((-t) ^ (1 / 4 : ℝ) * (-t) ^ (-(3 / 4 : ℝ))) := by ring
      _ = (B + 2 * A) * A * (-t) ^ (-(1 / 2 : ℝ)) := by rw [hp2]
      _ ≤ (A * A + (B + 2 * A) * A) * (-t) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hA, hB]) hp_nn

/-! ### Part 5: Contour shift and uniform asymptotic as `t → +∞` -/

noncomputable def contourIntegrand (ε : ℝ) (α : ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-z ^ 2 / 2 + (1 + (ε : ℂ) * I) * (t : ℂ) * z) * z ^ α

noncomputable def botInt (ε : ℝ) (α : ℂ) (t : ℝ) : ℂ :=
  ∫ r in Ioi (-t), Complex.exp (-(r : ℂ) ^ 2 / 2) * (1 + (r : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))) ^ α

noncomputable def leftInt (ε : ℝ) (α : ℂ) (t : ℝ) : ℂ :=
  ∫ y in (0 : ℝ)..(ε * t), contourIntegrand ε α t ((y : ℂ) * I)

lemma norm_cpow_le_of_ne_zero {z α : ℂ} (hz : z ≠ 0) (hα : ‖α‖ ≤ 1 / 4) :
    ‖z ^ α‖ ≤ (‖z‖ ^ (-(1 / 4 : ℝ)) + ‖z‖ ^ (1 / 4 : ℝ)) * Real.exp (Real.pi / 4) := by
  rw [Complex.norm_cpow_of_ne_zero hz, div_eq_mul_inv, ← Real.exp_neg]
  have hα_re : |α.re| ≤ 1 / 4 := (Complex.abs_re_le_norm α).trans hα
  have hα_im : |α.im| ≤ 1 / 4 := (Complex.abs_im_le_norm α).trans hα
  have harg : |z.arg| ≤ Real.pi := Complex.abs_arg_le_pi z
  have h1 := rpow_le_sum_quarter (norm_pos_iff.mpr hz) hα_re
  have h2 : Real.exp (-(z.arg * α.im)) ≤ Real.exp (Real.pi / 4) := by
    refine Real.exp_le_exp.mpr ?_
    have hprod : |z.arg * α.im| ≤ Real.pi / 4 := by
      rw [abs_mul]
      calc |z.arg| * |α.im| ≤ Real.pi * (1 / 4) := mul_le_mul harg hα_im (abs_nonneg _) Real.pi_pos.le
        _ = Real.pi / 4 := by ring
    linarith [(abs_le.mp hprod).1]
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)

lemma arg_one_add_eps_I {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (1 + (ε : ℂ) * I).arg = ε * (Real.pi / 4) := by
  have hpi4 : (1 + I : ℂ).arg = Real.pi / 4 := by
    have heq : (1 + I : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) *
        (Complex.cos ((Real.pi / 4 : ℝ) : ℂ) + Complex.sin ((Real.pi / 4 : ℝ) : ℂ) * I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      push_cast
      linear_combination (1 / 2 + 1 / 2 * I) * hsq.symm
    rw [heq, Complex.arg_real_mul _ (Real.sqrt_pos.mpr zero_lt_two)]
    exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rcases hε with rfl | rfl
  · simpa using hpi4
  · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]
    have h : (1 + -I : ℂ) = starRingEnd ℂ (1 + I) := by simp
    rw [h, Complex.arg_conj, hpi4, if_neg (by linarith [Real.pi_pos])]

lemma inv_one_add_eps_I {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (1 + (ε : ℂ) * I)⁻¹ = ((1 : ℂ) - (ε : ℂ) * I) / 2 := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hne : (1 + (ε : ℂ) * I) ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this
  have hmul : (1 + (ε : ℂ) * I) * (1 - (ε : ℂ) * I) = 2 := by
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    have hεc : ((ε : ℂ) ^ 2) = 1 := by exact_mod_cast hε2
    linear_combination -(ε : ℂ) ^ 2 * hI2 + hεc
  apply mul_left_cancel₀ hne
  rw [mul_inv_cancel₀ hne]
  linear_combination hmul.symm / 2

lemma re_one_add_div_one_add_eps_I {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (t r : ℝ) :
    (1 + (r : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))).re = 1 + r / (2 * t) := by
  have hrew : (1 : ℂ) + (r : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ)) =
      1 + ((r / (2 * t) : ℝ) : ℂ) * (1 - (ε : ℂ) * I) := by
    rw [div_eq_mul_inv, mul_inv, inv_one_add_eps_I hε]
    push_cast; ring
  rw [hrew]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one,
    zero_mul]

lemma cpow_shift_factor {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {t : ℝ} (ht : 0 < t)
    {r : ℝ} (hr : -t < r) (α : ℂ) :
    ((t + r : ℝ) + (ε * t : ℝ) * I : ℂ) ^ α =
      ((1 + (ε : ℂ) * I) * (t : ℂ)) ^ α *
        (1 + (r : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))) ^ α := by
  set w₁ : ℂ := (1 + (ε : ℂ) * I) * (t : ℂ)
  set w₂ : ℂ := 1 + (r : ℂ) / w₁
  have hw1_ne : w₁ ≠ 0 := by
    dsimp only [w₁]
    refine mul_ne_zero ?_ (Complex.ofReal_ne_zero.mpr ht.ne')
    intro h
    have := congr_arg Complex.re h
    simp at this
  have hw1_prod : w₁ * w₂ = ((t + r : ℝ) + (ε * t : ℝ) * I : ℂ) := by
    dsimp only [w₂]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hw1_ne]
    dsimp only [w₁]; push_cast; ring
  have hw2_re : 1 / 2 < w₂.re := by
    dsimp only [w₂, w₁]
    rw [re_one_add_div_one_add_eps_I hε t r]
    have : -(1 / 2 : ℝ) < r / (2 * t) := by
      rw [lt_div_iff₀ (by linarith)]; linarith
    linarith
  have hw2_ne : w₂ ≠ 0 := by intro h; rw [h] at hw2_re; simp at hw2_re; norm_num at hw2_re
  have harg1 : w₁.arg = ε * (Real.pi / 4) := by
    dsimp only [w₁]
    rw [mul_comm, Complex.arg_real_mul _ ht]
    exact arg_one_add_eps_I hε
  have harg2 : |w₂.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))
  have hsum_mem : w₁.arg + w₂.arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [harg1, abs_lt] at *
    rcases hε with rfl | rfl <;> constructor <;> linarith [Real.pi_pos]
  rw [← hw1_prod, Complex.cpow_def_of_ne_zero (mul_ne_zero hw1_ne hw2_ne),
    Complex.cpow_def_of_ne_zero hw1_ne, Complex.cpow_def_of_ne_zero hw2_ne,
    ← Complex.exp_add, ← add_mul, Complex.log_mul hw1_ne hw2_ne hsum_mem]

lemma contour_shift_eq {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {α : ℂ} (hα : ‖α‖ ≤ 1 / 4)
    {t : ℝ} (ht : 1 ≤ t) :
    FInt (1 + (ε : ℂ) * I) α t =
      Complex.exp ((ε : ℂ) * I * (t : ℂ) ^ 2) * ((1 + (ε : ℂ) * I) * (t : ℂ)) ^ α *
        botInt ε α t + I * leftInt ε α t := by
  have hb : (1 + (ε : ℂ) * I).re = 1 := by simp
  have hα_re : |α.re| ≤ 1 / 4 := (Complex.abs_re_le_norm α).trans hα
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have ht_pos : 0 < t := by linarith
  -- Step 1: For every 0 < δ < R, Cauchy rectangle gives the 4-side identity.
  have hrect : ∀ δ R : ℝ, 0 < δ → δ < R →
      (∫ x in δ..R, contourIntegrand ε α t (x : ℂ)) =
        (∫ x in δ..R, contourIntegrand ε α t ((x : ℂ) + (ε * t : ℝ) * I)) -
        I * (∫ y in (0 : ℝ)..(ε * t), contourIntegrand ε α t ((R : ℂ) + (y : ℂ) * I)) +
        I * (∫ y in (0 : ℝ)..(ε * t), contourIntegrand ε α t ((δ : ℂ) + (y : ℂ) * I)) := by
    intro δ R hδ hδR
    have hdiff : DifferentiableOn ℂ (contourIntegrand ε α t)
        ([[δ, R]] ×ℂ [[(0 : ℝ), ε * t]]) := by
      intro z hz
      have hz_re : 0 < z.re := by
        have hlo : min δ R ≤ z.re := hz.1.1
        rw [min_eq_left hδR.le] at hlo
        linarith
      have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (-w ^ 2 / 2 + (1 + (ε : ℂ) * I) * (t : ℂ) * w)) z :=
        ((differentiableAt_id.pow 2).neg.div_const 2 |>.add (differentiableAt_id.const_mul _)).cexp
      have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ α) z :=
        (differentiableAt_id : DifferentiableAt ℂ id z).cpow_const (Or.inl hz_re)
      exact (h1.mul h2).differentiableWithinAt
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (contourIntegrand ε α t) (δ : ℂ) ((R : ℂ) + (ε * t : ℝ) * I) (by
        simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using hdiff)
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
      zero_mul, mul_one, sub_zero, add_zero, zero_add, smul_eq_mul] at hcauchy
    linear_combination hcauchy
  -- Step 2: Bottom integrand is integrable on Ioi 0.
  have hbot_int : IntegrableOn (fun x : ℝ ↦ contourIntegrand ε α t ((x : ℂ) + (ε * t : ℝ) * I)) (Ioi 0) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ contourIntegrand ε α t ((x : ℂ) + (ε * t : ℝ) * I)) (Ioi 0) := by
      intro x hx
      have hne : ((x : ℂ) + (ε * t : ℝ) * I).re > 0 := by simp; exact hx
      have h1 : ContinuousAt (fun w : ℂ ↦ contourIntegrand ε α t w) ((x : ℂ) + (ε * t : ℝ) * I) := by
        unfold contourIntegrand
        refine (((continuousAt_id.pow 2).neg.div_const 2 |>.add
          (continuousAt_id.const_mul _)).cexp).mul ?_
        exact ((differentiableAt_id : DifferentiableAt ℂ id _).cpow_const (Or.inl hne)).continuousAt
      have h2 : ContinuousAt (fun y : ℝ ↦ (y : ℂ) + (ε * t : ℝ) * I) x :=
        (Complex.continuous_ofReal.add continuous_const).continuousAt
      exact (ContinuousAt.comp (g := contourIntegrand ε α t)
        (f := fun y : ℝ ↦ (y : ℂ) + (ε * t : ℝ) * I) h1 h2).continuousWithinAt
    have hdom : IntegrableOn (fun x : ℝ ↦ Real.exp (-(x - t) ^ 2 / 2) *
        ((t ^ (-(1 / 4 : ℝ)) + (x + t) ^ (1 / 4 : ℝ)) * Real.exp (Real.pi / 4))) (Ioi 0) := by
      have hdom2 : IntegrableOn (fun x : ℝ ↦ Real.exp ((t + 1) ^ 2 / 2) * Real.exp (Real.pi / 4) *
          (t ^ (-(1 / 4 : ℝ)) * (Real.exp (-x) * x ^ (0 : ℝ)) +
            (Real.exp (-x) * x ^ (1 : ℝ) + (1 + t) * (Real.exp (-x) * x ^ (0 : ℝ))))) (Ioi 0) := by
        have i0 := integrableOn_exp_neg_mul_rpow (p := (0 : ℝ)) (by norm_num)
        have i1 := integrableOn_exp_neg_mul_rpow (p := (1 : ℝ)) (by norm_num)
        exact ((i0.const_mul _).add (i1.add (i0.const_mul _))).const_mul _
      refine hdom2.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine (Real.continuous_exp.comp (((continuous_id.sub continuous_const).pow 2).neg.div_const 2)).continuousOn.mul ?_
        refine (ContinuousOn.add continuousOn_const ?_).mul continuousOn_const
        exact (continuous_id.add continuous_const).continuousOn.rpow_const fun x hx ↦
          Or.inl (by dsimp; linarith [Set.mem_Ioi.mp hx])
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx_pos : 0 < x := hx
        have hnn1 : 0 ≤ t ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg ht_pos.le _
        have hnn2 : 0 ≤ (x + t) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
        rw [Real.norm_of_nonneg (by positivity)]
        have hexp_le : Real.exp (-(x - t) ^ 2 / 2) ≤ Real.exp ((t + 1) ^ 2 / 2) * Real.exp (-x) := by
          rw [← Real.exp_add, ← sub_eq_add_neg]
          refine Real.exp_le_exp.mpr ?_
          have hsq : 0 ≤ (x - (t + 1)) ^ 2 / 2 + t ^ 2 / 2 := by positivity
          linarith
        have hxt : (x + t) ^ (1 / 4 : ℝ) ≤ x + (1 + t) := by
          have h1 : 1 ≤ x + t := by linarith
          calc (x + t) ^ (1 / 4 : ℝ) ≤ (x + t) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
            _ = x + t := Real.rpow_one _
            _ ≤ x + (1 + t) := by linarith
        have hmul := mul_le_mul hexp_le
          (mul_le_mul_of_nonneg_right (add_le_add le_rfl hxt) (Real.exp_pos (Real.pi / 4)).le)
          (mul_nonneg (add_nonneg hnn1 hnn2) (Real.exp_pos (Real.pi / 4)).le)
          (mul_nonneg (Real.exp_pos ((t + 1) ^ 2 / 2)).le (Real.exp_pos (-x)).le)
        simp only [Real.rpow_zero, Real.rpow_one, mul_one] at hmul ⊢
        linarith
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := hx
    set z : ℂ := (x : ℂ) + (ε * t : ℝ) * I
    have hz_ne : z ≠ 0 := by intro h; have := congr_arg Complex.re h; simp [z] at this; linarith
    have hre : (-z ^ 2 / 2 + (1 + (ε : ℂ) * I) * (t : ℂ) * z).re = -(x - t) ^ 2 / 2 := by
      dsimp only [z]
      simp only [sq, Complex.add_re, Complex.add_im, Complex.neg_re,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im]
      nlinarith only [hε2]
    have hnorm_lo : t ≤ ‖z‖ := by
      calc t = |ε * t| := by rw [abs_mul, abs_of_pos ht_pos]; rcases hε with rfl | rfl <;> norm_num
        _ = |z.im| := by simp [z]
        _ ≤ ‖z‖ := Complex.abs_im_le_norm z
    have hnorm_hi : ‖z‖ ≤ x + t := by
      calc ‖z‖ ≤ ‖(x : ℂ)‖ + ‖(ε * t : ℝ) * I‖ := norm_add_le _ _
        _ = x + t := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hx_pos.le, Real.norm_eq_abs, abs_mul, abs_of_pos ht_pos]
          rcases hε with rfl | rfl <;> norm_num
    unfold contourIntegrand
    rw [norm_mul, Complex.norm_exp, hre]
    refine mul_le_mul_of_nonneg_left ((norm_cpow_le_of_ne_zero hz_ne hα).trans ?_) (Real.exp_pos _).le
    refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (Real.exp_pos _).le
    · exact Real.rpow_le_rpow_of_nonpos ht_pos hnorm_lo (by norm_num)
    · exact Real.rpow_le_rpow (norm_nonneg z) hnorm_hi (by norm_num)
  -- Step 3: For every δ > 0, let R → ∞ to eliminate the right edge.
  have hdelta_eq : ∀ δ : ℝ, 0 < δ →
      (∫ x in Ioi δ, contourIntegrand ε α t (x : ℂ)) =
        (∫ x in Ioi δ, contourIntegrand ε α t ((x : ℂ) + (ε * t : ℝ) * I)) +
        I * (∫ y in (0 : ℝ)..(ε * t), contourIntegrand ε α t ((δ : ℂ) + (y : ℂ) * I)) := by
    intro δ hδ
    have htop_lim : Tendsto (fun R : ℝ ↦ ∫ x in δ..R, contourIntegrand ε α t (x : ℂ))
        atTop (𝓝 (∫ x in Ioi δ, contourIntegrand ε α t (x : ℂ))) := by
      refine intervalIntegral_tendsto_integral_Ioi δ ?_ tendsto_id
      have hint0 := integrableOn_kernel hb hα_re t
      exact (hint0.mono_set (Ioi_subset_Ioi hδ.le)).congr_fun (fun x _ ↦ by
        unfold kernel contourIntegrand; rfl) measurableSet_Ioi
    have hbot_lim : Tendsto (fun R : ℝ ↦ ∫ x in δ..R, contourIntegrand ε α t ((x : ℂ) + (ε * t : ℝ) * I))
        atTop (𝓝 (∫ x in Ioi δ, contourIntegrand ε α t ((x : ℂ) + (ε * t : ℝ) * I))) :=
      intervalIntegral_tendsto_integral_Ioi δ (hbot_int.mono_set (Ioi_subset_Ioi hδ.le)) tendsto_id
    have hright_lim : Tendsto (fun R : ℝ ↦ ∫ y in (0 : ℝ)..(ε * t),
        contourIntegrand ε α t ((R : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdecay : Tendsto (fun R : ℝ ↦ t * (Real.exp (2 * t ^ 2 + (t + 1) ^ 2 / 2) *
          Real.exp (Real.pi / 4) * ((1 + t + 1) * (R * Real.exp (-R)) + (1 + t + 1) * Real.exp (-R))))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun R : ℝ ↦ R * Real.exp (-R)) atTop (𝓝 0) := by
          simpa [Real.rpow_one, one_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one
        have h2 : Tendsto (fun R : ℝ ↦ Real.exp (-R)) atTop (𝓝 0) := by
          simpa [Real.rpow_zero, one_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 1 zero_lt_one
        have hsum := (h1.const_mul (1 + t + 1)).add (h2.const_mul (1 + t + 1))
        simpa using (hsum.const_mul (Real.exp (2 * t ^ 2 + (t + 1) ^ 2 / 2) *
          Real.exp (Real.pi / 4))).const_mul t
      refine squeeze_zero_norm' ?_ hdecay
      filter_upwards [Ioi_mem_atTop (max 1 δ)] with R hR
      have hR1 : 1 < R := lt_of_le_of_lt (le_max_left 1 δ) hR
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hbound_y : ∀ y ∈ uIoc (0 : ℝ) (ε * t),
          ‖contourIntegrand ε α t ((R : ℂ) + (y : ℂ) * I)‖ ≤
            Real.exp (2 * t ^ 2 + (t + 1) ^ 2 / 2) * Real.exp (Real.pi / 4) *
              ((1 + t + 1) * (R * Real.exp (-R)) + (1 + t + 1) * Real.exp (-R)) := by
        intro y hy
        have hy_abs : |y| ≤ t := by
          rw [Set.uIoc_eq_union] at hy
          rcases hε with rfl | rfl
          · rw [one_mul] at hy; rcases hy with ⟨h0, h1⟩ | ⟨h0, h1⟩
            · rw [abs_of_nonneg h0.le]; exact h1
            · linarith
          · rw [neg_one_mul] at hy; rcases hy with ⟨h0, h1⟩ | ⟨h0, h1⟩
            · linarith
            · rw [abs_of_nonpos h1]; linarith
        set z : ℂ := (R : ℂ) + (y : ℂ) * I
        have hz_ne : z ≠ 0 := by intro h; have := congr_arg Complex.re h; simp [z] at this; linarith
        have hre : (-z ^ 2 / 2 + (1 + (ε : ℂ) * I) * (t : ℂ) * z).re =
            -R ^ 2 / 2 + y ^ 2 / 2 + t * R - ε * t * y := by
          dsimp only [z]
          simp only [sq, Complex.add_re, Complex.add_im, Complex.neg_re,
            Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
            Complex.I_re, Complex.I_im]
          ring
        have hre_le : -R ^ 2 / 2 + y ^ 2 / 2 + t * R - ε * t * y ≤
            2 * t ^ 2 + (t + 1) ^ 2 / 2 - R := by
          have hy2 : y ^ 2 ≤ t ^ 2 := by nlinarith only [abs_le.mp hy_abs]
          have hεy : -ε * t * y ≤ t ^ 2 := by
            rcases hε with rfl | rfl <;> nlinarith only [abs_le.mp hy_abs, ht]
          have hsq : 0 ≤ (R - (t + 1)) ^ 2 / 2 := by positivity
          nlinarith only [hy2, hεy, hsq]
        have hexp : Real.exp (-R ^ 2 / 2 + y ^ 2 / 2 + t * R - ε * t * y) ≤
            Real.exp (2 * t ^ 2 + (t + 1) ^ 2 / 2) * Real.exp (-R) := by
          rw [← Real.exp_add, ← sub_eq_add_neg]
          exact Real.exp_le_exp.mpr hre_le
        have hnorm_lo : 1 ≤ ‖z‖ := by
          calc (1 : ℝ) ≤ R := hR1.le
            _ = |z.re| := by simp [z, abs_of_pos (by linarith : 0 < R)]
            _ ≤ ‖z‖ := Complex.abs_re_le_norm z
        have hnorm_hi : ‖z‖ ≤ R + t := by
          calc ‖z‖ ≤ ‖(R : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
            _ = R + |y| := by
              rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (by linarith), Real.norm_eq_abs]
            _ ≤ R + t := by linarith
        have hrp : ‖z‖ ^ (-(1 / 4 : ℝ)) + ‖z‖ ^ (1 / 4 : ℝ) ≤ (1 + t + 1) * R + (1 + t + 1) := by
          have h1 : ‖z‖ ^ (-(1 / 4 : ℝ)) ≤ 1 := by
            simpa using Real.rpow_le_rpow_of_exponent_le hnorm_lo (by norm_num : -(1 / 4 : ℝ) ≤ 0)
          have h2 : ‖z‖ ^ (1 / 4 : ℝ) ≤ R + t := by
            calc ‖z‖ ^ (1 / 4 : ℝ) ≤ ‖z‖ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hnorm_lo (by norm_num)
              _ = ‖z‖ := Real.rpow_one _
              _ ≤ R + t := hnorm_hi
          nlinarith only [h1, h2, hR1, ht]
        unfold contourIntegrand
        rw [norm_mul, Complex.norm_exp, hre]
        have hcp := (norm_cpow_le_of_ne_zero hz_ne hα).trans
          (mul_le_mul_of_nonneg_right hrp (Real.exp_pos _).le)
        have hmul := mul_le_mul hexp hcp (norm_nonneg _) (by positivity)
        have hrew : Real.exp (2 * t ^ 2 + (t + 1) ^ 2 / 2) * Real.exp (-R) *
            (((1 + t + 1) * R + (1 + t + 1)) * Real.exp (Real.pi / 4)) =
            Real.exp (2 * t ^ 2 + (t + 1) ^ 2 / 2) * Real.exp (Real.pi / 4) *
              ((1 + t + 1) * (R * Real.exp (-R)) + (1 + t + 1) * Real.exp (-R)) := by ring
        linarith
      have hlen : |ε * t - 0| = t := by
        rw [sub_zero, abs_mul, abs_of_pos ht_pos]; rcases hε with rfl | rfl <;> norm_num
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound_y
      rw [hlen] at hle
      linarith [hle]
    have hrhs_lim := (hbot_lim.sub (hright_lim.const_mul I)).add
      (tendsto_const_nhds (x := I * ∫ y in (0 : ℝ)..(ε * t), contourIntegrand ε α t ((δ : ℂ) + (y : ℂ) * I)))
    simp only [mul_zero, sub_zero] at hrhs_lim
    refine tendsto_nhds_unique htop_lim (hrhs_lim.congr' ?_)
    filter_upwards [Ioi_mem_atTop δ] with R hR
    exact (hrect δ R hδ hR).symm
  -- Step 4: Let δ ↓ 0 along δ_n = 1 / (n + 1).
  have hmono_Ioi : Monotone (fun n : ℕ ↦ Ioi ((n + 1 : ℝ)⁻¹)) := by
    intro m n hmn
    refine Ioi_subset_Ioi ?_
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hunion_Ioi : (⋃ n : ℕ, Ioi ((n + 1 : ℝ)⁻¹)) = Ioi (0 : ℝ) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ioi]
    constructor
    · rintro ⟨n, hn⟩; exact lt_trans (by positivity) hn
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact ⟨n, by simpa [one_div] using hn⟩
  have htop_zero : Tendsto (fun n : ℕ ↦ ∫ x in Ioi ((n + 1 : ℝ)⁻¹), contourIntegrand ε α t (x : ℂ))
      atTop (𝓝 (FInt (1 + (ε : ℂ) * I) α t)) := by
    have hint0 : IntegrableOn (fun x : ℝ ↦ contourIntegrand ε α t (x : ℂ)) (Ioi 0) :=
      (integrableOn_kernel hb hα_re t).congr_fun (fun x _ ↦ rfl) measurableSet_Ioi
    have h := tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Ioi) hmono_Ioi
      (by rw [hunion_Ioi]; exact hint0)
    rw [hunion_Ioi] at h
    exact h
  have hbot_zero : Tendsto (fun n : ℕ ↦ ∫ x in Ioi ((n + 1 : ℝ)⁻¹),
      contourIntegrand ε α t ((x : ℂ) + (ε * t : ℝ) * I))
      atTop (𝓝 (∫ x in Ioi (0 : ℝ), contourIntegrand ε α t ((x : ℂ) + (ε * t : ℝ) * I))) := by
    have h := tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Ioi) hmono_Ioi
      (by rw [hunion_Ioi]; exact hbot_int)
    simpa only [hunion_Ioi] using h
  have hleft_zero : Tendsto (fun n : ℕ ↦ ∫ y in (0 : ℝ)..(ε * t),
      contourIntegrand ε α t ((((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (leftInt ε α t)) := by
    let B : ℝ → ℝ := fun y ↦ Real.exp (t ^ 2 + t) * Real.exp (Real.pi / 4) *
      (|y| ^ (-(1 / 4 : ℝ)) + (1 + t) ^ (1 / 4 : ℝ))
    have hB_int : IntervalIntegrable B volume 0 (ε * t) := by
      have hr : IntervalIntegrable (fun y : ℝ ↦ |y| ^ (-(1 / 4 : ℝ))) volume 0 (ε * t) := by
        rcases hε with rfl | rfl
        · rw [one_mul]
          refine (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -(1 / 4 : ℝ))).congr ?_
          intro y hy
          rw [Set.uIoc_of_le ht_pos.le] at hy
          dsimp only
          rw [abs_of_pos hy.1]
        · rw [neg_one_mul]
          have h1 : IntervalIntegrable (fun y : ℝ ↦ (-y) ^ (-(1 / 4 : ℝ))) volume 0 (-t) := by
            have h0 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
              (by norm_num : -1 < -(1 / 4 : ℝ))
            have hneg := (IntervalIntegrable.iff_comp_neg (a := 0) (b := t)
              (f := fun y : ℝ ↦ y ^ (-(1 / 4 : ℝ)))).mp h0
            simpa only [neg_zero] using hneg
          refine h1.congr ?_
          intro y hy
          rw [Set.uIoc_of_ge (by linarith : -t ≤ 0)] at hy
          dsimp only
          rw [abs_of_nonpos hy.2]
      exact (hr.add intervalIntegrable_const).const_mul _
    have hae_ne : ∀ᵐ y ∂volume, y ≠ (0 : ℝ) := by
      rw [ae_iff]; simp
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB_int ?_
    · refine Eventually.of_forall fun n ↦ ?_
      have hcont : Continuous (fun y : ℝ ↦
          contourIntegrand ε α t ((((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) + (y : ℂ) * I)) := by
        unfold contourIntegrand
        refine Continuous.mul ?_ ?_
        · exact Complex.continuous_exp.comp ((((Complex.continuous_ofReal.mul continuous_const).const_add _).pow 2).neg.div_const 2 |>.add
            (((Complex.continuous_ofReal.mul continuous_const).const_add _).const_mul _))
        · refine continuous_iff_continuousAt.mpr fun y ↦ ?_
          have hre : 0 < ((((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) + (y : ℂ) * I).re := by
            simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
              Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
            positivity
          have hc1 : ContinuousAt (fun w : ℂ ↦ w ^ α) ((((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) + (y : ℂ) * I) :=
            ((differentiableAt_id : DifferentiableAt ℂ id _).cpow_const (Or.inl hre)).continuousAt
          have hc2 : ContinuousAt (fun x : ℝ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) + (x : ℂ) * I) y :=
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
          exact ContinuousAt.comp (g := fun w : ℂ ↦ w ^ α)
            (f := fun x : ℝ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) + (x : ℂ) * I) hc1 hc2
      exact hcont.aestronglyMeasurable
    · refine Eventually.of_forall fun n ↦ ?_
      filter_upwards [hae_ne] with y hy_ne hy
      have hδ_pos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
      have hδ_le1 : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hy_abs : |y| ≤ t := by
        rw [Set.uIoc_eq_union] at hy
        rcases hε with rfl | rfl
        · rw [one_mul] at hy; rcases hy with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · rw [abs_of_nonneg h0.le]; exact h1
          · linarith
        · rw [neg_one_mul] at hy; rcases hy with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · linarith
          · rw [abs_of_nonpos h1]; linarith
      set δ : ℝ := (n + 1 : ℝ)⁻¹
      set z : ℂ := (δ : ℂ) + (y : ℂ) * I
      have hz_ne : z ≠ 0 := by intro h; have := congr_arg Complex.re h; simp [z] at this; linarith
      have hre : (-z ^ 2 / 2 + (1 + (ε : ℂ) * I) * (t : ℂ) * z).re =
          -δ ^ 2 / 2 + y ^ 2 / 2 + t * δ - ε * t * y := by
        dsimp only [z]
        simp only [sq, Complex.add_re, Complex.add_im, Complex.neg_re,
          Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
          Complex.I_re, Complex.I_im]
        ring
      have hre_le : -δ ^ 2 / 2 + y ^ 2 / 2 + t * δ - ε * t * y ≤ t ^ 2 + t := by
        have hy2 : y ^ 2 ≤ t ^ 2 := by nlinarith only [abs_le.mp hy_abs]
        have hεy : 0 ≤ ε * t * y := by
          rcases hε with rfl | rfl
          · rw [one_mul, Set.uIoc_of_le ht_pos.le] at hy; nlinarith only [hy.1, ht_pos]
          · rw [neg_one_mul, Set.uIoc_of_ge (by linarith : -t ≤ 0)] at hy; nlinarith only [hy.2, ht_pos]
        nlinarith only [sq_nonneg δ, hy2, hεy, hδ_le1, ht_pos]
      have hnorm_lo : |y| ≤ ‖z‖ := by
        calc |y| = |z.im| := by simp [z]
          _ ≤ ‖z‖ := Complex.abs_im_le_norm z
      have hnorm_hi : ‖z‖ ≤ 1 + t := by
        calc ‖z‖ ≤ ‖(δ : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
          _ = δ + |y| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hδ_pos.le, Real.norm_eq_abs]
          _ ≤ 1 + t := by linarith
      unfold contourIntegrand
      rw [norm_mul, Complex.norm_exp, hre]
      dsimp only [B]
      have hexp : Real.exp (-δ ^ 2 / 2 + y ^ 2 / 2 + t * δ - ε * t * y) ≤ Real.exp (t ^ 2 + t) :=
        Real.exp_le_exp.mpr hre_le
      have hcp := (norm_cpow_le_of_ne_zero hz_ne hα).trans
        (mul_le_mul_of_nonneg_right
          (add_le_add (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hy_ne) hnorm_lo (by norm_num))
            (Real.rpow_le_rpow (norm_nonneg z) hnorm_hi (by norm_num)))
          (Real.exp_pos _).le)
      have hmul := mul_le_mul hexp hcp (norm_nonneg _) (Real.exp_pos _).le
      linarith
    · filter_upwards [hae_ne] with y hy_ne _
      have hδ0 : Tendsto (fun n : ℕ ↦ ((((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) + (y : ℂ) * I)) atTop
          (𝓝 ((y : ℂ) * I)) := by
        have h0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div _
        have h1 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
          have h := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h0
          rw [Complex.ofReal_zero] at h
          exact h
        simpa using h1.add tendsto_const_nhds
      have hcont : ContinuousAt (contourIntegrand ε α t) ((y : ℂ) * I) := by
        unfold contourIntegrand
        have hslit : ((y : ℂ) * I) ∈ Complex.slitPlane := Or.inr (by simp [hy_ne])
        refine (((continuousAt_id.pow 2).neg.div_const 2 |>.add
          (continuousAt_id.const_mul _)).cexp).mul ?_
        exact ((differentiableAt_id : DifferentiableAt ℂ id _).cpow_const hslit).continuousAt
      exact hcont.tendsto.comp hδ0
  have hmain_shift : FInt (1 + (ε : ℂ) * I) α t =
      (∫ x in Ioi (0 : ℝ), contourIntegrand ε α t ((x : ℂ) + (ε * t : ℝ) * I)) +
      I * leftInt ε α t := by
    have hrhs := hbot_zero.add (hleft_zero.const_mul I)
    refine tendsto_nhds_unique htop_zero (hrhs.congr fun n ↦ (hdelta_eq _ (by positivity)).symm)
  rw [hmain_shift]
  congr 1
  -- Step 5: Change variable x = t + r in the bottom integral.
  have hshift_var : ∫ x in Ioi (0 : ℝ), contourIntegrand ε α t ((x : ℂ) + (ε * t : ℝ) * I) =
      ∫ r in Ioi (-t), contourIntegrand ε α t (((t + r : ℝ) : ℂ) + (ε * t : ℝ) * I) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_add_left_eq_self (fun x : ℝ ↦ (Ioi (0 : ℝ)).indicator
        (fun y ↦ contourIntegrand ε α t ((y : ℂ) + (ε * t : ℝ) * I)) x) t]
    congr 1; ext r
    by_cases hr : -t < r
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < t + r)),
        Set.indicator_of_mem (Set.mem_Ioi.mpr hr)]
    · rw [Set.indicator_of_notMem (by simp only [Set.mem_Ioi]; linarith : t + r ∉ Ioi (0 : ℝ)),
        Set.indicator_of_notMem (by simp only [Set.mem_Ioi]; exact hr)]
  rw [hshift_var, botInt, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  unfold contourIntegrand
  have hexp_eq : -(((t + r : ℝ) : ℂ) + (ε * t : ℝ) * I) ^ 2 / 2 +
      (1 + (ε : ℂ) * I) * (t : ℂ) * (((t + r : ℝ) : ℂ) + (ε * t : ℝ) * I) =
      (ε : ℂ) * I * (t : ℂ) ^ 2 + (-(r : ℂ) ^ 2 / 2) := by
    push_cast
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    have hεc : ((ε : ℂ) ^ 2) = 1 := by exact_mod_cast hε2
    linear_combination ((ε : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2) * hI2 - ((t : ℂ) ^ 2 / 2) * hεc
  rw [hexp_eq, Complex.exp_add, cpow_shift_factor hε ht_pos hr α]
  ring

lemma norm_leftInt_le {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {α : ℂ} (hα : ‖α‖ ≤ 1 / 4)
    {t : ℝ} (ht : 1 ≤ t) :
    ‖leftInt ε α t‖ ≤
      (Real.Gamma (3 / 4) + Real.Gamma (5 / 4)) * Real.exp (Real.pi / 4) * 4 *
        t ^ (-(3 / 4 : ℝ)) := by
  have ht_pos : 0 < t := by linarith
  have ht2_pos : 0 < t / 2 := by linarith
  unfold leftInt
  have hrew : ‖∫ y in (0 : ℝ)..(ε * t), contourIntegrand ε α t ((y : ℂ) * I)‖ ≤
      ∫ v in (0 : ℝ)..t, ‖contourIntegrand ε α t (((ε * v : ℝ) : ℂ) * I)‖ := by
    rcases hε with rfl | rfl
    · simp only [one_mul]
      exact intervalIntegral.norm_integral_le_integral_norm ht_pos.le
    · simp only [neg_one_mul]
      rw [intervalIntegral.integral_symm, norm_neg]
      have hcomp := intervalIntegral.integral_comp_neg
        (f := fun y : ℝ ↦ contourIntegrand (-1) α t (((-y : ℝ) : ℂ) * I)) (a := -t) (b := 0)
      simp only [neg_zero, neg_neg] at hcomp
      rw [hcomp]
      exact intervalIntegral.norm_integral_le_integral_norm ht_pos.le
  have hbd : ∀ v ∈ Ioc (0 : ℝ) t, ‖contourIntegrand ε α t (((ε * v : ℝ) : ℂ) * I)‖ ≤
      Real.exp (Real.pi / 4) * (Real.exp (-(t / 2) * v) * v ^ (-(1 / 4 : ℝ)) +
        Real.exp (-(t / 2) * v) * v ^ (1 / 4 : ℝ)) := by
    intro v hv
    have hv_pos : 0 < v := hv.1
    have hv_le : v ≤ t := hv.2
    set z : ℂ := ((ε * v : ℝ) : ℂ) * I
    have hz_ne : z ≠ 0 := by
      dsimp only [z]
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) Complex.I_ne_zero
      rcases hε with rfl | rfl <;> linarith
    have hz_norm : ‖z‖ = v := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos hv_pos]
      rcases hε with rfl | rfl <;> norm_num
    have hre : (-z ^ 2 / 2 + (1 + (ε : ℂ) * I) * (t : ℂ) * z).re = v ^ 2 / 2 - t * v := by
      dsimp only [z]
      simp only [sq, Complex.add_re, Complex.add_im, Complex.neg_re,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, one_mul,
        sub_zero, add_zero, zero_add, zero_sub]
      rcases hε with rfl | rfl <;> ring
    have hre_le : v ^ 2 / 2 - t * v ≤ -(t / 2) * v := by nlinarith only [hv_pos, hv_le]
    unfold contourIntegrand
    rw [norm_mul, Complex.norm_exp, hre]
    have hcp := norm_cpow_le_of_ne_zero hz_ne hα
    rw [hz_norm] at hcp
    have hmul := mul_le_mul (Real.exp_le_exp.mpr hre_le) hcp (norm_nonneg _) (Real.exp_pos _).le
    linarith
  have hi1 := integrableOn_exp_neg_mul_rpow_scaled ht2_pos (p := -(1 / 4 : ℝ)) (by norm_num)
  have hi2 := integrableOn_exp_neg_mul_rpow_scaled ht2_pos (p := (1 / 4 : ℝ)) (by norm_num)
  have hsum_int : IntegrableOn (fun v : ℝ ↦ Real.exp (Real.pi / 4) *
      (Real.exp (-(t / 2) * v) * v ^ (-(1 / 4 : ℝ)) +
       Real.exp (-(t / 2) * v) * v ^ (1 / 4 : ℝ))) (Ioi 0) :=
    (hi1.add hi2).const_mul _
  have hmono : ∫ v in (0 : ℝ)..t, ‖contourIntegrand ε α t (((ε * v : ℝ) : ℂ) * I)‖ ≤
      ∫ v in Ioi (0 : ℝ), Real.exp (Real.pi / 4) *
        (Real.exp (-(t / 2) * v) * v ^ (-(1 / 4 : ℝ)) +
         Real.exp (-(t / 2) * v) * v ^ (1 / 4 : ℝ)) := by
    rw [intervalIntegral.integral_of_le ht_pos.le]
    have hint_lhs : IntegrableOn (fun v : ℝ ↦ ‖contourIntegrand ε α t (((ε * v : ℝ) : ℂ) * I)‖)
        (Ioc 0 t) := by
      refine (hsum_int.mono_set Ioc_subset_Ioi_self).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        refine ContinuousOn.norm ?_
        intro v hv
        have hslit : ((ε * v : ℝ) : ℂ) * I ∈ Complex.slitPlane := Or.inr (by
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
            Complex.I_im, mul_one, mul_zero, add_zero, ne_eq, mul_eq_zero, not_or]
          exact ⟨by rcases hε with rfl | rfl <;> norm_num, hv.1.ne'⟩)
        have h1 : ContinuousAt (contourIntegrand ε α t) (((ε * v : ℝ) : ℂ) * I) := by
          unfold contourIntegrand
          exact ((((continuousAt_id.pow 2).neg.div_const 2 |>.add
            (continuousAt_id.const_mul _)).cexp).mul
            ((differentiableAt_id : DifferentiableAt ℂ id _).cpow_const hslit).continuousAt)
        have h2 : ContinuousAt (fun x : ℝ ↦ ((ε * x : ℝ) : ℂ) * I) v :=
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const).continuousAt
        exact (ContinuousAt.comp (g := contourIntegrand ε α t)
          (f := fun x : ℝ ↦ ((ε * x : ℝ) : ℂ) * I) h1 h2).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hbd v hv
    calc
      ∫ v in Ioc (0 : ℝ) t, ‖contourIntegrand ε α t (((ε * v : ℝ) : ℂ) * I)‖
          ≤ ∫ v in Ioc (0 : ℝ) t, Real.exp (Real.pi / 4) *
              (Real.exp (-(t / 2) * v) * v ^ (-(1 / 4 : ℝ)) +
               Real.exp (-(t / 2) * v) * v ^ (1 / 4 : ℝ)) :=
        setIntegral_mono_on hint_lhs (hsum_int.mono_set Ioc_subset_Ioi_self)
          measurableSet_Ioc hbd
      _ ≤ ∫ v in Ioi (0 : ℝ), Real.exp (Real.pi / 4) *
            (Real.exp (-(t / 2) * v) * v ^ (-(1 / 4 : ℝ)) +
             Real.exp (-(t / 2) * v) * v ^ (1 / 4 : ℝ)) := by
        refine setIntegral_mono_set hsum_int ?_ Ioc_subset_Ioi_self.eventuallyLE
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        have h1 : 0 ≤ v ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (le_of_lt hv) _
        have h2 : 0 ≤ v ^ (1 / 4 : ℝ) := Real.rpow_nonneg (le_of_lt hv) _
        positivity
  have heval : ∫ v in Ioi (0 : ℝ), Real.exp (Real.pi / 4) *
      (Real.exp (-(t / 2) * v) * v ^ (-(1 / 4 : ℝ)) +
       Real.exp (-(t / 2) * v) * v ^ (1 / 4 : ℝ)) =
      Real.exp (Real.pi / 4) *
        ((t / 2) ^ (-(3 / 4 : ℝ)) * Real.Gamma (3 / 4) +
         (t / 2) ^ (-(5 / 4 : ℝ)) * Real.Gamma (5 / 4)) := by
    rw [integral_const_mul, integral_add hi1 hi2,
      integral_exp_neg_mul_rpow_one ht2_pos (by norm_num),
      integral_exp_neg_mul_rpow_one ht2_pos (by norm_num)]
    norm_num
  have ht2_1 : (t / 2) ^ (-(3 / 4 : ℝ)) ≤ 4 * t ^ (-(3 / 4 : ℝ)) := by
    rw [Real.div_rpow ht_pos.le (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 4 := by
      calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ht_pos.le _)
  have ht2_2 : (t / 2) ^ (-(5 / 4 : ℝ)) ≤ 4 * t ^ (-(3 / 4 : ℝ)) := by
    rw [Real.div_rpow ht_pos.le (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    have h2 : (2 : ℝ) ^ (5 / 4 : ℝ) ≤ 4 := by
      calc (2 : ℝ) ^ (5 / 4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    have htpow : t ^ (-(5 / 4 : ℝ)) ≤ t ^ (-(3 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
    exact mul_le_mul h2 htpow (Real.rpow_nonneg ht_pos.le _) (by norm_num)
  calc
    ‖leftInt ε α t‖ ≤ _ := hrew.trans hmono
    _ = _ := heval
    _ ≤ _ := by
      have hg3 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4)).le
      have hg5 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 4)).le
      have hexp := (Real.exp_pos (Real.pi / 4)).le
      have hinner : (t / 2) ^ (-(3 / 4 : ℝ)) * Real.Gamma (3 / 4) +
          (t / 2) ^ (-(5 / 4 : ℝ)) * Real.Gamma (5 / 4) ≤
          (Real.Gamma (3 / 4) + Real.Gamma (5 / 4)) * (4 * t ^ (-(3 / 4 : ℝ))) := by
        nlinarith only [ht2_1, ht2_2, hg3, hg5]
      have hmul := mul_le_mul_of_nonneg_left hinner hexp
      linarith

lemma botInt_integrand_bound {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {α : ℂ} (hα : ‖α‖ ≤ 1 / 4)
    {t r : ℝ} (ht : 1 ≤ t) (hr : -t < r) :
    ‖Complex.exp (-(r : ℂ) ^ 2 / 2) * (1 + (r : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))) ^ α‖ ≤
      4 * Real.exp (Real.pi / 4) * Real.exp (-r ^ 2 / 4) := by
  have ht_pos : 0 < t := by linarith
  set w₂ : ℂ := 1 + (r : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))
  have hw2_re : 1 / 2 < w₂.re := by
    dsimp only [w₂]
    rw [re_one_add_div_one_add_eps_I hε t r]
    have : -(1 / 2 : ℝ) < r / (2 * t) := by rw [lt_div_iff₀ (by linarith)]; linarith
    linarith
  have hw2_ne : w₂ ≠ 0 := by intro h; rw [h] at hw2_re; simp at hw2_re; norm_num at hw2_re
  have hw2_lo : 1 / 2 ≤ ‖w₂‖ := by
    calc (1 / 2 : ℝ) ≤ w₂.re := hw2_re.le
      _ ≤ |w₂.re| := le_abs_self _
      _ ≤ ‖w₂‖ := Complex.abs_re_le_norm w₂
  have hw2_hi : ‖w₂‖ ≤ 1 + |r| := by
    dsimp only [w₂]
    have hden_ge : 1 ≤ ‖(1 + (ε : ℂ) * I) * (t : ℂ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have h1 : 1 ≤ ‖(1 + (ε : ℂ) * I)‖ := by
        calc (1 : ℝ) = |(1 + (ε : ℂ) * I).re| := by simp
          _ ≤ ‖(1 + (ε : ℂ) * I)‖ := Complex.abs_re_le_norm _
      nlinarith only [h1, ht]
    calc ‖1 + (r : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))‖
        ≤ ‖(1 : ℂ)‖ + ‖(r : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))‖ := norm_add_le _ _
      _ = 1 + |r| / ‖(1 + (ε : ℂ) * I) * (t : ℂ)‖ := by
        rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 + |r| := by
        gcongr
        exact div_le_self (abs_nonneg r) hden_ge
  have hrp1 : ‖w₂‖ ^ (-(1 / 4 : ℝ)) ≤ 2 := by
    calc ‖w₂‖ ^ (-(1 / 4 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hw2_lo (by norm_num)
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hrp2 : ‖w₂‖ ^ (1 / 4 : ℝ) ≤ 1 + |r| := by
    have h1 : 1 ≤ 1 + |r| := by linarith [abs_nonneg r]
    calc ‖w₂‖ ^ (1 / 4 : ℝ) ≤ (1 + |r|) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg w₂) hw2_hi (by norm_num)
      _ ≤ (1 + |r|) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = 1 + |r| := Real.rpow_one _
  have hexp_re : (-(r : ℂ) ^ 2 / 2).re = -r ^ 2 / 2 := by simp [sq]
  rw [norm_mul, Complex.norm_exp, hexp_re]
  have hcp : ‖w₂ ^ α‖ ≤ (3 + |r|) * Real.exp (Real.pi / 4) := by
    have h1 := norm_cpow_le_of_ne_zero hw2_ne hα
    have h2 : ‖w₂‖ ^ (-(1 / 4 : ℝ)) + ‖w₂‖ ^ (1 / 4 : ℝ) ≤ 3 + |r| := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
  have hr_exp : Real.exp (-r ^ 2 / 2) * (3 + |r|) ≤ 4 * Real.exp (-r ^ 2 / 4) := by
    have h1 : |r| ≤ Real.exp (r ^ 2 / 4) := by
      have ha : |r| ≤ 1 + r ^ 2 / 4 := by
        have hsq : 0 ≤ (|r| - 2) ^ 2 := sq_nonneg _
        have habs2 : |r| ^ 2 = r ^ 2 := sq_abs r
        nlinarith only [hsq, habs2]
      linarith [Real.add_one_le_exp (r ^ 2 / 4)]
    have h2 : Real.exp (-r ^ 2 / 2) ≤ Real.exp (-r ^ 2 / 4) :=
      Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg r])
    have h3 : Real.exp (-r ^ 2 / 2) * |r| ≤ Real.exp (-r ^ 2 / 4) := by
      calc Real.exp (-r ^ 2 / 2) * |r|
          ≤ Real.exp (-r ^ 2 / 2) * Real.exp (r ^ 2 / 4) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = Real.exp (-r ^ 2 / 4) := by rw [← Real.exp_add]; congr 1; ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcp (Real.exp_pos (-r ^ 2 / 2)).le
  have hexp_pi := (Real.exp_pos (Real.pi / 4)).le
  nlinarith only [hmul, hr_exp, hexp_pi]

lemma norm_botInt_le {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {α : ℂ} (hα : ‖α‖ ≤ 1 / 4)
    {t : ℝ} (ht : 1 ≤ t) :
    ‖botInt ε α t‖ ≤ 4 * Real.exp (Real.pi / 4) * Real.sqrt (4 * Real.pi) := by
  have hint_g : Integrable (fun r : ℝ ↦ 4 * Real.exp (Real.pi / 4) * Real.exp (-r ^ 2 / 4)) := by
    have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (4 * Real.exp (Real.pi / 4))
    have heq : (fun r : ℝ ↦ 4 * Real.exp (Real.pi / 4) * Real.exp (-r ^ 2 / 4)) =
        fun r : ℝ ↦ 4 * Real.exp (Real.pi / 4) * Real.exp (-(1 / 4 : ℝ) * r ^ 2) := by
      ext r; congr 2; ring
    rw [heq]; exact h
  have hval_g : ∫ r : ℝ, 4 * Real.exp (Real.pi / 4) * Real.exp (-r ^ 2 / 4) =
      4 * Real.exp (Real.pi / 4) * Real.sqrt (4 * Real.pi) := by
    rw [integral_const_mul]
    have heq : (fun r : ℝ ↦ Real.exp (-r ^ 2 / 4)) = fun r : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * r ^ 2) := by
      ext r; congr 1; ring
    rw [heq, integral_gaussian (1 / 4)]
    congr 2; ring
  have hmeas : AEStronglyMeasurable
      (fun r : ℝ ↦ Complex.exp (-(r : ℂ) ^ 2 / 2) * (1 + (r : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))) ^ α)
      (volume.restrict (Ioi (-t))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro r hr
    have hw2_re : 0 < (1 + (r : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))).re := by
      rw [re_one_add_div_one_add_eps_I hε t r]
      have : -(1 / 2 : ℝ) < r / (2 * t) := by
        rw [lt_div_iff₀ (by linarith)]; linarith [Set.mem_Ioi.mp hr]
      linarith
    have h1 : ContinuousAt (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2 / 2)) r :=
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.pow 2).neg.div_const 2)).continuousAt
    have h2 : ContinuousAt (fun x : ℝ ↦ (1 + (x : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))) ^ α) r := by
      have ha : ContinuousAt (fun w : ℂ ↦ w ^ α) (1 + (r : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))) :=
        ((differentiableAt_id : DifferentiableAt ℂ id _).cpow_const (Or.inl hw2_re)).continuousAt
      have hb' : ContinuousAt (fun x : ℝ ↦ (1 : ℂ) + (x : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))) r :=
        (continuous_const.add (Complex.continuous_ofReal.div_const _)).continuousAt
      exact ContinuousAt.comp (g := fun w : ℂ ↦ w ^ α)
        (f := fun x : ℝ ↦ (1 : ℂ) + (x : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))) ha hb'
    exact (h1.mul h2).continuousWithinAt
  have hint_bot : IntegrableOn
      (fun r : ℝ ↦ Complex.exp (-(r : ℂ) ^ 2 / 2) * (1 + (r : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))) ^ α)
      (Ioi (-t)) := by
    refine hint_g.integrableOn.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact botInt_integrand_bound hε hα ht hr
  unfold botInt
  calc
    ‖∫ r in Ioi (-t), Complex.exp (-(r : ℂ) ^ 2 / 2) *
        (1 + (r : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))) ^ α‖
        ≤ ∫ r in Ioi (-t), ‖Complex.exp (-(r : ℂ) ^ 2 / 2) *
            (1 + (r : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))) ^ α‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ r in Ioi (-t), 4 * Real.exp (Real.pi / 4) * Real.exp (-r ^ 2 / 4) :=
        setIntegral_mono_on hint_bot.norm hint_g.integrableOn measurableSet_Ioi fun r hr ↦
          botInt_integrand_bound hε hα ht hr
    _ ≤ ∫ r : ℝ, 4 * Real.exp (Real.pi / 4) * Real.exp (-r ^ 2 / 4) :=
        setIntegral_le_integral hint_g (Eventually.of_forall fun r ↦ by positivity)
    _ = 4 * Real.exp (Real.pi / 4) * Real.sqrt (4 * Real.pi) := hval_g

lemma tendsto_botInt {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {α : ℂ} (hα : ‖α‖ ≤ 1 / 4) :
    Tendsto (botInt ε α) atTop (𝓝 (Real.sqrt (2 * Real.pi) : ℂ)) := by
  have hint_g : Integrable (fun r : ℝ ↦ 4 * Real.exp (Real.pi / 4) * Real.exp (-r ^ 2 / 4)) := by
    have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (4 * Real.exp (Real.pi / 4))
    have heq : (fun r : ℝ ↦ 4 * Real.exp (Real.pi / 4) * Real.exp (-r ^ 2 / 4)) =
        fun r : ℝ ↦ 4 * Real.exp (Real.pi / 4) * Real.exp (-(1 / 4 : ℝ) * r ^ 2) := by
      ext r; congr 2; ring
    rw [heq]; exact h
  have hbot_eq : ∀ t : ℝ, botInt ε α t =
      ∫ r : ℝ, (Ioi (-t)).indicator
        (fun r : ℝ ↦ Complex.exp (-(r : ℂ) ^ 2 / 2) *
          (1 + (r : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))) ^ α) r := fun t ↦ by
    unfold botInt
    rw [integral_indicator measurableSet_Ioi]
  have hlim_val : ∫ r : ℝ, Complex.exp (-(r : ℂ) ^ 2 / 2) = (Real.sqrt (2 * Real.pi) : ℂ) := by
    have hcast : (fun r : ℝ ↦ Complex.exp (-(r : ℂ) ^ 2 / 2)) =
        fun r : ℝ ↦ Complex.ofRealCLM (Real.exp (-(1 / 2 : ℝ) * r ^ 2)) := by
      ext r
      change Complex.exp (-(r : ℂ) ^ 2 / 2) = ((Real.exp (-(1 / 2 : ℝ) * r ^ 2) : ℝ) : ℂ)
      rw [Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [hcast, ContinuousLinearMap.integral_comp_comm _ (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)),
      integral_gaussian (1 / 2)]
    change ((Real.sqrt (Real.pi / (1 / 2)) : ℝ) : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ)
    congr 2; ring
  rw [← hlim_val]
  change Tendsto (fun t : ℝ ↦ botInt ε α t) atTop _
  simp_rw [hbot_eq]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun r : ℝ ↦ 4 * Real.exp (Real.pi / 4) * Real.exp (-r ^ 2 / 4)) ?_ ?_ hint_g ?_
  · filter_upwards [Ici_mem_atTop (1 : ℝ)] with t ht
    have hcont : ContinuousOn
        (fun r : ℝ ↦ Complex.exp (-(r : ℂ) ^ 2 / 2) * (1 + (r : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))) ^ α)
        (Ioi (-t)) := by
      intro r hr
      have hw2_re : 0 < (1 + (r : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))).re := by
        rw [re_one_add_div_one_add_eps_I hε t r]
        have : -(1 / 2 : ℝ) < r / (2 * t) := by
          rw [lt_div_iff₀ (by linarith [Set.mem_Ici.mp ht])]; linarith [Set.mem_Ioi.mp hr]
        linarith
      have h1 : ContinuousAt (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2 / 2)) r :=
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.pow 2).neg.div_const 2)).continuousAt
      have h2 : ContinuousAt (fun x : ℝ ↦ (1 + (x : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))) ^ α) r := by
        have ha : ContinuousAt (fun w : ℂ ↦ w ^ α) (1 + (r : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))) :=
          ((differentiableAt_id : DifferentiableAt ℂ id _).cpow_const (Or.inl hw2_re)).continuousAt
        have hb' : ContinuousAt (fun x : ℝ ↦ (1 : ℂ) + (x : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))) r :=
          (continuous_const.add (Complex.continuous_ofReal.div_const _)).continuousAt
        exact ContinuousAt.comp (g := fun w : ℂ ↦ w ^ α)
          (f := fun x : ℝ ↦ (1 : ℂ) + (x : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))) ha hb'
      exact (h1.mul h2).continuousWithinAt
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioi]
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [Ici_mem_atTop (1 : ℝ)] with t ht
    refine Eventually.of_forall fun r ↦ ?_
    by_cases hr : r ∈ Ioi (-t)
    · rw [Set.indicator_of_mem hr]
      exact botInt_integrand_bound hε hα ht hr
    · rw [Set.indicator_of_notMem hr, norm_zero]
      positivity
  · refine Eventually.of_forall fun r ↦ ?_
    have hdiv : Tendsto (fun t : ℝ ↦ (1 : ℂ) + (r : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))) atTop (𝓝 1) := by
      have ht0 : Tendsto (fun t : ℝ ↦ (r : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h1 : Tendsto (fun t : ℝ ↦ |r| / t) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        refine squeeze_zero_norm' ?_ h1
        filter_upwards [Ici_mem_atTop (1 : ℝ)] with t ht
        have ht1 : 1 ≤ t := ht
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_div, norm_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by linarith)]
        have hge : 1 ≤ ‖(1 + (ε : ℂ) * I)‖ := by
          calc (1 : ℝ) = |(1 + (ε : ℂ) * I).re| := by simp
            _ ≤ ‖(1 + (ε : ℂ) * I)‖ := Complex.abs_re_le_norm _
        exact div_le_div_of_nonneg_left (abs_nonneg r) (by linarith) (by nlinarith only [hge, ht1])
      simpa using tendsto_const_nhds.add ht0
    have hcp : Tendsto (fun t : ℝ ↦ (1 + (r : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))) ^ α) atTop (𝓝 1) := by
      have hcont : ContinuousAt (fun z : ℂ ↦ z ^ α) 1 :=
        ((differentiableAt_id : DifferentiableAt ℂ id _).cpow_const (Or.inl zero_lt_one)).continuousAt
      have h := hcont.tendsto.comp hdiv
      rw [Complex.one_cpow] at h
      exact h
    have hmul : Tendsto (fun t : ℝ ↦ Complex.exp (-(r : ℂ) ^ 2 / 2) *
        (1 + (r : ℂ) / ((1 + (ε : ℂ) * I) * (t : ℂ))) ^ α) atTop (𝓝 (Complex.exp (-(r : ℂ) ^ 2 / 2))) := by
      simpa using tendsto_const_nhds.mul hcp
    refine hmul.congr' ?_
    filter_upwards [Ioi_mem_atTop (-r)] with t ht
    rw [Set.indicator_of_mem (by simp only [Set.mem_Ioi]; linarith [Set.mem_Ioi.mp ht] : r ∈ Ioi (-t))]

lemma cpow_prefactor_product (lam : ℂ) {t : ℝ} (ht : 0 < t) :
    ((1 - I) * (t : ℂ)) ^ (I * lam / 8) * ((1 + I) * (t : ℂ)) ^ (-I * lam / 8) =
      Complex.exp (Real.pi * lam / 16) := by
  have h1m_ne : (1 - I : ℂ) ≠ 0 := by intro h; have := congr_arg Complex.re h; simp at this
  have h1p_ne : (1 + I : ℂ) ≠ 0 := by intro h; have := congr_arg Complex.re h; simp at this
  have hm_ne : (1 - I : ℂ) * (t : ℂ) ≠ 0 := mul_ne_zero h1m_ne (Complex.ofReal_ne_zero.mpr ht.ne')
  have hp_ne : (1 + I : ℂ) * (t : ℂ) ≠ 0 := mul_ne_zero h1p_ne (Complex.ofReal_ne_zero.mpr ht.ne')
  rw [Complex.cpow_def_of_ne_zero hm_ne, Complex.cpow_def_of_ne_zero hp_ne, ← Complex.exp_add]
  congr 1
  rw [Complex.log_mul_ofReal t ht _ h1m_ne, Complex.log_mul_ofReal t ht _ h1p_ne]
  have hnorm_eq : ‖(1 - I : ℂ)‖ = ‖(1 + I : ℂ)‖ := by
    have : (1 - I : ℂ) = starRingEnd ℂ (1 + I) := by simp [sub_eq_add_neg]
    rw [this, Complex.norm_conj]
  have harg_p : (1 + I : ℂ).arg = Real.pi / 4 := by
    have := arg_one_add_eps_I (ε := 1) (Or.inl rfl)
    simpa using this
  have harg_m : (1 - I : ℂ).arg = -(Real.pi / 4) := by
    have := arg_one_add_eps_I (ε := -1) (Or.inr rfl)
    simpa [sub_eq_add_neg] using this
  have hlog_sub : Complex.log (1 - I) - Complex.log (1 + I) = -(Real.pi / 2) * I := by
    rw [Complex.log, Complex.log, hnorm_eq, harg_m, harg_p]
    push_cast; ring
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  linear_combination (I * lam / 8) * hlog_sub - (Real.pi * lam / 16) * hI2

lemma uniform_asymptotic_pos_infty :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ lam : ℂ, ‖lam‖ = 1 → ∀ t : ℝ, 1 ≤ t → ‖GFun lam t‖ ≤ M) ∧
    (∀ lam : ℂ, ‖lam‖ = 1 →
      Tendsto (GFun lam) atTop (𝓝 (2 * Complex.exp (Real.pi * lam / 4) - 1))) := by
  have hC_bound : ∃ MC : ℝ, 0 ≤ MC ∧ ∀ lam : ℂ, ‖lam‖ = 1 → ‖Cfac lam‖ ≤ MC := by
    refine ⟨(Real.exp (Real.pi / 4) + 1) / (Real.pi * Real.exp (-(Real.pi / 16))), by positivity,
      fun lam hlam ↦ ?_⟩
    unfold Cfac
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_exp]
    have hre1 : ((Real.pi : ℂ) * lam / 4).re ≤ Real.pi / 4 := by
      calc ((Real.pi : ℂ) * lam / 4).re ≤ ‖(Real.pi : ℂ) * lam / 4‖ := Complex.re_le_norm _
        _ = Real.pi / 4 := by
          rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, hlam,
            mul_one, Complex.norm_ofNat]
    have hre2 : -(Real.pi / 16) ≤ ((Real.pi : ℂ) * lam / 16).re := by
      have : |((Real.pi : ℂ) * lam / 16).re| ≤ Real.pi / 16 := by
        calc |((Real.pi : ℂ) * lam / 16).re| ≤ ‖(Real.pi : ℂ) * lam / 16‖ := Complex.abs_re_le_norm _
          _ = Real.pi / 16 := by
            rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, hlam,
              mul_one, Complex.norm_ofNat]
      linarith [(abs_le.mp this).1]
    have hnum : ‖Complex.exp ((Real.pi : ℂ) * lam / 4) - 1‖ ≤ Real.exp (Real.pi / 4) + 1 := by
      calc ‖Complex.exp ((Real.pi : ℂ) * lam / 4) - 1‖
          ≤ ‖Complex.exp ((Real.pi : ℂ) * lam / 4)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = Real.exp ((Real.pi : ℂ) * lam / 4).re + 1 := by rw [Complex.norm_exp, norm_one]
        _ ≤ Real.exp (Real.pi / 4) + 1 := by linarith [Real.exp_le_exp.mpr hre1]
    have hden : Real.pi * Real.exp (-(Real.pi / 16)) ≤
        Real.pi * Real.exp ((Real.pi : ℂ) * lam / 16).re :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre2) Real.pi_pos.le
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  obtain ⟨MC, hMC_nn, hMC⟩ := hC_bound
  let MB : ℝ := 4 * Real.exp (Real.pi / 4) * Real.sqrt (4 * Real.pi)
  let ML : ℝ := (Real.Gamma (3 / 4) + Real.Gamma (5 / 4)) * Real.exp (Real.pi / 4) * 4
  let Mpre : ℝ := 4 * Real.exp (Real.pi / 4)
  have hMB_nn : 0 ≤ MB := by positivity
  have hML_nn : 0 ≤ ML := by
    have := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4)).le
    have := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 4)).le
    dsimp only [ML]; positivity
  have hMpre_nn : 0 ≤ Mpre := by positivity
  have hpref_norm : ∀ (ε : ℝ), (ε = 1 ∨ ε = -1) → ∀ (α : ℂ), ‖α‖ ≤ 1 / 4 → ∀ (t : ℝ), 1 ≤ t →
      ‖Complex.exp ((ε : ℂ) * I * (t : ℂ) ^ 2) * ((1 + (ε : ℂ) * I) * (t : ℂ)) ^ α‖ ≤
        Mpre * t ^ (1 / 4 : ℝ) := by
    intro ε hε α hα t ht
    have ht_pos : 0 < t := by linarith
    have hexp_n : ‖Complex.exp ((ε : ℂ) * I * (t : ℂ) ^ 2)‖ = 1 := by
      rw [Complex.norm_exp]
      have : ((ε : ℂ) * I * (t : ℂ) ^ 2).re = 0 := by simp [sq]
      rw [this, Real.exp_zero]
    rw [norm_mul, hexp_n, one_mul]
    set z : ℂ := (1 + (ε : ℂ) * I) * (t : ℂ)
    have hz_ne : z ≠ 0 := by
      refine mul_ne_zero ?_ (Complex.ofReal_ne_zero.mpr ht_pos.ne')
      intro h; have := congr_arg Complex.re h; simp at this
    have hz_lo : 1 ≤ ‖z‖ := by
      dsimp only [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have h1 : 1 ≤ ‖(1 + (ε : ℂ) * I)‖ := by
        calc (1 : ℝ) = |(1 + (ε : ℂ) * I).re| := by simp
          _ ≤ ‖(1 + (ε : ℂ) * I)‖ := Complex.abs_re_le_norm _
      nlinarith only [h1, ht]
    have hz_hi : ‖z‖ ≤ 2 * t := by
      dsimp only [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have h2 : ‖(1 + (ε : ℂ) * I)‖ ≤ 2 := by
        calc ‖(1 + (ε : ℂ) * I)‖ ≤ ‖(1 : ℂ)‖ + ‖(ε : ℂ) * I‖ := norm_add_le _ _
          _ = 2 := by
            rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
            rcases hε with rfl | rfl <;> norm_num
      nlinarith only [h2, ht_pos]
    have h1 : ‖z‖ ^ (-(1 / 4 : ℝ)) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hz_lo (by norm_num : -(1 / 4 : ℝ) ≤ 0)
    have h2 : ‖z‖ ^ (1 / 4 : ℝ) ≤ 2 * t ^ (1 / 4 : ℝ) := by
      calc ‖z‖ ^ (1 / 4 : ℝ) ≤ (2 * t) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (norm_nonneg z) hz_hi (by norm_num)
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) ht_pos.le
        _ ≤ 2 * t ^ (1 / 4 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht_pos.le _)
            calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    have h1t : 1 ≤ t ^ (1 / 4 : ℝ) := Real.one_le_rpow ht (by norm_num)
    have hsum : ‖z‖ ^ (-(1 / 4 : ℝ)) + ‖z‖ ^ (1 / 4 : ℝ) ≤ 4 * t ^ (1 / 4 : ℝ) := by linarith
    calc ‖z ^ α‖ ≤ (‖z‖ ^ (-(1 / 4 : ℝ)) + ‖z‖ ^ (1 / 4 : ℝ)) * Real.exp (Real.pi / 4) :=
          norm_cpow_le_of_ne_zero hz_ne hα
      _ ≤ (4 * t ^ (1 / 4 : ℝ)) * Real.exp (Real.pi / 4) :=
          mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le
      _ = Mpre * t ^ (1 / 4 : ℝ) := by dsimp only [Mpre]; ring
  have hprod_decomp : ∀ lam : ℂ, ‖lam‖ = 1 → ∀ t : ℝ, 1 ≤ t →
      uFun lam t * utFun lam t =
        Complex.exp (Real.pi * lam / 16) * botInt (-1) (I * lam / 8) t * botInt 1 (-I * lam / 8) t +
        (Complex.exp ((-1 : ℂ) * I * (t : ℂ) ^ 2) * ((1 + (-1 : ℂ) * I) * (t : ℂ)) ^ (I * lam / 8) *
          botInt (-1) (I * lam / 8) t) * (I * leftInt 1 (-I * lam / 8) t) +
        (I * leftInt (-1) (I * lam / 8) t) *
          (Complex.exp ((1 : ℂ) * I * (t : ℂ) ^ 2) * ((1 + (1 : ℂ) * I) * (t : ℂ)) ^ (-I * lam / 8) *
            botInt 1 (-I * lam / 8) t) +
        (I * leftInt (-1) (I * lam / 8) t) * (I * leftInt 1 (-I * lam / 8) t) := by
    intro lam hlam t ht
    have hα1 : ‖I * lam / 8‖ ≤ 1 / 4 := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, hlam, Complex.norm_ofNat]; norm_num
    have hα2 : ‖-I * lam / 8‖ ≤ 1 / 4 := by
      rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, hlam, Complex.norm_ofNat]; norm_num
    have hu := contour_shift_eq (ε := -1) (Or.inr rfl) hα1 ht
    have hut := contour_shift_eq (ε := 1) (Or.inl rfl) hα2 ht
    have hu_eq : uFun lam t = FInt (1 + ((-1 : ℝ) : ℂ) * I) (I * lam / 8) t := by
      unfold uFun; congr 1; push_cast; ring
    have hut_eq : utFun lam t = FInt (1 + ((1 : ℝ) : ℂ) * I) (-I * lam / 8) t := by
      unfold utFun; congr 1; push_cast; ring
    rw [hu_eq, hut_eq, hu, hut]
    have hpref : (Complex.exp (((-1 : ℝ) : ℂ) * I * (t : ℂ) ^ 2) *
        ((1 + ((-1 : ℝ) : ℂ) * I) * (t : ℂ)) ^ (I * lam / 8)) *
        (Complex.exp (((1 : ℝ) : ℂ) * I * (t : ℂ) ^ 2) *
        ((1 + ((1 : ℝ) : ℂ) * I) * (t : ℂ)) ^ (-I * lam / 8)) =
        Complex.exp (Real.pi * lam / 16) := by
      have hexp1 : Complex.exp (((-1 : ℝ) : ℂ) * I * (t : ℂ) ^ 2) *
          Complex.exp (((1 : ℝ) : ℂ) * I * (t : ℂ) ^ 2) = 1 := by
        rw [← Complex.exp_add]; convert Complex.exp_zero; push_cast; ring
      have hcp := cpow_prefactor_product lam (by linarith : 0 < t)
      have h1m : (1 + ((-1 : ℝ) : ℂ) * I) = 1 - I := by push_cast; ring
      have h1p : (1 + ((1 : ℝ) : ℂ) * I) = 1 + I := by push_cast; ring
      rw [h1m, h1p]
      calc _ = (Complex.exp (((-1 : ℝ) : ℂ) * I * (t : ℂ) ^ 2) *
                  Complex.exp (((1 : ℝ) : ℂ) * I * (t : ℂ) ^ 2)) *
                (((1 - I) * (t : ℂ)) ^ (I * lam / 8) * ((1 + I) * (t : ℂ)) ^ (-I * lam / 8)) := by ring
        _ = 1 * Complex.exp (Real.pi * lam / 16) := by rw [hexp1, hcp]
        _ = Complex.exp (Real.pi * lam / 16) := one_mul _
    push_cast at hpref ⊢
    linear_combination botInt (-1) (I * lam / 8) t * botInt 1 (-I * lam / 8) t * hpref
  constructor
  · refine ⟨1 + MC * (Real.exp (Real.pi / 16) * MB * MB + 2 * Mpre * MB * ML + ML * ML),
      by positivity, fun lam hlam t ht ↦ ?_⟩
    have hα1 : ‖I * lam / 8‖ ≤ 1 / 4 := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, hlam, Complex.norm_ofNat]; norm_num
    have hα2 : ‖-I * lam / 8‖ ≤ 1 / 4 := by
      rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, hlam, Complex.norm_ofNat]; norm_num
    have hb1 := norm_botInt_le (ε := -1) (Or.inr rfl) hα1 ht
    have hb2 := norm_botInt_le (ε := 1) (Or.inl rfl) hα2 ht
    have hl1 := norm_leftInt_le (ε := -1) (Or.inr rfl) hα1 ht
    have hl2 := norm_leftInt_le (ε := 1) (Or.inl rfl) hα2 ht
    have hp1 := hpref_norm (-1) (Or.inr rfl) (I * lam / 8) hα1 t ht
    have hp2 := hpref_norm 1 (Or.inl rfl) (-I * lam / 8) hα2 t ht
    have hexp_lam : ‖Complex.exp (Real.pi * lam / 16)‖ ≤ Real.exp (Real.pi / 16) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      calc ((Real.pi : ℂ) * lam / 16).re ≤ ‖(Real.pi : ℂ) * lam / 16‖ := Complex.re_le_norm _
        _ = Real.pi / 16 := by
          rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, hlam,
            mul_one, Complex.norm_ofNat]
    have ht_pos : 0 < t := by linarith
    have ht_half : t ^ (1 / 4 : ℝ) * t ^ (-(3 / 4 : ℝ)) ≤ 1 := by
      rw [← Real.rpow_add ht_pos]
      simpa using Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (1 / 4 : ℝ) + -(3 / 4 : ℝ) ≤ 0)
    have ht_neg : t ^ (-(3 / 4 : ℝ)) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le ht (by norm_num : -(3 / 4 : ℝ) ≤ 0)
    have hprod_le : ‖uFun lam t * utFun lam t‖ ≤
        Real.exp (Real.pi / 16) * MB * MB + 2 * Mpre * MB * ML + ML * ML := by
      rw [hprod_decomp lam hlam t ht]
      have h1 : ‖Complex.exp (Real.pi * lam / 16) * botInt (-1) (I * lam / 8) t *
          botInt 1 (-I * lam / 8) t‖ ≤ Real.exp (Real.pi / 16) * MB * MB := by
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul hexp_lam hb1 (norm_nonneg _) (Real.exp_pos _).le) hb2
          (norm_nonneg _) (by positivity)
      have h2 : ‖(Complex.exp ((-1 : ℂ) * I * (t : ℂ) ^ 2) *
          ((1 + (-1 : ℂ) * I) * (t : ℂ)) ^ (I * lam / 8) * botInt (-1) (I * lam / 8) t) *
          (I * leftInt 1 (-I * lam / 8) t)‖ ≤ Mpre * MB * ML := by
        rw [norm_mul, norm_mul, norm_mul (I : ℂ), Complex.norm_I, one_mul]
        push_cast at hp1
        have ha : ‖Complex.exp ((-1 : ℂ) * I * (t : ℂ) ^ 2) *
            ((1 + (-1 : ℂ) * I) * (t : ℂ)) ^ (I * lam / 8)‖ * ‖botInt (-1) (I * lam / 8) t‖ ≤
            (Mpre * t ^ (1 / 4 : ℝ)) * MB :=
          mul_le_mul hp1 hb1 (norm_nonneg _) (by positivity)
        have hb' := mul_le_mul ha hl2 (norm_nonneg _) (by positivity)
        have hrew : Mpre * t ^ (1 / 4 : ℝ) * MB * (ML * t ^ (-(3 / 4 : ℝ))) =
            Mpre * MB * ML * (t ^ (1 / 4 : ℝ) * t ^ (-(3 / 4 : ℝ))) := by ring
        have h3 := mul_le_mul_of_nonneg_left ht_half (by positivity : 0 ≤ Mpre * MB * ML)
        linarith
      have h3 : ‖(I * leftInt (-1) (I * lam / 8) t) *
          (Complex.exp ((1 : ℂ) * I * (t : ℂ) ^ 2) *
          ((1 + (1 : ℂ) * I) * (t : ℂ)) ^ (-I * lam / 8) * botInt 1 (-I * lam / 8) t)‖ ≤
          Mpre * MB * ML := by
        rw [norm_mul, norm_mul (I : ℂ), norm_mul, Complex.norm_I, one_mul]
        push_cast at hp2
        have ha : ‖Complex.exp ((1 : ℂ) * I * (t : ℂ) ^ 2) *
            ((1 + (1 : ℂ) * I) * (t : ℂ)) ^ (-I * lam / 8)‖ * ‖botInt 1 (-I * lam / 8) t‖ ≤
            (Mpre * t ^ (1 / 4 : ℝ)) * MB :=
          mul_le_mul hp2 hb2 (norm_nonneg _) (by positivity)
        have hb' := mul_le_mul hl1 ha (by positivity) (by positivity)
        have hrew : ML * t ^ (-(3 / 4 : ℝ)) * (Mpre * t ^ (1 / 4 : ℝ) * MB) =
            Mpre * MB * ML * (t ^ (1 / 4 : ℝ) * t ^ (-(3 / 4 : ℝ))) := by ring
        have hle := mul_le_mul_of_nonneg_left ht_half (by positivity : 0 ≤ Mpre * MB * ML)
        linarith
      have h4 : ‖(I * leftInt (-1) (I * lam / 8) t) * (I * leftInt 1 (-I * lam / 8) t)‖ ≤ ML * ML := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
        have ha : ‖leftInt (-1) (I * lam / 8) t‖ ≤ ML := by
          have := mul_le_mul_of_nonneg_left ht_neg hML_nn; linarith
        have hb' : ‖leftInt 1 (-I * lam / 8) t‖ ≤ ML := by
          have := mul_le_mul_of_nonneg_left ht_neg hML_nn; linarith
        exact mul_le_mul ha hb' (norm_nonneg _) hML_nn
      calc _ ≤ ‖Complex.exp (Real.pi * lam / 16) * botInt (-1) (I * lam / 8) t *
                botInt 1 (-I * lam / 8) t +
                (Complex.exp ((-1 : ℂ) * I * (t : ℂ) ^ 2) *
                  ((1 + (-1 : ℂ) * I) * (t : ℂ)) ^ (I * lam / 8) * botInt (-1) (I * lam / 8) t) *
                  (I * leftInt 1 (-I * lam / 8) t) +
                (I * leftInt (-1) (I * lam / 8) t) *
                  (Complex.exp ((1 : ℂ) * I * (t : ℂ) ^ 2) *
                  ((1 + (1 : ℂ) * I) * (t : ℂ)) ^ (-I * lam / 8) * botInt 1 (-I * lam / 8) t)‖ +
                ‖(I * leftInt (-1) (I * lam / 8) t) * (I * leftInt 1 (-I * lam / 8) t)‖ :=
            norm_add_le _ _
        _ ≤ _ := by
          have ha := norm_add_le
            (Complex.exp (Real.pi * lam / 16) * botInt (-1) (I * lam / 8) t *
              botInt 1 (-I * lam / 8) t +
              (Complex.exp ((-1 : ℂ) * I * (t : ℂ) ^ 2) *
                ((1 + (-1 : ℂ) * I) * (t : ℂ)) ^ (I * lam / 8) * botInt (-1) (I * lam / 8) t) *
                (I * leftInt 1 (-I * lam / 8) t))
            ((I * leftInt (-1) (I * lam / 8) t) *
              (Complex.exp ((1 : ℂ) * I * (t : ℂ) ^ 2) *
              ((1 + (1 : ℂ) * I) * (t : ℂ)) ^ (-I * lam / 8) * botInt 1 (-I * lam / 8) t))
          have hb' := norm_add_le
            (Complex.exp (Real.pi * lam / 16) * botInt (-1) (I * lam / 8) t *
              botInt 1 (-I * lam / 8) t)
            ((Complex.exp ((-1 : ℂ) * I * (t : ℂ) ^ 2) *
              ((1 + (-1 : ℂ) * I) * (t : ℂ)) ^ (I * lam / 8) * botInt (-1) (I * lam / 8) t) *
              (I * leftInt 1 (-I * lam / 8) t))
          linarith
    unfold GFun
    calc ‖1 + Cfac lam * uFun lam t * utFun lam t‖
        ≤ ‖(1 : ℂ)‖ + ‖Cfac lam * (uFun lam t * utFun lam t)‖ := by
          rw [mul_assoc]; exact norm_add_le _ _
      _ = 1 + ‖Cfac lam‖ * ‖uFun lam t * utFun lam t‖ := by rw [norm_one, norm_mul]
      _ ≤ 1 + MC * (Real.exp (Real.pi / 16) * MB * MB + 2 * Mpre * MB * ML + ML * ML) := by
        gcongr
        exact hMC lam hlam
  · intro lam hlam
    have hα1 : ‖I * lam / 8‖ ≤ 1 / 4 := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, hlam, Complex.norm_ofNat]; norm_num
    have hα2 : ‖-I * lam / 8‖ ≤ 1 / 4 := by
      rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, hlam, Complex.norm_ofNat]; norm_num
    have hlim_bot1 := tendsto_botInt (ε := -1) (Or.inr rfl) hα1
    have hlim_bot2 := tendsto_botInt (ε := 1) (Or.inl rfl) hα2
    have hlim_t1 : Tendsto (fun t : ℝ ↦ Complex.exp (Real.pi * lam / 16) *
        botInt (-1) (I * lam / 8) t * botInt 1 (-I * lam / 8) t)
        atTop (𝓝 (Complex.exp (Real.pi * lam / 16) * (2 * Real.pi : ℂ))) := by
      have hsq : ((Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ)) = (2 * Real.pi : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
      have h := ((tendsto_const_nhds (x := Complex.exp (Real.pi * lam / 16))).mul hlim_bot1).mul hlim_bot2
      rw [mul_assoc, hsq] at h
      exact h
    have hpow_zero : Tendsto (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have hpow_zero2 : Tendsto (fun t : ℝ ↦ t ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have hlim_t2 : Tendsto (fun t : ℝ ↦
        (Complex.exp ((-1 : ℂ) * I * (t : ℂ) ^ 2) *
          ((1 + (-1 : ℂ) * I) * (t : ℂ)) ^ (I * lam / 8) * botInt (-1) (I * lam / 8) t) *
          (I * leftInt 1 (-I * lam / 8) t)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' (a := fun t : ℝ ↦ Mpre * MB * ML * t ^ (-(1 / 2 : ℝ))) ?_
        (by simpa using hpow_zero.const_mul (Mpre * MB * ML))
      filter_upwards [Ici_mem_atTop (1 : ℝ)] with t ht
      have ht1 : 1 ≤ t := ht
      have ht_pos : 0 < t := by linarith
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, norm_mul (I : ℂ), Complex.norm_I, one_mul]
      have hp1 := hpref_norm (-1) (Or.inr rfl) (I * lam / 8) hα1 t ht1
      push_cast at hp1
      have hb1 := norm_botInt_le (ε := -1) (Or.inr rfl) hα1 ht1
      have hl2 := norm_leftInt_le (ε := 1) (Or.inl rfl) hα2 ht1
      have hmul := mul_le_mul (mul_le_mul hp1 hb1 (norm_nonneg _) (by positivity)) hl2
        (norm_nonneg _) (by positivity)
      have hpow_eq : t ^ (1 / 4 : ℝ) * t ^ (-(3 / 4 : ℝ)) = t ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add ht_pos]; norm_num
      have hrew : Mpre * t ^ (1 / 4 : ℝ) * MB * (ML * t ^ (-(3 / 4 : ℝ))) =
          Mpre * MB * ML * (t ^ (1 / 4 : ℝ) * t ^ (-(3 / 4 : ℝ))) := by ring
      rw [hrew, hpow_eq] at hmul
      exact hmul
    have hlim_t3 : Tendsto (fun t : ℝ ↦
        (I * leftInt (-1) (I * lam / 8) t) *
          (Complex.exp ((1 : ℂ) * I * (t : ℂ) ^ 2) *
          ((1 + (1 : ℂ) * I) * (t : ℂ)) ^ (-I * lam / 8) * botInt 1 (-I * lam / 8) t)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' (a := fun t : ℝ ↦ Mpre * MB * ML * t ^ (-(1 / 2 : ℝ))) ?_
        (by simpa using hpow_zero.const_mul (Mpre * MB * ML))
      filter_upwards [Ici_mem_atTop (1 : ℝ)] with t ht
      have ht1 : 1 ≤ t := ht
      have ht_pos : 0 < t := by linarith
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul (I : ℂ), norm_mul, Complex.norm_I, one_mul]
      have hp2 := hpref_norm 1 (Or.inl rfl) (-I * lam / 8) hα2 t ht1
      push_cast at hp2
      have hb2 := norm_botInt_le (ε := 1) (Or.inl rfl) hα2 ht1
      have hl1 := norm_leftInt_le (ε := -1) (Or.inr rfl) hα1 ht1
      have htr : 0 ≤ t ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg ht_pos.le _
      have hmul := mul_le_mul hl1 (mul_le_mul hp2 hb2 (norm_nonneg _) (by positivity))
        (by positivity) (by positivity)
      have hpow_eq : t ^ (1 / 4 : ℝ) * t ^ (-(3 / 4 : ℝ)) = t ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add ht_pos]; norm_num
      have hrew : ML * t ^ (-(3 / 4 : ℝ)) * (Mpre * t ^ (1 / 4 : ℝ) * MB) =
          Mpre * MB * ML * (t ^ (1 / 4 : ℝ) * t ^ (-(3 / 4 : ℝ))) := by ring
      rw [hrew, hpow_eq] at hmul
      exact hmul
    have hlim_t4 : Tendsto (fun t : ℝ ↦
        (I * leftInt (-1) (I * lam / 8) t) * (I * leftInt 1 (-I * lam / 8) t)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' (a := fun t : ℝ ↦ ML * ML * t ^ (-(3 / 4 : ℝ))) ?_
        (by simpa using hpow_zero2.const_mul (ML * ML))
      filter_upwards [Ici_mem_atTop (1 : ℝ)] with t ht
      have ht1 : 1 ≤ t := ht
      have ht_pos : 0 < t := by linarith
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, norm_mul,
        Complex.norm_I, one_mul, one_mul]
      have hl1 := norm_leftInt_le (ε := -1) (Or.inr rfl) hα1 ht1
      have hl2 := norm_leftInt_le (ε := 1) (Or.inl rfl) hα2 ht1
      have ht_neg : t ^ (-(3 / 4 : ℝ)) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : -(3 / 4 : ℝ) ≤ 0)
      have htr : 0 ≤ t ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg ht_pos.le _
      have ha : ‖leftInt 1 (-I * lam / 8) t‖ ≤ ML := by
        have := mul_le_mul_of_nonneg_left ht_neg hML_nn; linarith
      have hmul := mul_le_mul hl1 ha (norm_nonneg _) (by positivity)
      linarith
    have hlim_prod : Tendsto (fun t : ℝ ↦ uFun lam t * utFun lam t) atTop
        (𝓝 (Complex.exp (Real.pi * lam / 16) * (2 * Real.pi : ℂ))) := by
      have hsum := ((hlim_t1.add hlim_t2).add hlim_t3).add hlim_t4
      simp only [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [Ici_mem_atTop (1 : ℝ)] with t ht
      exact (hprod_decomp lam hlam t ht).symm
    have hlim_G := (hlim_prod.const_mul (Cfac lam)).const_add 1
    have hval_G : 1 + Cfac lam * (Complex.exp (Real.pi * lam / 16) * (2 * Real.pi : ℂ)) =
        2 * Complex.exp (Real.pi * lam / 4) - 1 := by
      unfold Cfac
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hexp : Complex.exp (Real.pi * lam / 16) ≠ 0 := Complex.exp_ne_zero _
      field_simp [hpi, hexp]
      ring
    rw [hval_G] at hlim_G
    refine hlim_G.congr fun t ↦ ?_
    unfold GFun; ring

/-! ### Part 6: Circle projections, ODEs, improper integrals, and limit -/

noncomputable def pairIntegral (n : ℕ) (t : ℝ) : ℝ :=
  ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    GFun (Complex.exp (I * (θ : ℂ))) t * Complex.exp (-I * (n : ℂ) * (θ : ℂ))).re

noncomputable def innerIntegral (n : ℕ) (t : ℝ) : ℝ :=
  ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    UFun (Complex.exp (I * (θ : ℂ))) t * Complex.exp (-I * (n : ℂ) * (θ : ℂ))).re

noncomputable def sinIntegral (n : ℕ) (t : ℝ) : ℝ :=
  ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    VFun (Complex.exp (I * (θ : ℂ))) t * Complex.exp (-I * (n : ℂ) * (θ : ℂ))).re

lemma norm_exp_I_theta (θ : ℝ) : ‖Complex.exp (I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ

lemma integral_exp_I_int_mul (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (I * (m : ℂ) * (θ : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_zero, Complex.real_smul, mul_one]
    push_cast; rfl
  · have hne : I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x : ℝ ↦ (I * (m : ℂ))⁻¹ * Complex.exp (I * (m : ℂ) * (x : ℂ)))
          (Complex.exp (I * (m : ℂ) * (θ : ℂ))) θ := fun θ _ ↦ by
      have hid : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
      have h := ((hid.const_mul (I * (m : ℂ))).cexp).const_mul (I * (m : ℂ))⁻¹
      have heq : Complex.exp (I * (m : ℂ) * (θ : ℂ)) =
          (I * (m : ℂ))⁻¹ * (Complex.exp (I * (m : ℂ) * (θ : ℂ)) * (I * (m : ℂ) * 1)) := by
        field_simp [hne]
      rw [heq]
      exact h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by
      exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)]
    have h2pi : Complex.exp (I * (m : ℂ) * (2 * (Real.pi : ℂ))) = 1 := by
      have : I * (m : ℂ) * (2 * (Real.pi : ℂ)) = (m : ℂ) * (2 * Real.pi * I) := by ring
      rw [this]; exact Complex.exp_int_mul_two_pi_mul_I m
    push_cast
    rw [h2pi]
    simp

lemma pairIntegral_zero (t : ℝ) : pairIntegral 0 t = 1 := by
  let f : ℂ → ℂ := fun z ↦ Cfac z * uFun z t * utFun z t
  have hf_diff : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DifferentiableAt ℂ f z := by
    intro z hz
    have hz_le : ‖z‖ ≤ 1 := by simpa using Metric.mem_closedBall.mp hz
    have hC : DifferentiableAt ℂ Cfac z := by
      unfold Cfac
      refine DifferentiableAt.div ?_ ?_ ?_
      · exact ((differentiableAt_id.const_mul (Real.pi : ℂ)).div_const 4).cexp.sub_const 1
      · exact (((differentiableAt_id.const_mul (Real.pi : ℂ)).div_const 16).cexp).const_mul (Real.pi : ℂ)
      · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') (Complex.exp_ne_zero _)
    have hu : DifferentiableAt ℂ (fun w ↦ uFun w t) z := by
      have h1 : ‖I * z / 8‖ < 1 / 4 := by
        rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_ofNat]; linarith
      exact DifferentiableAt.comp (g := fun α : ℂ ↦ FInt (1 - I) α t) (f := fun w : ℂ ↦ I * w / 8)
        z (differentiableAt_FInt_alpha (b := 1 - I) (by simp) h1 t)
        ((differentiableAt_id.const_mul I).div_const 8)
    have hut : DifferentiableAt ℂ (fun w ↦ utFun w t) z := by
      have h1 : ‖-I * z / 8‖ < 1 / 4 := by
        rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_ofNat]; linarith
      exact DifferentiableAt.comp (g := fun α : ℂ ↦ FInt (1 + I) α t) (f := fun w : ℂ ↦ -I * w / 8)
        z (differentiableAt_FInt_alpha (b := 1 + I) (by simp) h1 t)
        ((differentiableAt_id.const_mul (-I)).div_const 8)
    exact (hC.mul hu).mul hut
  have hf0 : f 0 = 0 := by
    dsimp only [f]; unfold Cfac; simp
  have hcauchy := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable
    (c := (0 : ℂ)) (R := 1) (s := ∅) zero_lt_one countable_empty
    (fun z hz ↦ (hf_diff z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ hf_diff z (Metric.ball_subset_closedBall hz.1))
  rw [hf0, smul_zero] at hcauchy
  have hint_f : ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp (I * (θ : ℂ))) = 0 := by
    unfold circleIntegral at hcauchy
    have heq : ∀ θ : ℝ, deriv (circleMap 0 1) θ • ((circleMap 0 1 θ - 0)⁻¹ • f (circleMap 0 1 θ)) =
        I * f (Complex.exp (I * (θ : ℂ))) := fun θ ↦ by
      rw [deriv_circleMap, circleMap, zero_add, sub_zero, smul_eq_mul, smul_eq_mul,
        Complex.ofReal_one, one_mul, mul_comm (θ : ℂ) I]
      have hne : Complex.exp (I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      calc Complex.exp (I * (θ : ℂ)) * I * ((Complex.exp (I * (θ : ℂ)))⁻¹ * f (Complex.exp (I * (θ : ℂ))))
          = (Complex.exp (I * (θ : ℂ)) * (Complex.exp (I * (θ : ℂ)))⁻¹) * (I * f (Complex.exp (I * (θ : ℂ)))) := by ring
        _ = I * f (Complex.exp (I * (θ : ℂ))) := by rw [mul_inv_cancel₀ hne, one_mul]
    simp_rw [heq, intervalIntegral.integral_const_mul] at hcauchy
    exact (mul_eq_zero.mp hcauchy).resolve_left Complex.I_ne_zero
  unfold pairIntegral
  simp only [Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  have hf_int : IntervalIntegrable (fun θ : ℝ ↦ f (Complex.exp (I * (θ : ℂ)))) volume 0 (2 * Real.pi) := by
    refine ContinuousOn.intervalIntegrable ?_
    intro θ _
    have hmem : Complex.exp (I * (θ : ℂ)) ∈ Metric.closedBall (0 : ℂ) 1 := by
      simp [Metric.mem_closedBall, dist_zero_right]
    have hc1 : ContinuousAt f (Complex.exp (I * (θ : ℂ))) := (hf_diff _ hmem).continuousAt
    have hc2 : ContinuousAt (fun x : ℝ ↦ Complex.exp (I * (x : ℂ))) θ :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousAt
    exact (ContinuousAt.comp (g := f) (f := fun x : ℝ ↦ Complex.exp (I * (x : ℂ))) hc1 hc2).continuousWithinAt
  have hG_eq : (fun θ : ℝ ↦ GFun (Complex.exp (I * (θ : ℂ))) t) =
      fun θ : ℝ ↦ (1 : ℂ) + f (Complex.exp (I * (θ : ℂ))) := by
    ext θ; unfold GFun; rfl
  rw [hG_eq, intervalIntegral.integral_add intervalIntegrable_const hf_int, hint_f, add_zero,
    intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hcast : ((2 * Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) := by push_cast; rfl
  rw [hcast, inv_mul_cancel₀ hpi]
  simp

lemma continuousOn_GUV_pair (T : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ GFun (Complex.exp (I * (p.1 : ℂ))) p.2)
      (Icc 0 (2 * Real.pi) ×ˢ Icc (-T) T) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ UFun (Complex.exp (I * (p.1 : ℂ))) p.2)
      (Icc 0 (2 * Real.pi) ×ˢ Icc (-T) T) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ VFun (Complex.exp (I * (p.1 : ℂ))) p.2)
      (Icc 0 (2 * Real.pi) ×ˢ Icc (-T) T) := by
  let S : Set (ℝ × ℝ) := Icc 0 (2 * Real.pi) ×ˢ Icc (-T) T
  have hlam : Continuous (fun p : ℝ × ℝ ↦ Complex.exp (I * (p.1 : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))
  have hmap1 : MapsTo (fun p : ℝ × ℝ ↦ (I * Complex.exp (I * (p.1 : ℂ)) / 8, p.2)) S
      (Metric.closedBall (0 : ℂ) (1 / 4) ×ˢ Icc (-T) T) := by
    intro p hp
    refine ⟨?_, hp.2⟩
    simp only [Metric.mem_closedBall, dist_zero_right, norm_div, norm_mul, Complex.norm_I, one_mul,
      norm_exp_I_theta, Complex.norm_ofNat]
    norm_num
  have hmap2 : MapsTo (fun p : ℝ × ℝ ↦ (-I * Complex.exp (I * (p.1 : ℂ)) / 8, p.2)) S
      (Metric.closedBall (0 : ℂ) (1 / 4) ×ˢ Icc (-T) T) := by
    intro p hp
    refine ⟨?_, hp.2⟩
    simp only [Metric.mem_closedBall, dist_zero_right, norm_div, norm_mul, norm_neg, Complex.norm_I,
      one_mul, norm_exp_I_theta, Complex.norm_ofNat]
    norm_num
  have hu : ContinuousOn (fun p : ℝ × ℝ ↦ uFun (Complex.exp (I * (p.1 : ℂ))) p.2) S := by
    change ContinuousOn ((fun q : ℂ × ℝ ↦ FInt (1 - I) q.1 q.2) ∘
      (fun p : ℝ × ℝ ↦ (I * Complex.exp (I * (p.1 : ℂ)) / 8, p.2))) S
    exact (continuousOn_FInt_pair (b := 1 - I) (by simp) T).comp
      ((((hlam.const_mul I).div_const 8).prodMk continuous_snd).continuousOn) hmap1
  have hut : ContinuousOn (fun p : ℝ × ℝ ↦ utFun (Complex.exp (I * (p.1 : ℂ))) p.2) S := by
    change ContinuousOn ((fun q : ℂ × ℝ ↦ FInt (1 + I) q.1 q.2) ∘
      (fun p : ℝ × ℝ ↦ (-I * Complex.exp (I * (p.1 : ℂ)) / 8, p.2))) S
    exact (continuousOn_FInt_pair (b := 1 + I) (by simp) T).comp
      ((((hlam.const_mul (-I)).div_const 8).prodMk continuous_snd).continuousOn) hmap2
  have hu1 : ContinuousOn (fun p : ℝ × ℝ ↦ FInt1 (1 - I) (I * Complex.exp (I * (p.1 : ℂ)) / 8) p.2) S := by
    change ContinuousOn ((fun q : ℂ × ℝ ↦ FInt1 (1 - I) q.1 q.2) ∘
      (fun p : ℝ × ℝ ↦ (I * Complex.exp (I * (p.1 : ℂ)) / 8, p.2))) S
    exact (continuousOn_FInt1_pair (b := 1 - I) (by simp) T).comp
      ((((hlam.const_mul I).div_const 8).prodMk continuous_snd).continuousOn) hmap1
  have hut1 : ContinuousOn (fun p : ℝ × ℝ ↦ FInt1 (1 + I) (-I * Complex.exp (I * (p.1 : ℂ)) / 8) p.2) S := by
    change ContinuousOn ((fun q : ℂ × ℝ ↦ FInt1 (1 + I) q.1 q.2) ∘
      (fun p : ℝ × ℝ ↦ (-I * Complex.exp (I * (p.1 : ℂ)) / 8, p.2))) S
    exact (continuousOn_FInt1_pair (b := 1 + I) (by simp) T).comp
      ((((hlam.const_mul (-I)).div_const 8).prodMk continuous_snd).continuousOn) hmap2
  have hw : ContinuousOn (fun p : ℝ × ℝ ↦ wFun (Complex.exp (I * (p.1 : ℂ))) p.2) S :=
    hu1.add (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).continuousOn).mul hu)
  have hwt : ContinuousOn (fun p : ℝ × ℝ ↦ wtFun (Complex.exp (I * (p.1 : ℂ))) p.2) S :=
    hut1.sub (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).continuousOn).mul hut)
  have hC : Continuous (fun p : ℝ × ℝ ↦ Cfac (Complex.exp (I * (p.1 : ℂ)))) := by
    unfold Cfac
    refine Continuous.div ?_ ?_ ?_
    · exact ((Complex.continuous_exp.comp ((continuous_const.mul hlam).div_const 4)).sub continuous_const)
    · exact continuous_const.mul (Complex.continuous_exp.comp ((continuous_const.mul hlam).div_const 16))
    · intro p; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') (Complex.exp_ne_zero _)
  have hD : Continuous (fun p : ℝ × ℝ ↦ Dfac (Complex.exp (I * (p.1 : ℂ)))) := by
    unfold Dfac
    exact hC.div hlam fun p ↦ Complex.exp_ne_zero _
  refine ⟨?_, ?_, ?_⟩
  · exact continuousOn_const.add ((hC.continuousOn.mul hu).mul hut)
  · exact hD.continuousOn.mul ((hwt.mul hu).add (hw.mul hut))
  · exact (hD.continuousOn.mul continuousOn_const).mul ((hwt.mul hu).sub (hw.mul hut))

lemma hasDerivAt_pairIntegral_succ (n : ℕ) (t₀ : ℝ) :
    HasDerivAt (pairIntegral (n + 1)) (innerIntegral n t₀) t₀ := by
  let T : ℝ := |t₀| + 1
  have hcont := continuousOn_GUV_pair T
  have hcomp_S : IsCompact (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (-T) T) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨MU, hMU⟩ := hcomp_S.exists_bound_of_continuousOn hcont.2.1
  let F : ℝ → ℝ → ℂ := fun t θ ↦
    GFun (Complex.exp (I * (θ : ℂ))) t * Complex.exp (-I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ))
  let F' : ℝ → ℝ → ℂ := fun t θ ↦
    UFun (Complex.exp (I * (θ : ℂ))) t * Complex.exp (-I * (n : ℂ) * (θ : ℂ))
  have hmem : Ioo (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have huIcc : uIoc (0 : ℝ) (2 * Real.pi) ⊆ Icc (0 : ℝ) (2 * Real.pi) := by
    rw [Set.uIoc_of_le (by positivity)]; exact Ioc_subset_Icc_self
  have hF_cont : ∀ t ∈ Icc (-T) T, ContinuousOn (F t) (Icc 0 (2 * Real.pi)) := fun t ht ↦ by
    have hG : ContinuousOn (fun θ : ℝ ↦ GFun (Complex.exp (I * (θ : ℂ))) t) (Icc 0 (2 * Real.pi)) := by
      change ContinuousOn ((fun p : ℝ × ℝ ↦ GFun (Complex.exp (I * (p.1 : ℂ))) p.2) ∘
        (fun θ : ℝ ↦ (θ, t))) (Icc 0 (2 * Real.pi))
      exact hcont.1.comp (continuous_id.prodMk continuous_const).continuousOn fun θ hθ ↦ ⟨hθ, ht⟩
    exact hG.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hF'_cont : ContinuousOn (F' t₀) (Icc 0 (2 * Real.pi)) := by
    have ht0 : t₀ ∈ Icc (-T) T := by
      dsimp only [T]; exact ⟨by linarith [neg_abs_le t₀], by linarith [le_abs_self t₀]⟩
    have hU : ContinuousOn (fun θ : ℝ ↦ UFun (Complex.exp (I * (θ : ℂ))) t₀) (Icc 0 (2 * Real.pi)) := by
      change ContinuousOn ((fun p : ℝ × ℝ ↦ UFun (Complex.exp (I * (p.1 : ℂ))) p.2) ∘
        (fun θ : ℝ ↦ (θ, t₀))) (Icc 0 (2 * Real.pi))
      exact hcont.2.1.comp (continuous_id.prodMk continuous_const).continuousOn fun θ hθ ↦ ⟨hθ, ht0⟩
    exact hU.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := F') (bound := fun _ ↦ MU) hmem
    (by
      filter_upwards [hmem] with t ht
      have htT : t ∈ Icc (-T) T := by
        dsimp only [T]
        exact ⟨by linarith [ht.1, neg_abs_le t₀], by linarith [ht.2, le_abs_self t₀]⟩
      exact ((hF_cont t htT).mono huIcc).aestronglyMeasurable measurableSet_uIoc)
    (by
      have ht0 : t₀ ∈ Icc (-T) T := by
        dsimp only [T]; exact ⟨by linarith [neg_abs_le t₀], by linarith [le_abs_self t₀]⟩
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
      exact ((hF_cont t₀ ht0).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    ((hF'_cont.mono huIcc).aestronglyMeasurable measurableSet_uIoc)
    (by
      refine Eventually.of_forall fun θ hθ t ht ↦ ?_
      have htT : t ∈ Icc (-T) T := by
        dsimp only [T]
        exact ⟨by linarith [ht.1, neg_abs_le t₀], by linarith [ht.2, le_abs_self t₀]⟩
      have hexp1 : ‖Complex.exp (-I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
        rw [show -I * (n : ℂ) * (θ : ℂ) = (((-(n : ℝ) * θ) : ℝ) : ℂ) * I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      dsimp only [F']
      rw [norm_mul, hexp1, mul_one]
      exact hMU (θ, t) ⟨huIcc hθ, htT⟩)
    intervalIntegrable_const
    (by
      refine Eventually.of_forall fun θ _ t _ ↦ ?_
      have hG := (hasDerivAt_GFun (norm_exp_I_theta θ) t).mul_const
        (Complex.exp (-I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ)))
      have heq : F' t θ = Complex.exp (I * (θ : ℂ)) * UFun (Complex.exp (I * (θ : ℂ))) t *
          Complex.exp (-I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ)) := by
        dsimp only [F']
        have hexp_mul : Complex.exp (I * (θ : ℂ)) * Complex.exp (-I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ)) =
            Complex.exp (-I * (n : ℂ) * (θ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc UFun (Complex.exp (I * (θ : ℂ))) t * Complex.exp (-I * (n : ℂ) * (θ : ℂ))
            = UFun (Complex.exp (I * (θ : ℂ))) t *
                (Complex.exp (I * (θ : ℂ)) * Complex.exp (-I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ))) := by
              rw [hexp_mul]
          _ = Complex.exp (I * (θ : ℂ)) * UFun (Complex.exp (I * (θ : ℂ))) t *
                Complex.exp (-I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ)) := by ring
      rw [heq]
      exact hG)
  have hcomplex := hres.2.const_mul (2 * Real.pi : ℂ)⁻¹
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hcomplex

lemma hasDerivAt_innerIntegral (n : ℕ) (t₀ : ℝ) :
    HasDerivAt (innerIntegral n) (pairIntegral n t₀ - 2 * t₀ * sinIntegral n t₀) t₀ := by
  let T : ℝ := |t₀| + 1
  have hcont := continuousOn_GUV_pair T
  have hcomp_S : IsCompact (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (-T) T) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨MG, hMG⟩ := hcomp_S.exists_bound_of_continuousOn hcont.1
  obtain ⟨MV, hMV⟩ := hcomp_S.exists_bound_of_continuousOn hcont.2.2
  let F : ℝ → ℝ → ℂ := fun t θ ↦
    UFun (Complex.exp (I * (θ : ℂ))) t * Complex.exp (-I * (n : ℂ) * (θ : ℂ))
  let F' : ℝ → ℝ → ℂ := fun t θ ↦
    (GFun (Complex.exp (I * (θ : ℂ))) t - 2 * (t : ℂ) * VFun (Complex.exp (I * (θ : ℂ))) t) *
      Complex.exp (-I * (n : ℂ) * (θ : ℂ))
  have hmem : Ioo (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have huIcc : uIoc (0 : ℝ) (2 * Real.pi) ⊆ Icc (0 : ℝ) (2 * Real.pi) := by
    rw [Set.uIoc_of_le (by positivity)]; exact Ioc_subset_Icc_self
  have ht0 : t₀ ∈ Icc (-T) T := by
    dsimp only [T]; exact ⟨by linarith [neg_abs_le t₀], by linarith [le_abs_self t₀]⟩
  have hF_cont : ∀ t ∈ Icc (-T) T, ContinuousOn (F t) (Icc 0 (2 * Real.pi)) := fun t ht ↦ by
    have hU : ContinuousOn (fun θ : ℝ ↦ UFun (Complex.exp (I * (θ : ℂ))) t) (Icc 0 (2 * Real.pi)) := by
      change ContinuousOn ((fun p : ℝ × ℝ ↦ UFun (Complex.exp (I * (p.1 : ℂ))) p.2) ∘
        (fun θ : ℝ ↦ (θ, t))) (Icc 0 (2 * Real.pi))
      exact hcont.2.1.comp (continuous_id.prodMk continuous_const).continuousOn fun θ hθ ↦ ⟨hθ, ht⟩
    exact hU.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hG0_cont : ContinuousOn (fun θ : ℝ ↦ GFun (Complex.exp (I * (θ : ℂ))) t₀ *
      Complex.exp (-I * (n : ℂ) * (θ : ℂ))) (Icc 0 (2 * Real.pi)) := by
    have hG : ContinuousOn (fun θ : ℝ ↦ GFun (Complex.exp (I * (θ : ℂ))) t₀) (Icc 0 (2 * Real.pi)) := by
      change ContinuousOn ((fun p : ℝ × ℝ ↦ GFun (Complex.exp (I * (p.1 : ℂ))) p.2) ∘
        (fun θ : ℝ ↦ (θ, t₀))) (Icc 0 (2 * Real.pi))
      exact hcont.1.comp (continuous_id.prodMk continuous_const).continuousOn fun θ hθ ↦ ⟨hθ, ht0⟩
    exact hG.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hV0_cont : ContinuousOn (fun θ : ℝ ↦ VFun (Complex.exp (I * (θ : ℂ))) t₀ *
      Complex.exp (-I * (n : ℂ) * (θ : ℂ))) (Icc 0 (2 * Real.pi)) := by
    have hV : ContinuousOn (fun θ : ℝ ↦ VFun (Complex.exp (I * (θ : ℂ))) t₀) (Icc 0 (2 * Real.pi)) := by
      change ContinuousOn ((fun p : ℝ × ℝ ↦ VFun (Complex.exp (I * (p.1 : ℂ))) p.2) ∘
        (fun θ : ℝ ↦ (θ, t₀))) (Icc 0 (2 * Real.pi))
      exact hcont.2.2.comp (continuous_id.prodMk continuous_const).continuousOn fun θ hθ ↦ ⟨hθ, ht0⟩
    exact hV.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hF'_cont : ContinuousOn (F' t₀) (Icc 0 (2 * Real.pi)) := by
    refine (hG0_cont.sub (hV0_cont.const_mul (2 * (t₀ : ℂ)))).congr fun θ _ ↦ ?_
    simp only [Pi.sub_apply]; dsimp only [F']; ring
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := F') (bound := fun _ ↦ MG + 2 * T * MV) hmem
    (by
      filter_upwards [hmem] with t ht
      have htT : t ∈ Icc (-T) T := by
        dsimp only [T]
        exact ⟨by linarith [ht.1, neg_abs_le t₀], by linarith [ht.2, le_abs_self t₀]⟩
      exact ((hF_cont t htT).mono huIcc).aestronglyMeasurable measurableSet_uIoc)
    (by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
      exact ((hF_cont t₀ ht0).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    ((hF'_cont.mono huIcc).aestronglyMeasurable measurableSet_uIoc)
    (by
      refine Eventually.of_forall fun θ hθ t ht ↦ ?_
      have htT : t ∈ Icc (-T) T := by
        dsimp only [T]
        exact ⟨by linarith [ht.1, neg_abs_le t₀], by linarith [ht.2, le_abs_self t₀]⟩
      have hexp1 : ‖Complex.exp (-I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
        rw [show -I * (n : ℂ) * (θ : ℂ) = (((-(n : ℝ) * θ) : ℝ) : ℂ) * I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      dsimp only [F']
      rw [norm_mul, hexp1, mul_one]
      have h1 := hMG (θ, t) ⟨huIcc hθ, htT⟩
      have h2 := hMV (θ, t) ⟨huIcc hθ, htT⟩
      have ht_abs : |t| ≤ T := abs_le.mpr htT
      have hT_nn : 0 ≤ T := by dsimp only [T]; linarith [abs_nonneg t₀]
      calc ‖GFun (Complex.exp (I * (θ : ℂ))) t - 2 * (t : ℂ) * VFun (Complex.exp (I * (θ : ℂ))) t‖
          ≤ ‖GFun (Complex.exp (I * (θ : ℂ))) t‖ +
              ‖2 * (t : ℂ) * VFun (Complex.exp (I * (θ : ℂ))) t‖ := norm_sub_le _ _
        _ = ‖GFun (Complex.exp (I * (θ : ℂ))) t‖ +
              2 * |t| * ‖VFun (Complex.exp (I * (θ : ℂ))) t‖ := by
            rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ MG + 2 * T * MV := by
            refine add_le_add h1 ?_
            have := mul_le_mul (mul_le_mul_of_nonneg_left ht_abs (by norm_num : (0 : ℝ) ≤ 2)) h2
              (norm_nonneg _) (by linarith)
            linarith)
    intervalIntegrable_const
    (by
      refine Eventually.of_forall fun θ _ t _ ↦ ?_
      exact (hasDerivAt_UFun (norm_exp_I_theta θ) t).mul_const _)
  have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), F' t₀ θ =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), GFun (Complex.exp (I * (θ : ℂ))) t₀ *
        Complex.exp (-I * (n : ℂ) * (θ : ℂ))) -
      (2 * (t₀ : ℂ)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), VFun (Complex.exp (I * (θ : ℂ))) t₀ *
        Complex.exp (-I * (n : ℂ) * (θ : ℂ))) := by
    have hiG : IntervalIntegrable (fun θ ↦ GFun (Complex.exp (I * (θ : ℂ))) t₀ *
        Complex.exp (-I * (n : ℂ) * (θ : ℂ))) volume 0 (2 * Real.pi) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
      exact hG0_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hiV : IntervalIntegrable (fun θ ↦ VFun (Complex.exp (I * (θ : ℂ))) t₀ *
        Complex.exp (-I * (n : ℂ) * (θ : ℂ))) volume 0 (2 * Real.pi) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
      exact hV0_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have heq : F' t₀ = fun θ : ℝ ↦ (GFun (Complex.exp (I * (θ : ℂ))) t₀ *
        Complex.exp (-I * (n : ℂ) * (θ : ℂ))) -
        (2 * (t₀ : ℂ)) * (VFun (Complex.exp (I * (θ : ℂ))) t₀ *
          Complex.exp (-I * (n : ℂ) * (θ : ℂ))) := by ext θ; dsimp only [F']; ring
    rw [heq, intervalIntegral.integral_sub hiG (hiV.const_mul _),
      intervalIntegral.integral_const_mul]
  have hcomplex := hres.2.const_mul (2 * Real.pi : ℂ)⁻¹
  have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hcomplex
  suffices hd : Complex.reCLM ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F' t₀ θ) =
      pairIntegral n t₀ - 2 * t₀ * sinIntegral n t₀ by
    rw [← hd]; exact hreal
  rw [hsplit]
  unfold pairIntegral sinIntegral
  have hrew : (2 * Real.pi : ℂ)⁻¹ * ((∫ θ in (0 : ℝ)..(2 * Real.pi),
      GFun (Complex.exp (I * (θ : ℂ))) t₀ * Complex.exp (-I * (n : ℂ) * (θ : ℂ))) -
      2 * (t₀ : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        VFun (Complex.exp (I * (θ : ℂ))) t₀ * Complex.exp (-I * (n : ℂ) * (θ : ℂ))) =
      ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        GFun (Complex.exp (I * (θ : ℂ))) t₀ * Complex.exp (-I * (n : ℂ) * (θ : ℂ))) -
      ((2 * t₀ : ℝ) : ℂ) * ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        VFun (Complex.exp (I * (θ : ℂ))) t₀ * Complex.exp (-I * (n : ℂ) * (θ : ℂ))) := by
    push_cast; ring
  simp only [Complex.reCLM_apply, hrew, Complex.sub_re, Complex.re_ofReal_mul]

lemma hasDerivAt_sinIntegral (n : ℕ) (t₀ : ℝ) :
    HasDerivAt (sinIntegral n) (2 * t₀ * innerIntegral n t₀) t₀ := by
  let T : ℝ := |t₀| + 1
  have hcont := continuousOn_GUV_pair T
  have hcomp_S : IsCompact (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (-T) T) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨MU, hMU⟩ := hcomp_S.exists_bound_of_continuousOn hcont.2.1
  let F : ℝ → ℝ → ℂ := fun t θ ↦
    VFun (Complex.exp (I * (θ : ℂ))) t * Complex.exp (-I * (n : ℂ) * (θ : ℂ))
  let F' : ℝ → ℝ → ℂ := fun t θ ↦
    (2 * (t : ℂ) * UFun (Complex.exp (I * (θ : ℂ))) t) * Complex.exp (-I * (n : ℂ) * (θ : ℂ))
  have hmem : Ioo (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have huIcc : uIoc (0 : ℝ) (2 * Real.pi) ⊆ Icc (0 : ℝ) (2 * Real.pi) := by
    rw [Set.uIoc_of_le (by positivity)]; exact Ioc_subset_Icc_self
  have ht0 : t₀ ∈ Icc (-T) T := by
    dsimp only [T]; exact ⟨by linarith [neg_abs_le t₀], by linarith [le_abs_self t₀]⟩
  have hF_cont : ∀ t ∈ Icc (-T) T, ContinuousOn (F t) (Icc 0 (2 * Real.pi)) := fun t ht ↦ by
    have hV : ContinuousOn (fun θ : ℝ ↦ VFun (Complex.exp (I * (θ : ℂ))) t) (Icc 0 (2 * Real.pi)) := by
      change ContinuousOn ((fun p : ℝ × ℝ ↦ VFun (Complex.exp (I * (p.1 : ℂ))) p.2) ∘
        (fun θ : ℝ ↦ (θ, t))) (Icc 0 (2 * Real.pi))
      exact hcont.2.2.comp (continuous_id.prodMk continuous_const).continuousOn fun θ hθ ↦ ⟨hθ, ht⟩
    exact hV.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hU0_cont : ContinuousOn (fun θ : ℝ ↦ UFun (Complex.exp (I * (θ : ℂ))) t₀ *
      Complex.exp (-I * (n : ℂ) * (θ : ℂ))) (Icc 0 (2 * Real.pi)) := by
    have hU : ContinuousOn (fun θ : ℝ ↦ UFun (Complex.exp (I * (θ : ℂ))) t₀) (Icc 0 (2 * Real.pi)) := by
      change ContinuousOn ((fun p : ℝ × ℝ ↦ UFun (Complex.exp (I * (p.1 : ℂ))) p.2) ∘
        (fun θ : ℝ ↦ (θ, t₀))) (Icc 0 (2 * Real.pi))
      exact hcont.2.1.comp (continuous_id.prodMk continuous_const).continuousOn fun θ hθ ↦ ⟨hθ, ht0⟩
    exact hU.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hF'_cont : ContinuousOn (F' t₀) (Icc 0 (2 * Real.pi)) := by
    refine (hU0_cont.const_mul (2 * (t₀ : ℂ))).congr fun θ _ ↦ ?_
    dsimp only [F']; ring
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := F') (bound := fun _ ↦ 2 * T * MU) hmem
    (by
      filter_upwards [hmem] with t ht
      have htT : t ∈ Icc (-T) T := by
        dsimp only [T]
        exact ⟨by linarith [ht.1, neg_abs_le t₀], by linarith [ht.2, le_abs_self t₀]⟩
      exact ((hF_cont t htT).mono huIcc).aestronglyMeasurable measurableSet_uIoc)
    (by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
      exact ((hF_cont t₀ ht0).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    ((hF'_cont.mono huIcc).aestronglyMeasurable measurableSet_uIoc)
    (by
      refine Eventually.of_forall fun θ hθ t ht ↦ ?_
      have htT : t ∈ Icc (-T) T := by
        dsimp only [T]
        exact ⟨by linarith [ht.1, neg_abs_le t₀], by linarith [ht.2, le_abs_self t₀]⟩
      have hexp1 : ‖Complex.exp (-I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
        rw [show -I * (n : ℂ) * (θ : ℂ) = (((-(n : ℝ) * θ) : ℝ) : ℂ) * I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      dsimp only [F']
      rw [norm_mul, norm_mul, norm_mul, hexp1, mul_one, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs]
      have h1 := hMU (θ, t) ⟨huIcc hθ, htT⟩
      have ht_abs : |t| ≤ T := abs_le.mpr htT
      have hT_nn : 0 ≤ T := by dsimp only [T]; linarith [abs_nonneg t₀]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ht_abs (by norm_num : (0 : ℝ) ≤ 2)) h1
        (norm_nonneg _) (by linarith))
    intervalIntegrable_const
    (by
      refine Eventually.of_forall fun θ _ t _ ↦ ?_
      exact (hasDerivAt_VFun (norm_exp_I_theta θ) t).mul_const _)
  have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), F' t₀ θ =
      (2 * (t₀ : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), UFun (Complex.exp (I * (θ : ℂ))) t₀ *
        Complex.exp (-I * (n : ℂ) * (θ : ℂ)) := by
    have heq : F' t₀ = fun θ : ℝ ↦ (2 * (t₀ : ℂ)) * (UFun (Complex.exp (I * (θ : ℂ))) t₀ *
        Complex.exp (-I * (n : ℂ) * (θ : ℂ))) := by ext θ; dsimp only [F']; ring
    rw [heq, intervalIntegral.integral_const_mul]
  have hcomplex := hres.2.const_mul (2 * Real.pi : ℂ)⁻¹
  have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hcomplex
  suffices hd : Complex.reCLM ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F' t₀ θ) =
      2 * t₀ * innerIntegral n t₀ by
    rw [← hd]; exact hreal
  rw [hsplit]
  unfold innerIntegral
  have hrew : (2 * Real.pi : ℂ)⁻¹ * (2 * (t₀ : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      UFun (Complex.exp (I * (θ : ℂ))) t₀ * Complex.exp (-I * (n : ℂ) * (θ : ℂ))) =
      ((2 * t₀ : ℝ) : ℂ) * ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        UFun (Complex.exp (I * (θ : ℂ))) t₀ * Complex.exp (-I * (n : ℂ) * (θ : ℂ))) := by
    push_cast; ring
  simp only [Complex.reCLM_apply, hrew, Complex.re_ofReal_mul]

lemma tendsto_neg_infty_projections (n : ℕ) :
    Tendsto (fun R : ℝ ↦ pairIntegral (n + 1) (-R)) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ ↦ innerIntegral n (-R)) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ ↦ sinIntegral n (-R)) atTop (𝓝 0) := by
  obtain ⟨M, hM_nn, hM⟩ := uniform_decay_neg_infty
  have hC_bound : ∃ MC : ℝ, 0 ≤ MC ∧ ∀ lam : ℂ, ‖lam‖ = 1 → ‖Cfac lam‖ ≤ MC ∧ ‖Dfac lam‖ ≤ MC := by
    refine ⟨(Real.exp (Real.pi / 4) + 1) / (Real.pi * Real.exp (-(Real.pi / 16))), by positivity,
      fun lam hlam ↦ ?_⟩
    have hC : ‖Cfac lam‖ ≤ (Real.exp (Real.pi / 4) + 1) / (Real.pi * Real.exp (-(Real.pi / 16))) := by
      unfold Cfac
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_exp]
      have hre1 : ((Real.pi : ℂ) * lam / 4).re ≤ Real.pi / 4 := by
        calc ((Real.pi : ℂ) * lam / 4).re ≤ ‖(Real.pi : ℂ) * lam / 4‖ := Complex.re_le_norm _
          _ = Real.pi / 4 := by
            rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, hlam,
              mul_one, Complex.norm_ofNat]
      have hre2 : -(Real.pi / 16) ≤ ((Real.pi : ℂ) * lam / 16).re := by
        have : |((Real.pi : ℂ) * lam / 16).re| ≤ Real.pi / 16 := by
          calc |((Real.pi : ℂ) * lam / 16).re| ≤ ‖(Real.pi : ℂ) * lam / 16‖ := Complex.abs_re_le_norm _
            _ = Real.pi / 16 := by
              rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, hlam,
                mul_one, Complex.norm_ofNat]
        linarith [(abs_le.mp this).1]
      have hnum : ‖Complex.exp ((Real.pi : ℂ) * lam / 4) - 1‖ ≤ Real.exp (Real.pi / 4) + 1 := by
        calc ‖Complex.exp ((Real.pi : ℂ) * lam / 4) - 1‖
            ≤ ‖Complex.exp ((Real.pi : ℂ) * lam / 4)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = Real.exp ((Real.pi : ℂ) * lam / 4).re + 1 := by rw [Complex.norm_exp, norm_one]
          _ ≤ Real.exp (Real.pi / 4) + 1 := by linarith [Real.exp_le_exp.mpr hre1]
      exact div_le_div₀ (by positivity) hnum (by positivity)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre2) Real.pi_pos.le)
    refine ⟨hC, ?_⟩
    unfold Dfac; rw [norm_div, hlam, div_one]; exact hC
  obtain ⟨MC, hMC_nn, hMC⟩ := hC_bound
  have hpow : Tendsto (fun R : ℝ ↦ R ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hpi_norm : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hlen : |2 * Real.pi - 0| = 2 * Real.pi := by
    rw [sub_zero, abs_of_pos (by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun R : ℝ ↦ MC * M * R ^ (-(1 / 2 : ℝ))) ?_
      (by simpa using hpow.const_mul (MC * M))
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with R hR
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
    unfold pairIntegral
    have h1_int : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 : ℂ) * Complex.exp (-I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ)) = 0 := by
      have h := integral_exp_I_int_mul (-(n + 1 : ℤ))
      rw [if_neg (by omega)] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [one_mul]; congr 1; push_cast; ring
    have hcont := (continuousOn_GUV_pair R).1
    have hG_int : IntervalIntegrable (fun θ : ℝ ↦ GFun (Complex.exp (I * (θ : ℂ))) (-R) *
        Complex.exp (-I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ))) volume 0 (2 * Real.pi) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
      have h1 : ContinuousOn (fun θ : ℝ ↦ GFun (Complex.exp (I * (θ : ℂ))) (-R)) (Icc 0 (2 * Real.pi)) := by
        change ContinuousOn ((fun p : ℝ × ℝ ↦ GFun (Complex.exp (I * (p.1 : ℂ))) p.2) ∘
          (fun θ : ℝ ↦ (θ, -R))) (Icc 0 (2 * Real.pi))
        exact hcont.comp (continuous_id.prodMk continuous_const).continuousOn fun θ hθ ↦
          ⟨hθ, by dsimp; linarith [Set.mem_Ici.mp hR], by dsimp; linarith [Set.mem_Ici.mp hR]⟩
      exact (h1.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hsub : ∫ θ in (0 : ℝ)..(2 * Real.pi), GFun (Complex.exp (I * (θ : ℂ))) (-R) *
        Complex.exp (-I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Cfac (Complex.exp (I * (θ : ℂ))) * uFun (Complex.exp (I * (θ : ℂ))) (-R) *
            utFun (Complex.exp (I * (θ : ℂ))) (-R)) *
            Complex.exp (-I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ)) := by
      have h1i : IntervalIntegrable (fun θ : ℝ ↦ (1 : ℂ) *
          Complex.exp (-I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ))) volume 0 (2 * Real.pi) :=
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
      have := intervalIntegral.integral_sub hG_int h1i
      rw [h1_int, sub_zero] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      unfold GFun; ring
    rw [hsub]
    calc |((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (Cfac (Complex.exp (I * (θ : ℂ))) * uFun (Complex.exp (I * (θ : ℂ))) (-R) *
              utFun (Complex.exp (I * (θ : ℂ))) (-R)) *
              Complex.exp (-I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ))).re|
        ≤ ‖(2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (Cfac (Complex.exp (I * (θ : ℂ))) * uFun (Complex.exp (I * (θ : ℂ))) (-R) *
              utFun (Complex.exp (I * (θ : ℂ))) (-R)) *
              Complex.exp (-I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ))‖ := Complex.abs_re_le_norm _
      _ ≤ (2 * Real.pi)⁻¹ * (MC * M * R ^ (-(1 / 2 : ℝ)) * (2 * Real.pi)) := by
        rw [norm_mul, hpi_norm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hR1 : (1 : ℝ) ≤ R := hR
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := MC * M * R ^ (-(1 / 2 : ℝ)))
          fun θ _ ↦ ?_).trans_eq (by rw [hlen])
        have hexp1 : ‖Complex.exp (-I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ))‖ = 1 := by
          rw [show -I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ) = (((-((n + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) * I by
            push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [norm_mul, hexp1, mul_one, mul_assoc, norm_mul]
        have hdec := (hM _ (norm_exp_I_theta θ) (-R) (by linarith)).1
        rw [neg_neg] at hdec
        calc ‖Cfac (Complex.exp (I * (θ : ℂ)))‖ *
              ‖uFun (Complex.exp (I * (θ : ℂ))) (-R) * utFun (Complex.exp (I * (θ : ℂ))) (-R)‖
            ≤ MC * (M * R ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul (hMC _ (norm_exp_I_theta θ)).1 hdec (norm_nonneg _) hMC_nn
          _ = MC * M * R ^ (-(1 / 2 : ℝ)) := by ring
      _ = MC * M * R ^ (-(1 / 2 : ℝ)) := by field_simp [Real.pi_pos.ne']
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun R : ℝ ↦ 2 * MC * M * R ^ (-(1 / 2 : ℝ))) ?_
      (by simpa using hpow.const_mul (2 * MC * M))
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with R hR
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
    unfold innerIntegral
    calc _ ≤ ‖(2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              UFun (Complex.exp (I * (θ : ℂ))) (-R) * Complex.exp (-I * (n : ℂ) * (θ : ℂ))‖ :=
          Complex.abs_re_le_norm _
      _ ≤ (2 * Real.pi)⁻¹ * (2 * MC * M * R ^ (-(1 / 2 : ℝ)) * (2 * Real.pi)) := by
        rw [norm_mul, hpi_norm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hR1 : (1 : ℝ) ≤ R := hR
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := 2 * MC * M * R ^ (-(1 / 2 : ℝ))) fun θ _ ↦ ?_).trans_eq (by rw [hlen])
        have hexp1 : ‖Complex.exp (-I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
          rw [show -I * (n : ℂ) * (θ : ℂ) = (((-(n : ℝ) * θ) : ℝ) : ℂ) * I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        unfold UFun
        rw [norm_mul, hexp1, mul_one, norm_mul]
        have hdec := hM _ (norm_exp_I_theta θ) (-R) (by linarith)
        rw [neg_neg] at hdec
        have hsum : ‖wtFun (Complex.exp (I * (θ : ℂ))) (-R) * uFun (Complex.exp (I * (θ : ℂ))) (-R) +
            wFun (Complex.exp (I * (θ : ℂ))) (-R) * utFun (Complex.exp (I * (θ : ℂ))) (-R)‖ ≤
            2 * M * R ^ (-(1 / 2 : ℝ)) := by
          have := norm_add_le
            (wtFun (Complex.exp (I * (θ : ℂ))) (-R) * uFun (Complex.exp (I * (θ : ℂ))) (-R))
            (wFun (Complex.exp (I * (θ : ℂ))) (-R) * utFun (Complex.exp (I * (θ : ℂ))) (-R))
          linarith [hdec.2.1, hdec.2.2]
        have hmul := mul_le_mul (hMC _ (norm_exp_I_theta θ)).2 hsum (norm_nonneg _) hMC_nn
        linarith
      _ = 2 * MC * M * R ^ (-(1 / 2 : ℝ)) := by field_simp [Real.pi_pos.ne']
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun R : ℝ ↦ 2 * MC * M * R ^ (-(1 / 2 : ℝ))) ?_
      (by simpa using hpow.const_mul (2 * MC * M))
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with R hR
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
    unfold sinIntegral
    calc _ ≤ ‖(2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              VFun (Complex.exp (I * (θ : ℂ))) (-R) * Complex.exp (-I * (n : ℂ) * (θ : ℂ))‖ :=
          Complex.abs_re_le_norm _
      _ ≤ (2 * Real.pi)⁻¹ * (2 * MC * M * R ^ (-(1 / 2 : ℝ)) * (2 * Real.pi)) := by
        rw [norm_mul, hpi_norm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hR1 : (1 : ℝ) ≤ R := hR
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := 2 * MC * M * R ^ (-(1 / 2 : ℝ))) fun θ _ ↦ ?_).trans_eq (by rw [hlen])
        have hexp1 : ‖Complex.exp (-I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
          rw [show -I * (n : ℂ) * (θ : ℂ) = (((-(n : ℝ) * θ) : ℝ) : ℂ) * I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        unfold VFun
        rw [norm_mul, hexp1, mul_one, norm_mul, norm_mul, Complex.norm_I, mul_one]
        have hdec := hM _ (norm_exp_I_theta θ) (-R) (by linarith)
        rw [neg_neg] at hdec
        have hsub : ‖wtFun (Complex.exp (I * (θ : ℂ))) (-R) * uFun (Complex.exp (I * (θ : ℂ))) (-R) -
            wFun (Complex.exp (I * (θ : ℂ))) (-R) * utFun (Complex.exp (I * (θ : ℂ))) (-R)‖ ≤
            2 * M * R ^ (-(1 / 2 : ℝ)) := by
          have := norm_sub_le
            (wtFun (Complex.exp (I * (θ : ℂ))) (-R) * uFun (Complex.exp (I * (θ : ℂ))) (-R))
            (wFun (Complex.exp (I * (θ : ℂ))) (-R) * utFun (Complex.exp (I * (θ : ℂ))) (-R))
          linarith [hdec.2.1, hdec.2.2]
        have hmul := mul_le_mul (hMC _ (norm_exp_I_theta θ)).2 hsub (norm_nonneg _) hMC_nn
        linarith
      _ = 2 * MC * M * R ^ (-(1 / 2 : ℝ)) := by field_simp [Real.pi_pos.ne']

lemma continuous_pairIntegral (n : ℕ) : Continuous (pairIntegral n) := by
  cases n with
  | zero =>
    have : pairIntegral 0 = fun _ ↦ 1 := funext pairIntegral_zero
    rw [this]; exact continuous_const
  | succ m => exact continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_pairIntegral_succ m t).continuousAt

lemma continuous_innerIntegral (n : ℕ) : Continuous (innerIntegral n) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_innerIntegral n t).continuousAt

lemma hasIntegral_inner (n : ℕ) (t : ℝ) :
    OMA.S_mo_172278.HasIntegralFromNegInfty
      (fun s ↦ Real.cos (t ^ 2 - s ^ 2) * pairIntegral n s) t (innerIntegral n t) := by
  have hcont : Continuous (fun s ↦ Real.cos (t ^ 2 - s ^ 2) * pairIntegral n s) :=
    (Real.continuous_cos.comp (continuous_const.sub (continuous_id.pow 2))).mul
      (continuous_pairIntegral n)
  refine ⟨fun a b ↦ hcont.intervalIntegrable a b, ?_⟩
  let A : ℝ → ℝ := fun s ↦ Real.cos (t ^ 2 - s ^ 2) * innerIntegral n s -
    Real.sin (t ^ 2 - s ^ 2) * sinIntegral n s
  have hderiv : ∀ s : ℝ, HasDerivAt A (Real.cos (t ^ 2 - s ^ 2) * pairIntegral n s) s := fun s ↦ by
    have harg : HasDerivAt (fun x : ℝ ↦ t ^ 2 - x ^ 2) (-(2 * s)) s := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      simpa using hsq.const_sub (t ^ 2)
    have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (t ^ 2 - x ^ 2))
        (-Real.sin (t ^ 2 - s ^ 2) * (-(2 * s))) s := (Real.hasDerivAt_cos _).comp s harg
    have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (t ^ 2 - x ^ 2))
        (Real.cos (t ^ 2 - s ^ 2) * (-(2 * s))) s := (Real.hasDerivAt_sin _).comp s harg
    have h1 := hcos.mul (hasDerivAt_innerIntegral n s)
    have h2 := hsin.mul (hasDerivAt_sinIntegral n s)
    have hder : Real.cos (t ^ 2 - s ^ 2) * pairIntegral n s =
        (-Real.sin (t ^ 2 - s ^ 2) * -(2 * s) * innerIntegral n s +
          Real.cos (t ^ 2 - s ^ 2) * (pairIntegral n s - 2 * s * sinIntegral n s)) -
        (Real.cos (t ^ 2 - s ^ 2) * -(2 * s) * sinIntegral n s +
          Real.sin (t ^ 2 - s ^ 2) * (2 * s * innerIntegral n s)) := by ring
    rw [hder]
    exact h1.sub h2
  have hAt : A t = innerIntegral n t := by
    dsimp only [A]; rw [sub_self, Real.cos_zero, Real.sin_zero]; ring
  have hftc : ∀ R : ℝ, ∫ s in (-R)..t, Real.cos (t ^ 2 - s ^ 2) * pairIntegral n s =
      innerIntegral n t - A (-R) := fun R ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hcont.intervalIntegrable (-R) t), hAt]
  simp_rw [hftc]
  have hA_zero : Tendsto (fun R : ℝ ↦ A (-R)) atTop (𝓝 0) := by
    obtain ⟨_, hI, hJ⟩ := tendsto_neg_infty_projections n
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsum : Tendsto (fun R : ℝ ↦ |innerIntegral n (-R)| + |sinIntegral n (-R)|) atTop (𝓝 0) := by
      simpa using hI.abs.add hJ.abs
    refine squeeze_zero_norm' ?_ hsum
    filter_upwards with R
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
    dsimp only [A]
    calc |Real.cos (t ^ 2 - (-R) ^ 2) * innerIntegral n (-R) -
            Real.sin (t ^ 2 - (-R) ^ 2) * sinIntegral n (-R)|
        ≤ |Real.cos (t ^ 2 - (-R) ^ 2) * innerIntegral n (-R)| +
            |Real.sin (t ^ 2 - (-R) ^ 2) * sinIntegral n (-R)| := abs_sub _ _
      _ = |Real.cos (t ^ 2 - (-R) ^ 2)| * |innerIntegral n (-R)| +
            |Real.sin (t ^ 2 - (-R) ^ 2)| * |sinIntegral n (-R)| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |innerIntegral n (-R)| + 1 * |sinIntegral n (-R)| :=
          add_le_add (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _))
      _ = |innerIntegral n (-R)| + |sinIntegral n (-R)| := by ring
  simpa using tendsto_const_nhds.sub hA_zero

lemma hasIntegral_pair (n : ℕ) (t : ℝ) :
    OMA.S_mo_172278.HasIntegralFromNegInfty (innerIntegral n) t (pairIntegral (n + 1) t) := by
  refine ⟨fun a b ↦ (continuous_innerIntegral n).intervalIntegrable a b, ?_⟩
  have hftc : ∀ R : ℝ, ∫ s in (-R)..t, innerIntegral n s =
      pairIntegral (n + 1) t - pairIntegral (n + 1) (-R) := fun R ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_pairIntegral_succ n s)
      ((continuous_innerIntegral n).intervalIntegrable (-R) t)
  simp_rw [hftc]
  simpa using tendsto_const_nhds.sub (tendsto_neg_infty_projections n).1

lemma integral_exp_circle_coeff (a : ℝ) (n : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp ((a : ℂ) * Complex.exp (I * (θ : ℂ))) * Complex.exp (-I * (n : ℂ) * (θ : ℂ)) =
      (2 * Real.pi : ℂ) * ((a : ℂ) ^ n / (n.factorial : ℂ)) := by
  let f : ℕ → ℝ → ℂ := fun k θ ↦
    ((a : ℂ) ^ k / (k.factorial : ℂ)) * Complex.exp (I * (((k : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ))
  have hsum_pt : ∀ θ : ℝ, HasSum (fun k : ℕ ↦ f k θ)
      (Complex.exp ((a : ℂ) * Complex.exp (I * (θ : ℂ))) * Complex.exp (-I * (n : ℂ) * (θ : ℂ))) := by
    intro θ
    have hexp := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) ((a : ℂ) * Complex.exp (I * (θ : ℂ)))
    rw [← Complex.exp_eq_exp_ℂ] at hexp
    have hmul := hexp.mul_right (Complex.exp (-I * (n : ℂ) * (θ : ℂ)))
    refine hmul.congr_fun fun k ↦ ?_
    dsimp only [f]
    have hexp_mul : Complex.exp (I * (θ : ℂ)) ^ k * Complex.exp (-I * (n : ℂ) * (θ : ℂ)) =
        Complex.exp (I * (((k : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    symm
    calc (((a : ℂ) * Complex.exp (I * (θ : ℂ))) ^ k / (k.factorial : ℂ)) *
            Complex.exp (-I * (n : ℂ) * (θ : ℂ))
        = ((a : ℂ) ^ k / (k.factorial : ℂ)) *
            (Complex.exp (I * (θ : ℂ)) ^ k * Complex.exp (-I * (n : ℂ) * (θ : ℂ))) := by
          rw [mul_pow]; ring
      _ = ((a : ℂ) ^ k / (k.factorial : ℂ)) *
            Complex.exp (I * (((k : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ)) := by
          rw [hexp_mul]
  have hbound : ∀ k : ℕ, ∀ θ ∈ uIoc (0 : ℝ) (2 * Real.pi),
      ‖f k θ‖ ≤ |a| ^ k / (k.factorial : ℝ) := fun k θ _ ↦ by
    dsimp only [f]
    have hexp1 : ‖Complex.exp (I * (((k : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ))‖ = 1 := by
      rw [show I * (((k : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ) =
        (((((k : ℤ) - (n : ℤ)) : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, hexp1, mul_one, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast]
  have hsumm : Summable (fun k : ℕ ↦ |a| ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial |a|
  have hint_tsum : HasSum (fun k : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), f k θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp ((a : ℂ) * Complex.exp (I * (θ : ℂ))) * Complex.exp (-I * (n : ℂ) * (θ : ℂ))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k (_ : ℝ) ↦ |a| ^ k / (k.factorial : ℝ))
      (fun k ↦ (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
      (fun k ↦ Eventually.of_forall fun θ hθ ↦ hbound k θ hθ)
      (Eventually.of_forall fun _ _ ↦ hsumm)
      (by
        change IntervalIntegrable (fun _ : ℝ ↦ ∑' k : ℕ, |a| ^ k / (k.factorial : ℝ)) volume 0 (2 * Real.pi)
        exact intervalIntegrable_const)
      (Eventually.of_forall fun θ _ ↦ hsum_pt θ)
  have hterm : ∀ k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), f k θ =
      if k = n then (2 * Real.pi : ℂ) * ((a : ℂ) ^ n / (n.factorial : ℂ)) else 0 := fun k ↦ by
    dsimp only [f]
    rw [intervalIntegral.integral_const_mul]
    have hcast : ((k : ℤ) : ℂ) - ((n : ℤ) : ℂ) = (((k : ℤ) - (n : ℤ) : ℤ) : ℂ) := by
      push_cast; rfl
    simp_rw [hcast]
    rw [integral_exp_I_int_mul ((k : ℤ) - (n : ℤ))]
    by_cases hkn : k = n
    · subst hkn
      rw [if_pos (by omega), if_pos rfl, mul_comm]
    · rw [if_neg (by omega), if_neg hkn, mul_zero]
  have hsum_single : HasSum (fun k : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), f k θ)
      ((2 * Real.pi : ℂ) * ((a : ℂ) ^ n / (n.factorial : ℂ))) := by
    simp_rw [hterm]
    exact hasSum_ite_eq n _
  exact hint_tsum.unique hsum_single

lemma tendsto_pairIntegral_atTop (n : ℕ) (hn : 0 < n) :
    Tendsto (pairIntegral n) atTop (𝓝 (2 / (n.factorial : ℝ) * (Real.pi / 4) ^ n)) := by
  obtain ⟨⟨MG, hMG_nn, hMG⟩, hlimG⟩ := uniform_asymptotic_pos_infty
  have hint_lim : Tendsto (fun t : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      GFun (Complex.exp (I * (θ : ℂ))) t * Complex.exp (-I * (n : ℂ) * (θ : ℂ)))
      atTop (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (2 * Complex.exp (Real.pi * Complex.exp (I * (θ : ℂ)) / 4) - 1) *
          Complex.exp (-I * (n : ℂ) * (θ : ℂ)))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ MG) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [Ici_mem_atTop (1 : ℝ)] with t ht
      have hcont := (continuousOn_GUV_pair t).1
      have hG1 : ContinuousOn (fun θ : ℝ ↦ GFun (Complex.exp (I * (θ : ℂ))) t) (Icc 0 (2 * Real.pi)) := by
        change ContinuousOn ((fun p : ℝ × ℝ ↦ GFun (Complex.exp (I * (p.1 : ℂ))) p.2) ∘
          (fun θ : ℝ ↦ (θ, t))) (Icc 0 (2 * Real.pi))
        exact hcont.comp (continuous_id.prodMk continuous_const).continuousOn fun θ hθ ↦
          ⟨hθ, by dsimp; linarith [Set.mem_Ici.mp ht], le_rfl⟩
      have hG : ContinuousOn (fun θ : ℝ ↦ GFun (Complex.exp (I * (θ : ℂ))) t *
          Complex.exp (-I * (n : ℂ) * (θ : ℂ))) (Icc 0 (2 * Real.pi)) :=
        hG1.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
      have huIcc : uIoc (0 : ℝ) (2 * Real.pi) ⊆ Icc (0 : ℝ) (2 * Real.pi) := by
        rw [Set.uIoc_of_le (by positivity)]; exact Ioc_subset_Icc_self
      exact (hG.mono huIcc).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [Ici_mem_atTop (1 : ℝ)] with t ht
      refine Eventually.of_forall fun θ _ ↦ ?_
      have hexp1 : ‖Complex.exp (-I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
        rw [show -I * (n : ℂ) * (θ : ℂ) = (((-(n : ℝ) * θ) : ℝ) : ℂ) * I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, hexp1, mul_one]
      exact hMG _ (norm_exp_I_theta θ) t ht
    · refine Eventually.of_forall fun θ _ ↦ ?_
      exact (hlimG _ (norm_exp_I_theta θ)).mul_const _
  have heval : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (2 * Complex.exp (Real.pi * Complex.exp (I * (θ : ℂ)) / 4) - 1) *
        Complex.exp (-I * (n : ℂ) * (θ : ℂ)) =
      (2 * Real.pi : ℂ) * (2 / (n.factorial : ℂ) * ((Real.pi : ℂ) / 4) ^ n) := by
    have h1 : IntervalIntegrable (fun θ : ℝ ↦
        2 * (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.exp (I * (θ : ℂ))) *
          Complex.exp (-I * (n : ℂ) * (θ : ℂ)))) volume 0 (2 * Real.pi) :=
      (continuous_const.mul ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun θ : ℝ ↦
        Complex.exp (-I * (n : ℂ) * (θ : ℂ))) volume 0 (2 * Real.pi) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    have heq : (fun θ : ℝ ↦ (2 * Complex.exp (Real.pi * Complex.exp (I * (θ : ℂ)) / 4) - 1) *
        Complex.exp (-I * (n : ℂ) * (θ : ℂ))) =
        fun θ : ℝ ↦ 2 * (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.exp (I * (θ : ℂ))) *
          Complex.exp (-I * (n : ℂ) * (θ : ℂ))) - Complex.exp (-I * (n : ℂ) * (θ : ℂ)) := by
      ext θ
      have harg : (Real.pi : ℂ) * Complex.exp (I * (θ : ℂ)) / 4 =
          ((Real.pi / 4 : ℝ) : ℂ) * Complex.exp (I * (θ : ℂ)) := by push_cast; ring
      rw [harg]; ring
    rw [heq, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      integral_exp_circle_coeff (Real.pi / 4) n]
    have hzero : ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-I * (n : ℂ) * (θ : ℂ)) = 0 := by
      have h := integral_exp_I_int_mul (-(n : ℤ))
      rw [if_neg (by omega)] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      congr 1; push_cast; ring
    rw [hzero, sub_zero]
    push_cast; ring
  have hcomplex := hint_lim.const_mul (2 * Real.pi : ℂ)⁻¹
  rw [heval] at hcomplex
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hcancel : (2 * Real.pi : ℂ)⁻¹ *
      ((2 * Real.pi : ℂ) * (2 / (n.factorial : ℂ) * ((Real.pi : ℂ) / 4) ^ n)) =
      ((2 / (n.factorial : ℝ) * (Real.pi / 4) ^ n : ℝ) : ℂ) := by
    rw [← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
    push_cast; rfl
  rw [hcancel] at hcomplex
  have hreal := (Complex.reCLM.continuous.tendsto _).comp hcomplex
  have hre_val : Complex.reCLM ((2 / (n.factorial : ℝ) * (Real.pi / 4) ^ n : ℝ) : ℂ) =
      2 / (n.factorial : ℝ) * (Real.pi / 4) ^ n := Complex.ofReal_re _
  rw [hre_val] at hreal
  exact hreal

end KholodenkoSilagadze

theorem OMA.solution : type_of% @OMA.S_mo_172278.main :=
  ⟨KholodenkoSilagadze.pairIntegral, KholodenkoSilagadze.innerIntegral,
    KholodenkoSilagadze.pairIntegral_zero,
    KholodenkoSilagadze.hasIntegral_inner,
    KholodenkoSilagadze.hasIntegral_pair,
    KholodenkoSilagadze.tendsto_pairIntegral_atTop⟩

