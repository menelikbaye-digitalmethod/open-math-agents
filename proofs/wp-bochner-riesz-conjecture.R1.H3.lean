import OMAReductions.R_wp_bochner_riesz_conjecture_R1
import Mathlib

open MeasureTheory Complex Set Filter Topology
open scoped ENNReal NNReal Real

namespace BR3

/-- The integral of `t ^ β * exp (-z t)` over the positive half-line. -/
noncomputable def Fz (β : ℝ) (z : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (β : ℂ) * cexp (-(z * t))

theorem norm_cpow_t {β t : ℝ} (ht : 0 < t) : ‖(t : ℂ) ^ (β : ℂ)‖ = t ^ β := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp

theorem norm_cexp_zt (z : ℂ) (t : ℝ) : ‖cexp (-(z * t))‖ = Real.exp (-(z.re * t)) := by
  rw [Complex.norm_exp]; simp

theorem integrableOn_pow_exp {s b : ℝ} (hs : -1 < s) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ s * Real.exp (-(b * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow hs one_pos hb
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp [Real.rpow_one, neg_mul]

theorem integrable_Fz_integrand {β : ℝ} (hβ : -1 < β) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (β : ℂ) * cexp (-(z * t))) (Ioi 0) := by
  have hb := integrableOn_pow_exp hβ hz
  refine hb.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · exact continuousAt_ofReal_cpow_const t β (Or.inr (ne_of_gt (show (0 : ℝ) < t from ht)))
    · fun_prop
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [norm_mul, norm_cpow_t ht, norm_cexp_zt]

theorem hasDerivAt_Fz {β : ℝ} (hβ : -1 < β) {z₀ : ℂ} (hz : 0 < z₀.re) :
    HasDerivAt (Fz β) (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (β : ℂ) * (-(t : ℂ) * cexp (-(z₀ * t)))) z₀ := by
  set b := z₀.re / 2 with hbdef
  have hb : 0 < b := by positivity
  have hs : Metric.ball z₀ b ∈ 𝓝 z₀ := Metric.ball_mem_nhds _ hb
  have hre : ∀ z ∈ Metric.ball z₀ b, b < z.re := by
    intro z hzb
    rw [Metric.mem_ball, dist_eq_norm] at hzb
    have := Complex.abs_re_le_norm (z - z₀)
    rw [Complex.sub_re] at this
    have h2 := abs_lt.1 (this.trans_lt hzb)
    linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun z (t : ℝ) => (t : ℂ) ^ (β : ℂ) * cexp (-(z * t)))
    (F' := fun z (t : ℝ) => (t : ℂ) ^ (β : ℂ) * (-(t : ℂ) * cexp (-(z * t))))
    (bound := fun t : ℝ => t ^ (β + 1) * Real.exp (-(b * t))) hs ?_ ?_ ?_ ?_ ?_ ?_
  · exact key.2
  · refine Eventually.of_forall (fun z => ?_)
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · exact continuousAt_ofReal_cpow_const t β (Or.inr (ne_of_gt (show (0 : ℝ) < t from ht)))
    · fun_prop
  · exact integrable_Fz_integrand hβ hz
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · exact continuousAt_ofReal_cpow_const t β (Or.inr (ne_of_gt (show (0 : ℝ) < t from ht)))
    · fun_prop
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    intro z hzb
    have ht' : (0 : ℝ) < t := ht
    rw [norm_mul, norm_mul, norm_neg, norm_cpow_t ht', norm_cexp_zt, Complex.norm_real,
      Real.norm_of_nonneg ht'.le, Real.rpow_add ht', Real.rpow_one, mul_assoc]
    gcongr
    have := hre z hzb
    nlinarith
  · exact integrableOn_pow_exp (by linarith) hb
  · refine Eventually.of_forall (fun t z _ => ?_)
    have h1 : HasDerivAt (fun z : ℂ => -(z * t)) (-(t : ℂ)) z :=
      (hasDerivAt_mul_const (t : ℂ)).neg
    have h2 := h1.cexp
    have h3 := h2.const_mul ((t : ℂ) ^ (β : ℂ))
    refine h3.congr_deriv ?_
    ring

theorem differentiableOn_Fz {β : ℝ} (hβ : -1 < β) :
    DifferentiableOn ℂ (Fz β) {z : ℂ | 0 < z.re} :=
  fun z hz => (hasDerivAt_Fz hβ hz).differentiableAt.differentiableWithinAt

theorem slit_of_re_pos {z : ℂ} (hz : 0 < z.re) : 1 / z ∈ slitPlane := by
  left
  rw [one_div, Complex.inv_re]
  apply div_pos hz
  exact Complex.normSq_pos.2 (fun h => by simp [h] at hz)

theorem differentiableOn_G (a : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ => (1 / z) ^ a) {z : ℂ | 0 < z.re} := by
  intro z hz
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.cpow_const
  · exact (differentiableAt_const _).div differentiableAt_id hz0
  · exact slit_of_re_pos hz

theorem Fz_real {β x : ℝ} (hβ : -1 < β) (hx : 0 < x) :
    Fz β x = (1 / (x : ℂ)) ^ ((β : ℂ) + 1) * Gamma (β + 1) := by
  have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (β : ℂ) + 1)
    (by simp; linarith) hx
  rw [Fz]
  convert h using 3
  simp

theorem Fz_eq {β : ℝ} (hβ : -1 < β) {z : ℂ} (hz : 0 < z.re) :
    Fz β z = (1 / z) ^ ((β : ℂ) + 1) * Gamma (β + 1) := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {z : ℂ | 0 < z.re} := convex_halfSpace_re_gt 0
  have hf := (differentiableOn_Fz hβ).analyticOnNhd hU
  have hg := ((differentiableOn_G ((β : ℂ) + 1)).mul (differentiableOn_const (Gamma (β + 1)))).analyticOnNhd hU
  have h1 : (1 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
  refine hf.eqOn_of_preconnected_of_frequently_eq hg hconv.isPreconnected h1 ?_ hz
  -- real points accumulate at 1
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds |>.trans (by simp)
    · refine eventually_nhdsWithin_of_forall (fun x hx => ?_)
      simpa using hx
  have hfr : ∃ᶠ x : ℝ in 𝓝[≠] (1 : ℝ), Fz β x = (1 / (x : ℂ)) ^ ((β : ℂ) + 1) * Gamma (β + 1) := by
    apply Eventually.frequently
    have : ∀ᶠ x : ℝ in 𝓝[≠] (1 : ℝ), 0 < x :=
      nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    exact this.mono (fun x hx => Fz_real hβ hx)
  exact ht.frequently hfr


/-! The bump `ρ` and its transform -/

open scoped FourierTransform ContDiff SchwartzMap

noncomputable def bump : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

noncomputable def ρ (r : ℝ) : ℝ := bump r

theorem ρ_nonneg (r : ℝ) : 0 ≤ ρ r := bump.nonneg

theorem ρ_le_one (r : ℝ) : ρ r ≤ 1 := bump.le_one

theorem ρ_mem {r : ℝ} (h : ρ r ≠ 0) : 1 < r ∧ r < 2 := by
  have : r ∈ Function.support (⇑bump) := h
  rw [bump.support_eq] at this
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at this
  have h2 : bump.rOut = 1 / 2 := rfl
  rw [h2] at this
  constructor <;> linarith [this.1, this.2]

theorem ρ_smooth : ContDiff ℝ ∞ ρ := bump.contDiff

theorem ρ_hcs : HasCompactSupport ρ := bump.hasCompactSupport

theorem ρ_cont : Continuous ρ := ρ_smooth.continuous

theorem ρ_three_halves : ρ (3 / 2) = 1 := bump.one_of_mem_closedBall (by simp; norm_num [bump])

noncomputable def ρC (r : ℝ) : ℂ := (ρ r : ℂ)

theorem ρC_hcs : HasCompactSupport ρC := ρ_hcs.comp_left Complex.ofReal_zero

theorem ρC_smooth : ContDiff ℝ ∞ ρC := Complex.ofRealCLM.contDiff.comp ρ_smooth

noncomputable def ρS : 𝓢(ℝ, ℂ) := ρC_hcs.toSchwartzMap ρC_smooth

theorem ρS_apply (r : ℝ) : ρS r = ρC r := rfl

theorem integrable_ρC : Integrable ρC := ρS.integrable

theorem integrable_ρ : Integrable ρ := ρ_cont.integrable_of_hasCompactSupport ρ_hcs

/-- The transform of `ρ`. -/
noncomputable def ρh (u : ℝ) : ℂ := 𝓕 ρC u

theorem ρh_eq_schwartz (u : ℝ) : ρh u = (𝓕 ρS) u := by
  rw [ρh, SchwartzMap.fourier_coe]; rfl

theorem ρh_eq (u : ℝ) : ρh u = ∫ r : ℝ, cexp (-((2 * π * r * Complex.I) * u)) * ρC r := by
  rw [ρh, Real.fourier_real_eq]
  congr 1; ext r
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  congr 2
  push_cast; ring

theorem continuous_ρh : Continuous ρh := by
  have : ρh = fun u => (𝓕 ρS : 𝓢(ℝ, ℂ)) u := funext ρh_eq_schwartz
  rw [this]; exact (𝓕 ρS : 𝓢(ℝ, ℂ)).continuous

theorem rpow_le_one_add_pow {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) :
    u ^ s ≤ 1 + u ^ (⌈s⌉₊) := by
  rcases le_or_gt u 1 with h | h
  · have : u ^ s ≤ 1 := Real.rpow_le_one hu h hs
    have : 0 ≤ u ^ (⌈s⌉₊) := pow_nonneg hu _
    linarith
  · have h1 : u ^ s ≤ u ^ ((⌈s⌉₊ : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h.le (Nat.le_ceil s)
    rw [Real.rpow_natCast] at h1
    linarith

theorem integrableOn_rpow_ρh {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun u : ℝ => u ^ s * ‖ρh u‖) (Ioi 0) := by
  have h0 := (𝓕 ρS).integrable_pow_mul volume 0
  have hk := (𝓕 ρS).integrable_pow_mul volume (⌈s⌉₊)
  have hsum : Integrable (fun u : ℝ => ‖u‖ ^ 0 * ‖(𝓕 ρS) u‖ + ‖u‖ ^ (⌈s⌉₊) * ‖(𝓕 ρS) u‖) :=
    h0.add hk
  refine (hsum.integrableOn (s := Ioi 0)).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    apply ContinuousAt.continuousWithinAt
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hu))).mul
      continuous_ρh.norm.continuousAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    have hu' : (0 : ℝ) < u := hu
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hu'.le _), ρh_eq_schwartz,
      Real.norm_of_nonneg hu'.le, pow_zero, one_mul, norm_norm]
    have := rpow_le_one_add_pow hu'.le hs
    have hn : 0 ≤ ‖(𝓕 ρS) u‖ := norm_nonneg _
    nlinarith

/-- The constant `I = ∫_0^∞ u^β ρ̂(u) du`. -/
noncomputable def Iβ (β : ℝ) : ℂ := ∫ u in Ioi (0 : ℝ), ((u ^ β : ℝ) : ℂ) * ρh u

/-- Abel-regularised version. -/
noncomputable def Iε (β ε : ℝ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), ((u ^ β : ℝ) : ℂ) * cexp (-(ε * u)) * ρh u

theorem tendsto_Iε {β : ℝ} (hβ : 0 ≤ β) : Tendsto (Iε β) (𝓝[>] 0) (𝓝 (Iβ β)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun u => u ^ β * ‖ρh u‖)
  · refine Eventually.of_forall (fun ε => ?_)
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    apply ContinuousAt.continuousWithinAt
    refine ContinuousAt.mul (ContinuousAt.mul ?_ (by fun_prop)) continuous_ρh.continuousAt
    exact Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hu)))
  · refine eventually_nhdsWithin_of_forall (fun ε hε => ?_)
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    have hu' : (0 : ℝ) < u := hu
    have hε' : (0 : ℝ) < ε := hε
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu'.le _)]
    have : ‖cexp (-(ε * u))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      apply Real.exp_le_one_iff.2
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      nlinarith
    have h1 : 0 ≤ u ^ β := Real.rpow_nonneg hu'.le _
    calc u ^ β * ‖cexp (-(ε * u))‖ * ‖ρh u‖ ≤ u ^ β * 1 * ‖ρh u‖ := by gcongr
      _ = u ^ β * ‖ρh u‖ := by ring
  · exact integrableOn_rpow_ρh hβ
  · refine Eventually.of_forall (fun u => ?_)
    have : Tendsto (fun ε : ℝ => ((u ^ β : ℝ) : ℂ) * cexp (-(ε * u)) * ρh u) (𝓝 0)
        (𝓝 (((u ^ β : ℝ) : ℂ) * cexp (-((0 : ℝ) * u)) * ρh u)) := by
      apply Continuous.tendsto
      fun_prop
    simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds


theorem norm_cexp_I_mul (c u : ℝ) : ‖cexp (-((c * Complex.I) * u))‖ = 1 := by
  rw [Complex.norm_exp]; simp

/-- Swapping integrals: the regularised integral via `Fz`. -/
theorem Iε_eq {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    Iε β ε = ∫ r : ℝ, ρC r * Fz β (ε + 2 * π * r * Complex.I) := by
  set f : ℝ → ℝ → ℂ := fun u r =>
    ((u ^ β : ℝ) : ℂ) * cexp (-(ε * u)) * (cexp (-((2 * π * r * Complex.I) * u)) * ρC r) with hf
  have h1 : Iε β ε = ∫ u in Ioi (0 : ℝ), ∫ r : ℝ, f u r := by
    rw [Iε]
    congr 1; ext u
    rw [ρh_eq, ← MeasureTheory.integral_const_mul]
  have hb : IntegrableOn (fun u : ℝ => |u ^ β| * Real.exp (-(ε * u))) (Ioi 0) := by
    refine (integrableOn_pow_exp (s := β) (by linarith) hε).congr_fun (fun u hu => ?_) measurableSet_Ioi
    show u ^ β * _ = _
    rw [abs_of_nonneg (Real.rpow_nonneg (le_of_lt hu) _)]
  have hint : Integrable (Function.uncurry f) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hp := Integrable.mul_prod (L := ℝ) hb integrable_ρ
    refine hp.mono' ?_ (Eventually.of_forall fun z => ?_)
    · apply Continuous.aestronglyMeasurable
      simp only [hf, Function.uncurry_def]
      have hr : Continuous fun z : ℝ × ℝ => z.1 ^ β := (Real.continuous_rpow_const hβ.le).comp continuous_fst
      have hρ : Continuous fun z : ℝ × ℝ => ρC z.2 :=
        (Complex.continuous_ofReal.comp ρ_cont).comp continuous_snd
      fun_prop
    · obtain ⟨u, r⟩ := z
      simp only [hf, Function.uncurry_apply_pair, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_cexp_I_mul, one_mul, ρC]
      have hn : ‖cexp (-(2 * ↑π * ↑r * Complex.I * ↑u))‖ = 1 := by rw [Complex.norm_exp]; simp
      rw [hn, one_mul]
      have hn2 : ‖cexp (-(↑ε * ↑u))‖ = Real.exp (-(ε * u)) := by rw [Complex.norm_exp]; simp
      rw [hn2, abs_of_nonneg (ρ_nonneg r)]
  rw [h1, integral_integral_swap hint]
  congr 1; ext r
  have hre : 0 < ((ε : ℂ) + 2 * π * r * Complex.I).re := by simpa using hε
  rw [Fz, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
  have hu' : (0 : ℝ) ≤ u := le_of_lt hu
  simp only [hf]
  rw [Complex.ofReal_cpow hu']
  have : cexp (-(ε * u)) * cexp (-((2 * π * r * Complex.I) * u)) =
      cexp (-(((ε : ℂ) + 2 * π * r * Complex.I) * u)) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc (u : ℂ) ^ (β : ℂ) * cexp (-(ε * u)) * (cexp (-((2 * π * r * Complex.I) * u)) * ρC r)
      = ρC r * ((u : ℂ) ^ (β : ℂ) * (cexp (-(ε * u)) * cexp (-((2 * π * r * Complex.I) * u)))) := by
        ring
    _ = _ := by rw [this]

/-- the limit integrand -/
noncomputable def Lz (β : ℝ) (z : ℂ) : ℂ := (1 / z) ^ ((β : ℂ) + 1)

theorem norm_Lz_le {β ε r : ℝ} (hβ : 0 < β) (hr : 1 < r) :
    ‖Lz β (ε + 2 * π * r * Complex.I)‖ ≤ 1 := by
  set z : ℂ := ε + 2 * π * r * Complex.I
  have him : z.im = 2 * π * r := by simp [z]
  have hz : 1 < ‖z‖ := by
    have := Complex.abs_im_le_norm z
    rw [him, abs_of_pos (by positivity)] at this
    have : (1 : ℝ) < 2 * π * r := by nlinarith [Real.pi_gt_three]
    linarith
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; linarith
  rw [Lz, Complex.norm_cpow_of_ne_zero (one_div_ne_zero hz0)]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.add_im, Complex.ofReal_im,
    Complex.one_im, add_zero, mul_zero, Real.exp_zero, div_one]
  apply Real.rpow_le_one (norm_nonneg _)
  · rw [norm_div, norm_one]
    exact (div_le_one (by linarith)).2 hz.le
  · linarith

theorem tendsto_Lint {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun ε : ℝ => ∫ r : ℝ, ρC r * Lz β (ε + 2 * π * r * Complex.I)) (𝓝[>] 0)
      (𝓝 (∫ r : ℝ, ρC r * Lz β (2 * π * r * Complex.I))) := by
  apply tendsto_integral_filter_of_dominated_convergence ρ
  · refine Eventually.of_forall (fun ε => ?_)
    -- measurability: the integrand vanishes off (1,2) and is continuous on it
    have hmeas : Measurable fun r : ℝ => ρC r * Lz β (ε + 2 * π * r * Complex.I) := by
      have := ρ_cont.measurable
      unfold Lz ρC
      fun_prop
    exact hmeas.aestronglyMeasurable
  · refine Eventually.of_forall (fun ε => Eventually.of_forall fun r => ?_)
    by_cases h : ρ r = 0
    · simp [ρC, h]
    · rw [norm_mul, ρC, Complex.norm_real, Real.norm_of_nonneg (ρ_nonneg r)]
      have := norm_Lz_le (ε := ε) hβ (ρ_mem h).1
      have := ρ_nonneg r
      nlinarith
  · exact integrable_ρ
  · refine Eventually.of_forall (fun r => ?_)
    by_cases h : ρ r = 0
    · simp [ρC, h]
    · have hr := (ρ_mem h).1
      apply Tendsto.const_mul
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      have hz0 : (2 * π * r * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero]; linarith
      have hslit : 1 / (2 * π * r * Complex.I : ℂ) ∈ slitPlane := by
        rw [mem_slitPlane_iff]; right
        rw [one_div, Complex.inv_im]
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
        have : 0 < π * r := by positivity
        field_simp
        simp [Complex.normSq_apply]
        positivity
      have hc : ContinuousAt (fun ε : ℝ => 1 / ((ε : ℂ) + 2 * π * r * Complex.I)) 0 := by
        apply ContinuousAt.div continuousAt_const (by fun_prop)
        simpa using hz0
      have := (continuousAt_cpow_const (b := (β : ℂ) + 1) (by simpa using hslit)).comp hc
      simpa [Lz, Function.comp_def] using this.tendsto

theorem cpow_ofReal_mul {x : ℝ} (hx : 0 < x) {w : ℂ} (hw : w ≠ 0) (a : ℂ) :
    ((x : ℂ) * w) ^ a = (x : ℂ) ^ a * w ^ a := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hx0 hw), Complex.log_ofReal_mul hx hw,
    Complex.cpow_def_of_ne_zero hx0, Complex.cpow_def_of_ne_zero hw, ← Complex.exp_add,
    Complex.ofReal_log hx.le]
  congr 1; ring

theorem Lint_ne_zero {β : ℝ} (hβ : 0 < β) :
    (∫ r : ℝ, ρC r * Lz β (2 * π * r * Complex.I)) ≠ 0 := by
  set a : ℝ := β + 1
  set g : ℝ → ℝ := fun r => ρ r * (1 / (2 * π * r)) ^ a with hg
  have hpt : ∀ r, ρC r * Lz β (2 * π * r * Complex.I) = (-Complex.I) ^ ((β : ℂ) + 1) * (g r : ℂ) := by
    intro r
    by_cases h : ρ r = 0
    · simp [ρC, h, hg]
    · have hr : 0 < r := by linarith [(ρ_mem h).1]
      have hx : 0 < 1 / (2 * π * r) := by positivity
      have e : 1 / (2 * π * r * Complex.I : ℂ) = ((1 / (2 * π * r) : ℝ) : ℂ) * (-Complex.I) := by
        push_cast
        field_simp
        rw [Complex.I_sq]; ring
      rw [Lz, e, cpow_ofReal_mul hx (by simp)]
      rw [show ((β : ℂ) + 1) = ((β + 1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hx.le]
      simp only [ρC, hg, a]
      push_cast
      ring
  have hgnn : ∀ r, 0 ≤ g r := by
    intro r
    by_cases h : ρ r = 0
    · simp [hg, h]
    · have hr : 0 < r := by linarith [(ρ_mem h).1]
      exact mul_nonneg (ρ_nonneg r) (Real.rpow_nonneg (by positivity) _)
  have hgle : ∀ r, g r ≤ ρ r := by
    intro r
    by_cases h : ρ r = 0
    · simp [hg, h]
    · have hr : 1 < r := (ρ_mem h).1
      have h1 : (1 / (2 * π * r)) ^ a ≤ 1 := by
        apply Real.rpow_le_one (by positivity) _ (by positivity)
        rw [div_le_one (by positivity)]
        nlinarith [Real.pi_gt_three]
      have := ρ_nonneg r
      simp only [hg]; nlinarith
  have hgint : Integrable g := by
    refine integrable_ρ.mono' ?_ (Eventually.of_forall fun r => ?_)
    · have : Measurable g := by have := ρ_cont.measurable; simp only [hg]; fun_prop
      exact this.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hgnn r)]; exact hgle r
  have hpos : 0 < ∫ r, g r := by
    rw [integral_pos_iff_support_of_nonneg hgnn hgint]
    have hsub : Ioo (5 / 4 : ℝ) (7 / 4) ⊆ Function.support g := by
      intro r hr
      have hρ : ρ r = 1 := bump.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        have hrin : bump.rIn = 1 / 4 := rfl
        rw [hrin]
        constructor <;> linarith [hr.1, hr.2])
      simp only [Function.mem_support, hg, hρ, one_mul]
      have : 0 < r := by linarith [hr.1]
      exact (Real.rpow_pos_of_pos (by positivity) _).ne'
    calc (0 : ℝ≥0∞) < volume (Ioo (5 / 4 : ℝ) (7 / 4)) := by simp; norm_num
      _ ≤ _ := measure_mono hsub
  rw [show (fun r => ρC r * Lz β (2 * π * r * Complex.I)) = fun r => (-Complex.I) ^ ((β : ℂ) + 1) * (g r : ℂ)
    from funext hpt, MeasureTheory.integral_const_mul, integral_complex_ofReal]
  apply mul_ne_zero
  · rw [Ne, Complex.cpow_eq_zero_iff]; simp
  · exact_mod_cast hpos.ne'

theorem Iβ_eq {β : ℝ} (hβ : 0 < β) :
    Iβ β = Complex.Gamma (β + 1) * ∫ r : ℝ, ρC r * Lz β (2 * π * r * Complex.I) := by
  have h1 := tendsto_Iε hβ.le
  have h2 : Tendsto (Iε β) (𝓝[>] 0)
      (𝓝 (Complex.Gamma (β + 1) * ∫ r : ℝ, ρC r * Lz β (2 * π * r * Complex.I))) := by
    have := (tendsto_Lint hβ).const_mul (Complex.Gamma (β + 1))
    refine this.congr' (eventually_nhdsWithin_of_forall fun ε hε => ?_)
    rw [Iε_eq hβ hε, ← MeasureTheory.integral_const_mul]
    congr 1; ext r
    have hre : 0 < ((ε : ℂ) + 2 * π * r * Complex.I).re := by simpa using hε
    rw [Fz_eq (by linarith) hre, Lz]; ring
  exact tendsto_nhds_unique h1 h2

theorem Iβ_ne_zero {β : ℝ} (hβ : 0 < β) : Iβ β ≠ 0 := by
  rw [Iβ_eq hβ]
  apply mul_ne_zero
  · apply Complex.Gamma_ne_zero_of_re_pos; simp; linarith
  · exact Lint_ne_zero hβ


/-! The one-dimensional profile and its weighted average -/

/-- `(1 - t²)_+ ^ β` -/
noncomputable def hfun (β t : ℝ) : ℝ := (max (1 - t ^ 2) 0) ^ β

theorem hfun_nonneg (β t : ℝ) : 0 ≤ hfun β t := Real.rpow_nonneg (le_max_right _ _) _

theorem hfun_le_one {β : ℝ} (hβ : 0 < β) (t : ℝ) : hfun β t ≤ 1 := by
  apply Real.rpow_le_one (le_max_right _ _) _ hβ.le
  apply max_le _ zero_le_one
  nlinarith [sq_nonneg t]

theorem hfun_zero {β t : ℝ} (hβ : 0 < β) (ht : 1 ≤ |t|) : hfun β t = 0 := by
  rw [hfun, max_eq_right, Real.zero_rpow hβ.ne']
  have : 1 ≤ t ^ 2 := by
    have := sq_abs t
    nlinarith
  linarith

theorem continuous_hfun {β : ℝ} (hβ : 0 < β) : Continuous (hfun β) :=
  (Real.continuous_rpow_const hβ.le).comp (by fun_prop)

theorem hfun_hcs {β : ℝ} (hβ : 0 < β) : HasCompactSupport (hfun β) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
  intro t ht
  apply hfun_zero hβ
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

theorem integrable_hfun {β : ℝ} (hβ : 0 < β) : Integrable (hfun β) :=
  (continuous_hfun hβ).integrable_of_hasCompactSupport (hfun_hcs hβ)

/-- `G(r) = ∫ (1-t²)_+^β e^{2πirt} dt`. -/
noncomputable def Gβ (β r : ℝ) : ℂ :=
  ∫ t : ℝ, cexp (2 * π * r * t * Complex.I) * (hfun β t : ℂ)

/-- The weighted average against `e^{-2πir} ρ(r/R)`. -/
noncomputable def Qβ (β R : ℝ) : ℂ :=
  ∫ r : ℝ, Gβ β r * (cexp (-(2 * π * r * Complex.I)) * ρC (r / R))

theorem Qβ_eq {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) :
    Qβ β R = ∫ u : ℝ, (hfun β (1 - u / R) : ℂ) * ρh u := by
  -- swap the integrals
  set F : ℝ → ℝ → ℂ := fun r t =>
    cexp (2 * π * r * t * Complex.I) * (hfun β t : ℂ) * (cexp (-(2 * π * r * Complex.I)) * ρC (r / R))
    with hF
  have hint : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hρR : Integrable (fun r : ℝ => ρ (r / R)) := by
      simpa [div_eq_mul_inv, mul_comm] using integrable_ρ.comp_mul_left' (inv_ne_zero hR.ne')
    have hp := Integrable.mul_prod (L := ℝ) hρR (integrable_hfun hβ)
    refine hp.mono' ?_ (Eventually.of_forall fun z => ?_)
    · apply Continuous.aestronglyMeasurable
      simp only [hF, Function.uncurry_def, ρC]
      have h1 := continuous_hfun hβ
      have h2 := ρ_cont
      fun_prop
    · obtain ⟨r, t⟩ := z
      simp only [hF, Function.uncurry_apply_pair, norm_mul, Complex.norm_real, ρC]
      have e1 : ‖cexp (2 * π * r * t * Complex.I)‖ = 1 := by
        rw [Complex.norm_exp]; simp
      have e2 : ‖cexp (-(2 * π * r * Complex.I))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [e1, e2, Real.norm_of_nonneg (hfun_nonneg _ _), Real.norm_of_nonneg (ρ_nonneg _)]
      ring_nf; rfl
  have h1 : Qβ β R = ∫ r : ℝ, ∫ t : ℝ, F r t := by
    rw [Qβ]; congr 1; ext r
    rw [Gβ, ← MeasureTheory.integral_mul_const]
  rw [h1, integral_integral_swap hint]
  -- inner integral in r
  have h2 : ∀ t : ℝ, ∫ r : ℝ, F r t = (hfun β t : ℂ) * (R * ρh (R * (1 - t))) := by
    intro t
    have e : ∀ r : ℝ, F r t = (hfun β t : ℂ) *
        (fun v : ℝ => cexp (-((2 * π * v * Complex.I) * (R * (1 - t)))) * ρC v) (R⁻¹ * r) := by
      intro r
      simp only [hF]
      have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
      rw [show r / R = R⁻¹ * r by ring]
      have : cexp (2 * π * r * t * Complex.I) * cexp (-(2 * π * r * Complex.I)) =
          cexp (-((2 * π * ((R⁻¹ * r : ℝ) : ℂ) * Complex.I) * (R * (1 - t)))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; field_simp; ring
      calc cexp (2 * π * r * t * Complex.I) * (hfun β t : ℂ) *
            (cexp (-(2 * π * r * Complex.I)) * ρC (R⁻¹ * r))
          = (hfun β t : ℂ) * ((cexp (2 * π * r * t * Complex.I) * cexp (-(2 * π * r * Complex.I))) *
            ρC (R⁻¹ * r)) := by ring
        _ = _ := by rw [this]
    simp_rw [e]
    have hc := Measure.integral_comp_inv_mul_left
      (fun v : ℝ => cexp (-((2 * π * v * Complex.I) * (R * (1 - t)))) * ρC v) R
    rw [MeasureTheory.integral_const_mul, hc, abs_of_pos hR, ρh_eq (R * (1 - t)), Complex.real_smul]
    push_cast; rfl
  simp_rw [h2]
  -- substitution t = 1 - u / R
  have h3 : ∫ t : ℝ, (hfun β t : ℂ) * (R * ρh (R * (1 - t))) =
      ∫ u : ℝ, (hfun β (1 - u) : ℂ) * (R * ρh (R * u)) := by
    rw [← integral_sub_left_eq_self _ volume 1]
    congr 1; ext u; congr 3; ring
  rw [h3]
  have h4 := Measure.integral_comp_inv_mul_left
    (fun u : ℝ => (hfun β (1 - u) : ℂ) * (R * ρh (R * u))) R
  rw [abs_of_pos hR] at h4
  have h5 : ∫ u : ℝ, (hfun β (1 - u) : ℂ) * (R * ρh (R * u)) =
      R⁻¹ • ∫ u : ℝ, (hfun β (1 - R⁻¹ * u) : ℂ) * (R * ρh (R * (R⁻¹ * u))) := by
    rw [h4, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  rw [h5, ← integral_smul]
  congr 1; ext u
  rw [Complex.real_smul, show R * (R⁻¹ * u) = u by field_simp, show 1 - R⁻¹ * u = 1 - u / R by ring]
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  push_cast
  field_simp

/-- The pointwise comparison with the endpoint model. -/
noncomputable def Cβ (β : ℝ) : ℝ := 2 ^ β * max β 1 + 1 + 4 ^ β

theorem one_sub_rpow_le {β x : ℝ} (hβ : 0 < β) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - (1 - x) ^ β ≤ max β 1 * x := by
  rcases le_or_gt 1 β with h | h
  · have := one_add_mul_self_le_rpow_one_add (s := -x) (by linarith) h
    rw [show 1 + -x = 1 - x by ring] at this
    have : β ≤ max β 1 := le_max_left _ _
    nlinarith
  · rcases eq_or_lt_of_le hx1 with h1 | h1
    · subst h1; simp [Real.zero_rpow hβ.ne']
    · have := Real.rpow_le_rpow_of_exponent_ge (x := 1 - x) (by linarith) (by linarith) h.le
      rw [Real.rpow_one] at this
      have : 1 ≤ max β 1 := le_max_right _ _
      nlinarith

theorem diff_bound {β v : ℝ} (hβ : 0 < β) (hv : 0 < v) :
    |hfun β (1 - v) - (2 * v) ^ β| ≤ Cβ β * v ^ (β + 1) := by
  have h2b : 0 < (2 : ℝ) ^ β := by positivity
  have h4b : 0 < (4 : ℝ) ^ β := by positivity
  have hvb : 0 < v ^ (β + 1) := by positivity
  have hm : 1 ≤ max β 1 := le_max_right _ _
  have hbase : 1 - (1 - v) ^ 2 = v * (2 - v) := by ring
  have hv1 : v ^ (β + 1) = v ^ β * v := by rw [Real.rpow_add hv, Real.rpow_one]
  rcases le_or_gt v 1 with h1 | h1
  · -- 0 < v ≤ 1
    have hpos : 0 ≤ v * (2 - v) := by nlinarith
    have hh : hfun β (1 - v) = v ^ β * (2 - v) ^ β := by
      rw [hfun, hbase, max_eq_left hpos, Real.mul_rpow hv.le (by linarith)]
    have h2v : (2 - v) ^ β = 2 ^ β * (1 - v / 2) ^ β := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]; congr 1; ring
    have hb := one_sub_rpow_le hβ (x := v / 2) (by linarith) (by linarith)
    have hle : (1 - v / 2) ^ β ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hβ.le
    rw [hh, h2v, Real.mul_rpow (by norm_num) hv.le]
    have hvβ : 0 < v ^ β := by positivity
    have h3 : 2 ^ β * (1 - v / 2) ^ β ≤ 2 ^ β := by nlinarith
    have h3' := mul_le_mul_of_nonneg_left h3 hvβ.le
    rw [abs_of_nonpos (by linarith)]
    have : v ^ β * 2 ^ β * (1 - (1 - v / 2) ^ β) ≤ v ^ β * 2 ^ β * (max β 1 * (v / 2)) := by
      apply mul_le_mul_of_nonneg_left hb; positivity
    have hC : 2 ^ β * max β 1 ≤ Cβ β := by rw [Cβ]; linarith
    calc -(v ^ β * (2 ^ β * (1 - v / 2) ^ β) - 2 ^ β * v ^ β)
        = v ^ β * 2 ^ β * (1 - (1 - v / 2) ^ β) := by ring
      _ ≤ v ^ β * 2 ^ β * (max β 1 * (v / 2)) := this
      _ ≤ (2 ^ β * max β 1) * v ^ (β + 1) := by
        rw [hv1]; nlinarith [mul_pos hvβ h2b, hv.le]
      _ ≤ Cβ β * v ^ (β + 1) := by gcongr
  · rcases le_or_gt v 2 with h2 | h2
    · -- 1 < v ≤ 2
      have hh0 := hfun_nonneg β (1 - v)
      have hh1 := hfun_le_one hβ (1 - v)
      have h2v : (2 * v) ^ β ≤ 4 ^ β := Real.rpow_le_rpow (by linarith) (by linarith) hβ.le
      have h2v0 : 0 ≤ (2 * v) ^ β := Real.rpow_nonneg (by linarith) _
      have hvb1 : 1 ≤ v ^ (β + 1) := Real.one_le_rpow h1.le (by linarith)
      have : |hfun β (1 - v) - (2 * v) ^ β| ≤ 1 + 4 ^ β := by
        rw [abs_le]; constructor <;> linarith
      have hC : 1 + 4 ^ β ≤ Cβ β := by rw [Cβ]; nlinarith
      nlinarith
    · -- v > 2
      have hh : hfun β (1 - v) = 0 := by
        apply hfun_zero hβ; rw [abs_of_neg (by linarith)]; linarith
      rw [hh, zero_sub, abs_neg, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
        Real.mul_rpow (by norm_num) hv.le]
      have hvb' : v ^ β ≤ v ^ (β + 1) := by
        rw [hv1]; have : 0 < v ^ β := by positivity
        nlinarith
      have hC : 2 ^ β ≤ Cβ β := by rw [Cβ]; nlinarith
      calc 2 ^ β * v ^ β ≤ 2 ^ β * v ^ (β + 1) := by gcongr
        _ ≤ Cβ β * v ^ (β + 1) := by gcongr

noncomputable def Jβ (β : ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), u ^ (β + 1) * ‖ρh u‖

theorem Qβ_main {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) :
    ‖Qβ β R - ((2 ^ β * R ^ (-β) : ℝ) : ℂ) * Iβ β‖ ≤ Cβ β * Jβ β * R ^ (-(β + 1)) := by
  have hz : ∀ u : ℝ, u ∉ Ioi (0 : ℝ) → (hfun β (1 - u / R) : ℂ) * ρh u = 0 := by
    intro u hu
    rw [Set.mem_Ioi, not_lt] at hu
    have : hfun β (1 - u / R) = 0 := by
      apply hfun_zero hβ
      have : u / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu hR.le
      rw [abs_of_pos (by linarith)]; linarith
    simp [this]
  rw [Qβ_eq hβ hR, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz, Iβ,
    ← MeasureTheory.integral_const_mul]
  have hA : IntegrableOn (fun u : ℝ => (hfun β (1 - u / R) : ℂ) * ρh u) (Ioi 0) := by
    have hρ : Integrable ρh := by
      have : ρh = fun u => (𝓕 ρS : 𝓢(ℝ, ℂ)) u := funext ρh_eq_schwartz
      rw [this]; exact (𝓕 ρS : 𝓢(ℝ, ℂ)).integrable
    refine (hρ.norm.restrict (s := Ioi 0)).mono' ?_ (Eventually.of_forall fun u => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have := continuous_hfun hβ
      have := continuous_ρh
      fun_prop
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hfun_nonneg _ _)]
      have := hfun_le_one hβ (1 - u / R)
      have := norm_nonneg (ρh u)
      nlinarith
  have hB : IntegrableOn (fun u : ℝ => ((2 ^ β * R ^ (-β) : ℝ) : ℂ) * (((u ^ β : ℝ) : ℂ) * ρh u))
      (Ioi 0) := by
    refine ((integrableOn_rpow_ρh hβ.le).const_mul (2 ^ β * R ^ (-β))).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro u hu
      apply ContinuousAt.continuousWithinAt
      refine continuousAt_const.mul (ContinuousAt.mul ?_ continuous_ρh.continuousAt)
      exact Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hu)))
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
      have hu' : (0 : ℝ) < u := hu
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_nonneg hu'.le _), mul_assoc]
  rw [← integral_sub hA hB]
  have hC : IntegrableOn (fun u : ℝ => Cβ β * R ^ (-(β + 1)) * (u ^ (β + 1) * ‖ρh u‖)) (Ioi 0) :=
    (integrableOn_rpow_ρh (by linarith)).const_mul _
  calc ‖∫ u in Ioi (0 : ℝ), ((hfun β (1 - u / R) : ℂ) * ρh u -
        ((2 ^ β * R ^ (-β) : ℝ) : ℂ) * (((u ^ β : ℝ) : ℂ) * ρh u))‖
      ≤ ∫ u in Ioi (0 : ℝ), Cβ β * R ^ (-(β + 1)) * (u ^ (β + 1) * ‖ρh u‖) := by
        apply norm_integral_le_of_norm_le hC
        refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
        have hu' : (0 : ℝ) < u := hu
        have hv : 0 < u / R := div_pos hu' hR
        have hdb := diff_bound hβ hv
        have e : (hfun β (1 - u / R) : ℂ) * ρh u -
            ((2 ^ β * R ^ (-β) : ℝ) : ℂ) * (((u ^ β : ℝ) : ℂ) * ρh u) =
            ((hfun β (1 - u / R) - (2 * (u / R)) ^ β : ℝ) : ℂ) * ρh u := by
          have : (2 * (u / R)) ^ β = 2 ^ β * R ^ (-β) * u ^ β := by
            rw [Real.mul_rpow (by norm_num) hv.le, Real.div_rpow hu'.le hR.le, Real.rpow_neg hR.le]
            field_simp
          rw [this]; push_cast; ring
        rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have e2 : (u / R) ^ (β + 1) = R ^ (-(β + 1)) * u ^ (β + 1) := by
          rw [Real.div_rpow hu'.le hR.le, Real.rpow_neg hR.le]; field_simp
        rw [e2] at hdb
        have := norm_nonneg (ρh u)
        calc |hfun β (1 - u / R) - (2 * (u / R)) ^ β| * ‖ρh u‖
            ≤ Cβ β * (R ^ (-(β + 1)) * u ^ (β + 1)) * ‖ρh u‖ := by gcongr
          _ = _ := by ring
    _ = Cβ β * Jβ β * R ^ (-(β + 1)) := by
        rw [MeasureTheory.integral_const_mul, Jβ]; ring

/-! Radial structure of the kernel -/

abbrev Ek (k : ℕ) := EuclideanSpace ℝ (Fin (k + 1))

noncomputable def mfun {k : ℕ} (δ : ℝ) (ξ : Ek k) : ℂ := (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ)

noncomputable def Kfun {k : ℕ} (δ : ℝ) : Ek k → ℂ := 𝓕⁻ (mfun (k := k) δ)

/-- the slice constant -/
noncomputable def cK (k : ℕ) (δ : ℝ) : ℝ := ∫ w : Fin k → ℝ, (max (1 - ∑ i, w i ^ 2) 0) ^ δ

theorem Kfun_comp {k : ℕ} (δ : ℝ) (A : Ek k ≃ₗᵢ[ℝ] Ek k) (x : Ek k) :
    Kfun δ (A x) = Kfun δ x := by
  have h : mfun (k := k) δ ∘ A = mfun δ := by
    ext ξ; simp [mfun, LinearIsometryEquiv.norm_map]
  rw [Kfun, ← Real.fourierInv_comp_linearIsometry, h]

noncomputable def e0 (k : ℕ) : Ek k := EuclideanSpace.single 0 (1 : ℝ)

theorem Kfun_norm {k : ℕ} (δ : ℝ) (x : Ek k) : Kfun δ x = Kfun δ (‖x‖ • e0 k) := by
  have hn : ‖‖x‖ • e0 k‖ = ‖x‖ := by
    simp [e0, norm_smul]
  have := Submodule.reflection_sub hn
  conv_lhs => rw [← this]
  rw [Kfun_comp]

theorem norm_sq_toLp {k : ℕ} (y : Fin (k + 1) → ℝ) :
    ‖(WithLp.toLp 2 y : Ek k)‖ ^ 2 = ∑ i, y i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
  simp

theorem Kfun_e0 {k : ℕ} (δ r : ℝ) :
    Kfun δ (r • e0 k) = ∫ y : Fin (k + 1) → ℝ,
      cexp (2 * π * r * y 0 * Complex.I) * (((max (1 - ∑ i, y i ^ 2) 0) ^ δ : ℝ) : ℂ) := by
  rw [Kfun, Real.fourierInv_eq']
  rw [← (PiLp.volume_preserving_toLp (Fin (k + 1))).integral_comp
    (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).measurableEmbedding]
  congr 1; ext y
  rw [mfun, smul_eq_mul, norm_sq_toLp]
  congr 2
  rw [e0, inner_smul_right, EuclideanSpace.inner_single_right]
  simp; ring

theorem integral_cons {k : ℕ} (g : (Fin (k + 1) → ℝ) → ℂ)
    (hg : Integrable (fun z : ℝ × (Fin k → ℝ) => g (Fin.cons z.1 z.2)) (volume.prod volume)) :
    ∫ y, g y = ∫ t : ℝ, ∫ w : Fin k → ℝ, g (Fin.cons t w) := by
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  rw [← hmp.symm.integral_comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm.measurableEmbedding]
  have e : ∀ z : ℝ × (Fin k → ℝ), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm z
      = Fin.cons z.1 z.2 := by
    intro z
    simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_zero']
  simp_rw [e]
  rw [Measure.volume_eq_prod, integral_prod _ hg]

theorem sum_cons {k : ℕ} (t : ℝ) (w : Fin k → ℝ) :
    ∑ i, (Fin.cons t w : Fin (k + 1) → ℝ) i ^ 2 = t ^ 2 + ∑ i, w i ^ 2 := by
  rw [Fin.sum_univ_succ]; simp

/-- the scaling identity for the slice integral -/
theorem slice_scale {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    ∫ w : Fin k → ℝ, (max (a - ∑ i, w i ^ 2) 0) ^ δ = (max a 0) ^ (δ + k / 2) * cK k δ := by
  rcases le_or_gt a 0 with ha | ha
  · rw [max_eq_right ha, Real.zero_rpow (by positivity), zero_mul]
    have : ∀ w : Fin k → ℝ, (max (a - ∑ i, w i ^ 2) 0) ^ δ = 0 := by
      intro w
      rw [max_eq_right, Real.zero_rpow hδ.ne']
      have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (w i))
      linarith
    simp [this]
  · set s := Real.sqrt a with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 ha
    have hss : s ^ 2 = a := Real.sq_sqrt ha.le
    have h := Measure.integral_comp_smul (volume : Measure (Fin k → ℝ))
      (fun w : Fin k → ℝ => (max (a - ∑ i, w i ^ 2) 0) ^ δ) s
    simp only [Module.finrank_fin_fun] at h
    have h2 : ∀ z : Fin k → ℝ, (max (a - ∑ i, (s • z) i ^ 2) 0) ^ δ =
        a ^ δ * (max (1 - ∑ i, z i ^ 2) 0) ^ δ := by
      intro z
      have : a - ∑ i, (s • z) i ^ 2 = a * (1 - ∑ i, z i ^ 2) := by
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hss]; ring
      rw [this, ← Real.mul_rpow ha.le (le_max_right _ _), mul_max_of_nonneg _ _ ha.le, mul_zero]
    simp_rw [h2] at h
    rw [MeasureTheory.integral_const_mul] at h
    have hk : |s ^ k|⁻¹ ≠ 0 := by positivity
    rw [max_eq_left ha.le, cK]
    have hsk : s ^ k = a ^ ((k : ℝ) / 2) := by
      rw [hs, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha.le]; ring_nf
    rw [abs_of_pos (by positivity), smul_eq_mul] at h
    rw [Real.rpow_add ha, ← hsk]
    field_simp at h ⊢
    linarith [h]

theorem hcs_slice {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    HasCompactSupport (fun z : ℝ × (Fin k → ℝ) =>
      cexp (2 * π * r * z.1 * Complex.I) *
        (((max (1 - (z.1 ^ 2 + ∑ i, z.2 i ^ 2)) 0) ^ δ : ℝ) : ℂ)) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × (Fin k → ℝ)) 1)
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
  have hbig : 1 < z.1 ^ 2 + ∑ i, z.2 i ^ 2 := by
    rw [Prod.norm_def, lt_max_iff] at hz
    have hs := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (z.2 i))
    rcases hz with h | h
    · rw [Real.norm_eq_abs] at h
      have : 1 < z.1 ^ 2 := by nlinarith [sq_abs z.1, abs_nonneg z.1]
      linarith
    · have : ∃ i, 1 < |z.2 i| := by
        by_contra hc
        push Not at hc
        have : ‖z.2‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => by
          rw [Real.norm_eq_abs]; exact hc i)
        linarith
      obtain ⟨i, hi⟩ := this
      have h1 : 1 < z.2 i ^ 2 := by nlinarith [sq_abs (z.2 i), abs_nonneg (z.2 i)]
      have h2 : z.2 i ^ 2 ≤ ∑ j, z.2 j ^ 2 :=
        Finset.single_le_sum (f := fun j => z.2 j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith [sq_nonneg z.1]
  simp [max_eq_right (by linarith : 1 - (z.1 ^ 2 + ∑ i, z.2 i ^ 2) ≤ 0), Real.zero_rpow hδ.ne']

theorem Kfun_radial {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : Ek k) :
    Kfun δ x = (cK k δ : ℂ) * Gβ (δ + k / 2) ‖x‖ := by
  rw [Kfun_norm, Kfun_e0]
  rw [integral_cons]
  · rw [Gβ, ← MeasureTheory.integral_const_mul]
    congr 1; ext t
    simp only [Fin.cons_zero, sum_cons]
    rw [MeasureTheory.integral_const_mul, integral_complex_ofReal]
    have : ∀ w : Fin k → ℝ, max (1 - (t ^ 2 + ∑ i, w i ^ 2)) 0 = max ((1 - t ^ 2) - ∑ i, w i ^ 2) 0 := by
      intro w; ring_nf
    simp_rw [this]
    rw [slice_scale hδ, hfun]
    push_cast; ring
  · simp only [Fin.cons_zero, sum_cons]
    apply Continuous.integrable_of_hasCompactSupport _ (hcs_slice hδ ‖x‖)
    apply Continuous.mul (by fun_prop)
    apply Complex.continuous_ofReal.comp
    exact (Real.continuous_rpow_const hδ.le).comp (by fun_prop)

theorem cK_pos (k : ℕ) {δ : ℝ} (hδ : 0 < δ) : 0 < cK k δ := by
  have hcont : Continuous fun w : Fin k → ℝ => (max (1 - ∑ i, w i ^ 2) 0) ^ δ :=
    (Real.continuous_rpow_const hδ.le).comp (by fun_prop)
  have hhcs : HasCompactSupport fun w : Fin k → ℝ => (max (1 - ∑ i, w i ^ 2) 0) ^ δ := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Fin k → ℝ) 1)
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw
    have : ∃ i, 1 < |w i| := by
      by_contra hc
      push Not at hc
      have : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => by
        rw [Real.norm_eq_abs]; exact hc i)
      linarith
    obtain ⟨i, hi⟩ := this
    have h1 : 1 < w i ^ 2 := by nlinarith [sq_abs (w i), abs_nonneg (w i)]
    have h2 : w i ^ 2 ≤ ∑ j, w j ^ 2 :=
      Finset.single_le_sum (f := fun j => w j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simp [max_eq_right (by linarith : 1 - ∑ i, w i ^ 2 ≤ 0), Real.zero_rpow hδ.ne']
  have hint := hcont.integrable_of_hasCompactSupport (μ := (volume : Measure (Fin k → ℝ))) hhcs
  rw [cK, integral_pos_iff_support_of_nonneg (fun w => Real.rpow_nonneg (le_max_right _ _) _) hint]
  have hopen : IsOpen (Function.support fun w : Fin k → ℝ => (max (1 - ∑ i, w i ^ 2) 0) ^ δ) :=
    hcont.isOpen_support
  have h0 : (0 : Fin k → ℝ) ∈ Function.support fun w : Fin k → ℝ => (max (1 - ∑ i, w i ^ 2) 0) ^ δ := by
    simp [Real.one_rpow]
  exact hopen.measure_pos (volume : Measure (Fin k → ℝ)) ⟨0, h0⟩


/-! Radial test functions on dyadic shells -/

noncomputable def Rj (j : ℕ) : ℝ := 2 ^ j

theorem Rj_pos (j : ℕ) : 0 < Rj j := by unfold Rj; positivity

theorem one_le_Rj (j : ℕ) : 1 ≤ Rj j := one_le_pow₀ (by norm_num)

/-- the profile of a test function at scale `R` (`k = n - 1`) -/
noncomputable def Wf (k : ℕ) (β R y : ℝ) : ℂ :=
  cexp (-(2 * π * y * Complex.I)) * ρC (y / R) * ((y ^ (-(k : ℝ)) * R ^ β : ℝ) : ℂ)

theorem ρ_div_zero {R y : ℝ} (hR : 0 < R) (h : ¬ (R < y ∧ y < 2 * R)) : ρ (y / R) = 0 := by
  by_contra hc
  obtain ⟨h1, h2⟩ := ρ_mem hc
  apply h
  constructor
  · rwa [lt_div_iff₀ hR, one_mul] at h1
  · rwa [div_lt_iff₀ hR] at h2

theorem Wf_zero {k : ℕ} {β R y : ℝ} (hR : 0 < R) (h : ¬ (R < y ∧ y < 2 * R)) : Wf k β R y = 0 := by
  simp [Wf, ρC, ρ_div_zero hR h]

theorem norm_Wf_le {k : ℕ} {β R y : ℝ} (hR : 0 < R) : ‖Wf k β R y‖ ≤ R ^ (β - k) := by
  by_cases h : R < y ∧ y < 2 * R
  · have hy : 0 < y := by linarith [h.1]
    rw [Wf, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ρC,
      Complex.norm_real, Real.norm_of_nonneg (ρ_nonneg _)]
    have e1 : ‖cexp (-(2 * π * y * Complex.I))‖ = 1 := by rw [Complex.norm_exp]; simp
    rw [e1, one_mul]
    have h1 : y ^ (-(k : ℝ)) ≤ R ^ (-(k : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hR h.1.le (by simp)
    have h2 := ρ_le_one (y / R)
    have h3 := ρ_nonneg (y / R)
    have h4 : 0 ≤ y ^ (-(k : ℝ)) * R ^ β := by positivity
    have h5 : R ^ (β - k) = R ^ (-(k : ℝ)) * R ^ β := by
      rw [← Real.rpow_add hR]; ring_nf
    rw [h5]
    calc ρ (y / R) * (y ^ (-(k : ℝ)) * R ^ β) ≤ 1 * (y ^ (-(k : ℝ)) * R ^ β) := by gcongr
      _ ≤ R ^ (-(k : ℝ)) * R ^ β := by rw [one_mul]; gcongr
  · rw [Wf_zero hR h, norm_zero]; positivity

theorem contDiff_Wf_norm {k : ℕ} {β R : ℝ} (hR : 0 < R) :
    ContDiff ℝ ∞ (fun x : Ek k => Wf k β R ‖x‖) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < R
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    have : ∀ᶠ y in 𝓝 x, ‖y‖ < R :=
      (continuous_norm.isOpen_preimage _ isOpen_Iio).mem_nhds hx
    filter_upwards [this] with y hy
    exact Wf_zero hR (fun h => by linarith [h.1])
  · have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; linarith
    have hn : ContDiffAt ℝ ∞ (fun y : Ek k => ‖y‖) x := contDiffAt_norm ℝ hx0
    have h1 : ContDiffAt ℝ ∞ (fun y : Ek k => ((‖y‖ : ℝ) : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x hn
    have h2 : ContDiffAt ℝ ∞ (fun y : Ek k => -(2 * π * ((‖y‖ : ℝ) : ℂ) * Complex.I)) x :=
      ((contDiffAt_const.mul h1).mul contDiffAt_const).neg
    have h3 : ContDiffAt ℝ ∞ (fun y : Ek k => cexp (-(2 * π * ((‖y‖ : ℝ) : ℂ) * Complex.I))) x :=
      Complex.contDiff_exp.contDiffAt.comp x h2
    have h4 : ContDiffAt ℝ ∞ (fun y : Ek k => ρC (‖y‖ / R)) x :=
      ρC_smooth.contDiffAt.comp x (hn.div_const R)
    have h5 : ContDiffAt ℝ ∞ (fun y : Ek k => ‖y‖ ^ (-(k : ℝ)) * R ^ β) x :=
      ((Real.contDiffAt_rpow_const_of_ne (norm_ne_zero_iff.2 hx0)).comp x hn).mul contDiffAt_const
    have h6 : ContDiffAt ℝ ∞ (fun y : Ek k => (((‖y‖ ^ (-(k : ℝ)) * R ^ β) : ℝ) : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x h5
    exact (h3.mul h4).mul h6

noncomputable def WN (k : ℕ) (β : ℝ) (N : ℕ) (y : ℝ) : ℂ := ∑ j ∈ Finset.range N, Wf k β (Rj j) y

theorem contDiff_WN_norm {k : ℕ} {β : ℝ} (N : ℕ) : ContDiff ℝ ∞ (fun x : Ek k => WN k β N ‖x‖) := by
  unfold WN
  exact ContDiff.sum (fun j _ => contDiff_Wf_norm (Rj_pos j))

theorem WN_zero_of_large {k : ℕ} {β : ℝ} {N : ℕ} {y : ℝ} (hy : 2 ^ N ≤ y) : WN k β N y = 0 := by
  unfold WN
  apply Finset.sum_eq_zero
  intro j hj
  apply Wf_zero (Rj_pos j)
  rintro ⟨_, h2⟩
  have : 2 * Rj j ≤ 2 ^ N := by
    rw [Rj, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hj)
  linarith

theorem hcs_WN_norm {k : ℕ} {β : ℝ} (N : ℕ) : HasCompactSupport (fun x : Ek k => WN k β N ‖x‖) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Ek k) (2 ^ N))
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact WN_zero_of_large hx.le

open scoped SchwartzMap in
noncomputable def φS (k : ℕ) (β : ℝ) (N : ℕ) : 𝓢(Ek k, ℂ) :=
  (hcs_WN_norm (k := k) (β := β) N).toSchwartzMap (contDiff_WN_norm N)

theorem φS_apply (k : ℕ) (β : ℝ) (N : ℕ) (x : Ek k) : φS k β N x = WN k β N ‖x‖ := rfl

/-- the polar-coordinates constant -/
noncomputable def c0 (k : ℕ) : ℝ := (k + 1 : ℝ) * (volume : Measure (Ek k)).real (Metric.ball 0 1)

theorem c0_pos (k : ℕ) : 0 < c0 k := by
  unfold c0
  apply mul_pos (by positivity)
  rw [Measure.real]
  apply ENNReal.toReal_pos
  · exact (Metric.isOpen_ball.measure_pos _ ⟨0, Metric.mem_ball_self one_pos⟩).ne'
  · exact measure_ball_lt_top.ne

theorem polar {k : ℕ} (f : ℝ → ℂ) :
    ∫ x : Ek k, f ‖x‖ = (c0 k : ℂ) * ∫ y in Ioi (0 : ℝ), (y ^ k : ℝ) * f y := by
  rw [integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin, c0, Nat.add_sub_cancel,
    nsmul_eq_mul, Complex.real_smul]
  simp_rw [Complex.real_smul]
  push_cast; ring

theorem polar_real {k : ℕ} (f : ℝ → ℝ) :
    ∫ x : Ek k, f ‖x‖ = c0 k * ∫ y in Ioi (0 : ℝ), y ^ k * f y := by
  rw [integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin, c0, Nat.add_sub_cancel]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast; ring

theorem integral_K_Wf {k : ℕ} {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∫ x : Ek k, Kfun δ x * Wf k (δ + k / 2) R ‖x‖ =
      (c0 k : ℂ) * (cK k δ : ℂ) * ((R ^ (δ + k / 2) : ℝ) : ℂ) * Qβ (δ + k / 2) R := by
  set β := δ + k / 2
  simp_rw [Kfun_radial hδ]
  rw [polar (fun y => (cK k δ : ℂ) * Gβ β y * Wf k β R y)]
  have hQ : Qβ β R = ∫ y in Ioi (0 : ℝ), Gβ β y * (cexp (-(2 * π * y * Complex.I)) * ρC (y / R)) := by
    rw [Qβ, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy
    rw [Set.mem_Ioi, not_lt] at hy
    have : ρ (y / R) = 0 := ρ_div_zero hR (fun h => by linarith [h.1])
    simp [ρC, this]
  rw [hQ, mul_assoc, mul_assoc]
  congr 1
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hy' : (0 : ℝ) < y := hy
  have hyk : y ^ k * y ^ (-(k : ℝ)) = 1 := by
    rw [Real.rpow_neg hy'.le, Real.rpow_natCast, mul_inv_cancel₀ (by positivity)]
  have hyk' : ((y ^ k : ℝ) : ℂ) * ((y ^ (-(k : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, hyk, Complex.ofReal_one]
  simp only [Wf]
  rw [Complex.ofReal_mul]
  linear_combination (cK k δ : ℂ) * Gβ β y * cexp (-(2 * π * y * Complex.I)) * ρC (y / R) *
    ((R ^ β : ℝ) : ℂ) * hyk'


theorem continuous_Gβ {β : ℝ} (hβ : 0 < β) : Continuous (Gβ β) := by
  apply continuous_of_dominated (bound := hfun β)
  · intro r
    exact (Continuous.mul (by fun_prop)
      (Complex.continuous_ofReal.comp (continuous_hfun hβ))).aestronglyMeasurable
  · intro r
    refine Eventually.of_forall (fun t => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hfun_nonneg _ _)]
    have : ‖cexp (2 * π * r * t * Complex.I)‖ = 1 := by rw [Complex.norm_exp]; simp
    rw [this, one_mul]
  · exact integrable_hfun hβ
  · refine Eventually.of_forall (fun t => ?_)
    exact Continuous.mul (by fun_prop) continuous_const

theorem continuous_Kfun {k : ℕ} {δ : ℝ} (hδ : 0 < δ) : Continuous (Kfun (k := k) δ) := by
  have : Kfun (k := k) δ = fun x => (cK k δ : ℂ) * Gβ (δ + k / 2) ‖x‖ := funext (Kfun_radial hδ)
  rw [this]
  exact continuous_const.mul ((continuous_Gβ (by positivity)).comp continuous_norm)

theorem integrable_K_Wf {k : ℕ} {δ : ℝ} (hδ : 0 < δ) {β R : ℝ} (hR : 0 < R) :
    Integrable (fun x : Ek k => Kfun δ x * Wf k β R ‖x‖) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (continuous_Kfun hδ).mul (contDiff_Wf_norm hR).continuous
  · apply HasCompactSupport.mul_left
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Ek k) (2 * R))
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact Wf_zero hR (fun h => by linarith [h.2])

/-- the pairing of the kernel with the test function `φ_N` -/
theorem integral_K_φ {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∫ x : Ek k, Kfun δ x * φS k (δ + k / 2) N x =
      (c0 k : ℂ) * (cK k δ : ℂ) * ∑ j ∈ Finset.range N,
        ((Rj j ^ (δ + k / 2) : ℝ) : ℂ) * Qβ (δ + k / 2) (Rj j) := by
  simp_rw [φS_apply, WN, Finset.mul_sum]
  rw [integral_finset_sum _ (fun j _ => integrable_K_Wf hδ (Rj_pos j))]
  congr 1; ext j
  rw [integral_K_Wf hδ (Rj_pos j)]
  ring

theorem Jβ_nonneg (β : ℝ) : 0 ≤ Jβ β := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro u hu
  have : (0 : ℝ) < u := hu
  positivity

theorem sum_lower {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    (N : ℝ) * (2 ^ β * ‖Iβ β‖) - 2 * (Cβ β * Jβ β) ≤
      ‖∑ j ∈ Finset.range N, ((Rj j ^ β : ℝ) : ℂ) * Qβ β (Rj j)‖ := by
  set E : ℕ → ℂ := fun j => ((Rj j ^ β : ℝ) : ℂ) * (Qβ β (Rj j) - ((2 ^ β * Rj j ^ (-β) : ℝ) : ℂ) * Iβ β)
  have hsplit : ∑ j ∈ Finset.range N, ((Rj j ^ β : ℝ) : ℂ) * Qβ β (Rj j) =
      (N : ℂ) * (((2 ^ β : ℝ) : ℂ) * Iβ β) + ∑ j ∈ Finset.range N, E j := by
    rw [show (N : ℂ) * (((2 ^ β : ℝ) : ℂ) * Iβ β) =
        ∑ j ∈ Finset.range N, (((2 ^ β : ℝ) : ℂ) * Iβ β) by simp, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hR := Rj_pos j
    have : Rj j ^ β * Rj j ^ (-β) = 1 := by
      rw [Real.rpow_neg hR.le, mul_inv_cancel₀ (by positivity)]
    have hc : ((Rj j ^ β : ℝ) : ℂ) * ((Rj j ^ (-β) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, this, Complex.ofReal_one]
    simp only [E]
    rw [Complex.ofReal_mul]
    linear_combination (((2 ^ β : ℝ) : ℂ) * Iβ β) * hc
  have hE : ∀ j, ‖E j‖ ≤ Cβ β * Jβ β * (1 / 2) ^ j := by
    intro j
    have hR := Rj_pos j
    have h1 := Qβ_main hβ hR
    simp only [E]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hc : Rj j ^ β * Rj j ^ (-(β + 1)) = (1 / 2) ^ j := by
      rw [← Real.rpow_add hR, show β + -(β + 1) = -1 by ring, Real.rpow_neg_one, Rj]
      rw [one_div, inv_pow]
    calc Rj j ^ β * ‖Qβ β (Rj j) - ((2 ^ β * Rj j ^ (-β) : ℝ) : ℂ) * Iβ β‖
        ≤ Rj j ^ β * (Cβ β * Jβ β * Rj j ^ (-(β + 1))) := by gcongr
      _ = Cβ β * Jβ β * (Rj j ^ β * Rj j ^ (-(β + 1))) := by ring
      _ = _ := by rw [hc]
  have hCJ : 0 ≤ Cβ β * Jβ β := by
    apply mul_nonneg _ (Jβ_nonneg β)
    rw [Cβ]; positivity
  have hsumE : ‖∑ j ∈ Finset.range N, E j‖ ≤ 2 * (Cβ β * Jβ β) := by
    calc ‖∑ j ∈ Finset.range N, E j‖ ≤ ∑ j ∈ Finset.range N, ‖E j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range N, Cβ β * Jβ β * (1 / 2) ^ j := Finset.sum_le_sum (fun j _ => hE j)
      _ = Cβ β * Jβ β * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j := by rw [Finset.mul_sum]
      _ ≤ Cβ β * Jβ β * 2 := by
        gcongr
        have := sum_geometric_two_le N
        simpa using this
      _ = _ := by ring
  rw [hsplit]
  have hmain : ‖(N : ℂ) * (((2 ^ β : ℝ) : ℂ) * Iβ β)‖ = (N : ℝ) * (2 ^ β * ‖Iβ β‖) := by
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have := norm_sub_norm_le ((N : ℂ) * (((2 ^ β : ℝ) : ℂ) * Iβ β)) (-(∑ j ∈ Finset.range N, E j))
  rw [sub_neg_eq_add, norm_neg] at this
  linarith

/-- the `L^q` mass of `φ_N` -/
theorem integral_norm_φ_le {k : ℕ} {β q : ℝ} (hq : 0 < q) (hexp : (k : ℝ) + 1 + q * (β - k) ≤ 0)
    (N : ℕ) :
    ∫ x : Ek k, ‖φS k β N x‖ ^ q ≤ c0 k * (2 ^ k * N) := by
  simp_rw [φS_apply]
  rw [polar_real (fun y => ‖WN k β N y‖ ^ q)]
  apply mul_le_mul_of_nonneg_left _ (c0_pos k).le
  -- pointwise domination by a step function
  set b : ℝ → ℝ := fun y => ∑ j ∈ Finset.range N,
    (Ioo (Rj j) (2 * Rj j)).indicator (fun _ => (2 * Rj j) ^ k * Rj j ^ (q * (β - k))) y with hb
  have hbint : IntegrableOn b (Ioi 0) := by
    apply Integrable.integrableOn
    apply integrable_finset_sum
    intro j _
    exact (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))
  have hpt : ∀ y : ℝ, 0 < y → y ^ k * ‖WN k β N y‖ ^ q ≤ b y := by
    intro y hy
    by_cases hin : ∃ j ∈ Finset.range N, Rj j < y ∧ y < 2 * Rj j
    · obtain ⟨j, hj, hjy⟩ := hin
      have hother : ∀ i ∈ Finset.range N, i ≠ j → Wf k β (Rj i) y = 0 := by
        intro i _ hij
        apply Wf_zero (Rj_pos i)
        rintro ⟨h1, h2⟩
        rcases lt_or_gt_of_ne hij with h | h
        · have : 2 * Rj i ≤ Rj j := by
            rw [Rj, Rj, ← pow_succ']; exact pow_le_pow_right₀ (by norm_num) h
          linarith [hjy.1]
        · have : 2 * Rj j ≤ Rj i := by
            rw [Rj, Rj, ← pow_succ']; exact pow_le_pow_right₀ (by norm_num) h
          linarith [hjy.2]
      have hW : WN k β N y = Wf k β (Rj j) y := by
        unfold WN
        exact Finset.sum_eq_single j hother (fun h => absurd hj h)
      have hbj : b y ≥ (2 * Rj j) ^ k * Rj j ^ (q * (β - k)) := by
        simp only [hb]
        rw [← Finset.add_sum_erase _ _ hj]
        have h1 : (Ioo (Rj j) (2 * Rj j)).indicator (fun _ => (2 * Rj j) ^ k * Rj j ^ (q * (β - k))) y
            = (2 * Rj j) ^ k * Rj j ^ (q * (β - k)) := Set.indicator_of_mem (show y ∈ Ioo (Rj j) (2 * Rj j) from ⟨hjy.1, hjy.2⟩) _
        have h2 : 0 ≤ ∑ x ∈ (Finset.range N).erase j,
            (Ioo (Rj x) (2 * Rj x)).indicator (fun _ => (2 * Rj x) ^ k * Rj x ^ (q * (β - k))) y := by
          apply Finset.sum_nonneg
          intro i _
          apply Set.indicator_nonneg
          intro _ _
          have := Rj_pos i
          positivity
        linarith
      rw [hW]
      have hR := Rj_pos j
      have hn := norm_Wf_le (k := k) (β := β) (y := y) hR
      have hyk : y ^ k ≤ (2 * Rj j) ^ k := pow_le_pow_left₀ hy.le hjy.2.le k
      have hnq : ‖Wf k β (Rj j) y‖ ^ q ≤ (Rj j ^ (β - k)) ^ q :=
        Real.rpow_le_rpow (norm_nonneg _) hn hq.le
      rw [← Real.rpow_mul hR.le, mul_comm (β - k) q] at hnq
      have : 0 ≤ ‖Wf k β (Rj j) y‖ ^ q := Real.rpow_nonneg (norm_nonneg _) _
      calc y ^ k * ‖Wf k β (Rj j) y‖ ^ q ≤ (2 * Rj j) ^ k * Rj j ^ (q * (β - k)) := by
            gcongr
        _ ≤ b y := hbj
    · have hW : WN k β N y = 0 := by
        unfold WN
        apply Finset.sum_eq_zero
        intro j hj
        apply Wf_zero (Rj_pos j)
        intro h
        exact hin ⟨j, hj, h⟩
      rw [hW, norm_zero, Real.zero_rpow hq.ne', mul_zero]
      apply Finset.sum_nonneg
      intro i _
      apply Set.indicator_nonneg
      intro _ _
      have := Rj_pos i
      positivity
  calc ∫ y in Ioi (0 : ℝ), y ^ k * ‖WN k β N y‖ ^ q ≤ ∫ y in Ioi (0 : ℝ), b y := by
        apply setIntegral_mono_on _ hbint measurableSet_Ioi (fun y hy => hpt y hy)
        -- integrability of the left side
        refine hbint.mono' ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
          intro y hy
          have hy' : (0 : ℝ) < y := hy
          apply ContinuousAt.continuousWithinAt
          have hc : ContinuousAt (WN k β N) y := by
            unfold WN
            refine tendsto_finset_sum _ (fun j _ => ?_)
            show ContinuousAt (fun y => Wf k β (Rj j) y) y
            unfold Wf
            apply ContinuousAt.mul
            · exact ContinuousAt.mul (by fun_prop) (Complex.continuous_ofReal.comp
                (ρ_cont.comp (continuous_id.div_const _))).continuousAt
            · exact Complex.continuous_ofReal.continuousAt.comp
                ((Real.continuousAt_rpow_const _ _ (Or.inl hy'.ne')).mul continuousAt_const)
          exact (continuous_pow k).continuousAt.mul
            ((Real.continuousAt_rpow_const _ _ (Or.inr hq.le)).comp hc.norm)
        · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
          rw [Real.norm_of_nonneg (by
            have : (0 : ℝ) < y := hy
            positivity)]
          exact hpt y hy
    _ ≤ ∫ y : ℝ, b y := by
        apply setIntegral_le_integral (hbint.integrable_of_forall_notMem_eq_zero ?_)
        · exact Eventually.of_forall (fun y => Finset.sum_nonneg (fun i _ =>
            Set.indicator_nonneg (fun _ _ => by have := Rj_pos i; positivity) _))
        · intro y hy
          apply Finset.sum_eq_zero
          intro j _
          apply Set.indicator_of_notMem
          intro h
          exact hy (lt_trans (Rj_pos j) h.1)
    _ = ∑ j ∈ Finset.range N, (Rj j) * ((2 * Rj j) ^ k * Rj j ^ (q * (β - k))) := by
        simp only [hb]
        rw [integral_finset_sum]
        · congr 1; ext j
          rw [integral_indicator measurableSet_Ioo, setIntegral_const, Measure.real,
            Real.volume_Ioo, smul_eq_mul]
          congr 1
          rw [ENNReal.toReal_ofReal (by have := Rj_pos j; linarith)]
          ring
        · intro j _
          exact (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))
    _ ≤ ∑ j ∈ Finset.range N, (2 ^ k : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        have hR := Rj_pos j
        have h1 : Rj j * ((2 * Rj j) ^ k * Rj j ^ (q * (β - k))) =
            2 ^ k * Rj j ^ ((k : ℝ) + 1 + q * (β - k)) := by
          rw [mul_pow, Real.rpow_add hR, Real.rpow_add hR, Real.rpow_natCast, Real.rpow_one]
          ring
        rw [h1]
        have : Rj j ^ ((k : ℝ) + 1 + q * (β - k)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (one_le_Rj j) hexp
        have : (0 : ℝ) < 2 ^ k := by positivity
        nlinarith
    _ = 2 ^ k * N := by simp; ring


/-! The test function whose transform equals one on the unit ball -/

noncomputable def chi : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def ψf {k : ℕ} (ξ : Ek k) : ℂ := ((chi (‖ξ‖ ^ 2) : ℝ) : ℂ)

theorem ψf_one {k : ℕ} {ξ : Ek k} (h : ‖ξ‖ ≤ 1) : ψf ξ = 1 := by
  have : chi (‖ξ‖ ^ 2) = 1 := chi.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have : ‖ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ξ]
    exact this)
  simp [ψf, this]

theorem ψf_neg {k : ℕ} (ξ : Ek k) : ψf (-ξ) = ψf ξ := by simp [ψf]

theorem ψf_smooth {k : ℕ} : ContDiff ℝ ∞ (ψf (k := k)) :=
  Complex.ofRealCLM.contDiff.comp (chi.contDiff.comp (contDiff_norm_sq ℝ))

theorem ψf_hcs {k : ℕ} : HasCompactSupport (ψf (k := k)) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Ek k) 2)
  intro ξ hξ
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hξ
  have : chi (‖ξ‖ ^ 2) = 0 := by
    apply Function.notMem_support.1
    rw [chi.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, not_lt,
      abs_of_nonneg (by positivity)]
    show (2 : ℝ) ≤ ‖ξ‖ ^ 2
    nlinarith
  simp [ψf, this]

open scoped SchwartzMap in
noncomputable def ψS (k : ℕ) : 𝓢(Ek k, ℂ) := ψf_hcs.toSchwartzMap ψf_smooth

open scoped SchwartzMap in
noncomputable def f0 (k : ℕ) : 𝓢(Ek k, ℂ) := 𝓕⁻ (ψS k)

theorem fourier_f0 (k : ℕ) : 𝓕 (f0 k : Ek k → ℂ) = ψf := by
  have h : 𝓕 (f0 k) = ψS k := FourierInvPair.fourier_fourierInv_eq (ψS k)
  ext ξ
  rw [← SchwartzMap.fourier_coe, h]; rfl

theorem fourierInv_f0 (k : ℕ) : 𝓕⁻ (f0 k : Ek k → ℂ) = ψf := by
  ext ξ
  rw [Real.fourierInv_eq_fourier_neg, fourier_f0, ψf_neg]

theorem mfun_zero {k : ℕ} {δ : ℝ} (hδ : 0 < δ) {ξ : Ek k} (h : 1 < ‖ξ‖) : mfun δ ξ = 0 := by
  have : 1 - ‖ξ‖ ^ 2 ≤ 0 := by nlinarith
  simp [mfun, max_eq_right this, Real.zero_rpow hδ.ne']

theorem mfun_mul_ψf {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (ξ : Ek k) : mfun δ ξ * ψf ξ = mfun δ ξ := by
  rcases le_or_gt ‖ξ‖ 1 with h | h
  · rw [ψf_one h, mul_one]
  · rw [mfun_zero hδ h, zero_mul]

theorem T_f0 {k : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    𝓕⁻ (fun ξ : Ek k => (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f0 k : Ek k → ℂ) ξ) = Kfun δ := by
  rw [fourier_f0, Kfun]
  congr 1; ext ξ
  exact mfun_mul_ψf hδ ξ

theorem continuous_mfun {k : ℕ} {δ : ℝ} (hδ : 0 < δ) : Continuous (mfun (k := k) δ) :=
  Complex.continuous_ofReal.comp ((Real.continuous_rpow_const hδ.le).comp (by fun_prop))

theorem norm_mfun_le {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (ξ : Ek k) : ‖mfun δ ξ‖ ≤ 1 := by
  rw [mfun, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
  apply Real.rpow_le_one (le_max_right _ _) _ hδ.le
  apply max_le _ zero_le_one
  nlinarith [sq_nonneg ‖ξ‖]

theorem integrable_mfun {k : ℕ} {δ : ℝ} (hδ : 0 < δ) : Integrable (mfun (k := k) δ) := by
  apply (continuous_mfun hδ).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Ek k) 1)
  intro ξ hξ
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hξ
  exact mfun_zero hδ hξ

/-- multiplication formula for the inverse transform -/
theorem mult_formula {k : ℕ} {g u : Ek k → ℂ} (hg : Integrable g) (hu : Integrable u) :
    ∫ x, 𝓕⁻ g x * u x = ∫ ξ, g ξ * 𝓕⁻ u ξ := by
  simp_rw [Real.fourierInv_eq', smul_eq_mul]
  have hint : Integrable (fun z : Ek k × Ek k =>
      cexp (↑(2 * π * inner ℝ z.2 z.1) * Complex.I) * g z.2 * u z.1) (volume.prod volume) := by
    have hp := Integrable.mul_prod (L := ℝ) hu.norm hg.norm
    refine hp.mono' ?_ (Eventually.of_forall fun z => ?_)
    · apply AEStronglyMeasurable.mul
      · apply AEStronglyMeasurable.mul
        · exact (Continuous.aestronglyMeasurable (by fun_prop))
        · exact hg.aestronglyMeasurable.comp_snd
      · exact hu.aestronglyMeasurable.comp_fst
    · rw [norm_mul, norm_mul]
      have : ‖cexp (↑(2 * π * inner ℝ z.2 z.1) * Complex.I)‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [this, one_mul, mul_comm]
  have h1 : ∫ x, (∫ ξ, cexp (↑(2 * π * inner ℝ ξ x) * Complex.I) * g ξ) * u x =
      ∫ x, ∫ ξ, cexp (↑(2 * π * inner ℝ ξ x) * Complex.I) * g ξ * u x := by
    congr 1; ext x; rw [MeasureTheory.integral_mul_const]
  rw [h1, integral_integral_swap (by simpa [Function.uncurry_def] using hint)]
  congr 1; ext ξ
  rw [← MeasureTheory.integral_const_mul]
  congr 1; ext x
  rw [real_inner_comm]; ring

theorem integrable_fourier_schwartz {k : ℕ} (φ : SchwartzMap (Ek k) ℂ) :
    Integrable (𝓕 (φ : Ek k → ℂ)) := by
  rw [← SchwartzMap.fourier_coe]; exact (𝓕 φ : SchwartzMap (Ek k) ℂ).integrable

/-- transposition: `∫ K φ = ∫ f0 · T φ` -/
theorem transpose {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (φ : SchwartzMap (Ek k) ℂ) :
    ∫ x, Kfun δ x * φ x = ∫ x, (f0 k : Ek k → ℂ) x *
      𝓕⁻ (fun ξ : Ek k => (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (φ : Ek k → ℂ) ξ) x := by
  have hm := integrable_mfun (k := k) hδ
  have hF := integrable_fourier_schwartz φ
  have hmF : Integrable (fun ξ : Ek k => mfun δ ξ * 𝓕 (φ : Ek k → ℂ) ξ) := by
    refine hF.norm.mono' ((continuous_mfun hδ).aestronglyMeasurable.mul hF.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul]
    have := norm_mfun_le hδ ξ
    have := norm_nonneg (𝓕 (φ : Ek k → ℂ) ξ)
    nlinarith
  -- left side
  have hL : ∫ x, Kfun δ x * φ x = ∫ ξ, mfun δ ξ * 𝓕 (φ : Ek k → ℂ) ξ := by
    rw [Kfun, mult_formula hm φ.integrable]
    simp_rw [Real.fourierInv_eq_fourier_neg]
    rw [← integral_neg_eq_self]
    congr 1; ext ξ
    simp [mfun]
  -- right side
  have hR : ∫ x, (f0 k : Ek k → ℂ) x *
      𝓕⁻ (fun ξ : Ek k => mfun δ ξ * 𝓕 (φ : Ek k → ℂ) ξ) x =
      ∫ ξ, mfun δ ξ * 𝓕 (φ : Ek k → ℂ) ξ := by
    simp_rw [mul_comm ((f0 k : Ek k → ℂ) _)]
    rw [mult_formula hmF (f0 k).integrable, fourierInv_f0]
    congr 1; ext ξ
    have := mfun_mul_ψf hδ ξ
    linear_combination (𝓕 (φ : Ek k → ℂ) ξ) * this
  rw [hL]
  exact hR.symm


theorem continuous_fourierInv_int {k : ℕ} {h : Ek k → ℂ} (hh : Integrable h) :
    Continuous (𝓕⁻ h) := by
  have e : 𝓕⁻ h = fun x => ∫ ξ, cexp (↑(2 * π * inner ℝ ξ x) * Complex.I) * h ξ := by
    funext x; rw [Real.fourierInv_eq']; simp only [smul_eq_mul]
  rw [e]
  apply continuous_of_dominated (bound := fun ξ => ‖h ξ‖)
  · intro x
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hh.aestronglyMeasurable
  · intro x
    refine Eventually.of_forall (fun ξ => ?_)
    rw [norm_mul]
    have : ‖cexp (↑(2 * π * inner ℝ ξ x) * Complex.I)‖ = 1 := by rw [Complex.norm_exp]; simp
    rw [this, one_mul]
  · exact hh.norm
  · refine Eventually.of_forall (fun ξ => ?_)
    exact Continuous.mul (by fun_prop) continuous_const

/-! Pairing inequality and the final contradiction -/

theorem lp_pair {k : ℕ} {f g : Ek k → ℂ} (hf : AEStronglyMeasurable f) (hg : AEStronglyMeasurable g)
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    ‖∫ x, f x * g x‖ₑ ≤ (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) * (∫⁻ x, ‖g x‖ₑ ^ q) ^ (1 / q) := by
  calc ‖∫ x, f x * g x‖ₑ ≤ ∫⁻ x, ‖f x * g x‖ₑ := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ x, ((fun x => ‖f x‖ₑ) * (fun x => ‖g x‖ₑ)) x := by
        congr 1; ext x; simp [enorm_mul]
    _ ≤ _ := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hf.enorm hg.enorm

theorem eLpNorm_ofReal {k : ℕ} {f : Ek k → ℂ} {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) volume = (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]

theorem lintegral_φ_le {k : ℕ} {β q : ℝ} (hq : 0 < q) (hexp : (k : ℝ) + 1 + q * (β - k) ≤ 0)
    (N : ℕ) :
    ∫⁻ x, ‖φS k β N x‖ₑ ^ q ≤ ENNReal.ofReal (c0 k * (2 ^ k * N)) := by
  have hint : Integrable (fun x : Ek k => ‖φS k β N x‖ ^ q) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (Real.continuous_rpow_const hq.le).comp (φS k β N).continuous.norm
    · have h := (hcs_WN_norm (k := k) (β := β) N).comp_left (g := fun z : ℂ => ‖z‖ ^ q)
        (by simp [Real.zero_rpow hq.ne'])
      exact h
  have e : ∫⁻ x, ‖φS k β N x‖ₑ ^ q = ENNReal.ofReal (∫ x, ‖φS k β N x‖ ^ q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => by positivity)]
    congr 1; ext x
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, ofReal_norm_eq_enorm]
  rw [e]
  exact ENNReal.ofReal_le_ofReal (integral_norm_φ_le hq hexp N)

theorem no_sublinear {α B D θ : ℝ} (hα : 0 < α) (hθ0 : 0 ≤ θ) (hθ : θ < 1) (hD : 0 ≤ D)
    (hB : 0 ≤ B) (h : ∀ N : ℕ, α * N - B ≤ D * (N : ℝ) ^ θ) : False := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - θ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN1, hN2⟩ := ((ht.eventually_gt_atTop ((B + D) / α)).and
    (eventually_ge_atTop 1)).exists
  have hNpos : (1 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNθ : 1 ≤ (N : ℝ) ^ θ := Real.one_le_rpow hNpos hθ0
  have hsplit : (N : ℝ) = (N : ℝ) ^ θ * (N : ℝ) ^ (1 - θ) := by
    rw [← Real.rpow_add (by linarith), show θ + (1 - θ) = 1 by ring, Real.rpow_one]
  have h1 := h N
  have h2 : α * N ≤ (B + D) * (N : ℝ) ^ θ := by nlinarith
  rw [hsplit] at h2
  have h3 : α * (N : ℝ) ^ (1 - θ) ≤ B + D := by
    have hpos : 0 < (N : ℝ) ^ θ := by positivity
    nlinarith
  rw [div_lt_iff₀ hα] at hN1
  linarith

theorem exp_lt2 {k : ℕ} {p δ : ℝ} (hp : 1 < p) (hcrit : δ ≤ ((k : ℝ) + 1) * (1 / p - 1 / 2) - 1 / 2) :
    (k : ℝ) + 1 + Real.conjExponent p * (δ + k / 2 - k) ≤ 0 := by
  rw [Real.conjExponent]
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hc' : δ * p ≤ ((k : ℝ) + 1) * (1 - p / 2) - p / 2 := by
    have h := mul_le_mul_of_nonneg_right hcrit hp0.le
    have e : (((k : ℝ) + 1) * (1 / p - 1 / 2) - 1 / 2) * p = ((k : ℝ) + 1) * (1 - p / 2) - p / 2 := by
      field_simp
    linarith
  have e1 : p / (p - 1) * (δ + k / 2 - k) = p * (δ + k / 2 - k) / (p - 1) := by ring
  have h3 : p * (δ + k / 2 - k) / (p - 1) ≤ -((k : ℝ) + 1) := by
    rw [div_le_iff₀ hp1]; nlinarith
  rw [e1]; linarith

theorem exp_gt2 {k : ℕ} {p δ : ℝ} (hp : 1 < p) (hcrit : δ ≤ ((k : ℝ) + 1) * (1 / 2 - 1 / p) - 1 / 2) :
    (k : ℝ) + 1 + p * (δ + k / 2 - k) ≤ 0 := by
  have hp0 : 0 < p := by linarith
  have hc' : δ * p ≤ ((k : ℝ) + 1) * (p / 2 - 1) - p / 2 := by
    have h := mul_le_mul_of_nonneg_right hcrit hp0.le
    have e : (((k : ℝ) + 1) * (1 / 2 - 1 / p) - 1 / 2) * p = ((k : ℝ) + 1) * (p / 2 - 1) - p / 2 := by
      field_simp
    linarith
  nlinarith

set_option maxHeartbeats 1000000 in
theorem pairing_lt2 {k : ℕ} {p δ : ℝ} (hp : 1 < p) (hδ : 0 < δ) (C : ℝ≥0)
    (hC : ∀ f : SchwartzMap (Ek k) ℂ,
      eLpNorm (𝓕⁻ (fun ξ : Ek k => (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : Ek k → ℂ) ξ))
        (ENNReal.ofReal p) volume ≤ (C : ℝ≥0∞) * eLpNorm (f : Ek k → ℂ) (ENNReal.ofReal p) volume)
    (β : ℝ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ N : ℕ, ‖∫ x, Kfun δ x * φS k β N x‖ₑ ≤
      A * (∫⁻ x, ‖φS k β N x‖ₑ ^ Real.conjExponent p) ^ (1 / Real.conjExponent p) := by
  have hp0 : 0 < p := by linarith
  have hconj := Real.HolderConjugate.conjExponent hp
  refine ⟨eLpNorm (Kfun (k := k) δ) (ENNReal.ofReal p) volume, ?_, fun N => ?_⟩
  · have h1 := hC (f0 k)
    rw [T_f0 hδ] at h1
    have h2 : eLpNorm ((f0 k : SchwartzMap (Ek k) ℂ) : Ek k → ℂ) (ENNReal.ofReal p) volume ≠ ⊤ :=
      ((f0 k).eLpNorm_lt_top (ENNReal.ofReal p) volume).ne
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top h2) h1
  · rw [eLpNorm_ofReal hp0]
    exact lp_pair (continuous_Kfun hδ).aestronglyMeasurable
      (φS k β N).continuous.aestronglyMeasurable hconj

set_option maxHeartbeats 1000000 in
theorem pairing_gt2 {k : ℕ} {p δ : ℝ} (hp : 1 < p) (hδ : 0 < δ) (C : ℝ≥0)
    (hC : ∀ f : SchwartzMap (Ek k) ℂ,
      eLpNorm (𝓕⁻ (fun ξ : Ek k => (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : Ek k → ℂ) ξ))
        (ENNReal.ofReal p) volume ≤ (C : ℝ≥0∞) * eLpNorm (f : Ek k → ℂ) (ENNReal.ofReal p) volume)
    (β : ℝ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ N : ℕ, ‖∫ x, Kfun δ x * φS k β N x‖ₑ ≤
      A * (∫⁻ x, ‖φS k β N x‖ₑ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hconj := (Real.HolderConjugate.conjExponent hp).symm
  have hp'0 : 0 < Real.conjExponent p := by
    rw [Real.conjExponent]; apply div_pos hp0; linarith
  have hf0 : eLpNorm ((f0 k : SchwartzMap (Ek k) ℂ) : Ek k → ℂ)
      (ENNReal.ofReal (Real.conjExponent p)) volume ≠ ⊤ :=
    ((f0 k).eLpNorm_lt_top (ENNReal.ofReal (Real.conjExponent p)) volume).ne
  refine ⟨eLpNorm ((f0 k : SchwartzMap (Ek k) ℂ) : Ek k → ℂ) (ENNReal.ofReal (Real.conjExponent p))
      volume * C, ENNReal.mul_ne_top hf0 ENNReal.coe_ne_top, fun N => ?_⟩
  rw [transpose hδ]
  have hT := hC (φS k β N)
  have hmeas : AEStronglyMeasurable (𝓕⁻ (fun ξ : Ek k =>
      (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 ((φS k β N) : Ek k → ℂ) ξ)) := by
    apply Continuous.aestronglyMeasurable
    apply continuous_fourierInv_int
    have hF := integrable_fourier_schwartz (φS k β N)
    refine hF.norm.mono' ((continuous_mfun hδ).aestronglyMeasurable.mul hF.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_mfun_le (k := k) hδ ξ)
  calc _ ≤ (∫⁻ x, ‖(f0 k : Ek k → ℂ) x‖ₑ ^ Real.conjExponent p) ^ (1 / Real.conjExponent p) *
        (∫⁻ x, ‖𝓕⁻ (fun ξ : Ek k => (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) *
          𝓕 ((φS k β N) : Ek k → ℂ) ξ) x‖ₑ ^ p) ^ (1 / p) :=
        lp_pair (f0 k).continuous.aestronglyMeasurable hmeas hconj
    _ = eLpNorm (f0 k : Ek k → ℂ) (ENNReal.ofReal (Real.conjExponent p)) volume *
        eLpNorm (𝓕⁻ (fun ξ : Ek k => (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) *
          𝓕 ((φS k β N) : Ek k → ℂ) ξ)) (ENNReal.ofReal p) volume := by
        rw [eLpNorm_ofReal hp'0, eLpNorm_ofReal hp0]
    _ ≤ eLpNorm (f0 k : Ek k → ℂ) (ENNReal.ofReal (Real.conjExponent p)) volume *
        ((C : ℝ≥0∞) * eLpNorm ((φS k β N) : Ek k → ℂ) (ENNReal.ofReal p) volume) := by
        gcongr
    _ = _ := by rw [eLpNorm_ofReal hp0, mul_assoc]

theorem key_pairing {k : ℕ} {p δ : ℝ} (hp : 1 < p) (hδ : 0 < δ)
    (hcrit : δ ≤ ((k : ℝ) + 1) * |1 / p - 1 / 2| - 1 / 2) (C : ℝ≥0)
    (hC : ∀ f : SchwartzMap (Ek k) ℂ,
      eLpNorm (𝓕⁻ (fun ξ : Ek k => (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : Ek k → ℂ) ξ))
        (ENNReal.ofReal p) volume ≤ (C : ℝ≥0∞) * eLpNorm (f : Ek k → ℂ) (ENNReal.ofReal p) volume) :
    ∃ q : ℝ, 2 < q ∧ (k : ℝ) + 1 + q * (δ + k / 2 - k) ≤ 0 ∧ ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∀ N : ℕ, ‖∫ x, Kfun δ x * φS k (δ + k / 2) N x‖ₑ ≤
        A * (∫⁻ x, ‖φS k (δ + k / 2) N x‖ₑ ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := by linarith
  by_cases hp2 : p < 2
  · have habs : |1 / p - 1 / 2| = 1 / p - 1 / 2 := by
      apply abs_of_nonneg
      rw [sub_nonneg, div_le_div_iff₀ (by norm_num) hp0]; linarith
    rw [habs] at hcrit
    refine ⟨Real.conjExponent p, ?_, exp_lt2 hp hcrit, pairing_lt2 hp hδ C hC _⟩
    rw [Real.conjExponent, lt_div_iff₀ (by linarith)]; linarith
  · have hp2' : 2 < p := by
      rcases lt_or_eq_of_le (not_lt.1 hp2) with h | h
      · exact h
      · exfalso; rw [← h] at hcrit; norm_num at hcrit; linarith
    have habs : |1 / p - 1 / 2| = 1 / 2 - 1 / p := by
      rw [abs_sub_comm]; apply abs_of_nonneg
      rw [sub_nonneg, div_le_div_iff₀ hp0 (by norm_num)]; linarith
    rw [habs] at hcrit
    exact ⟨p, hp2', exp_gt2 hp hcrit, pairing_gt2 hp hδ C hC _⟩

theorem lower_real {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    c0 k * cK k δ * (N * (2 ^ (δ + k / 2) * ‖Iβ (δ + k / 2)‖) -
      2 * (Cβ (δ + k / 2) * Jβ (δ + k / 2))) ≤ ‖∫ x, Kfun δ x * φS k (δ + k / 2) N x‖ := by
  have hβ : 0 < δ + k / 2 := by positivity
  rw [integral_K_φ hδ N, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (c0_pos k).le, Real.norm_of_nonneg (cK_pos k hδ).le]
  exact mul_le_mul_of_nonneg_left (sum_lower hβ N) (le_of_lt (mul_pos (c0_pos k) (cK_pos k hδ)))

theorem main_k {k : ℕ} {p δ : ℝ} (hp : 1 < p) (hδ : 0 < δ)
    (hcrit : δ ≤ ((k + 1 : ℕ) : ℝ) * |1 / p - 1 / 2| - 1 / 2) :
    ¬ ∃ C : ℝ≥0, ∀ f : SchwartzMap (Ek k) ℂ,
      eLpNorm (𝓕⁻ (fun ξ : Ek k => (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : Ek k → ℂ) ξ))
        (ENNReal.ofReal p) volume ≤ (C : ℝ≥0∞) * eLpNorm (f : Ek k → ℂ) (ENNReal.ofReal p) volume := by
  rintro ⟨C, hC⟩
  push_cast at hcrit
  obtain ⟨q, hq2, hexp, A, hA, hpair⟩ := key_pairing hp hδ hcrit C hC
  have hq0 : 0 < q := by linarith
  have hβ : 0 < δ + k / 2 := by positivity
  have hI := Iβ_ne_zero hβ
  set a : ℝ := 2 ^ (δ + k / 2) * ‖Iβ (δ + k / 2)‖ with ha_def
  set b : ℝ := 2 * (Cβ (δ + k / 2) * Jβ (δ + k / 2)) with hb_def
  have ha : 0 < a := by positivity
  have hb : 0 ≤ b := by
    have := Jβ_nonneg (δ + k / 2)
    have : 0 ≤ Cβ (δ + k / 2) := by rw [Cβ]; positivity
    positivity
  have hc0 := c0_pos k
  have hcK := cK_pos k hδ
  have hreal : ∀ N : ℕ, c0 k * cK k δ * (N * a - b) ≤
      A.toReal * ((c0 k * 2 ^ k) ^ (1 / q) * (N : ℝ) ^ (1 / q)) := by
    intro N
    have hlow := lower_real (k := k) hδ N
    have hup : ‖∫ x, Kfun δ x * φS k (δ + k / 2) N x‖ₑ ≤
        A * (ENNReal.ofReal (c0 k * (2 ^ k * N))) ^ (1 / q) :=
      (hpair N).trans (by gcongr; exact lintegral_φ_le hq0 hexp N)
    rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hup
    have hup' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hup
    rw [show c0 k * (2 ^ k * (N : ℝ)) = (c0 k * 2 ^ k) * N by ring,
      Real.mul_rpow (by positivity) (by positivity)] at hup'
    linarith
  apply no_sublinear (α := c0 k * cK k δ * a) (B := c0 k * cK k δ * b)
    (D := A.toReal * (c0 k * 2 ^ k) ^ (1 / q)) (θ := 1 / q) (by positivity) (by positivity)
    (by rw [div_lt_one hq0]; linarith) (by positivity) (by positivity)
  intro N
  have := hreal N
  linarith

end BR3

open BR3 in
theorem OMA.solution : OMA.R_wp_bochner_riesz_conjecture_R1.H3 := by
  intro n hn p δ hp hδ hcrit
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact main_k hp hδ hcrit
