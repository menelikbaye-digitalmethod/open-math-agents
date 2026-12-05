import OMAStatements.S_mo_191900
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Filter MeasureTheory Set
open scoped Topology

namespace OMA.S_mo_191900

private noncomputable def realGaussian (t q : ℝ) : ℝ :=
  Real.exp (-q ^ 2 / (2 * t)) / Real.sqrt (2 * Real.pi * t)

private noncomputable def gaussian (z : ℂ) (q : ℝ) : ℂ :=
  Complex.exp (-(q : ℂ) ^ 2 / (2 * z)) / ((2 * (Real.pi : ℂ) * z) ^ (1 / 2 : ℂ))

private noncomputable def reflected (z : ℂ) (x y : ℝ) : ℂ :=
  if 0 < x * y then gaussian z (x - y) - gaussian z (x + y) else 0

private lemma gaussian_real {t : ℝ} (ht : 0 < t) (q : ℝ) :
    gaussian t q = (realGaussian t q : ℂ) := by
  rw [gaussian, realGaussian, Complex.ofReal_div, Complex.ofReal_exp]
  push_cast
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
  push_cast
  congr 2

private lemma realGaussian_nonneg (t q : ℝ) : 0 ≤ realGaussian t q := by
  unfold realGaussian
  positivity

private lemma realGaussian_even (t q : ℝ) : realGaussian t (-q) = realGaussian t q := by
  simp [realGaussian]

private lemma realGaussian_le {t : ℝ} (ht : 0 < t) {a b : ℝ} (hab : b ^ 2 ≤ a ^ 2) :
    realGaussian t a ≤ realGaussian t b := by
  unfold realGaussian
  gcongr

private lemma realGaussian_integrable {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun u => realGaussian t (u - x)) := by
  have h : Integrable (fun u : ℝ => Real.exp (-(1 / (2 * t)) * u ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  convert (h.div_const (Real.sqrt (2 * Real.pi * t))).comp_sub_right x using 1
  ext u
  simp [realGaussian]
  ring_nf

private lemma realGaussian_mass {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y, realGaussian t (x - y)) = 1 := by
  have heq : (fun y => realGaussian t (x - y)) =
      fun y => Real.exp (-(1 / (2 * t)) * (y - x) ^ 2) / Real.sqrt (2 * Real.pi * t) := by
    ext y
    simp [realGaussian]
    ring_nf
  rw [heq, integral_div,
    integral_sub_right_eq_self (fun u : ℝ => Real.exp (-(1 / (2*t)) * u^2)) x,
    integral_gaussian]
  have hc : Real.pi / (1 / (2*t)) = 2*Real.pi*t := by
    field_simp
  rw [hc, div_self (ne_of_gt (Real.sqrt_pos.2 (by positivity)))]

private lemma realGaussian_product {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y u : ℝ) :
    realGaussian s (x-u) * realGaussian t (u-y) =
      (Real.exp (-(x-y)^2/(2*(s+t))) /
        (Real.sqrt (2 * Real.pi * s) * Real.sqrt (2 * Real.pi * t))) *
      Real.exp (-((s+t)/(2*s*t)) * (u-(t*x+s*y)/(s+t))^2) := by
  rw [realGaussian, realGaussian, div_mul_div_comm, mul_comm (_ / _), ← mul_div_assoc,
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  have hst : 0 < s + t := by positivity
  field_simp
  ring

private lemma realGaussian_mul_integrable {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    Integrable (fun u => realGaussian s (x-u) * realGaussian t (u-y)) := by
  simp_rw [realGaussian_product hs ht x y]
  apply Integrable.const_mul
  exact (integrable_exp_neg_mul_sq (show 0 < (s+t)/(2*s*t) by positivity)).comp_sub_right _

private lemma realGaussian_comp {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    (∫ u, realGaussian s (x-u) * realGaussian t (u-y)) = realGaussian (s+t) (x-y) := by
  simp_rw [realGaussian_product hs ht x y]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun u : ℝ => Real.exp (-((s+t)/(2*s*t)) * u^2))
      ((t*x+s*y)/(s+t)), integral_gaussian, realGaussian]
  have hπ := Real.pi_pos
  have hst : 0 < s+t := by positivity
  have hs' : Real.sqrt (2 * Real.pi * s) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have ht' : Real.sqrt (2 * Real.pi * t) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have hst' : Real.sqrt (2 * Real.pi * (s+t)) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have hu : Real.sqrt (Real.pi / ((s+t)/(2*s*t))) * Real.sqrt (2*Real.pi*(s+t)) =
      Real.sqrt (2*Real.pi*s) * Real.sqrt (2*Real.pi*t) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (show 0 ≤ 2*Real.pi*s by positivity)]
    congr 1
    field_simp
  rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hs' ht') hst']
  simpa only [mul_assoc] using congrArg (Real.exp (-(x-y)^2/(2*(s+t))) * ·) hu

private lemma gaussian_even (z : ℂ) (q : ℝ) : gaussian z (-q) = gaussian z q := by
  simp [gaussian]

private lemma gaussian_continuous_space (z : ℂ) : Continuous (gaussian z) := by
  unfold gaussian
  fun_prop

private lemma gaussian_norm {t : ℝ} (ht : 0 < t) (q : ℝ) :
    ‖gaussian t q‖ = realGaussian t q := by
  rw [gaussian_real ht, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (realGaussian_nonneg t q)]

private lemma reflected_measurable (z : ℂ) :
    Measurable (fun p : ℝ × ℝ => reflected z p.1 p.2) := by
  apply Measurable.ite
  · exact measurableSet_lt measurable_const (measurable_fst.mul measurable_snd)
  · exact ((gaussian_continuous_space z).measurable.comp
      (measurable_fst.sub measurable_snd)).sub
      ((gaussian_continuous_space z).measurable.comp (measurable_fst.add measurable_snd))
  · exact measurable_const

private lemma reflected_hermitian {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    reflected t x y = star (reflected t y x) := by
  have hsub : gaussian (t : ℂ) (y-x) = gaussian t (x-y) := by
    rw [show y-x = -(x-y) by ring, gaussian_even]
  rw [reflected, reflected, mul_comm y x, hsub, add_comm y x]
  split <;> simp [gaussian_real ht]

private lemma reflected_norm_le {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ‖reflected t x y‖ ≤ realGaussian t (x-y) := by
  by_cases h : 0 < x*y
  · have he := realGaussian_le ht (show (x-y)^2 ≤ (x+y)^2 by nlinarith)
    simp only [reflected, if_pos h, gaussian_real ht, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr he)]
    linarith [realGaussian_nonneg t (x+y)]
  · simp [reflected, h, realGaussian_nonneg]

private lemma realGaussian_bound {t : ℝ} (ht : 0 < t) (x : ℝ) :
    realGaussian t x ≤ Real.exp (-x^2/(4*t)) / Real.sqrt t := by
  have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hq : 0 ≤ x^2 / (4*t) := by positivity
  have he : -x^2 / (2*t) ≤ -x^2 / (4*t) := calc
    _ = -(x^2/(4*t))*2 := by ring
    _ ≤ _ := by rw [neg_div]; linarith
  calc
    realGaussian t x ≤ Real.exp (-x^2/(4*t)) / Real.sqrt (2*Real.pi*t) :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr he) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.sqrt_pos.2 ht)
      (Real.sqrt_le_sqrt (by simpa using mul_le_mul_of_nonneg_right hπ ht.le))

private lemma gaussian_bounded {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ‖gaussian t (x-y)‖ ≤ realGaussian t 0 :=
  (gaussian_norm ht _).trans_le (realGaussian_le ht (by simpa using sq_nonneg (x-y)))

private lemma reflected_integrable {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (reflected t x) := by
  apply (realGaussian_integrable ht x).mono'
  · exact ((reflected_measurable t).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact ae_of_all _ fun u => by
      rw [← realGaussian_even t (u-x), neg_sub]
      exact reflected_norm_le ht x u

private noncomputable def mask (x : ℝ) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  if 0 < x*y then f y else 0

-- Reflect the data on the half-line containing x across the Dirichlet boundary.
private noncomputable def oddExtension (x : ℝ) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  mask x f y - mask x f (-y)

private lemma mask_integrable (x : ℝ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (mask x f) := by
  change Integrable ({y | 0 < x*y}.indicator f)
  exact hf.indicator (measurableSet_lt measurable_const (measurable_const.mul measurable_id))

private lemma oddExtension_integrable (x : ℝ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (oddExtension x f) :=
  (mask_integrable x hf).sub
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable
      (mask_integrable x hf))

private lemma integral_reflected_eq {t : ℝ} (ht : 0 < t) (x : ℝ)
    {f : ℝ → ℂ} (hf : Integrable f) :
    (∫ u, reflected t x u * f u) =
      ∫ u, gaussian t (x-u) * oddExtension x f u := by
  have hb {g : ℝ → ℂ} (hg : Integrable g) :
      Integrable (fun u : ℝ => gaussian t (x-u) * g u) := by
    have hc : Continuous (fun u : ℝ => gaussian t (x-u)) :=
      (gaussian_continuous_space t).comp (by fun_prop : Continuous (fun u : ℝ => x-u))
    exact hg.bdd_mul hc.aestronglyMeasurable (ae_of_all _ (gaussian_bounded ht x))
  have h₁ := hb (mask_integrable x hf)
  have h₂ : Integrable (fun u : ℝ => gaussian t (x-u) * mask x f (-u)) :=
    hb ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable
      (mask_integrable x hf))
  have h₃ : Integrable (fun u : ℝ => gaussian t (x+u) * mask x f u) := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable h₂
    simpa [Function.comp_def] using h
  have heq : (fun u => reflected t x u * f u) =
      fun u => gaussian t (x-u) * mask x f u - gaussian t (x+u) * mask x f u := by
    ext u
    by_cases h : 0 < x*u <;> simp [reflected, mask, h, sub_mul]
  rw [heq, integral_sub h₁ h₃]
  simp_rw [oddExtension, mul_sub]
  rw [integral_sub h₁ h₂]
  congr 1
  simpa only [neg_neg, sub_neg_eq_add] using
    (integral_neg_eq_self (fun u : ℝ => gaussian t (x-u) * mask x f (-u)) volume)

private lemma gaussian_comp {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    (∫ u, gaussian s (x-u) * gaussian t (u-y)) = gaussian (↑(s+t)) (x-y) := by
  simp_rw [gaussian_real (add_pos hs ht), gaussian_real hs, gaussian_real ht, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal, realGaussian_comp hs ht]

private lemma gaussian_mul_integrable {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    Integrable (fun u => gaussian s (x-u) * gaussian t (u-y)) := by
  simp_rw [gaussian_real hs, gaussian_real ht, ← Complex.ofReal_mul]
  exact (realGaussian_mul_integrable hs ht x y).ofReal

private lemma oddExtension_reflected (z : ℂ) (x y u : ℝ) :
    oddExtension x (fun v => reflected z v y) u =
      if 0 < x*y then gaussian z (u-y) - gaussian z (u+y) else 0 := by
  unfold oddExtension mask reflected
  have h₁ : gaussian z (-u-y) = gaussian z (u+y) := by
    rw [show -u-y = -(u+y) by ring, gaussian_even]
  have h₂ : gaussian z (-u+y) = gaussian z (u-y) := by
    rw [show -u+y = -(u-y) by ring, gaussian_even]
  dsimp only
  rw [h₁, h₂]
  rcases lt_trichotomy x 0 with hx | hx | hx <;>
    rcases lt_trichotomy y 0 with hy | hy | hy <;>
    rcases lt_trichotomy u 0 with hu | hu | hu <;>
    simp_all [mul_pos_iff, mul_neg_iff, gaussian_even, not_lt_of_gt]

private lemma reflected_comp {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    reflected (↑(s+t)) x y = ∫ u, reflected s x u * reflected t u y := by
  have heq : (fun u => reflected t u y) = reflected t y := by
    ext u
    symm
    have hsub : gaussian (t : ℂ) (y-u) = gaussian t (u-y) := by
      rw [show y-u = -(u-y) by ring, gaussian_even]
    simp only [reflected, mul_comm y u, add_comm y u, hsub]
  rw [integral_reflected_eq hs x (heq ▸ reflected_integrable ht y)]
  simp_rw [oddExtension_reflected]
  by_cases h : 0 < x*y
  · simp_rw [if_pos h, mul_sub, ← sub_neg_eq_add _ y]
    rw [integral_sub (gaussian_mul_integrable hs ht x y) (gaussian_mul_integrable hs ht x (-y)),
      gaussian_comp hs ht, gaussian_comp hs ht, sub_neg_eq_add, reflected, if_pos h]
  · simp [reflected, h]

private lemma tendsTo_gaussian {f : ℝ → ℂ} (hf : Integrable f) {x : ℝ}
    (hfx : ContinuousAt f x) :
    Tendsto (fun t : ℝ => ∫ y, gaussian t (x-y) * f y) (𝓝[>] 0) (𝓝 (f x)) := by
  let c : ℝ := (2*Real.pi^2)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hc_lim : Tendsto (fun t : ℝ => c * t⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop hc
  apply ((Real.tendsto_integral_gaussian_smul' hf hfx).comp hc_lim).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hcoeff : Real.pi * (c*t⁻¹) = (2*Real.pi*t)⁻¹ := by
    dsimp [c]
    field_simp [Real.pi_ne_zero]
  change (∫ y : ℝ,
    (((Real.pi : ℂ) * ↑(c*t⁻¹)) ^ (↑(Module.finrank ℝ ℝ)/2 : ℂ) *
      Complex.exp (-(Real.pi : ℂ)^2 * ↑(c*t⁻¹) * ↑‖x-y‖^2)) • f y) = _
  congr 1
  ext y
  have hcoeff' : ((Real.pi : ℂ) * ↑(c*t⁻¹)) ^ (1/2 : ℂ) =
      (↑(Real.sqrt (2*Real.pi*t)) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, hcoeff, ← show (↑(1/2 : ℝ) : ℂ) = (1/2 : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), Real.inv_rpow (by positivity : 0 ≤ 2*Real.pi*t),
      ← Real.sqrt_eq_rpow, Complex.ofReal_inv]
  have hexp : -Real.pi^2 * (c*t⁻¹) * ‖x-y‖^2 = -(x-y)^2/(2*t) := by
    rw [Real.norm_eq_abs, sq_abs]
    dsimp [c]
    field_simp [Real.pi_ne_zero]
  rw [Module.finrank_self, Nat.cast_one, smul_eq_mul, hcoeff', ← Complex.ofReal_pow,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    hexp, gaussian_real ht', realGaussian]
  rw [← Complex.ofReal_exp, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 2
  ring

private lemma oddExtension_eq_near {f : ℝ → ℂ} {x : ℝ} (hx : x ≠ 0) :
    oddExtension x f =ᶠ[𝓝 x] f := by
  have hmul : ContinuousAt (fun y : ℝ => x*y) x := by fun_prop
  have h : ∀ᶠ y in 𝓝 x, 0 < x*y :=
    ContinuousAt.eventually_lt continuousAt_const hmul (mul_self_pos.mpr hx)
  filter_upwards [h] with y hy
  simp [oddExtension, mask, hy, mul_neg, not_lt.mpr (neg_nonpos.mpr hy.le)]

private lemma reflected_tendsTo {f : ℝ → ℂ} (hf : Integrable f) {x : ℝ}
    (hx : x ≠ 0) (hfx : ContinuousAt f x) :
    Tendsto (fun t : ℝ => ∫ y, reflected t x y * f y) (𝓝[>] 0) (𝓝 (f x)) := by
  have heq := oddExtension_eq_near (f := f) hx
  have h := tendsTo_gaussian (oddExtension_integrable x hf) (hfx.congr heq.symm)
  rw [heq.eq_of_nhds] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht using (integral_reflected_eq ht x hf).symm

private lemma reflected_integral_bound {t C : ℝ} (ht : 0 < t)
    (x : ℝ) (f : ℝ → ℂ) (hf : ∀ y, ‖f y‖ ≤ C) :
    ‖∫ y, reflected t x y * f y‖ ≤ C := by
  calc
    ‖∫ y, reflected t x y * f y‖ ≤ ∫ y, realGaussian t (x-y)*C := by
      apply norm_integral_le_of_norm_le
      · have h := (realGaussian_integrable ht x).mul_const C
        simpa only [← realGaussian_even t (x-_) , neg_sub] using h
      · exact ae_of_all _ fun y => by
          rw [norm_mul]
          exact mul_le_mul (reflected_norm_le ht _ _) (hf y) (norm_nonneg _)
            (realGaussian_nonneg _ _)
    _ = C := by rw [integral_mul_const, realGaussian_mass ht, one_mul]

private lemma reflected_weakIdentity (f g : ℝ → ℂ) (hf : Continuous f)
    (hcf : HasCompactSupport f) (hg : Continuous g) (hcg : HasCompactSupport g) :
    Tendsto (fun t : ℝ => ∫ x, star (g x) * (∫ y, reflected t x y * f y))
      (𝓝[>] 0) (𝓝 (∫ x, star (g x) * f x)) := by
  obtain ⟨C, hC⟩ := (hcf.isCompact_range hf).isBounded.exists_norm_le
  have hfC (x : ℝ) : ‖f x‖ ≤ C := hC _ ⟨x, rfl⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖ * C)
  · exact Eventually.of_forall fun t => by
      have hm := (reflected_measurable t).mul (hf.measurable.comp measurable_snd)
      have hs := hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
      exact ((Complex.continuous_conj.comp hg).measurable.mul hs.measurable).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ae_of_all _ fun x => by
      rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left (reflected_integral_bound ht x f hfC) (norm_nonneg _)
  · exact (hg.integrable_of_hasCompactSupport hcg).norm.mul_const _
  · filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
    exact tendsto_const_nhds.mul
      (reflected_tendsTo (hf.integrable_of_hasCompactSupport hcf) hx hf.continuousAt)

private lemma gaussian_differentiable {z : ℂ} (hz : z ≠ 0)
    (hslit : (2 * (Real.pi : ℂ) * z) ∈ Complex.slitPlane) (q : ℝ) :
    DifferentiableAt ℂ (fun w : ℂ => gaussian w q) z := by
  have h₁ : DifferentiableAt ℂ (fun w : ℂ => 2 * w) z := by fun_prop
  have h₂ : DifferentiableAt ℂ (fun w : ℂ => 2 * (Real.pi : ℂ) * w) z := by fun_prop
  have h₃ : DifferentiableAt ℂ (fun w : ℂ => -(q : ℂ)^2 / (2*w)) z :=
    (differentiableAt_const _).div h₁ (mul_ne_zero (by norm_num) hz)
  exact h₃.cexp.div (h₂.cpow (differentiableAt_const _) hslit)
    (Complex.cpow_ne_zero_iff.mpr (Or.inl
      (mul_ne_zero (show 2 * (Real.pi : ℂ) ≠ 0 by exact_mod_cast
        (show 2 * Real.pi ≠ 0 by positivity)) hz)))

private lemma reflected_holomorphic (x y : ℝ) :
    DifferentiableOn ℂ (fun z => reflected z x y) {z | 0 < z.re} := by
  intro z hz
  have hz' : 0 < z.re := hz
  have hz₀ : z ≠ 0 := by rintro rfl; simp at hz'
  have hslit : (2 * (Real.pi : ℂ) * z) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simp [Complex.mul_re]
    positivity
  by_cases h : 0 < x*y
  · simp only [reflected, if_pos h]
    exact DifferentiableAt.differentiableWithinAt
      ((gaussian_differentiable hz₀ hslit (x-y)).sub
        (gaussian_differentiable hz₀ hslit (x+y)))
  · simp only [reflected, if_neg h]
    exact differentiableWithinAt_const _

private lemma gaussian_exponent_re (z : ℂ) (q : ℝ) :
    (-(q : ℂ)^2 / (2*z)).re = -(q^2) / 2 * z⁻¹.re := by
  rw [show -(q : ℂ)^2 / (2*z) = ((-(q^2)/2 : ℝ) : ℂ)*z⁻¹ by
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma reflected_ne_zero {z : ℂ} (hz : 0 < z.re) :
    reflected z 1 Real.pi ≠ 0 := by
  have hz₀ : z ≠ 0 := by rintro rfl; simp at hz
  have hi : 0 < z⁻¹.re :=
    Complex.inv_re z ▸ div_pos hz (Complex.normSq_pos.mpr hz₀)
  have hlt : (1-Real.pi)^2 < (1+Real.pi)^2 := by nlinarith [Real.pi_pos]
  have heq : Complex.exp (-(↑(1-Real.pi) : ℂ)^2/(2*z)) ≠
      Complex.exp (-(↑(1+Real.pi) : ℂ)^2/(2*z)) := by
    apply ne_of_apply_ne norm
    simp only [Complex.norm_exp, gaussian_exponent_re]
    exact ne_of_gt (Real.exp_lt_exp.mpr (by nlinarith))
  have hd : ((2*(Real.pi : ℂ)*z) ^ (1/2 : ℂ)) ≠ 0 := by
    apply Complex.cpow_ne_zero_iff.mpr
    left
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) hz₀
  simp only [reflected, one_mul, if_pos Real.pi_pos, gaussian, ← sub_div]
  exact div_ne_zero (sub_ne_zero.mpr heq) hd

-- At imaginary time the two Gaussian phases differ by one full turn.
private lemma reflected_boundary (z : ℂ) (hz : z = Complex.I ∨ z = -Complex.I) :
    reflected z 1 Real.pi = 0 := by
  let a : ℂ := -(↑(1-Real.pi) : ℂ)^2 / (2*Complex.I)
  let b : ℂ := -(↑(1+Real.pi) : ℂ)^2 / (2*Complex.I)
  have hab : b = a + 2 * (Real.pi : ℂ) * Complex.I := by
    dsimp [a,b]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev, Complex.inv_I]
    ring
  have h : Complex.exp a = Complex.exp b := by
    rw [hab, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [reflected, one_mul, if_pos Real.pi_pos, gaussian]
  rcases hz with rfl | rfl
  · change Complex.exp a / _ - Complex.exp b / _ = 0
    rw [h, sub_self]
  · rw [mul_neg, div_neg, div_neg]
    change Complex.exp (-a) / _ - Complex.exp (-b) / _ = 0
    rw [Complex.exp_neg, Complex.exp_neg, h, sub_self]

private noncomputable def arc (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ)*Complex.I)

private lemma arc_re (θ : ℝ) : (arc θ).re = Real.cos θ := by
  simp [arc, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re]

private lemma gaussian_arc_norm {r : ℝ} (hr : 0 < r) (θ q : ℝ) :
    ‖gaussian ((r : ℂ) * arc θ) q‖ =
      Real.exp (-q^2 * Real.cos θ/(2*r)) / Real.sqrt (2*Real.pi*r) := by
  let z : ℂ := (r : ℂ) * arc θ
  have hnorm : ‖z‖ = r := by
    simp [z, arc, Complex.norm_exp, Complex.mul_re, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
  have hre : z.re = r*Real.cos θ := by simp [z, Complex.mul_re, arc_re]
  have hinv : z⁻¹.re = Real.cos θ / r := by
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq, hnorm, hre]
    field_simp
  have hden : ‖(2 * (Real.pi : ℂ) * z) ^ (1/2 : ℂ)‖ = Real.sqrt (2*Real.pi*r) := by
    rw [← show (↑(1/2 : ℝ) : ℂ) = (1/2 : ℂ) by norm_num, Complex.norm_cpow_real,
      Real.sqrt_eq_rpow, norm_mul, norm_mul, hnorm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
  change ‖gaussian z q‖ = _
  rw [gaussian, norm_div, hden, Complex.norm_exp, gaussian_exponent_re, hinv]
  congr 2
  ring

private lemma reflected_arc_bound {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioo (-Real.pi/2) (Real.pi/2)) (x y : ℝ) :
    ‖reflected ((r : ℂ) * arc θ) x y‖ ≤
      Real.exp (-(x-y)^2 * Real.cos θ/(2*r)) / Real.sqrt (r*Real.cos θ) := by
  have hc := Real.cos_pos_of_mem_Ioo (by simpa only [neg_div] using hθ)
  by_cases h : 0 < x*y
  · let z : ℂ := (r : ℂ) * arc θ
    let b : ℝ := Real.exp (-(x-y)^2 * Real.cos θ/(2*r))
    have hb : 0 ≤ b := Real.exp_nonneg _
    have hle : ‖gaussian z (x+y)‖ ≤ ‖gaussian z (x-y)‖ := by
      dsimp [z]
      rw [gaussian_arc_norm hr, gaussian_arc_norm hr]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by nlinarith) hc.le
    have hsin : 0 < Real.sqrt (r*Real.cos θ) := Real.sqrt_pos.2 (mul_pos hr hc)
    have hs : 2 * Real.sqrt (r*Real.cos θ) ≤ Real.sqrt (2*Real.pi*r) := calc
      _ = Real.sqrt (4*(r*Real.cos θ)) := by
        rw [Real.sqrt_mul (show 0 ≤ (4:ℝ) by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
      _ ≤ _ := by
        apply Real.sqrt_le_sqrt
        have hc' := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hr.le
        have hp := mul_le_mul_of_nonneg_right Real.two_le_pi hr.le
        linarith
    calc
      ‖reflected z x y‖ ≤ ‖gaussian z (x-y)‖ + ‖gaussian z (x+y)‖ := by
        simpa only [reflected, if_pos h] using norm_sub_le (gaussian z (x-y)) (gaussian z (x+y))
      _ ≤ ‖gaussian z (x-y)‖ + ‖gaussian z (x-y)‖ :=
        add_le_add (le_refl _) hle
      _ = (2*b) / Real.sqrt (2*Real.pi*r) := by
        dsimp [z,b]
        rw [gaussian_arc_norm hr]
        ring
      _ ≤ b / Real.sqrt (r*Real.cos θ) := by
        apply (div_le_div_iff₀ (Real.sqrt_pos.2 (by positivity)) hsin).2
        simpa only [mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_left hs hb
  · simp only [reflected, if_neg h, norm_zero]
    positivity

private lemma reflected_isHeatKernel : IsHeatKernel reflected where
  measurable z _ := reflected_measurable z
  hermitian _ ht := ae_of_all _ fun p => reflected_hermitian ht p.1 p.2
  gaussian t ht x y := by
    apply (reflected_norm_le ht x y).trans
    simpa [Module.finrank_self, Real.norm_eq_abs, sq_abs, Real.sqrt_eq_rpow,
      Real.rpow_neg ht.le, div_eq_mul_inv, mul_comm] using realGaussian_bound ht (x-y)
  angularGaussian r θ hr hθ x y := by
    simpa [arc, Module.finrank_self, Real.norm_eq_abs, sq_abs, Real.sqrt_eq_rpow, div_eq_mul_inv,
      Real.rpow_neg (mul_nonneg hr.le (Real.cos_pos_of_mem_Ioo
        (by simpa only [neg_div] using hθ)).le), mul_comm] using reflected_arc_bound hr hθ x y
  compose _ _ hs ht := ae_of_all _ fun p => reflected_comp hs ht p.1 p.2
  weakIdentity := reflected_weakIdentity
  holomorphic := reflected_holomorphic

private lemma arc_boundary : arc (Real.pi/2) = Complex.I := by
  unfold arc
  push_cast
  exact Complex.exp_pi_div_two_mul_I

private lemma arc_neg_boundary : arc (-(Real.pi/2)) = -Complex.I := by
  unfold arc
  push_cast
  rw [← neg_div]
  exact Complex.exp_neg_pi_div_two_mul_I

private lemma reflected_continuous_boundary (z : ℂ) (hz : z = Complex.I ∨ z = -Complex.I) :
    ContinuousAt (fun z => reflected z 1 Real.pi) z := by
  have hz₀ : z ≠ 0 := by rcases hz with rfl | rfl <;> simp
  have hslit : (2 * (Real.pi : ℂ) * z) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    rcases hz with rfl | rfl <;>
      simp [Complex.mul_im, Complex.mul_re, Real.pi_ne_zero]
  simp only [reflected, one_mul, if_pos Real.pi_pos]
  exact ((gaussian_differentiable hz₀ hslit _).sub
    (gaussian_differentiable hz₀ hslit _)).continuousAt

private lemma not_convex_log_reflected :
    ¬ ConvexOn ℝ (Ioo (-Real.pi/2) (Real.pi/2))
      (fun θ => Real.log ‖reflected (arc θ) 1 Real.pi‖) := by
  intro h
  let A : ℝ → ℝ := fun θ => ‖reflected (arc θ) 1 Real.pi‖
  have hπ := Real.pi_pos
  have hArc : Continuous arc := by unfold arc; fun_prop
  have hpos {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi/2) (Real.pi/2)) : 0 < A θ :=
    norm_pos_iff.mpr (reflected_ne_zero (arc_re θ ▸ Real.cos_pos_of_mem_Ioo (by simpa only [neg_div] using hθ)))
  have hpos₀ : 0 < A 0 := hpos ⟨by linarith, by linarith⟩
  have h₁ : A (Real.pi/2) = 0 := by
    simp [A, arc_boundary, reflected_boundary _ (Or.inl rfl)]
  have h₂ : A (-(Real.pi/2)) = 0 := by
    simp [A, arc_neg_boundary, reflected_boundary _ (Or.inr rfl)]
  have hc₁ : ContinuousAt A (Real.pi/2) :=
    ((reflected_continuous_boundary _ (Or.inl arc_boundary)).comp hArc.continuousAt).norm
  have hc₂ : ContinuousAt A (-(Real.pi/2)) :=
    ((reflected_continuous_boundary _ (Or.inr arc_neg_boundary)).comp hArc.continuousAt).norm
  have hp : ∀ᶠ θ in 𝓝 (Real.pi/2), A θ < A 0 :=
    hc₁.eventually_lt continuousAt_const (h₁ ▸ hpos₀)
  have hm : ∀ᶠ θ in 𝓝 (Real.pi/2), A (-θ) < A 0 :=
    (hc₂.comp continuousAt_neg).eventually_lt continuousAt_const (h₂ ▸ hpos₀)
  have hnear : ∀ᶠ θ in 𝓝 (Real.pi/2), 0 < θ := Ioi_mem_nhds (by positivity)
  have he : ∀ᶠ θ in 𝓝[<] (Real.pi/2), 0 < θ ∧ A θ < A 0 ∧ A (-θ) < A 0 :=
    nhdsWithin_le_nhds (hnear.and (hp.and hm))
  have hbelow : ∀ᶠ θ in 𝓝[<] (Real.pi/2), θ < Real.pi/2 := self_mem_nhdsWithin
  obtain ⟨θ, hlo, hθ, hplus, hminus⟩ := (hbelow.and he).exists
  have hL : -θ ∈ Ioo (-Real.pi/2) (Real.pi/2) := ⟨by linarith [show θ < Real.pi/2 from hlo], by linarith⟩
  have hR : θ ∈ Ioo (-Real.pi/2) (Real.pi/2) := ⟨by linarith, hlo⟩
  have hlogL := Real.log_lt_log (hpos hL) hminus
  have hlogR := Real.log_lt_log (hpos hR) hplus
  have hconv := h.2
  have hmid := hconv hL hR (a := (1/2 : ℝ)) (b := (1/2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  change Real.log (A ((1/2 : ℝ) * -θ + (1/2 : ℝ)*θ)) ≤
    (1/2 : ℝ)*Real.log (A (-θ)) + (1/2 : ℝ)*Real.log (A θ) at hmid
  rw [show (1/2 : ℝ) * -θ + (1/2 : ℝ)*θ = 0 by ring] at hmid
  linarith

end OMA.S_mo_191900

open OMA.S_mo_191900 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_191900.main) := by
  intro h
  have hconv := h ℝ reflected reflected_isHeatKernel 1 zero_lt_one 1 Real.pi
    (by linarith [Real.two_le_pi])
  apply not_convex_log_reflected
  simpa [arc] using hconv
