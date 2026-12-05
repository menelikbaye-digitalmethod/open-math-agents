import OMAStatements.S_mo_437639
import Mathlib

namespace OMA.MO437639

open MeasureTheory Complex
open scoped ENNReal NNReal Topology

private lemma integrable_exp_neg_mul_norm_sq {d : ℕ} {α : ℝ} (hα : 0 < α) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-α * ‖y‖ ^ 2)) volume := by
  have hprod : Integrable (fun x : Fin d → ℝ => ∏ i : Fin d, Real.exp (-α * x i ^ 2)) volume :=
    Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq hα
  have hcomp :
      Integrable ((fun x : Fin d → ℝ => ∏ i : Fin d, Real.exp (-α * x i ^ 2)) ∘
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm) volume :=
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).mpr hprod
  refine hcomp.congr (ae_of_all _ fun y => ?_)
  dsimp only [Function.comp_apply]
  rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [MeasurableEquiv.coe_toLp_symm, Real.norm_eq_abs, sq_abs]

private lemma integrable_exp_neg_mul_norm_sq_sub {d : ℕ} {α : ℝ} (hα : 0 < α)
    (a : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-α * ‖a - y‖ ^ 2)) volume := by
  have h := ((Measure.measurePreserving_sub_left
    (volume : Measure (EuclideanSpace ℝ (Fin d))) a).integrable_comp_emb
    (MeasurableEquiv.subLeft a).measurableEmbedding).mpr (integrable_exp_neg_mul_norm_sq hα)
  exact h

private lemma memLp_exp_neg_mul_norm_sq {d : ℕ} {α : ℝ} (hα : 0 < α)
    (a : EuclideanSpace ℝ (Fin d)) (q : ℝ≥0∞) (hq : 1 ≤ q) :
    MemLp (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-α * ‖a - y‖ ^ 2)) q volume := by
  by_cases hq_top : q = ⊤
  · subst hq_top
    refine memLp_top_of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 ?_
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖a - y‖])
  · have hq0 : q ≠ 0 := by
      intro h0
      rw [h0] at hq
      simp at hq
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    rw [← memLp_norm_rpow_iff (Continuous.aestronglyMeasurable (by fun_prop)) hq0 hq_top]
    have hqq : q / q = 1 := ENNReal.div_self hq0 hq_top
    rw [hqq, memLp_one_iff_integrable]
    have hint : Integrable
        (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-(q.toReal * α) * ‖a - y‖ ^ 2)) volume :=
      integrable_exp_neg_mul_norm_sq_sub (mul_pos hq_pos hα) a
    refine hint.congr (ae_of_all _ fun y => ?_)
    dsimp only
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_mul]
    congr 1
    ring

private lemma holderConj_exists {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ q : ℝ≥0∞, 1 ≤ q ∧ ENNReal.HolderConjugate p q := by
  refine ⟨(1 - p⁻¹)⁻¹, ENNReal.one_le_inv.mpr tsub_le_self, ?_⟩
  rw [ENNReal.holderConjugate_iff, inv_inv]
  exact add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr hp)

private lemma integrable_abs_mul_exp {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : MemLp v p volume)
    {α : ℝ} (hα : 0 < α) (a : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) => |v y| * Real.exp (-α * ‖a - y‖ ^ 2)) volume := by
  obtain ⟨q, hq, hpq⟩ := holderConj_exists hp
  have hv' : MemLp (fun y => |v y|) p volume := by
    simpa only [Real.norm_eq_abs] using hv.norm
  exact hv'.integrable_mul (memLp_exp_neg_mul_norm_sq hα a q hq)

private lemma norm_sq_add_smul_single {d : ℕ} [NeZero d] (a y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ‖(a + t • PiLp.single 2 (0 : Fin d) (1 : ℝ)) - y‖ ^ 2 =
      t ^ 2 + 2 * (a 0 - y 0) * t + ‖a - y‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.single_apply, Real.norm_eq_abs, sq_abs]
  have hpt : ∀ i : Fin d,
      (a i + t * (if i = 0 then (1 : ℝ) else 0) - y i) ^ 2 =
        (a i - y i) ^ 2 + (if i = 0 then 2 * (a 0 - y 0) * t + t ^ 2 else 0) := by
    intro i
    split_ifs with hi
    · subst hi; ring
    · ring
  change ∑ i : Fin d, (a i + t * (if i = 0 then (1 : ℝ) else 0) - y i) ^ 2 =
      t ^ 2 + 2 * (a 0 - y 0) * t + ∑ i : Fin d, (a i - y i) ^ 2
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

private lemma gaussian_complex_bound {d : ℕ} [NeZero d] (a y : EuclideanSpace ℝ (Fin d))
    (R₀ : ℝ) {z : ℂ} (hz : ‖z‖ ≤ R₀) :
    (-(z ^ 2 + 2 * ((a 0 - y 0 : ℝ) : ℂ) * z + ((‖a - y‖ ^ 2 : ℝ) : ℂ))).re ≤
      3 * R₀ ^ 2 - (1 / 2 : ℝ) * ‖a - y‖ ^ 2 := by
  have hcoord : |a 0 - y 0| ≤ ‖a - y‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (a - y) 0
  have hsq : (a 0 - y 0) ^ 2 ≤ ‖a - y‖ ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) hcoord
    simpa only [sq_abs, ← sq] using this
  have hre_sq : z.re ^ 2 ≤ R₀ ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg z.re) ((Complex.abs_re_le_norm z).trans hz)
    simpa only [sq_abs, ← sq] using this
  have him_sq : z.im ^ 2 ≤ R₀ ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg z.im) ((Complex.abs_im_le_norm z).trans hz)
    simpa only [sq_abs, ← sq] using this
  have hre :
      (-(z ^ 2 + 2 * ((a 0 - y 0 : ℝ) : ℂ) * z + ((‖a - y‖ ^ 2 : ℝ) : ℂ))).re =
        -(z.re ^ 2 - z.im ^ 2 + 2 * (a 0 - y 0) * z.re + ‖a - y‖ ^ 2) := by
    simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, sq,
      sub_zero, mul_zero]
    ring
  rw [hre]
  nlinarith [sq_nonneg (a 0 - y 0 + 2 * z.re), sq_nonneg z.re]

private lemma norm_exp_quarter_bound (r : ℝ) :
    r * Real.exp (-(1 / 2 : ℝ) * r ^ 2) ≤ Real.exp (-(1 / 4 : ℝ) * r ^ 2) := by
  have h1 : r ≤ 1 + r ^ 2 / 4 := by nlinarith [sq_nonneg (r / 2 - 1)]
  have h2 : 1 + r ^ 2 / 4 ≤ Real.exp (r ^ 2 / 4) := by
    linarith [Real.add_one_le_exp (r ^ 2 / 4)]
  calc
    r * Real.exp (-(1 / 2 : ℝ) * r ^ 2)
        ≤ Real.exp (r ^ 2 / 4) * Real.exp (-(1 / 2 : ℝ) * r ^ 2) :=
      mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
    _ = Real.exp (-(1 / 4 : ℝ) * r ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring

theorem main_proof :
    ∀ (d : ℕ) [NeZero d] (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
      ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ), MemLp v p volume → ¬ v =ᵐ[volume] 0 →
      ∀ (c : ℝ), 0 < c → (∫ x : EuclideanSpace ℝ (Fin d), OMA.S_mo_437639.gaussianKernel c x) = 1 →
      ¬ ∃ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r ∧
        ∀ x ∈ Metric.ball a r,
          OMA.S_mo_437639.convAbsGaussian v c x = OMA.S_mo_437639.convAbsGaussian v c a := by
  intro d _ p hp hp_top v hv hv_nz c hc _ ⟨a, r, hr_pos, hconst⟩
  let u : EuclideanSpace ℝ (Fin d) → ℝ := OMA.S_mo_437639.convAbsGaussian v c
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := OMA.S_mo_437639.gaussianKernel c
  let e₀ : EuclideanSpace ℝ (Fin d) := PiLp.single 2 0 1
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀, PiLp.norm_single]
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0] at hp
    simp at hp
  have hp_real_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hua_pos : 0 < u a := by
    have hint : Integrable (fun y => |v y| * φ (a - y)) volume := by
      have h := (integrable_abs_mul_exp hp hv one_pos a).mul_const c
      refine h.congr (ae_of_all _ fun y => ?_)
      simp only [φ, OMA.S_mo_437639.gaussianKernel, neg_one_mul]
      ring
    have hnn : 0 ≤ᵐ[volume] fun y => |v y| * φ (a - y) :=
      ae_of_all _ fun y => mul_nonneg (abs_nonneg _) (mul_nonneg hc.le (Real.exp_pos _).le)
    have hge : 0 ≤ u a := integral_nonneg_of_ae hnn
    refine lt_of_le_of_ne hge (fun hzero => ?_)
    have hae : (fun y => |v y| * φ (a - y)) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero.symm
    apply hv_nz
    filter_upwards [hae] with y hy
    have hφ_pos : 0 < φ (a - y) := mul_pos hc (Real.exp_pos _)
    simp only [Pi.zero_apply, mul_eq_zero] at hy
    exact abs_eq_zero.mp (hy.resolve_right hφ_pos.ne')
  let F : ℂ → EuclideanSpace ℝ (Fin d) → ℂ := fun z y =>
    ((|v y| * c : ℝ) : ℂ) *
      Complex.exp (-(z ^ 2 + 2 * ((a 0 - y 0 : ℝ) : ℂ) * z + ((‖a - y‖ ^ 2 : ℝ) : ℂ)))
  let F' : ℂ → EuclideanSpace ℝ (Fin d) → ℂ := fun z y =>
    -(2 * z + 2 * ((a 0 - y 0 : ℝ) : ℂ)) * F z y
  let g : ℂ → ℂ := fun z => ∫ y, F z y
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) volume := by
    intro z
    have hv_abs : AEStronglyMeasurable (fun y => ((|v y| * c : ℝ) : ℂ)) volume := by
      have h1 : AEStronglyMeasurable (fun y => |v y|) volume :=
        (hv.aestronglyMeasurable.norm).congr (ae_of_all _ fun y => Real.norm_eq_abs (v y))
      exact Continuous.comp_aestronglyMeasurable (by fun_prop) (h1.mul_const c)
    have hexp : Continuous (fun y : EuclideanSpace ℝ (Fin d) =>
        Complex.exp (-(z ^ 2 + 2 * ((a 0 - y 0 : ℝ) : ℂ) * z + ((‖a - y‖ ^ 2 : ℝ) : ℂ)))) := by
      fun_prop
    exact hv_abs.mul hexp.aestronglyMeasurable
  have hF'_meas : ∀ z : ℂ, AEStronglyMeasurable (F' z) volume := by
    intro z
    have hlin : Continuous (fun y : EuclideanSpace ℝ (Fin d) =>
        -(2 * z + 2 * ((a 0 - y 0 : ℝ) : ℂ))) := by fun_prop
    exact hlin.aestronglyMeasurable.mul (hF_meas z)
  have hF_bound : ∀ (z₀ : ℂ), ∀ z ∈ Metric.ball z₀ 1, ∀ y,
      ‖F z y‖ ≤ (c * Real.exp (3 * (‖z₀‖ + 1) ^ 2)) *
        (|v y| * Real.exp (-(1 / 2 : ℝ) * ‖a - y‖ ^ 2)) := by
    intro z₀ z hz y
    have hzR : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hdist : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by ring_nf
        _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
        _ ≤ ‖z₀‖ + 1 := by linarith
    have hre := gaussian_complex_bound a y (‖z₀‖ + 1) hzR
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs,
      abs_of_pos hc, Complex.norm_exp]
    have hexp_le :
        Real.exp (-(z ^ 2 + 2 * ((a 0 - y 0 : ℝ) : ℂ) * z + ((‖a - y‖ ^ 2 : ℝ) : ℂ))).re ≤
          Real.exp (3 * (‖z₀‖ + 1) ^ 2) * Real.exp (-(1 / 2 : ℝ) * ‖a - y‖ ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      |v y| * c * Real.exp (-(z ^ 2 + 2 * ((a 0 - y 0 : ℝ) : ℂ) * z +
          ((‖a - y‖ ^ 2 : ℝ) : ℂ))).re
          ≤ |v y| * c * (Real.exp (3 * (‖z₀‖ + 1) ^ 2) *
              Real.exp (-(1 / 2 : ℝ) * ‖a - y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (abs_nonneg _) hc.le)
      _ = (c * Real.exp (3 * (‖z₀‖ + 1) ^ 2)) *
            (|v y| * Real.exp (-(1 / 2 : ℝ) * ‖a - y‖ ^ 2)) := by ring
  have hF_int : ∀ z : ℂ, Integrable (F z) volume := by
    intro z
    have hdom : Integrable (fun y => (c * Real.exp (3 * (‖z‖ + 1) ^ 2)) *
        (|v y| * Real.exp (-(1 / 2 : ℝ) * ‖a - y‖ ^ 2))) volume :=
      (integrable_abs_mul_exp hp hv (by norm_num) a).const_mul _
    refine hdom.mono (hF_meas z) (ae_of_all _ fun y => ?_)
    have hb := hF_bound z z (Metric.mem_ball_self one_pos) y
    rwa [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hc.le (Real.exp_pos _).le)
      (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le))]
  have hg_diff : Differentiable ℂ g := by
    intro z₀
    let R₀ := ‖z₀‖ + 1
    let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun y =>
      (c * Real.exp (3 * R₀ ^ 2) * (2 * R₀ + 2)) *
        (|v y| * Real.exp (-(1 / 4 : ℝ) * ‖a - y‖ ^ 2))
    have hbound_int : Integrable bound volume :=
      (integrable_abs_mul_exp hp hv (by norm_num) a).const_mul _
    have hdiff_pt : ∀ᵐ y ∂volume, ∀ z ∈ Metric.ball z₀ 1,
        HasDerivAt (fun w => F w y) (F' z y) z := by
      refine ae_of_all _ fun y z _ => ?_
      have harg : HasDerivAt
          (fun w : ℂ => -(w ^ 2 + 2 * ((a 0 - y 0 : ℝ) : ℂ) * w + ((‖a - y‖ ^ 2 : ℝ) : ℂ)))
          (-(2 * z + 2 * ((a 0 - y 0 : ℝ) : ℂ))) z := by
        have h1 : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by
          simpa using (hasDerivAt_pow 2 z)
        have h2 : HasDerivAt (fun w : ℂ => 2 * ((a 0 - y 0 : ℝ) : ℂ) * w)
            (2 * ((a 0 - y 0 : ℝ) : ℂ)) z := by
          simpa using ((hasDerivAt_id z).const_mul (2 * ((a 0 - y 0 : ℝ) : ℂ)))
        have h3 := (h1.add h2).add_const (((‖a - y‖ ^ 2 : ℝ) : ℂ))
        exact h3.fun_neg
      have hexp := harg.cexp
      have hmul := hexp.const_mul (((|v y| * c : ℝ) : ℂ))
      exact (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by
        simp only [F])).congr_deriv (by simp only [F', F]; ring)
    have hle_pt : ∀ᵐ y ∂volume, ∀ z ∈ Metric.ball z₀ 1, ‖F' z y‖ ≤ bound y := by
      refine ae_of_all _ fun y z hz => ?_
      have hzR : ‖z‖ ≤ R₀ := by
        have hdist : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
        calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by ring_nf
          _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
          _ ≤ R₀ := by linarith
      have hcoord : |a 0 - y 0| ≤ ‖a - y‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (a - y) 0
      have hlin : ‖-(2 * z + 2 * ((a 0 - y 0 : ℝ) : ℂ))‖ ≤ 2 * R₀ + 2 * ‖a - y‖ := by
        rw [norm_neg]
        calc
          ‖2 * z + 2 * ((a 0 - y 0 : ℝ) : ℂ)‖
              ≤ ‖2 * z‖ + ‖2 * ((a 0 - y 0 : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = 2 * ‖z‖ + 2 * |a 0 - y 0| := by
              simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 2 * R₀ + 2 * ‖a - y‖ := by linarith
      have hFb := hF_bound z₀ z hz y
      have hexp_q :
          (2 * R₀ + 2 * ‖a - y‖) * Real.exp (-(1 / 2 : ℝ) * ‖a - y‖ ^ 2) ≤
            (2 * R₀ + 2) * Real.exp (-(1 / 4 : ℝ) * ‖a - y‖ ^ 2) := by
        have hA : Real.exp (-(1 / 2 : ℝ) * ‖a - y‖ ^ 2) ≤
            Real.exp (-(1 / 4 : ℝ) * ‖a - y‖ ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖a - y‖])
        have hB := norm_exp_quarter_bound ‖a - y‖
        nlinarith [norm_nonneg z₀]
      calc
        ‖F' z y‖ = ‖-(2 * z + 2 * ((a 0 - y 0 : ℝ) : ℂ))‖ * ‖F z y‖ := norm_mul _ _
        _ ≤ (2 * R₀ + 2 * ‖a - y‖) *
              ((c * Real.exp (3 * R₀ ^ 2)) * (|v y| * Real.exp (-(1 / 2 : ℝ) * ‖a - y‖ ^ 2))) :=
          mul_le_mul hlin hFb (norm_nonneg _) (by positivity)
        _ = (c * Real.exp (3 * R₀ ^ 2)) * |v y| *
              ((2 * R₀ + 2 * ‖a - y‖) * Real.exp (-(1 / 2 : ℝ) * ‖a - y‖ ^ 2)) := by ring
        _ ≤ (c * Real.exp (3 * R₀ ^ 2)) * |v y| *
              ((2 * R₀ + 2) * Real.exp (-(1 / 4 : ℝ) * ‖a - y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_q (by positivity)
        _ = bound y := by simp only [bound]; ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ one_pos)
      (Filter.Eventually.of_forall hF_meas) (hF_int z₀) (hF'_meas z₀)
      hle_pt hbound_int hdiff_pt).2.differentiableAt
  have hg_real : ∀ t : ℝ, g (t : ℂ) = (u (a + t • e₀) : ℂ) := by
    intro t
    have hF_real : ∀ y : EuclideanSpace ℝ (Fin d),
        F (t : ℂ) y = ((|v y| * φ ((a + t • e₀) - y) : ℝ) : ℂ) := by
      intro y
      dsimp only [F, φ, OMA.S_mo_437639.gaussianKernel, e₀]
      rw [norm_sq_add_smul_single]
      push_cast [Complex.ofReal_exp]
      ring
    simp only [g, hF_real]
    rw [integral_complex_ofReal]
    rfl
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = ((u a : ℝ) : ℂ) := by
    let s : ℕ → ℝ := fun k => min (r / 2) 1 / ((k : ℝ) + 1)
    have hs_pos : ∀ k : ℕ, 0 < s k := fun k => by
      have : (0 : ℝ) < min (r / 2) 1 := lt_min (half_pos hr_pos) one_pos
      positivity
    have hs_lt : ∀ k : ℕ, s k < r := fun k => by
      have h1 : s k ≤ min (r / 2) 1 := div_le_self (lt_min (half_pos hr_pos) one_pos).le
        (by exact_mod_cast Nat.succ_pos k)
      have h2 : min (r / 2) 1 ≤ r / 2 := min_le_left _ _
      linarith
    have hs_tendsto : Filter.Tendsto (fun k => (s k : ℂ)) Filter.atTop (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun k => Complex.ofReal_ne_zero.mpr (hs_pos k).ne'⟩
      have h0 : Filter.Tendsto s Filter.atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      exact (Complex.continuous_ofReal.tendsto 0).comp h0
    refine hs_tendsto.frequently (Filter.Eventually.of_forall fun k => ?_).frequently
    rw [hg_real (s k)]
    congr 1
    apply hconst
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀_norm, mul_one,
      Real.norm_of_nonneg (hs_pos k).le]
    exact hs_lt k
  have hg_const : g = fun _ => ((u a : ℝ) : ℂ) :=
    (analyticOnNhd_univ_iff_differentiable.mpr hg_diff).eq_of_frequently_eq
      analyticOnNhd_const hfreq
  have hu_line : ∀ t : ℝ, u (a + t • e₀) = u a := by
    intro t
    have h := congrFun hg_const (t : ℂ)
    rw [hg_real t] at h
    exact Complex.ofReal_injective h
  obtain ⟨q, hq1, hpq⟩ := holderConj_exists hp
  have hφ_memLp : MemLp φ q volume := by
    have h := (memLp_exp_neg_mul_norm_sq one_pos (0 : EuclideanSpace ℝ (Fin d)) q hq1).const_mul c
    exact MemLp.ae_eq (ae_of_all _ fun y => by
      simp only [φ, OMA.S_mo_437639.gaussianKernel, zero_sub, norm_neg, neg_one_mul]) h
  let tail : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun N =>
    (Metric.closedBall a (N : ℝ))ᶜ.indicator (fun y => |v y|)
  have htail_norm_rpow_int : Integrable (fun y => ‖v y‖ ^ p.toReal) volume := by
    simpa only [← memLp_one_iff_integrable] using hv.norm_rpow hp0 hp_top
  have htail_rpow_tendsto :
      Filter.Tendsto (fun N : ℕ => ∫ y, ‖tail N y‖ ^ p.toReal ∂volume) Filter.atTop (𝓝 (0 : ℝ)) := by
    have hmeas : ∀ N : ℕ, AEStronglyMeasurable (fun y => ‖tail N y‖ ^ p.toReal) volume := by
      intro N
      have ht : AEStronglyMeasurable (tail N) volume :=
        ((hv.aestronglyMeasurable.norm).congr (ae_of_all _ fun y => Real.norm_eq_abs _)).indicator
          measurableSet_closedBall.compl
      exact (continuous_id.rpow_const fun _ => Or.inr hp_real_pos.le).comp_aestronglyMeasurable
        ht.norm
    have htend := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
      (fun y => ‖v y‖ ^ p.toReal) hmeas htail_norm_rpow_int ?_ ?_
    · simpa only [integral_zero] using htend
    · intro N
      refine ae_of_all _ fun y => ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp_real_pos.le
      simp only [tail, Real.norm_eq_abs]
      by_cases hy : y ∈ Metric.closedBall a (N : ℝ)
      · simp [hy]
      · simp [hy]
    · refine ae_of_all _ fun y => ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (dist y a)
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩)
      have hy : y ∈ Metric.closedBall a (N : ℝ) := by
        rw [Metric.mem_closedBall]
        have : (N₀ : ℝ) ≤ N := Nat.cast_le.mpr hN
        linarith
      simp only [tail, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy), norm_zero,
        Real.zero_rpow hp_real_pos.ne']
  have htail_eLpNorm_tendsto :
      Filter.Tendsto (fun N : ℕ => eLpNorm (tail N) p volume * eLpNorm φ q volume)
        Filter.atTop (𝓝 (0 : ℝ≥0∞)) := by
    have h1 : Filter.Tendsto
        (fun N : ℕ => (ENNReal.ofReal (∫ y, ‖tail N y‖ ^ p.toReal ∂volume)) ^ (1 / p.toReal))
        Filter.atTop (𝓝 (0 : ℝ≥0∞)) := by
      have h0 : Filter.Tendsto (fun N : ℕ => ENNReal.ofReal (∫ y, ‖tail N y‖ ^ p.toReal ∂volume))
          Filter.atTop (𝓝 (ENNReal.ofReal 0)) :=
        ENNReal.tendsto_ofReal htail_rpow_tendsto
      rw [ENNReal.ofReal_zero] at h0
      have hr := h0.ennrpow_const (1 / p.toReal)
      simpa only [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_real_pos)] using hr
    have heq : ∀ N : ℕ, eLpNorm (tail N) p volume =
        (ENNReal.ofReal (∫ y, ‖tail N y‖ ^ p.toReal ∂volume)) ^ (1 / p.toReal) := by
      intro N
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top, one_div]
      congr 1
      have hi : Integrable (fun y => ‖tail N y‖ ^ p.toReal) volume := by
        have ht : AEStronglyMeasurable (tail N) volume :=
          ((hv.aestronglyMeasurable.norm).congr (ae_of_all _ fun y => Real.norm_eq_abs _)).indicator
            measurableSet_closedBall.compl
        refine htail_norm_rpow_int.mono
          ((continuous_id.rpow_const fun _ => Or.inr hp_real_pos.le).comp_aestronglyMeasurable
            ht.norm)
          (ae_of_all _ fun y => ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp_real_pos.le
        simp only [tail, Real.norm_eq_abs]
        by_cases hy : y ∈ Metric.closedBall a (N : ℝ) <;> simp [hy]
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => Real.rpow_nonneg (norm_nonneg _) _)]
      congr 1
      ext y
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_real_pos.le]
    simp_rw [heq]
    have hmul := ENNReal.Tendsto.mul_const h1 (Or.inr hφ_memLp.eLpNorm_lt_top.ne)
    simpa only [zero_mul] using hmul
  have hpos_half : (0 : ℝ≥0∞) < ENNReal.ofReal (u a / 2) := ENNReal.ofReal_pos.mpr (half_pos hua_pos)
  obtain ⟨N, hN⟩ := (htail_eLpNorm_tendsto.eventually (Iio_mem_nhds hpos_half)).exists
  let head : EuclideanSpace ℝ (Fin d) → ℝ := (Metric.closedBall a (N : ℝ)).indicator (fun y => |v y|)
  have hhead_int : Integrable head volume := by
    have hind_int : Integrable ((Metric.closedBall a (N : ℝ)).indicator (fun _ => (1 : ℝ))) volume :=
      (integrableOn_const (C := (1 : ℝ))
        (isCompact_closedBall a (N : ℝ)).measure_lt_top.ne).integrable_indicator
          measurableSet_closedBall
    have hind_mem : MemLp ((Metric.closedBall a (N : ℝ)).indicator (fun _ => (1 : ℝ))) q volume := by
      by_cases hq_top : q = ⊤
      · subst hq_top
        refine memLp_top_of_bound hind_int.aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)
        by_cases hy : y ∈ Metric.closedBall a (N : ℝ) <;> simp [hy]
      · have hq0 : q ≠ 0 := by intro h0; rw [h0] at hq1; simp at hq1
        have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
        rw [← memLp_norm_rpow_iff hind_int.aestronglyMeasurable hq0 hq_top,
          ENNReal.div_self hq0 hq_top, memLp_one_iff_integrable]
        refine hind_int.congr (ae_of_all _ fun y => ?_)
        by_cases hy : y ∈ Metric.closedBall a (N : ℝ)
        · simp [hy]
        · simp [hy, Real.zero_rpow hq_pos.ne']
    have hv_abs : MemLp (fun y => |v y|) p volume := by
      simpa only [Real.norm_eq_abs] using hv.norm
    have hmul := hv_abs.integrable_mul hind_mem
    refine hmul.congr (ae_of_all _ fun y => ?_)
    simp only [Pi.mul_apply, head]
    by_cases hy : y ∈ Metric.closedBall a (N : ℝ) <;> simp [hy]
  have hhead_nn : 0 ≤ᵐ[volume] head := ae_of_all _ fun y => by
    by_cases hy : y ∈ Metric.closedBall a (N : ℝ) <;> simp [head, hy]
  have hhead_int_nonneg : 0 ≤ ∫ y, head y ∂volume := integral_nonneg_of_ae hhead_nn
  let C₁ : ℝ := c * (∫ y, head y ∂volume)
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg hc.le hhead_int_nonneg
  have hexp_tendsto : Filter.Tendsto (fun R₁ : ℝ => C₁ * Real.exp (-R₁ ^ 2))
      Filter.atTop (𝓝 (0 : ℝ)) := by
    have hpow : Filter.Tendsto (fun R₁ : ℝ => R₁ ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by norm_num)
    have hexp : Filter.Tendsto (fun R₁ : ℝ => Real.exp (-R₁ ^ 2)) Filter.atTop (𝓝 (0 : ℝ)) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hpow)
    simpa only [mul_zero] using hexp.const_mul C₁
  have hexp_ev : ∀ᶠ R₁ : ℝ in Filter.atTop, C₁ * Real.exp (-R₁ ^ 2) < u a / 2 :=
    hexp_tendsto.eventually (Iio_mem_nhds (half_pos hua_pos))
  obtain ⟨R₁, hR₁_lt, hR₁_pos⟩ := (hexp_ev.and (Filter.eventually_gt_atTop (0 : ℝ))).exists
  let x₀ : EuclideanSpace ℝ (Fin d) := a + ((N : ℝ) + R₁) • e₀
  have hu_eq : u x₀ = u a := hu_line ((N : ℝ) + R₁)
  have hphi_nn : ∀ y, 0 ≤ φ (x₀ - y) := fun y => mul_nonneg hc.le (Real.exp_pos _).le
  have hphi_cont : Continuous (fun y => φ (x₀ - y)) := by
    simp only [φ, OMA.S_mo_437639.gaussianKernel]
    fun_prop
  have hhead_phi_int : Integrable (fun y => head y * φ (x₀ - y)) volume := by
    refine hhead_int.mul_bdd (c := c) hphi_cont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (hphi_nn y)]
    calc φ (x₀ - y) = c * Real.exp (-‖x₀ - y‖ ^ 2) := rfl
      _ ≤ c * 1 :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x₀ - y‖])) hc.le
      _ = c := mul_one c
  have hv_abs : MemLp (fun y => |v y|) p volume := by
    simpa only [Real.norm_eq_abs] using hv.norm
  have htail_mem : MemLp (tail N) p volume :=
    hv_abs.mono' (hv_abs.aestronglyMeasurable.indicator measurableSet_closedBall.compl)
      (ae_of_all _ fun y => by by_cases hy : y ∈ Metric.closedBall a (N : ℝ) <;> simp [tail, hy])
  have hphi_shift_mem : MemLp (fun y => φ (x₀ - y)) q volume := by
    have h := (memLp_exp_neg_mul_norm_sq one_pos x₀ q hq1).const_mul c
    exact MemLp.ae_eq (ae_of_all _ fun y => by
      simp only [φ, OMA.S_mo_437639.gaussianKernel, neg_one_mul]) h
  have htail_phi_int : Integrable (fun y => tail N y * φ (x₀ - y)) volume :=
    htail_mem.integrable_mul hphi_shift_mem
  have hsplit : u x₀ = (∫ y, head y * φ (x₀ - y) ∂volume) +
      (∫ y, tail N y * φ (x₀ - y) ∂volume) := by
    rw [← integral_add hhead_phi_int htail_phi_int]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only [u, OMA.S_mo_437639.convAbsGaussian]
    simp only [head, tail, φ]
    by_cases hy : y ∈ Metric.closedBall a (N : ℝ) <;> simp [hy]
  have hhead_lt : ∫ y, head y * φ (x₀ - y) ∂volume < u a / 2 := by
    have hle : ∀ y, head y * φ (x₀ - y) ≤ (c * Real.exp (-R₁ ^ 2)) * head y := by
      intro y
      by_cases hy : y ∈ Metric.closedBall a (N : ℝ)
      · have hdist : ‖y - a‖ ≤ (N : ℝ) := by
          simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
        have hstep : ‖x₀ - a‖ = (N : ℝ) + R₁ := by
          simp only [x₀, add_sub_cancel_left, norm_smul, he₀_norm, mul_one,
            Real.norm_of_nonneg (by positivity : 0 ≤ (N : ℝ) + R₁)]
        have htri : R₁ ≤ ‖x₀ - y‖ := by
          have h1 : ‖x₀ - a‖ ≤ ‖x₀ - y‖ + ‖y - a‖ := by
            calc ‖x₀ - a‖ = ‖(x₀ - y) + (y - a)‖ := by rw [sub_add_sub_cancel]
              _ ≤ ‖x₀ - y‖ + ‖y - a‖ := norm_add_le _ _
          linarith
        have hsq : R₁ ^ 2 ≤ ‖x₀ - y‖ ^ 2 := by
          nlinarith [sq_nonneg (‖x₀ - y‖ - R₁)]
        have hphi_le : φ (x₀ - y) ≤ c * Real.exp (-R₁ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc.le
        calc head y * φ (x₀ - y)
            ≤ head y * (c * Real.exp (-R₁ ^ 2)) :=
              mul_le_mul_of_nonneg_left hphi_le (by simp [head, hy])
          _ = (c * Real.exp (-R₁ ^ 2)) * head y := by ring
      · simp [head, hy]
    calc ∫ y, head y * φ (x₀ - y) ∂volume
        ≤ ∫ y, (c * Real.exp (-R₁ ^ 2)) * head y ∂volume :=
          integral_mono hhead_phi_int (hhead_int.const_mul _) hle
      _ = (c * Real.exp (-R₁ ^ 2)) * ∫ y, head y ∂volume := integral_const_mul _ _
      _ = C₁ * Real.exp (-R₁ ^ 2) := by simp only [C₁]; ring
      _ < u a / 2 := hR₁_lt
  have htail_lt : ∫ y, tail N y * φ (x₀ - y) ∂volume < u a / 2 := by
    have hnn_prod : ∀ y, 0 ≤ tail N y * φ (x₀ - y) := fun y => by
      refine mul_nonneg ?_ (hphi_nn y)
      by_cases hy : y ∈ Metric.closedBall a (N : ℝ) <;> simp [tail, hy]
    have h_enorm : ENNReal.ofReal (∫ y, tail N y * φ (x₀ - y) ∂volume) < ENNReal.ofReal (u a / 2) := by
      have h1 : ENNReal.ofReal (∫ y, tail N y * φ (x₀ - y) ∂volume) =
          ∫⁻ y, ‖tail N y * φ (x₀ - y)‖ₑ ∂volume := by
        rw [ofReal_integral_eq_lintegral_ofReal htail_phi_int (ae_of_all _ hnn_prod)]
        congr 1
        ext y
        rw [← ofReal_norm, Real.norm_of_nonneg (hnn_prod y)]
      have h2 : ∫⁻ y, ‖tail N y * φ (x₀ - y)‖ₑ ∂volume =
          eLpNorm (fun y => tail N y * φ (x₀ - y)) 1 volume := by
        simp only [eLpNorm_one_eq_lintegral_enorm]
      have h3 : eLpNorm (fun y => tail N y * φ (x₀ - y)) 1 volume ≤
          eLpNorm (tail N) p volume * eLpNorm (fun y => φ (x₀ - y)) q volume := by
        simpa using eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm htail_mem.aestronglyMeasurable
          hphi_shift_mem.aestronglyMeasurable (fun x y : ℝ => x * y) 1
          (ae_of_all _ fun y => by simp [norm_mul])
      have h4 : eLpNorm (fun y => φ (x₀ - y)) q volume = eLpNorm φ q volume := by
        have hmp := Measure.measurePreserving_sub_left
          (volume : Measure (EuclideanSpace ℝ (Fin d))) x₀
        exact eLpNorm_comp_measurePreserving hφ_memLp.aestronglyMeasurable hmp
      calc ENNReal.ofReal (∫ y, tail N y * φ (x₀ - y) ∂volume)
          = eLpNorm (fun y => tail N y * φ (x₀ - y)) 1 volume := h1.trans h2
        _ ≤ eLpNorm (tail N) p volume * eLpNorm φ q volume := by
          simpa [h4] using h3
        _ < ENNReal.ofReal (u a / 2) := hN
    exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hua_pos)).mp h_enorm
  linarith [hsplit, hhead_lt, htail_lt, hu_eq]

end OMA.MO437639

theorem OMA.solution : type_of% @OMA.S_mo_437639.main :=
  OMA.MO437639.main_proof
