import OMAStatements.S_mo_20942

/-!
# Proof of MO 20942: Brownian Bridge under observational error

Proof outline:
1. Establish the master Gaussian product-factorization identity for `v₁, v₂ > 0`:
   `gaussianPDFReal m v₁ z * gaussianPDFReal z v₂ y = gaussianPDFReal m (v₁ + v₂) y * gaussianPDFReal ((v₂ * m + v₁ * y) / (v₁ + v₂)) ((v₁ * v₂) / (v₁ + v₂)) z`
   (along with its `ENNReal` counterpart for `gaussianPDF`).
2. Deduce Parts 1 and 2 (diffuse-prior density ratio and Bayesian disintegration against
   `gaussianReal (condMean V₁ V₂ y_a y_b) (S_mo_20942.condVar V₁ V₂)` via
   `integral_gaussianReal_eq_integral_smul`).
3. Deduce Part 3 (exact proper-prior disintegration of the 5-variable independent Gaussian random
   walk `jointMeasure`) via Tonelli (`lintegral_prod`, `lintegral_lintegral_swap`), Gaussian
   convolution (`gaussianReal_conv_gaussianReal`), translation (`gaussianReal_map_const_add`),
   and two applications of the master factorization lemma (handling both `O_a = 0` and `O_a > 0`).
4. Deduce Part 4 (flat-prior limit `V₀ → ∞`) via elementary rational-function limits.
-/

namespace OMA.P_mo_20942

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_20942
open scoped ENNReal NNReal

/-! ### Section 1: Master Gaussian product-factorization lemma -/

private lemma gaussianPDFReal_mul_gaussianPDFReal
    (m y z : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    gaussianPDFReal m v₁ z * gaussianPDFReal z v₂ y =
      gaussianPDFReal m (v₁ + v₂) y *
        gaussianPDFReal (condMean v₁ v₂ m y) (S_mo_20942.condVar v₁ v₂) z := by
  have hv1p : (0 : ℝ) < (v₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv2p : (0 : ℝ) < (v₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  have hv12p : (0 : ℝ) < (v₁ : ℝ) + (v₂ : ℝ) := add_pos hv1p hv2p
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hcoef : (Real.sqrt (2 * Real.pi * (v₁ : ℝ)))⁻¹ * (Real.sqrt (2 * Real.pi * (v₂ : ℝ)))⁻¹ =
      (Real.sqrt (2 * Real.pi * ((v₁ + v₂ : ℝ≥0) : ℝ)))⁻¹ *
        (Real.sqrt (2 * Real.pi * ((S_mo_20942.condVar v₁ v₂ : ℝ≥0) : ℝ)))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2
    simp only [S_mo_20942.condVar, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul]
    field_simp [hv12p.ne']
  have hexp : -(z - m) ^ 2 / (2 * (v₁ : ℝ)) + -(y - z) ^ 2 / (2 * (v₂ : ℝ)) =
      -(y - m) ^ 2 / (2 * ((v₁ + v₂ : ℝ≥0) : ℝ)) +
        -(z - condMean v₁ v₂ m y) ^ 2 / (2 * ((S_mo_20942.condVar v₁ v₂ : ℝ≥0) : ℝ)) := by
    simp only [condMean, S_mo_20942.condVar, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul]
    field_simp [hv1p.ne', hv2p.ne', hv12p.ne']
    ring
  simp only [gaussianPDFReal_def]
  calc (Real.sqrt (2 * Real.pi * (v₁ : ℝ)))⁻¹ * Real.exp (-(z - m) ^ 2 / (2 * (v₁ : ℝ))) *
          ((Real.sqrt (2 * Real.pi * (v₂ : ℝ)))⁻¹ * Real.exp (-(y - z) ^ 2 / (2 * (v₂ : ℝ))))
      = ((Real.sqrt (2 * Real.pi * (v₁ : ℝ)))⁻¹ * (Real.sqrt (2 * Real.pi * (v₂ : ℝ)))⁻¹) *
          Real.exp (-(z - m) ^ 2 / (2 * (v₁ : ℝ)) + -(y - z) ^ 2 / (2 * (v₂ : ℝ))) := by
        rw [Real.exp_add]; ring
    _ = ((Real.sqrt (2 * Real.pi * ((v₁ + v₂ : ℝ≥0) : ℝ)))⁻¹ *
            (Real.sqrt (2 * Real.pi * ((S_mo_20942.condVar v₁ v₂ : ℝ≥0) : ℝ)))⁻¹) *
          Real.exp (-(y - m) ^ 2 / (2 * ((v₁ + v₂ : ℝ≥0) : ℝ)) +
            -(z - condMean v₁ v₂ m y) ^ 2 / (2 * ((S_mo_20942.condVar v₁ v₂ : ℝ≥0) : ℝ))) := by
        rw [hcoef, hexp]
    _ = (Real.sqrt (2 * Real.pi * ((v₁ + v₂ : ℝ≥0) : ℝ)))⁻¹ *
            Real.exp (-(y - m) ^ 2 / (2 * ((v₁ + v₂ : ℝ≥0) : ℝ))) *
          ((Real.sqrt (2 * Real.pi * ((S_mo_20942.condVar v₁ v₂ : ℝ≥0) : ℝ)))⁻¹ *
            Real.exp (-(z - condMean v₁ v₂ m y) ^ 2 /
              (2 * ((S_mo_20942.condVar v₁ v₂ : ℝ≥0) : ℝ)))) := by
        rw [Real.exp_add]; ring

private lemma gaussianPDF_mul_gaussianPDF
    (m y z : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    gaussianPDF m v₁ z * gaussianPDF z v₂ y =
      gaussianPDF m (v₁ + v₂) y *
        gaussianPDF (condMean v₁ v₂ m y) (S_mo_20942.condVar v₁ v₂) z := by
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    gaussianPDFReal_mul_gaussianPDFReal m y z hv₁ hv₂]

private lemma gaussianPDFReal_shift (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal 0 v (x - m) = gaussianPDFReal m v x := by
  simp [gaussianPDFReal_def]

private lemma var1_ne_zero {a t σ : ℝ} (hat : a < t) (hσ : 0 < σ) (Oa : ℝ≥0) :
    var1 a t σ Oa ≠ 0 := by
  have hpos : (0 : ℝ) < (t - a) * σ ^ 2 := mul_pos (sub_pos.mpr hat) (sq_pos_of_pos hσ)
  have h1 : (0 : ℝ≥0) < Real.toNNReal ((t - a) * σ ^ 2) := Real.toNNReal_pos.mpr hpos
  exact ne_of_gt (add_pos_of_pos_of_nonneg h1 (by positivity))

private lemma var2_ne_zero {t b σ : ℝ} (htb : t < b) (hσ : 0 < σ) (Ob : ℝ≥0) :
    var2 t b σ Ob ≠ 0 := by
  have hpos : (0 : ℝ) < (b - t) * σ ^ 2 := mul_pos (sub_pos.mpr htb) (sq_pos_of_pos hσ)
  have h1 : (0 : ℝ≥0) < Real.toNNReal ((b - t) * σ ^ 2) := Real.toNNReal_pos.mpr hpos
  exact ne_of_gt (add_pos_of_pos_of_nonneg h1 (by positivity))

private lemma postVar1_ne_zero {a t σ : ℝ} (hat : a < t) (hσ : 0 < σ) (V₀ Oa : ℝ≥0) :
    postVar1 a t σ V₀ Oa ≠ 0 := by
  have hpos : (0 : ℝ) < (t - a) * σ ^ 2 := mul_pos (sub_pos.mpr hat) (sq_pos_of_pos hσ)
  have h1 : (0 : ℝ≥0) < Real.toNNReal ((t - a) * σ ^ 2) := Real.toNNReal_pos.mpr hpos
  exact ne_of_gt (add_pos_of_pos_of_nonneg h1 (by positivity))

private lemma condVar_ne_zero {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    S_mo_20942.condVar v₁ v₂ ≠ 0 := by
  unfold S_mo_20942.condVar
  have h1 : 0 < v₁ := pos_iff_ne_zero.mpr hv₁
  have h2 : 0 < v₂ := pos_iff_ne_zero.mpr hv₂
  exact ne_of_gt (div_pos (mul_pos h1 h2) (add_pos h1 h2))

/-! ### Section 2: Parts 1 and 2 (diffuse-prior density ratio and disintegration) -/

private lemma part1 {a t b σ : ℝ} {Oa Ob : ℝ≥0} (hat : a < t) (htb : t < b) (hσ : 0 < σ)
    (ya yb z : ℝ) :
    gaussianPDFReal 0 (var1 a t σ Oa) (z - ya) *
      gaussianPDFReal 0 (var2 t b σ Ob) (yb - z) /
      gaussianPDFReal 0 (var1 a t σ Oa + var2 t b σ Ob) (yb - ya) =
    gaussianPDFReal (condMean (var1 a t σ Oa) (var2 t b σ Ob) ya yb)
      (S_mo_20942.condVar (var1 a t σ Oa) (var2 t b σ Ob)) z := by
  have hv1 := var1_ne_zero hat hσ Oa
  have hv2 := var2_ne_zero htb hσ Ob
  have hv12 : var1 a t σ Oa + var2 t b σ Ob ≠ 0 :=
    ne_of_gt (add_pos (pos_iff_ne_zero.mpr hv1) (pos_iff_ne_zero.mpr hv2))
  rw [gaussianPDFReal_shift, gaussianPDFReal_shift, gaussianPDFReal_shift,
    gaussianPDFReal_mul_gaussianPDFReal ya yb z hv1 hv2]
  have hpos := (gaussianPDFReal_pos ya (var1 a t σ Oa + var2 t b σ Ob) yb hv12).ne'
  exact mul_div_cancel_left₀ _ hpos

private lemma part2 {a t b σ : ℝ} {Oa Ob : ℝ≥0} (hat : a < t) (htb : t < b) (hσ : 0 < σ)
    (ya yb : ℝ) (f : ℝ → ℝ) :
    ∫ z : ℝ, f z * gaussianPDFReal 0 (var1 a t σ Oa) (z - ya) *
        gaussianPDFReal 0 (var2 t b σ Ob) (yb - z) =
      gaussianPDFReal 0 (var1 a t σ Oa + var2 t b σ Ob) (yb - ya) *
        ∫ z : ℝ, f z ∂(gaussianReal (condMean (var1 a t σ Oa) (var2 t b σ Ob) ya yb)
          (S_mo_20942.condVar (var1 a t σ Oa) (var2 t b σ Ob))) := by
  have hv1 := var1_ne_zero hat hσ Oa
  have hv2 := var2_ne_zero htb hσ Ob
  have hvc := condVar_ne_zero hv1 hv2
  rw [integral_gaussianReal_eq_integral_smul hvc, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  have hmul := gaussianPDFReal_mul_gaussianPDFReal ya yb z hv1 hv2
  rw [gaussianPDFReal_shift, gaussianPDFReal_shift, gaussianPDFReal_shift, smul_eq_mul]
  calc f z * gaussianPDFReal ya (var1 a t σ Oa) z * gaussianPDFReal z (var2 t b σ Ob) yb
      = f z * (gaussianPDFReal ya (var1 a t σ Oa) z * gaussianPDFReal z (var2 t b σ Ob) yb) := by
          ring
    _ = f z * (gaussianPDFReal ya (var1 a t σ Oa + var2 t b σ Ob) yb *
          gaussianPDFReal (condMean (var1 a t σ Oa) (var2 t b σ Ob) ya yb)
            (S_mo_20942.condVar (var1 a t σ Oa) (var2 t b σ Ob)) z) := by rw [hmul]
    _ = gaussianPDFReal ya (var1 a t σ Oa + var2 t b σ Ob) yb *
          (gaussianPDFReal (condMean (var1 a t σ Oa) (var2 t b σ Ob) ya yb)
            (S_mo_20942.condVar (var1 a t σ Oa) (var2 t b σ Ob)) z * f z) := by ring

/-! ### Section 3: Part 3 (exact proper-prior 5-variable disintegration) -/

private lemma lintegral_gaussianReal_eq_mul {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(gaussianReal μ v) = ∫⁻ x, gaussianPDF μ v x * f x := by
  rw [gaussianReal_of_var_ne_zero μ hv]
  exact lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF μ v) hf

private lemma lintegral_gaussianReal_add_gaussianReal
    {m₁ m₂ : ℝ} {v₁ v₂ : ℝ≥0} {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, (∫⁻ y, f (x + y) ∂(gaussianReal m₂ v₂)) ∂(gaussianReal m₁ v₁) =
      ∫⁻ u, f u ∂(gaussianReal (m₁ + m₂) (v₁ + v₂)) := by
  rw [← gaussianReal_conv_gaussianReal]
  have hconv : (gaussianReal m₁ v₁ ∗ gaussianReal m₂ v₂) =
      ((gaussianReal m₁ v₁).prod (gaussianReal m₂ v₂)).map (fun p : ℝ × ℝ => p.1 + p.2) := rfl
  rw [hconv, lintegral_map hf measurable_add]
  exact (lintegral_prod (fun p : ℝ × ℝ => f (p.1 + p.2)) (hf.comp measurable_add).aemeasurable).symm

private lemma lintegral_gaussianReal_const_add {m c : ℝ} {v : ℝ≥0} {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f (c + x) ∂(gaussianReal m v) = ∫⁻ y, f y ∂(gaussianReal (c + m) v) := by
  rw [add_comm c m, ← gaussianReal_map_const_add c, lintegral_map hf (measurable_const_add c)]

private lemma measurable_gaussianPDF_uncurry (v : ℝ≥0) :
    Measurable (fun p : ℝ × ℝ => gaussianPDF p.1 v p.2) := by
  have heq : (fun p : ℝ × ℝ => gaussianPDF p.1 v p.2) =
      (fun r : ℝ × ℝ≥0 × ℝ => ENNReal.ofReal (gaussianPDFReal r.1 r.2.1 r.2.2)) ∘
        (fun p : ℝ × ℝ => (p.1, v, p.2)) := rfl
  rw [heq]
  exact (ENNReal.measurable_ofReal.comp measurable_uncurry_gaussianPDFReal).comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

private lemma measurable_F_helper (v : ℝ≥0) (h : ℝ → ℝ → ℝ → ℝ≥0∞)
    (hh : Measurable (fun q : ℝ × ℝ × ℝ => h q.1 q.2.1 q.2.2)) :
    Measurable (fun p : ℝ × ℝ => ∫⁻ yb, gaussianPDF p.2 v yb * h p.1 p.2 yb) := by
  have hm1 : Measurable (fun q : (ℝ × ℝ) × ℝ => gaussianPDF q.1.2 v q.2) := by
    have heq : (fun q : (ℝ × ℝ) × ℝ => gaussianPDF q.1.2 v q.2) =
        (fun p : ℝ × ℝ => gaussianPDF p.1 v p.2) ∘ (fun q : (ℝ × ℝ) × ℝ => (q.1.2, q.2)) := rfl
    rw [heq]
    have hmap : Measurable (fun q : (ℝ × ℝ) × ℝ => (q.1.2, q.2)) :=
      (measurable_snd.comp (measurable_fst : Measurable fun q : (ℝ × ℝ) × ℝ => q.1)).prodMk
        measurable_snd
    exact Measurable.comp (measurable_gaussianPDF_uncurry v) hmap
  have hm2 : Measurable (fun q : (ℝ × ℝ) × ℝ => h q.1.1 q.1.2 q.2) := by
    have heq : (fun q : (ℝ × ℝ) × ℝ => h q.1.1 q.1.2 q.2) =
        (fun r : ℝ × ℝ × ℝ => h r.1 r.2.1 r.2.2) ∘
          (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2)) := rfl
    rw [heq]
    have hf : Measurable (fun q : (ℝ × ℝ) × ℝ => q.1) := measurable_fst
    have hmap : Measurable (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2)) :=
      (measurable_fst.comp hf).prodMk ((measurable_snd.comp hf).prodMk measurable_snd)
    exact Measurable.comp hh hmap
  exact (hm1.mul hm2).lintegral_prod_right

private lemma part3_step1 {vw1 vw2 V₀ Oa Ob : ℝ≥0} {μ₀ : ℝ}
    (hV2_ne : vw2 + Ob ≠ 0)
    (h : ℝ → ℝ → ℝ → ℝ≥0∞) (hh : Measurable (fun q : ℝ × ℝ × ℝ => h q.1 q.2.1 q.2.2)) :
    ∫⁻ ω : ℝ × ℝ × ℝ × ℝ × ℝ,
        h (ω.1 + ω.2.2.2.1) (ω.1 + ω.2.1) (ω.1 + ω.2.1 + ω.2.2.1 + ω.2.2.2.2)
        ∂((gaussianReal μ₀ V₀).prod
          ((gaussianReal 0 vw1).prod
            ((gaussianReal 0 vw2).prod ((gaussianReal 0 Oa).prod (gaussianReal 0 Ob))))) =
      ∫⁻ za, (∫⁻ ea, (∫⁻ w1,
        (∫⁻ yb, gaussianPDF (za + w1) (vw2 + Ob) yb * h (za + ea) (za + w1) yb)
        ∂(gaussianReal 0 vw1)) ∂(gaussianReal 0 Oa)) ∂(gaussianReal μ₀ V₀) := by
  let F : ℝ → ℝ → ℝ≥0∞ := fun ya z => ∫⁻ yb, gaussianPDF z (vw2 + Ob) yb * h ya z yb
  have hmeas_full : Measurable (fun ω : ℝ × ℝ × ℝ × ℝ × ℝ =>
      h (ω.1 + ω.2.2.2.1) (ω.1 + ω.2.1) (ω.1 + ω.2.1 + ω.2.2.1 + ω.2.2.2.2)) := by
    have m1 : Measurable (fun ω : ℝ × ℝ × ℝ × ℝ × ℝ => ω.1) := measurable_fst
    have m2 : Measurable (fun ω : ℝ × ℝ × ℝ × ℝ × ℝ => ω.2.1) := measurable_fst.comp measurable_snd
    have m3 : Measurable (fun ω : ℝ × ℝ × ℝ × ℝ × ℝ => ω.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have m4 : Measurable (fun ω : ℝ × ℝ × ℝ × ℝ × ℝ => ω.2.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have m5 : Measurable (fun ω : ℝ × ℝ × ℝ × ℝ × ℝ => ω.2.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    exact hh.comp ((m1.add m4).prodMk ((m1.add m2).prodMk (((m1.add m2).add m3).add m5)))
  have hF_meas : Measurable (fun p : ℝ × ℝ => F p.1 p.2) :=
    measurable_F_helper (vw2 + Ob) h hh
  rw [lintegral_prod _ hmeas_full.aemeasurable]
  refine lintegral_congr fun za => ?_
  have hm1 : Measurable (fun p : ℝ × ℝ × ℝ × ℝ =>
      h (za + p.2.2.1) (za + p.1) (za + p.1 + p.2.1 + p.2.2.2)) :=
    hmeas_full.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hm1.aemeasurable]
  have hinner : ∀ w1 : ℝ,
      ∫⁻ p : ℝ × ℝ × ℝ, h (za + p.2.1) (za + w1) (za + w1 + p.1 + p.2.2)
          ∂((gaussianReal 0 vw2).prod ((gaussianReal 0 Oa).prod (gaussianReal 0 Ob))) =
        ∫⁻ ea, F (za + ea) (za + w1) ∂(gaussianReal 0 Oa) := by
    intro w1
    have hm2 : Measurable (fun p : ℝ × ℝ × ℝ =>
        h (za + p.2.1) (za + w1) (za + w1 + p.1 + p.2.2)) :=
      hm1.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hm2.aemeasurable]
    have hsub : ∀ w2 : ℝ,
        ∫⁻ q : ℝ × ℝ, h (za + q.1) (za + w1) (za + w1 + w2 + q.2)
            ∂((gaussianReal 0 Oa).prod (gaussianReal 0 Ob)) =
          ∫⁻ ea, (∫⁻ eb, h (za + ea) (za + w1) (za + w1 + w2 + eb) ∂(gaussianReal 0 Ob))
            ∂(gaussianReal 0 Oa) := fun w2 =>
      lintegral_prod _ (hm2.comp (measurable_const.prodMk measurable_id)).aemeasurable
    simp_rw [hsub]
    have hm3 : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        h (za + p.1.2) (za + w1) (za + w1 + p.1.1 + p.2)) :=
      hh.comp ((measurable_const.add (measurable_snd.comp measurable_fst)).prodMk
        (measurable_const.prodMk
          ((measurable_const.add (measurable_fst.comp measurable_fst)).add measurable_snd)))
    rw [lintegral_lintegral_swap hm3.lintegral_prod_right.aemeasurable]
    refine lintegral_congr fun ea => ?_
    have hf : Measurable (fun u : ℝ => h (za + ea) (za + w1) (za + w1 + u)) :=
      hh.comp (measurable_const.prodMk (measurable_const.prodMk (measurable_const_add (za + w1))))
    have hrew : ∀ w2 eb : ℝ, za + w1 + w2 + eb = za + w1 + (w2 + eb) := fun _ _ => by ring
    simp_rw [hrew]
    rw [lintegral_gaussianReal_add_gaussianReal hf, zero_add]
    have hf2 : Measurable (fun yb : ℝ => h (za + ea) (za + w1) yb) :=
      hh.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [lintegral_gaussianReal_const_add hf2, add_zero]
    exact lintegral_gaussianReal_eq_mul hV2_ne hf2
  simp_rw [hinner]
  refine lintegral_lintegral_swap ?_
  exact (hF_meas.comp ((measurable_const_add za |>.comp measurable_snd).prodMk
    (measurable_const_add za |>.comp measurable_fst))).aemeasurable

private lemma part3_step2 {a t σ : ℝ} {V₀ Oa : ℝ≥0} (hat : a < t) (hσ : 0 < σ)
    (μ₀ : ℝ) (hV₀ : 0 < V₀) (F : ℝ → ℝ → ℝ≥0∞) (hF_meas : Measurable (fun p : ℝ × ℝ => F p.1 p.2)) :
    let vw1 : ℝ≥0 := Real.toNNReal ((t - a) * σ ^ 2)
    let V1' : ℝ≥0 := postVar1 a t σ V₀ Oa
    (∫⁻ za, (∫⁻ ea, (∫⁻ w1, F (za + ea) (za + w1) ∂(gaussianReal 0 vw1))
        ∂(gaussianReal 0 Oa)) ∂(gaussianReal μ₀ V₀)) =
      ∫⁻ ya, ∫⁻ z,
        gaussianPDF μ₀ (V₀ + Oa) ya * gaussianPDF (postMeanA μ₀ ya V₀ Oa) V1' z * F ya z := by
  intro vw1 V1'
  have hvw1_ne : vw1 ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr
    (mul_pos (sub_pos.mpr hat) (sq_pos_of_pos hσ)))
  have hV₀_ne : V₀ ≠ 0 := ne_of_gt hV₀
  have hV1'_ne : V1' ≠ 0 := postVar1_ne_zero hat hσ V₀ Oa
  by_cases hOa : Oa = 0
  · subst hOa
    simp only [gaussianReal_zero_var, lintegral_dirac, add_zero]
    have hmean_eq : ∀ ya : ℝ, postMeanA μ₀ ya V₀ 0 = ya := fun ya => by
      have hpos : (V₀ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hV₀_ne
      simp only [postMeanA, NNReal.coe_zero, zero_mul, zero_add, add_zero]
      field_simp [hpos]
    have hV1'_eq : V1' = vw1 := by
      simp [V1', postVar1, vw1]
    have hf_outer : Measurable (fun za : ℝ => ∫⁻ w1, F za (za + w1) ∂(gaussianReal 0 vw1)) := by
      have h1 : Measurable (fun p : ℝ × ℝ => F p.1 (p.1 + p.2)) :=
        hF_meas.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))
      exact h1.lintegral_prod_right
    rw [lintegral_gaussianReal_eq_mul hV₀_ne hf_outer]
    refine lintegral_congr fun ya => ?_
    have hFz : Measurable (fun z : ℝ => F ya z) :=
      hF_meas.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_gaussianReal_const_add hFz, add_zero,
      lintegral_gaussianReal_eq_mul hvw1_ne hFz,
      ← lintegral_const_mul' _ _ gaussianPDF_ne_top]
    refine lintegral_congr fun z => ?_
    rw [hmean_eq, hV1'_eq, mul_assoc]
  · have hG_meas : ∀ za : ℝ,
        Measurable (fun ya : ℝ => ∫⁻ w1, F ya (za + w1) ∂(gaussianReal 0 vw1)) := fun za => by
      have h1 : Measurable (fun p : ℝ × ℝ => F p.1 (za + p.2)) :=
        hF_meas.comp (measurable_fst.prodMk (measurable_const.add measurable_snd))
      exact h1.lintegral_prod_right
    have hinner_ea : ∀ za : ℝ,
        (∫⁻ ea, (∫⁻ w1, F (za + ea) (za + w1) ∂(gaussianReal 0 vw1)) ∂(gaussianReal 0 Oa)) =
          ∫⁻ ya, gaussianPDF za Oa ya * (∫⁻ w1, F ya (za + w1) ∂(gaussianReal 0 vw1)) := by
      intro za
      rw [lintegral_gaussianReal_const_add (hG_meas za), add_zero,
        lintegral_gaussianReal_eq_mul hOa (hG_meas za)]
    simp_rw [hinner_ea]
    have hm_w1 : Measurable (fun p : ℝ × ℝ => ∫⁻ w1, F p.2 (p.1 + w1) ∂(gaussianReal 0 vw1)) := by
      have h1 : Measurable (fun q : (ℝ × ℝ) × ℝ => F q.1.2 (q.1.1 + q.2)) :=
        hF_meas.comp ((measurable_snd.comp measurable_fst).prodMk
          ((measurable_fst.comp measurable_fst).add measurable_snd))
      exact h1.lintegral_prod_right
    have hf_za : Measurable (fun za : ℝ =>
        ∫⁻ ya, gaussianPDF za Oa ya * (∫⁻ w1, F ya (za + w1) ∂(gaussianReal 0 vw1))) := by
      have h1 : Measurable (fun p : ℝ × ℝ =>
          gaussianPDF p.1 Oa p.2 * (∫⁻ w1, F p.2 (p.1 + w1) ∂(gaussianReal 0 vw1))) :=
        (measurable_gaussianPDF_uncurry Oa).mul hm_w1
      exact h1.lintegral_prod_right
    rw [lintegral_gaussianReal_eq_mul hV₀_ne hf_za]
    have hpull : ∀ za : ℝ,
        gaussianPDF μ₀ V₀ za *
          (∫⁻ ya, gaussianPDF za Oa ya * (∫⁻ w1, F ya (za + w1) ∂(gaussianReal 0 vw1))) =
        ∫⁻ ya, gaussianPDF μ₀ V₀ za * gaussianPDF za Oa ya *
          (∫⁻ w1, F ya (za + w1) ∂(gaussianReal 0 vw1)) := by
      intro za
      rw [← lintegral_const_mul' _ _ gaussianPDF_ne_top]
      refine lintegral_congr fun ya => by rw [mul_assoc]
    simp_rw [hpull]
    have hm_swap : Measurable (fun p : ℝ × ℝ =>
        gaussianPDF μ₀ V₀ p.1 * gaussianPDF p.1 Oa p.2 *
          (∫⁻ w1, F p.2 (p.1 + w1) ∂(gaussianReal 0 vw1))) :=
      (((measurable_gaussianPDF μ₀ V₀).comp measurable_fst).mul
        (measurable_gaussianPDF_uncurry Oa)).mul hm_w1
    rw [lintegral_lintegral_swap hm_swap.aemeasurable]
    refine lintegral_congr fun ya => ?_
    have hfac : ∀ za : ℝ,
        gaussianPDF μ₀ V₀ za * gaussianPDF za Oa ya =
          gaussianPDF μ₀ (V₀ + Oa) ya *
            gaussianPDF (postMeanA μ₀ ya V₀ Oa) (S_mo_20942.condVar V₀ Oa) za := fun za =>
      gaussianPDF_mul_gaussianPDF μ₀ ya za hV₀_ne hOa
    simp_rw [hfac, mul_assoc]
    have hm_inner : Measurable (fun za : ℝ => ∫⁻ w1, F ya (za + w1) ∂(gaussianReal 0 vw1)) := by
      have h1 : Measurable (fun p : ℝ × ℝ => F ya (p.1 + p.2)) :=
        hF_meas.comp (measurable_const.prodMk (measurable_fst.add measurable_snd))
      exact h1.lintegral_prod_right
    have hFz : Measurable (fun z : ℝ => F ya z) :=
      hF_meas.comp (measurable_const.prodMk measurable_id)
    have hconv_step :
        (∫⁻ za, gaussianPDF (postMeanA μ₀ ya V₀ Oa) (S_mo_20942.condVar V₀ Oa) za *
          (∫⁻ w1, F ya (za + w1) ∂(gaussianReal 0 vw1))) =
        ∫⁻ z, gaussianPDF (postMeanA μ₀ ya V₀ Oa) V1' z * F ya z := by
      have hvc := condVar_ne_zero hV₀_ne hOa
      rw [← lintegral_gaussianReal_eq_mul hvc hm_inner,
        lintegral_gaussianReal_add_gaussianReal hFz, add_zero]
      have hv_eq : S_mo_20942.condVar V₀ Oa + vw1 = V1' := by
        simp [S_mo_20942.condVar, V1', postVar1, vw1, add_comm]
      rw [hv_eq]
      exact lintegral_gaussianReal_eq_mul hV1'_ne hFz
    rw [lintegral_const_mul' _ _ gaussianPDF_ne_top, hconv_step,
      ← lintegral_const_mul' _ _ gaussianPDF_ne_top]

private lemma part3 {a t b σ : ℝ} {Oa Ob : ℝ≥0} (hat : a < t) (htb : t < b) (hσ : 0 < σ)
    (μ₀ : ℝ) {V₀ : ℝ≥0} (hV₀ : 0 < V₀)
    (h : ℝ → ℝ → ℝ → ℝ≥0∞) (hh : Measurable (fun q : ℝ × ℝ × ℝ => h q.1 q.2.1 q.2.2)) :
    ∫⁻ ω, h (ω.1 + ω.2.2.2.1) (ω.1 + ω.2.1) (ω.1 + ω.2.1 + ω.2.2.1 + ω.2.2.2.2)
        ∂(jointMeasure a t b σ μ₀ V₀ Oa Ob) =
      ∫⁻ ya, ∫⁻ yb,
        gaussianPDF μ₀ (V₀ + Oa) ya *
        gaussianPDF (postMeanA μ₀ ya V₀ Oa) (postVar1 a t σ V₀ Oa + var2 t b σ Ob) yb *
        (∫⁻ z, h ya z yb ∂(gaussianReal (postMean a t b σ μ₀ ya yb V₀ Oa Ob)
          (postVar a t b σ V₀ Oa Ob))) := by
  set V1' : ℝ≥0 := postVar1 a t σ V₀ Oa
  set V2 : ℝ≥0 := var2 t b σ Ob
  have hV1'_ne : V1' ≠ 0 := postVar1_ne_zero hat hσ V₀ Oa
  have hV2_ne : V2 ≠ 0 := var2_ne_zero htb hσ Ob
  have hpostV_ne : postVar a t b σ V₀ Oa Ob ≠ 0 := condVar_ne_zero hV1'_ne hV2_ne
  let F : ℝ → ℝ → ℝ≥0∞ := fun ya z => ∫⁻ yb, gaussianPDF z V2 yb * h ya z yb
  have hF_meas : Measurable (fun p : ℝ × ℝ => F p.1 p.2) :=
    measurable_F_helper V2 h hh
  have h1 := part3_step1 (vw1 := Real.toNNReal ((t - a) * σ ^ 2))
    (vw2 := Real.toNNReal ((b - t) * σ ^ 2)) (V₀ := V₀) (Oa := Oa) (Ob := Ob) (μ₀ := μ₀)
    hV2_ne h hh
  have h2 := part3_step2 (Oa := Oa) hat hσ μ₀ hV₀ F hF_meas
  change _ = _
  rw [show ∫⁻ ω, h (ω.1 + ω.2.2.2.1) (ω.1 + ω.2.1) (ω.1 + ω.2.1 + ω.2.2.1 + ω.2.2.2.2)
      ∂(jointMeasure a t b σ μ₀ V₀ Oa Ob) =
      ∫⁻ ya, ∫⁻ z, gaussianPDF μ₀ (V₀ + Oa) ya * gaussianPDF (postMeanA μ₀ ya V₀ Oa) V1' z * F ya z
      from h1.trans h2]
  refine lintegral_congr fun ya => ?_
  have hstep3_inner : ∀ z : ℝ,
      gaussianPDF μ₀ (V₀ + Oa) ya * gaussianPDF (postMeanA μ₀ ya V₀ Oa) V1' z * F ya z =
        ∫⁻ yb, gaussianPDF μ₀ (V₀ + Oa) ya *
          (gaussianPDF (postMeanA μ₀ ya V₀ Oa) V1' z * gaussianPDF z V2 yb) * h ya z yb := by
    intro z
    simp only [F]
    rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top gaussianPDF_ne_top gaussianPDF_ne_top)]
    refine lintegral_congr fun yb => by ring
  simp_rw [hstep3_inner]
  have hm_swap : Measurable (fun p : ℝ × ℝ =>
      gaussianPDF μ₀ (V₀ + Oa) ya *
        (gaussianPDF (postMeanA μ₀ ya V₀ Oa) V1' p.1 * gaussianPDF p.1 V2 p.2) *
        h ya p.1 p.2) := by
    have hm_a : Measurable (fun p : ℝ × ℝ => gaussianPDF (postMeanA μ₀ ya V₀ Oa) V1' p.1) :=
      (measurable_gaussianPDF _ _).comp measurable_fst
    have hm_b : Measurable (fun p : ℝ × ℝ => gaussianPDF p.1 V2 p.2) :=
      measurable_gaussianPDF_uncurry V2
    have hm_c : Measurable (fun p : ℝ × ℝ => h ya p.1 p.2) :=
      hh.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
    exact (measurable_const.mul (hm_a.mul hm_b)).mul hm_c
  rw [lintegral_lintegral_swap hm_swap.aemeasurable]
  refine lintegral_congr fun yb => ?_
  have hfac2 : ∀ z : ℝ,
      gaussianPDF (postMeanA μ₀ ya V₀ Oa) V1' z * gaussianPDF z V2 yb =
        gaussianPDF (postMeanA μ₀ ya V₀ Oa) (V1' + V2) yb *
          gaussianPDF (postMean a t b σ μ₀ ya yb V₀ Oa Ob) (postVar a t b σ V₀ Oa Ob) z :=
    fun z => gaussianPDF_mul_gaussianPDF (postMeanA μ₀ ya V₀ Oa) yb z hV1'_ne hV2_ne
  simp_rw [hfac2]
  have hrew2 : ∀ z : ℝ,
      gaussianPDF μ₀ (V₀ + Oa) ya *
        (gaussianPDF (postMeanA μ₀ ya V₀ Oa) (V1' + V2) yb *
          gaussianPDF (postMean a t b σ μ₀ ya yb V₀ Oa Ob) (postVar a t b σ V₀ Oa Ob) z) *
        h ya z yb =
      (gaussianPDF μ₀ (V₀ + Oa) ya * gaussianPDF (postMeanA μ₀ ya V₀ Oa) (V1' + V2) yb) *
        (gaussianPDF (postMean a t b σ μ₀ ya yb V₀ Oa Ob) (postVar a t b σ V₀ Oa Ob) z *
          h ya z yb) := fun z => by ring
  simp_rw [hrew2]
  have hhz : Measurable (fun z : ℝ => h ya z yb) :=
    hh.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top gaussianPDF_ne_top gaussianPDF_ne_top),
    ← lintegral_gaussianReal_eq_mul hpostV_ne hhz]

/-! ### Section 4: Part 4 (flat-prior limit `V₀ → ∞`) -/

private lemma tendsto_div_add_right (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun V₀ : ℝ≥0 => (V₀ : ℝ) / ((V₀ : ℝ) + c)) atTop (nhds 1) := by
  have hV : Tendsto (fun V₀ : ℝ≥0 => (V₀ : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hinv : Tendsto (fun V₀ : ℝ≥0 => c / (V₀ : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hV
  have h1 : Tendsto (fun V₀ : ℝ≥0 => (1 : ℝ) / (1 + c / (V₀ : ℝ))) atTop (nhds (1 / (1 + 0))) := by
    refine tendsto_const_nhds.div (tendsto_const_nhds.add hinv) (by norm_num)
  simp only [add_zero, div_one] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ≥0)] with V₀ hV₀
  have hpos : (0 : ℝ) < (V₀ : ℝ) := NNReal.coe_pos.mpr hV₀
  have hden : (V₀ : ℝ) + c ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hpos hc)
  field_simp [hpos.ne', hden]

private lemma tendsto_const_div_add_right (c : ℝ) :
    Tendsto (fun V₀ : ℝ≥0 => c / ((V₀ : ℝ) + c)) atTop (nhds 0) := by
  have hV : Tendsto (fun V₀ : ℝ≥0 => (V₀ : ℝ) + c) atTop atTop :=
    (NNReal.tendsto_coe_atTop.mpr tendsto_id).atTop_add tendsto_const_nhds
  exact tendsto_const_nhds.div_atTop hV

private lemma part4 {a t b σ : ℝ} {Oa Ob : ℝ≥0} (hat : a < t) (htb : t < b) (hσ : 0 < σ)
    (μ₀ ya yb : ℝ) :
    Tendsto (fun V₀ : ℝ≥0 => postMean a t b σ μ₀ ya yb V₀ Oa Ob) atTop
      (nhds (condMean (var1 a t σ Oa) (var2 t b σ Ob) ya yb)) ∧
    Tendsto (fun V₀ : ℝ≥0 => (postVar a t b σ V₀ Oa Ob : ℝ)) atTop
      (nhds (S_mo_20942.condVar (var1 a t σ Oa) (var2 t b σ Ob) : ℝ)) := by
  have hV1_pos : (0 : ℝ) < (var1 a t σ Oa : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (var1_ne_zero hat hσ Oa))
  have hV2_pos : (0 : ℝ) < (var2 t b σ Ob : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (var2_ne_zero htb hσ Ob))
  have hsum_ne : (var1 a t σ Oa : ℝ) + (var2 t b σ Ob : ℝ) ≠ 0 := ne_of_gt (add_pos hV1_pos hV2_pos)
  have hV1'_tend : Tendsto (fun V₀ : ℝ≥0 => (postVar1 a t σ V₀ Oa : ℝ)) atTop
      (nhds (var1 a t σ Oa : ℝ)) := by
    have hmul : Tendsto (fun V₀ : ℝ≥0 => ((V₀ : ℝ) / ((V₀ : ℝ) + (Oa : ℝ))) * (Oa : ℝ))
        atTop (nhds (1 * (Oa : ℝ))) :=
      (tendsto_div_add_right (Oa : ℝ) Oa.coe_nonneg).mul_const (Oa : ℝ)
    have hadd : Tendsto (fun V₀ : ℝ≥0 =>
        ((Real.toNNReal ((t - a) * σ ^ 2) : ℝ) + ((V₀ : ℝ) / ((V₀ : ℝ) + (Oa : ℝ))) * (Oa : ℝ)))
        atTop (nhds ((Real.toNNReal ((t - a) * σ ^ 2) : ℝ) + 1 * (Oa : ℝ))) :=
      tendsto_const_nhds.add hmul
    refine hadd.congr (fun V₀ => ?_) |>.trans (by simp [var1])
    simp only [postVar1, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul]
    ring
  have hmuA_tend : Tendsto (fun V₀ : ℝ≥0 => postMeanA μ₀ ya V₀ Oa) atTop (nhds ya) := by
    have h1 : Tendsto (fun V₀ : ℝ≥0 =>
        ((Oa : ℝ) / ((V₀ : ℝ) + (Oa : ℝ))) * μ₀ + ((V₀ : ℝ) / ((V₀ : ℝ) + (Oa : ℝ))) * ya)
        atTop (nhds (0 * μ₀ + 1 * ya)) :=
      ((tendsto_const_div_add_right (Oa : ℝ)).mul_const μ₀).add
        ((tendsto_div_add_right (Oa : ℝ) Oa.coe_nonneg).mul_const ya)
    refine h1.congr (fun V₀ => ?_) |>.trans (by simp)
    simp only [postMeanA]
    ring
  constructor
  · unfold postMean condMean
    refine ((tendsto_const_nhds.mul hmuA_tend).add (hV1'_tend.mul tendsto_const_nhds)).div
      (hV1'_tend.add tendsto_const_nhds) hsum_ne
  · simp only [postVar, S_mo_20942.condVar, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add]
    exact (hV1'_tend.mul tendsto_const_nhds).div (hV1'_tend.add tendsto_const_nhds) hsum_ne

end OMA.P_mo_20942

theorem OMA.solution : type_of% @OMA.S_mo_20942.main :=
  fun _a _t _b _σ _Oa _Ob hat htb hσ =>
    ⟨fun ya yb z => OMA.P_mo_20942.part1 hat htb hσ ya yb z,
      fun ya yb f => OMA.P_mo_20942.part2 hat htb hσ ya yb f,
      fun μ₀ _V₀ hV₀ h hh => OMA.P_mo_20942.part3 hat htb hσ μ₀ hV₀ h hh,
      fun μ₀ ya yb => OMA.P_mo_20942.part4 hat htb hσ μ₀ ya yb⟩
