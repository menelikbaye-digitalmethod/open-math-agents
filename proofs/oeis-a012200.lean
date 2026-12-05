import OMAStatements.S_oeis_a012200

-- Problem: A012200: arctanh(arctan(arcsin(x))) = x + 1/3!*x^3 + 17/5!*x^5 + 393/7!*x^7 + 25601/9!*x^9 + ...
-- Credit: @sobrien032

namespace NeonProof

open Complex Real Filter Topology

noncomputable def z0 : ℝ := Real.sin (Real.tan 1)

lemma tan_one_pos : 0 < Real.tan 1 := by
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have h1 : 0 < (1 : ℝ) := by norm_num
  have h2 : (1 : ℝ) < Real.pi / 2 := by linarith
  exact Real.tan_pos_of_pos_of_lt_pi_div_two h1 h2

lemma tan_one_lt_pi_div_two : Real.tan 1 < Real.pi / 2 := by
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have hsin : Real.sin 1 ≤ 5 / 6 + 1 / 100 := by
    have h := Real.sin_bound (x := 1) (by norm_num)
    rw [abs_le] at h
    norm_num at h
    linarith
  have hcos_eighth : (0.99217 : ℝ) ≤ Real.cos (1 / 8) := by
    have h := Real.cos_bound (x := 1 / 8) (by norm_num)
    rw [abs_le] at h
    norm_num at h
    linarith
  have hcos_quarter : (0.9688 : ℝ) ≤ Real.cos (1 / 4) := by
    have heq : Real.cos (1 / 4) = 2 * Real.cos (1 / 8) ^ 2 - 1 := by
      have := Real.cos_two_mul (1 / 8)
      norm_num at this
      exact this
    nlinarith
  have hcos_half : (0.8771 : ℝ) ≤ Real.cos (1 / 2) := by
    have heq : Real.cos (1 / 2) = 2 * Real.cos (1 / 4) ^ 2 - 1 := by
      have := Real.cos_two_mul (1 / 4)
      norm_num at this
      exact this
    nlinarith
  have hcos_one : (0.5386 : ℝ) ≤ Real.cos 1 := by
    have heq : Real.cos 1 = 2 * Real.cos (1 / 2) ^ 2 - 1 := by
      have := Real.cos_two_mul (1 / 2)
      norm_num at this
      exact this
    nlinarith
  have hcos_pos : 0 < Real.cos 1 := by linarith
  rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ hcos_pos]
  nlinarith

lemma z0_pos : 0 < z0 := by
  unfold z0
  have h1 := tan_one_pos
  have h2 := tan_one_lt_pi_div_two
  exact Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos])

lemma z0_lt_one : z0 < 1 := by
  unfold z0
  have h1 := tan_one_pos
  have h2 := tan_one_lt_pi_div_two
  have hsm := Real.strictMonoOn_sin
  have hlt : Real.sin (Real.tan 1) < Real.sin (Real.pi / 2) :=
    hsm ⟨by linarith [Real.pi_pos], le_of_lt h2⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ h2
  rwa [Real.sin_pi_div_two] at hlt

lemma one_lt_sinh_one : 1 < Real.sinh 1 := by
  rw [Real.sinh_eq]
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv : Real.exp (-1) < 1 / 2.7 := by
    rw [Real.exp_neg, inv_lt_comm₀ he_pos (by norm_num)]
    linarith
  linarith

noncomputable def sC (z : ℂ) : ℂ :=
  Complex.exp ((1 / 2 : ℂ) * Complex.log (1 - z ^ 2))

lemma one_sub_sq_re_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (1 - z ^ 2).re := by
  have h1 : (z ^ 2).re ≤ ‖z ^ 2‖ := Complex.re_le_norm (z ^ 2)
  have h2 : ‖z ^ 2‖ = ‖z‖ ^ 2 := norm_pow z 2
  have h3 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  simp only [Complex.sub_re, Complex.one_re]
  linarith

lemma one_sub_sq_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ^ 2 ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (one_sub_sq_re_pos hz))

lemma one_sub_sq_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ^ 2 ≠ 0 := by
  intro h
  have := one_sub_sq_re_pos hz
  rw [h] at this
  simp at this

lemma sC_sq {z : ℂ} (hz : ‖z‖ < 1) : sC z ^ 2 = 1 - z ^ 2 := by
  unfold sC
  rw [sq, ← Complex.exp_add]
  have hhalf : (1 / 2 : ℂ) * Complex.log (1 - z ^ 2) + (1 / 2 : ℂ) * Complex.log (1 - z ^ 2) =
      Complex.log (1 - z ^ 2) := by ring
  rw [hhalf, Complex.exp_log (one_sub_sq_ne_zero hz)]

lemma sC_re_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (sC z).re := by
  unfold sC
  rw [Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  have harg : |(1 - z ^ 2).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (one_sub_sq_re_pos hz))
  have him : ((1 / 2 : ℂ) * Complex.log (1 - z ^ 2)).im = (1 / 2 : ℝ) * (1 - z ^ 2).arg := by
    have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]
    ring
  rw [him]
  apply Real.cos_pos_of_mem_Ioo
  rw [abs_lt] at harg
  constructor <;> linarith

lemma differentiableOn_sC : DifferentiableOn ℂ sC (Metric.ball 0 1) := by
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have h1 : DifferentiableAt ℂ (fun w : ℂ => 1 - w ^ 2) z :=
    (differentiableAt_const 1).sub (differentiableAt_id.pow 2)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => Complex.log (1 - w ^ 2)) z := by
    change DifferentiableAt ℂ (Complex.log ∘ fun w : ℂ => 1 - w ^ 2) z
    exact (Complex.differentiableAt_log (one_sub_sq_mem_slitPlane hz')).comp z h1
  have h3 : DifferentiableAt ℂ sC z :=
    ((differentiableAt_const (1 / 2 : ℂ)).mul h2).cexp
  exact h3.differentiableWithinAt

noncomputable def wC (z : ℂ) : ℂ :=
  -Complex.I * Complex.log (Complex.I * z + sC z)

lemma I_mul_add_sC_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.I * z + sC z ∈ Complex.slitPlane := by
  by_contra h
  rw [Complex.mem_slitPlane_iff] at h
  push Not at h
  obtain ⟨hre, him⟩ := h
  set t : ℝ := -(Complex.I * z + sC z).re
  have ht : 0 ≤ t := by linarith
  have hsum : Complex.I * z + sC z = (-t : ℂ) := by
    apply Complex.ext
    · simp [t]
    · simp [him]
  have hs : sC z = (-t : ℂ) - Complex.I * z := by
    linear_combination hsum
  have hsq : sC z ^ 2 = (t : ℂ) ^ 2 + 2 * (t : ℂ) * (Complex.I * z) - z ^ 2 := by
    rw [hs]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (z ^ 2) * hI2
  rw [sC_sq hz] at hsq
  have heq : 2 * (t : ℂ) * (Complex.I * z) = 1 - (t : ℂ) ^ 2 := by
    linear_combination -hsq
  by_cases ht0 : t = 0
  · rw [ht0] at heq
    simp at heq
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have h2t : (2 * (t : ℂ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ht0)
    have hIz : Complex.I * z = (((1 - t ^ 2) / (2 * t) : ℝ) : ℂ) := by
      push_cast
      rw [eq_div_iff h2t]
      linear_combination heq
    have hs_real : sC z = ((-(t ^ 2 + 1) / (2 * t) : ℝ) : ℂ) := by
      rw [hs, hIz]
      push_cast
      field_simp [h2t]
      ring
    have hs_re : (sC z).re = -(t ^ 2 + 1) / (2 * t) := by
      rw [hs_real, Complex.ofReal_re]
    have hneg : -(t ^ 2 + 1) / (2 * t) < 0 := by
      apply div_neg_of_neg_of_pos
      · nlinarith
      · linarith
    linarith [sC_re_pos hz]

lemma differentiableOn_wC : DifferentiableOn ℂ wC (Metric.ball 0 1) := by
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hs : DifferentiableAt ℂ sC z :=
    differentiableOn_sC.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have h1 : DifferentiableAt ℂ (fun w : ℂ => Complex.I * w + sC w) z :=
    ((differentiableAt_const Complex.I).mul differentiableAt_id).add hs
  have h2 : DifferentiableAt ℂ (fun w : ℂ => Complex.log (Complex.I * w + sC w)) z := by
    change DifferentiableAt ℂ (Complex.log ∘ fun w : ℂ => Complex.I * w + sC w) z
    exact (Complex.differentiableAt_log (I_mul_add_sC_mem_slitPlane hz')).comp z h1
  have h3 : DifferentiableAt ℂ wC z :=
    (differentiableAt_const (-Complex.I)).mul h2
  exact h3.differentiableWithinAt

lemma sin_wC {z : ℂ} (hz : ‖z‖ < 1) : Complex.sin (wC z) = z := by
  set u : ℂ := Complex.I * z + sC z
  have hu : u ≠ 0 := Complex.slitPlane_ne_zero (I_mul_add_sC_mem_slitPlane hz)
  have hIw : wC z * Complex.I = Complex.log u := by
    unfold wC
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -Complex.log u * hI2
  have hexp1 : Complex.exp (wC z * Complex.I) = u := by
    rw [hIw, Complex.exp_log hu]
  have hprod : u * (sC z - Complex.I * z) = 1 := by
    have h1 : u * (sC z - Complex.I * z) = sC z ^ 2 - (Complex.I * z) ^ 2 := by
      dsimp only [u]; ring
    rw [h1, sC_sq hz]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -(z ^ 2) * hI2
  have hexp2 : Complex.exp (-(wC z * Complex.I)) = sC z - Complex.I * z := by
    rw [Complex.exp_neg, hexp1]
    exact inv_eq_of_mul_eq_one_right hprod
  rw [Complex.sin]
  have hneg : -wC z * Complex.I = -(wC z * Complex.I) := by ring
  rw [hneg, hexp2, hexp1]
  dsimp only [u]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp
  linear_combination (-2 * z) * hI2

lemma abs_im_wC_lt_one {z : ℂ} (hz : ‖z‖ < 1) : |(wC z).im| < 1 := by
  set a : ℝ := (wC z).re
  set b : ℝ := (wC z).im
  have hsin : Complex.sin (wC z) =
      ↑(Real.sin a * Real.cosh b) + ↑(Real.cos a * Real.sinh b) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im (wC z)]
    rw [Complex.sin_add_mul_I]
    simp only [a, b, Complex.ofReal_mul, Complex.ofReal_sin, Complex.ofReal_cos,
      Complex.ofReal_sinh, Complex.ofReal_cosh]
  have hre : (Complex.sin (wC z)).re = Real.sin a * Real.cosh b := by
    rw [hsin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have him : (Complex.sin (wC z)).im = Real.cos a * Real.sinh b := by
    rw [hsin]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im]
    ring
  have hnorm_sq : ‖Complex.sin (wC z)‖ ^ 2 = Real.sin a ^ 2 + Real.sinh b ^ 2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity), hre, him]
    have h1 : Real.cosh b ^ 2 = Real.sinh b ^ 2 + 1 := Real.cosh_sq b
    have h2 : Real.sin a ^ 2 + Real.cos a ^ 2 = 1 := Real.sin_sq_add_cos_sq a
    nlinarith
  have hlt1 : ‖Complex.sin (wC z)‖ ^ 2 < 1 := by
    rw [sin_wC hz]
    nlinarith [norm_nonneg z]
  have hsinh_sq : Real.sinh b ^ 2 < 1 := by
    nlinarith [sq_nonneg (Real.sin a)]
  have hsinh_abs : |Real.sinh b| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith
  have hlt_sinh1 : Real.sinh |b| < Real.sinh 1 := by
    have : Real.sinh |b| = |Real.sinh b| := by
      rcases le_total 0 b with hb | hb
      · rw [abs_of_nonneg hb, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hb)]
      · rw [abs_of_nonpos hb, Real.sinh_neg, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hb)]
    linarith [one_lt_sinh_one]
  exact Real.sinh_strictMono.lt_iff_lt.mp hlt_sinh1

noncomputable def gC (z : ℂ) : ℂ :=
  (1 / (2 * Complex.I)) * (Complex.log (1 + Complex.I * wC z) - Complex.log (1 - Complex.I * wC z))

lemma one_add_I_mul_wC_re_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (1 + Complex.I * wC z).re := by
  have h := abs_im_wC_lt_one hz
  rw [abs_lt] at h
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im]
  linarith

lemma one_sub_I_mul_wC_re_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (1 - Complex.I * wC z).re := by
  have h := abs_im_wC_lt_one hz
  rw [abs_lt] at h
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im]
  linarith

lemma differentiableOn_gC : DifferentiableOn ℂ gC (Metric.ball 0 1) := by
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hw : DifferentiableAt ℂ wC z :=
    differentiableOn_wC.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have h1 : DifferentiableAt ℂ (fun w : ℂ => 1 + Complex.I * wC w) z :=
    (differentiableAt_const 1).add ((differentiableAt_const Complex.I).mul hw)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => 1 - Complex.I * wC w) z :=
    (differentiableAt_const 1).sub ((differentiableAt_const Complex.I).mul hw)
  have hl1 : DifferentiableAt ℂ (fun w : ℂ => Complex.log (1 + Complex.I * wC w)) z := by
    change DifferentiableAt ℂ (Complex.log ∘ fun w : ℂ => 1 + Complex.I * wC w) z
    exact (Complex.differentiableAt_log
      (Complex.mem_slitPlane_iff.mpr (Or.inl (one_add_I_mul_wC_re_pos hz')))).comp z h1
  have hl2 : DifferentiableAt ℂ (fun w : ℂ => Complex.log (1 - Complex.I * wC w)) z := by
    change DifferentiableAt ℂ (Complex.log ∘ fun w : ℂ => 1 - Complex.I * wC w) z
    exact (Complex.differentiableAt_log
      (Complex.mem_slitPlane_iff.mpr (Or.inl (one_sub_I_mul_wC_re_pos hz')))).comp z h2
  exact ((differentiableAt_const (1 / (2 * Complex.I))).mul (hl1.sub hl2)).differentiableWithinAt

lemma tan_gC {z : ℂ} (hz : ‖z‖ < 1) : Complex.tan (gC z) = wC z := by
  set A : ℂ := 1 + Complex.I * wC z
  set B : ℂ := 1 - Complex.I * wC z
  have hA : A ≠ 0 := by
    intro h; dsimp only [A] at h; have := one_add_I_mul_wC_re_pos hz; rw [h] at this; simp at this
  have hB : B ≠ 0 := by
    intro h; dsimp only [B] at h; have := one_sub_I_mul_wC_re_pos hz; rw [h] at this; simp at this
  set E : ℂ := Complex.exp (gC z * Complex.I)
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have h2g : 2 * (gC z * Complex.I) = Complex.log A - Complex.log B := by
    unfold gC
    dsimp only [A, B]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    field_simp [h2I]
  have hE2 : E ^ 2 = A / B := by
    dsimp only [E]
    rw [sq, ← Complex.exp_add, ← two_mul, h2g, Complex.exp_sub,
      Complex.exp_log hA, Complex.exp_log hB]
  have hE2_add_one : E ^ 2 + 1 ≠ 0 := by
    rw [hE2]
    have hAB : A + B = 2 := by dsimp only [A, B]; ring
    have : A / B + 1 = 2 / B := by
      field_simp [hB]
      linear_combination hAB
    rw [this]
    exact div_ne_zero (by norm_num) hB
  rw [Complex.tan_eq_sin_div_cos, Complex.sin, Complex.cos]
  have hneg : -gC z * Complex.I = -(gC z * Complex.I) := by ring
  rw [hneg, Complex.exp_neg]
  change ((E⁻¹ - E) * Complex.I / 2) / ((E + E⁻¹) / 2) = wC z
  have hden : E + E⁻¹ ≠ 0 := by
    intro h
    apply hE2_add_one
    have : E * (E + E⁻¹) = E ^ 2 + 1 := by field_simp [hE]
    rw [h, mul_zero] at this
    exact this.symm
  have hstep : ((E⁻¹ - E) * Complex.I / 2) / ((E + E⁻¹) / 2) =
      (1 - E ^ 2) * Complex.I / (E ^ 2 + 1) := by
    field_simp [hE, hden, hE2_add_one]
  rw [hstep, hE2]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hAB : A + B = 2 := by dsimp only [A, B]; ring
  have hBA : B - A = -(2 * Complex.I * wC z) := by dsimp only [A, B]; ring
  have hB2 : A / B + 1 = 2 / B := by
    field_simp [hB]
    linear_combination hAB
  rw [hB2]
  field_simp [hB]
  linear_combination (Complex.I * hBA) - (2 * wC z) * hI2

lemma sin_tan_gC {z : ℂ} (hz : ‖z‖ < 1) : Complex.sin (Complex.tan (gC z)) = z := by
  rw [tan_gC hz, sin_wC hz]

lemma eq_z0_of_gC_eq_one {z : ℂ} (hz : ‖z‖ < 1) (hg : gC z = 1) : z = (z0 : ℂ) := by
  have h := sin_tan_gC hz
  rw [hg] at h
  rw [← h]
  unfold z0
  push_cast
  rfl

lemma eq_neg_z0_of_gC_eq_neg_one {z : ℂ} (hz : ‖z‖ < 1) (hg : gC z = -1) : z = -(z0 : ℂ) := by
  have h := sin_tan_gC hz
  rw [hg, Complex.tan_neg, Complex.sin_neg] at h
  rw [← h]
  unfold z0
  push_cast
  rfl

lemma wC_ofReal {x : ℝ} (hx : |x| < 1) : wC (x : ℂ) = (Real.arcsin x : ℂ) := by
  set φ : ℝ := Real.arcsin x
  have hx1 : -1 < x ∧ x < 1 := abs_lt.mp hx
  have hφ_Ioo : φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have h1 : Real.arcsin (-1) < Real.arcsin x :=
      Real.strictMonoOn_arcsin (by norm_num) ⟨le_of_lt hx1.1, le_of_lt hx1.2⟩ hx1.1
    have h2 : Real.arcsin x < Real.arcsin 1 :=
      Real.strictMonoOn_arcsin ⟨le_of_lt hx1.1, le_of_lt hx1.2⟩ (by norm_num) hx1.2
    rw [Real.arcsin_neg, Real.arcsin_one] at h1
    rw [Real.arcsin_one] at h2
    exact ⟨h1, h2⟩
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ_Ioo
  have hsin_eq : Real.sin φ = x := Real.sin_arcsin (le_of_lt hx1.1) (le_of_lt hx1.2)
  have hcos_sq : Real.cos φ ^ 2 = 1 - x ^ 2 := by
    rw [← hsin_eq]
    linarith [Real.sin_sq_add_cos_sq φ]
  have hsx : sC (x : ℂ) = (Real.cos φ : ℂ) := by
    unfold sC
    have h1x : 1 - (x : ℂ) ^ 2 = Complex.exp (↑(2 * Real.log (Real.cos φ))) := by
      have h2l : Real.exp (2 * Real.log (Real.cos φ)) = Real.cos φ ^ 2 := by
        rw [two_mul, Real.exp_add, Real.exp_log hcos_pos, sq]
      rw [← Complex.ofReal_exp, h2l, hcos_sq]
      push_cast
      rfl
    rw [h1x, Complex.log_exp (by simp [Real.pi_pos]) (by simp [le_of_lt Real.pi_pos])]
    have : (1 / 2 : ℂ) * ↑(2 * Real.log (Real.cos φ)) = ↑(Real.log (Real.cos φ)) := by
      push_cast; ring
    rw [this, ← Complex.ofReal_exp, Real.exp_log hcos_pos]
  unfold wC
  rw [hsx]
  have hexp : Complex.I * (x : ℂ) + (Real.cos φ : ℂ) = Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hsin_eq]
    ring
  rw [hexp, Complex.log_exp]
  · have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -(φ : ℂ) * hI2
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
    linarith [hφ_Ioo.1, Real.pi_pos]
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
    linarith [hφ_Ioo.2, Real.pi_pos]

lemma gC_ofReal {x : ℝ} (hx : |x| < 1) :
    gC (x : ℂ) = (Real.arctan (Real.arcsin x) : ℂ) := by
  unfold gC
  rw [wC_ofReal hx]
  set y : ℝ := Real.arcsin x
  set θ : ℝ := Real.arctan y
  have hθ_Ioo : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arctan y, Real.arctan_lt_pi_div_two y⟩
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ_Ioo
  have htan_eq : Real.tan θ = y := Real.tan_arctan y
  have hsin : Real.sin θ = y * Real.cos θ := by
    rw [← htan_eq, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ (ne_of_gt hcos_pos)]
  set L : ℝ := Real.log (1 / Real.cos θ)
  have hcos_inv_pos : 0 < 1 / Real.cos θ := one_div_pos.mpr hcos_pos
  have hc : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hcos_pos)
  have hexp_pos : 1 + Complex.I * (y : ℂ) = Complex.exp ((L : ℂ) + (θ : ℂ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hcos_inv_pos,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hsin]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul]
    field_simp [hc]
  have hexp_neg : 1 - Complex.I * (y : ℂ) = Complex.exp ((L : ℂ) - (θ : ℂ) * Complex.I) := by
    have hrhs : (L : ℂ) - (θ : ℂ) * Complex.I = (L : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hrhs, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hcos_inv_pos,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, hsin]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_mul]
    field_simp [hc]
    ring
  rw [hexp_pos, hexp_neg, Complex.log_exp, Complex.log_exp]
  · have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    field_simp [h2I]
    ring
  · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re]
    linarith [hθ_Ioo.2, Real.pi_pos]
  · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re]
    linarith [hθ_Ioo.1, Real.pi_pos]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re]
    linarith [hθ_Ioo.1, Real.pi_pos]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re]
    linarith [hθ_Ioo.2, Real.pi_pos]

lemma gC_z0 : gC (z0 : ℂ) = 1 := by
  have hz0 : |z0| < 1 := by
    rw [abs_of_pos z0_pos]; exact z0_lt_one
  rw [gC_ofReal hz0]
  unfold z0
  rw [Real.arcsin_sin (by linarith [tan_one_pos, Real.pi_pos]) (le_of_lt tan_one_lt_pi_div_two)]
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  rw [Real.arctan_tan (by linarith) (by linarith)]
  norm_cast

lemma gC_neg_z0 : gC (-(z0 : ℂ)) = -1 := by
  have hz0 : |-z0| < 1 := by
    rw [abs_neg, abs_of_pos z0_pos]; exact z0_lt_one
  have hcast : -(z0 : ℂ) = ((-z0 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, gC_ofReal hz0]
  unfold z0
  rw [Real.arcsin_neg, Real.arcsin_sin (by linarith [tan_one_pos, Real.pi_pos])
    (le_of_lt tan_one_lt_pi_div_two)]
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  rw [Real.arctan_neg, Real.arctan_tan (by linarith) (by linarith)]
  norm_cast

-- dslope decomposition and holomorphic remainder

noncomputable def qPlus (z : ℂ) : ℂ := dslope gC (z0 : ℂ) z
noncomputable def qMinus (z : ℂ) : ℂ := dslope gC (-(z0 : ℂ)) z

noncomputable def H (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (deriv qMinus z / qMinus z - deriv qPlus z / qPlus z)

noncomputable def RC (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (((z0 : ℂ) - z)⁻¹ + ((z0 : ℂ) + z)⁻¹) + H z

lemma z0_mem_ball : (z0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos z0_pos]
  exact z0_lt_one

lemma neg_z0_mem_ball : (-(z0 : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos z0_pos]
  exact z0_lt_one

lemma differentiableOn_qPlus : DifferentiableOn ℂ qPlus (Metric.ball 0 1) :=
  (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds z0_mem_ball)).mpr differentiableOn_gC

lemma differentiableOn_qMinus : DifferentiableOn ℂ qMinus (Metric.ball 0 1) :=
  (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds neg_z0_mem_ball)).mpr
    differentiableOn_gC

lemma cos_one_ne_zero : Complex.cos (1 : ℂ) ≠ 0 := by
  have h1 : (1 : ℂ) = ((1 : ℝ) : ℂ) := by norm_cast
  rw [h1, ← Complex.ofReal_cos, Complex.ofReal_ne_zero]
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  exact ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

lemma deriv_gC_ne_zero_of_cos_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hcos : Complex.cos (gC z) ≠ 0) : deriv gC z ≠ 0 := by
  have htan : DifferentiableAt ℂ Complex.tan (gC z) := by
    have heq : Complex.tan = fun w => Complex.sin w / Complex.cos w := by
      ext w; exact Complex.tan_eq_sin_div_cos w
    rw [heq]
    exact Complex.differentiableAt_sin.div Complex.differentiableAt_cos hcos
  have hST : DifferentiableAt ℂ (fun w => Complex.sin (Complex.tan w)) (gC z) := by
    change DifferentiableAt ℂ (Complex.sin ∘ Complex.tan) (gC z)
    exact Complex.differentiableAt_sin.comp (gC z) htan
  have hg : HasDerivAt gC (deriv gC z) z :=
    (differentiableOn_gC.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  have hcomp : HasDerivAt (fun w => Complex.sin (Complex.tan (gC w)))
      (deriv (fun w => Complex.sin (Complex.tan w)) (gC z) * deriv gC z) z :=
    hST.hasDerivAt.comp z hg
  have hev : (fun w => Complex.sin (Complex.tan (gC w))) =ᶠ[nhds z] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    have hw' : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    exact sin_tan_gC hw'
  have hid : HasDerivAt (fun w => Complex.sin (Complex.tan (gC w))) 1 z :=
    (hasDerivAt_id z).congr_of_eventuallyEq hev
  have hmul : deriv (fun w => Complex.sin (Complex.tan w)) (gC z) * deriv gC z = 1 :=
    hcomp.unique hid
  intro h0
  rw [h0, mul_zero] at hmul
  exact zero_ne_one hmul

lemma qPlus_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : qPlus z ≠ 0 := by
  by_cases h : z = (z0 : ℂ)
  · subst h
    unfold qPlus
    rw [dslope_same]
    apply deriv_gC_ne_zero_of_cos_ne_zero z0_mem_ball
    rw [gC_z0]
    exact cos_one_ne_zero
  · intro h0
    have hmul : (z - (z0 : ℂ)) * qPlus z = gC z - gC (z0 : ℂ) := by
      unfold qPlus
      simpa [smul_eq_mul] using sub_smul_dslope gC (z0 : ℂ) z
    rw [h0, mul_zero, gC_z0] at hmul
    have hg1 : gC z = 1 := by linear_combination -hmul
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    exact h (eq_z0_of_gC_eq_one hz' hg1)

lemma qMinus_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : qMinus z ≠ 0 := by
  by_cases h : z = -(z0 : ℂ)
  · subst h
    unfold qMinus
    rw [dslope_same]
    apply deriv_gC_ne_zero_of_cos_ne_zero neg_z0_mem_ball
    rw [gC_neg_z0, Complex.cos_neg]
    exact cos_one_ne_zero
  · intro h0
    have hmul : (z - -(z0 : ℂ)) * qMinus z = gC z - gC (-(z0 : ℂ)) := by
      unfold qMinus
      simpa [smul_eq_mul] using sub_smul_dslope gC (-(z0 : ℂ)) z
    rw [h0, mul_zero, gC_neg_z0] at hmul
    have hg1 : gC z = -1 := by linear_combination -hmul
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    exact h (eq_neg_z0_of_gC_eq_neg_one hz' hg1)

lemma differentiableOn_H : DifferentiableOn ℂ H (Metric.ball 0 1) := by
  have hdqP : DifferentiableOn ℂ (deriv qPlus) (Metric.ball 0 1) :=
    differentiableOn_qPlus.deriv Metric.isOpen_ball
  have hdqM : DifferentiableOn ℂ (deriv qMinus) (Metric.ball 0 1) :=
    differentiableOn_qMinus.deriv Metric.isOpen_ball
  intro z hz
  have h1 := (hdqM z hz).div (differentiableOn_qMinus z hz) (qMinus_ne_zero hz)
  have h2 := (hdqP z hz).div (differentiableOn_qPlus z hz) (qPlus_ne_zero hz)
  exact (differentiableWithinAt_const (1 / 2 : ℂ)).mul (h1.sub h2)

lemma differentiableOn_RC : DifferentiableOn ℂ RC (Metric.ball 0 z0) := by
  have hsub : Metric.ball (0 : ℂ) z0 ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.ball_subset_ball (le_of_lt z0_lt_one)
  intro z hz
  have hz' : ‖z‖ < z0 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have h1 : (z0 : ℂ) - z ≠ 0 := by
    intro h
    have hzeq : z = (z0 : ℂ) := by linear_combination -h
    rw [hzeq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos z0_pos] at hz'
    exact lt_irrefl _ hz'
  have h2 : (z0 : ℂ) + z ≠ 0 := by
    intro h
    have hzeq : z = -(z0 : ℂ) := by linear_combination h
    rw [hzeq, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos z0_pos] at hz'
    exact lt_irrefl _ hz'
  have hd1 : DifferentiableAt ℂ (fun w : ℂ => ((z0 : ℂ) - w)⁻¹) z :=
    ((differentiableAt_const (z0 : ℂ)).sub differentiableAt_id).inv h1
  have hd2 : DifferentiableAt ℂ (fun w : ℂ => ((z0 : ℂ) + w)⁻¹) z :=
    ((differentiableAt_const (z0 : ℂ)).add differentiableAt_id).inv h2
  have hdH : DifferentiableAt ℂ H z :=
    differentiableOn_H.differentiableAt (Metric.isOpen_ball.mem_nhds (hsub hz))
  exact (((differentiableAt_const (1 / 2 : ℂ)).mul (hd1.add hd2)).add hdH).differentiableWithinAt

lemma deriv_gC_eq_qPlus {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv gC z = qPlus z + (z - (z0 : ℂ)) * deriv qPlus z := by
  have heq : gC = fun w => 1 + (w - (z0 : ℂ)) * qPlus w := by
    ext w
    have h := sub_smul_dslope gC (z0 : ℂ) w
    rw [gC_z0, smul_eq_mul] at h
    change (w - (z0 : ℂ)) * qPlus w = gC w - 1 at h
    linear_combination -h
  have hq : HasDerivAt qPlus (deriv qPlus z) z :=
    (differentiableOn_qPlus.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  have hlin : HasDerivAt (fun w : ℂ => w - (z0 : ℂ)) 1 z :=
    (hasDerivAt_id z).sub_const (z0 : ℂ)
  have hprod : HasDerivAt (fun w : ℂ => 1 + (w - (z0 : ℂ)) * qPlus w)
      (1 * qPlus z + (z - (z0 : ℂ)) * deriv qPlus z) z :=
    (hlin.mul hq).const_add (1 : ℂ)
  rw [heq, hprod.deriv, one_mul]

lemma deriv_gC_eq_qMinus {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv gC z = qMinus z + (z + (z0 : ℂ)) * deriv qMinus z := by
  have heq : gC = fun w => -1 + (w + (z0 : ℂ)) * qMinus w := by
    ext w
    have h := sub_smul_dslope gC (-(z0 : ℂ)) w
    rw [gC_neg_z0, smul_eq_mul] at h
    change (w - -(z0 : ℂ)) * qMinus w = gC w - -1 at h
    linear_combination -h
  have hq : HasDerivAt qMinus (deriv qMinus z) z :=
    (differentiableOn_qMinus.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  have hlin : HasDerivAt (fun w : ℂ => w + (z0 : ℂ)) 1 z :=
    (hasDerivAt_id z).add_const (z0 : ℂ)
  have hprod : HasDerivAt (fun w : ℂ => -1 + (w + (z0 : ℂ)) * qMinus w)
      (1 * qMinus z + (z + (z0 : ℂ)) * deriv qMinus z) z :=
    (hlin.mul hq).const_add (-1 : ℂ)
  rw [heq, hprod.deriv, one_mul]

lemma RC_eq_deriv_gC_div {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) z0) :
    RC z = deriv gC z / (1 - gC z ^ 2) := by
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (le_of_lt z0_lt_one) hz
  have hz' : ‖z‖ < z0 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hzsub : (z0 : ℂ) - z ≠ 0 := by
    intro h
    have hzeq : z = (z0 : ℂ) := by linear_combination -h
    rw [hzeq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos z0_pos] at hz'
    exact lt_irrefl _ hz'
  have hzadd : (z0 : ℂ) + z ≠ 0 := by
    intro h
    have hzeq : z = -(z0 : ℂ) := by linear_combination h
    rw [hzeq, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos z0_pos] at hz'
    exact lt_irrefl _ hz'
  have hqP : qPlus z ≠ 0 := qPlus_ne_zero hz1
  have hqM : qMinus z ≠ 0 := qMinus_ne_zero hz1
  have h1sub : 1 - gC z = ((z0 : ℂ) - z) * qPlus z := by
    have h := sub_smul_dslope gC (z0 : ℂ) z
    rw [gC_z0, smul_eq_mul] at h
    change (z - (z0 : ℂ)) * qPlus z = gC z - 1 at h
    linear_combination h
  have h1add : 1 + gC z = ((z0 : ℂ) + z) * qMinus z := by
    have h := sub_smul_dslope gC (-(z0 : ℂ)) z
    rw [gC_neg_z0, smul_eq_mul] at h
    change (z - -(z0 : ℂ)) * qMinus z = gC z - -1 at h
    linear_combination -h
  have h1sub_ne : 1 - gC z ≠ 0 := by rw [h1sub]; exact mul_ne_zero hzsub hqP
  have h1add_ne : 1 + gC z ≠ 0 := by rw [h1add]; exact mul_ne_zero hzadd hqM
  have h1sq_ne : 1 - gC z ^ 2 ≠ 0 := by
    have : 1 - gC z ^ 2 = (1 - gC z) * (1 + gC z) := by ring
    rw [this]; exact mul_ne_zero h1sub_ne h1add_ne
  have hpart : deriv gC z / (1 - gC z ^ 2) =
      (1 / 2 : ℂ) * (deriv gC z / (1 - gC z) + deriv gC z / (1 + gC z)) := by
    have : 1 - gC z ^ 2 = (1 - gC z) * (1 + gC z) := by ring
    rw [this]
    field_simp [h1sub_ne, h1add_ne]
    ring
  have htermP : deriv gC z / (1 - gC z) = ((z0 : ℂ) - z)⁻¹ - deriv qPlus z / qPlus z := by
    rw [deriv_gC_eq_qPlus hz1, h1sub]
    field_simp [hzsub, hqP]
    ring
  have htermM : deriv gC z / (1 + gC z) = ((z0 : ℂ) + z)⁻¹ + deriv qMinus z / qMinus z := by
    rw [deriv_gC_eq_qMinus hz1, h1add]
    field_simp [hzadd, hqM]
    ring
  rw [hpart, htermP, htermM]
  unfold RC H
  ring

-- Connecting real derivatives to RC

noncomputable def fR (x : ℝ) : ℝ :=
  OMA.S_oeis_a012200.artanh (Real.arctan (Real.arcsin x))

lemma abs_arctan_arcsin_lt_one {x : ℝ} (hx : |x| < z0) :
    |Real.arctan (Real.arcsin x)| < 1 := by
  have hx1 : -z0 < x ∧ x < z0 := abs_lt.mp hx
  have hz1 : z0 < 1 := z0_lt_one
  have harcsin_lt : Real.arcsin x < Real.tan 1 := by
    have h1 : Real.arcsin x < Real.arcsin z0 :=
      Real.strictMonoOn_arcsin ⟨by linarith, by linarith⟩ ⟨by linarith [z0_pos], le_of_lt hz1⟩ hx1.2
    have h2 : Real.arcsin z0 = Real.tan 1 := by
      unfold z0
      exact Real.arcsin_sin (by linarith [tan_one_pos, Real.pi_pos]) (le_of_lt tan_one_lt_pi_div_two)
    linarith
  have harcsin_gt : -Real.tan 1 < Real.arcsin x := by
    have h1 : Real.arcsin (-z0) < Real.arcsin x :=
      Real.strictMonoOn_arcsin ⟨by linarith, by linarith [z0_pos]⟩ ⟨by linarith, by linarith⟩ hx1.1
    have h2 : Real.arcsin (-z0) = -Real.tan 1 := by
      rw [Real.arcsin_neg]
      unfold z0
      rw [Real.arcsin_sin (by linarith [tan_one_pos, Real.pi_pos]) (le_of_lt tan_one_lt_pi_div_two)]
    linarith
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  rw [abs_lt]
  constructor
  · have h := Real.arctan_strictMono harcsin_gt
    rw [Real.arctan_neg, Real.arctan_tan (by linarith) (by linarith)] at h
    exact h
  · have h := Real.arctan_strictMono harcsin_lt
    rw [Real.arctan_tan (by linarith) (by linarith)] at h
    exact h

lemma hasDerivAt_artanh {u : ℝ} (hu : |u| < 1) :
    HasDerivAt OMA.S_oeis_a012200.artanh (1 / (1 - u ^ 2)) u := by
  have hu1 : -1 < u ∧ u < 1 := abs_lt.mp hu
  have h1u : 0 < 1 + u := by linarith
  have h1mu : 0 < 1 - u := by linarith
  have hden : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
    have h := (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    rwa [zero_sub] at h
  have hquot : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t))
      ((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2) u :=
    ((hasDerivAt_id u).const_add 1).fun_div hden (ne_of_gt h1mu)
  have hlog : HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t)))
      (((1 + u) / (1 - u))⁻¹ * ((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2)) u := by
    change HasDerivAt (Real.log ∘ fun t : ℝ => (1 + t) / (1 - t)) _ u
    exact (Real.hasDerivAt_log (ne_of_gt (div_pos h1u h1mu))).comp u hquot
  have hfull := hlog.const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (((1 + u) / (1 - u))⁻¹ *
      ((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2)) = 1 / (1 - u ^ 2) := by
    have h1u' : 1 + u ≠ 0 := ne_of_gt h1u
    have h1mu' : 1 - u ≠ 0 := ne_of_gt h1mu
    have h1sq : 1 - u ^ 2 ≠ 0 := by nlinarith
    field_simp [h1u', h1mu', h1sq]
    ring
  rw [hval] at hfull
  exact hfull

lemma deriv_fR_eq_RC {x : ℝ} (hx : |x| < z0) : ((deriv fR x : ℝ) : ℂ) = RC (x : ℂ) := by
  have hx1 : |x| < 1 := lt_trans hx z0_lt_one
  have hxball : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hx1
  have hxball0 : (x : ℂ) ∈ Metric.ball (0 : ℂ) z0 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hx
  have hgC_hd : HasDerivAt (fun y : ℝ => gC (y : ℂ)) (deriv gC (x : ℂ)) x :=
    (differentiableOn_gC.differentiableAt (Metric.isOpen_ball.mem_nhds hxball)).hasDerivAt.comp_ofReal
  have hev : (fun y : ℝ => (Real.arctan (Real.arcsin y) : ℂ)) =ᶠ[nhds x]
      (fun y : ℝ => gC (y : ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hx1)] with y hy
    exact (gC_ofReal (abs_lt.mpr hy)).symm
  have hgR_C : HasDerivAt (fun y : ℝ => (Real.arctan (Real.arcsin y) : ℂ)) (deriv gC (x : ℂ)) x :=
    hgC_hd.congr_of_eventuallyEq hev
  have hgR_re : HasDerivAt (fun y : ℝ => Real.arctan (Real.arcsin y)) (deriv gC (x : ℂ)).re x := by
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hgR_C
  have hgR_im : (deriv gC (x : ℂ)).im = 0 := by
    have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (deriv gC (x : ℂ)).im x := by
      simpa only [Function.comp_def, Complex.imCLM_apply, Complex.ofReal_im] using
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hgR_C
    exact h0.unique (hasDerivAt_const x (0 : ℝ))
  have hf_hd : HasDerivAt fR
      ((1 / (1 - (Real.arctan (Real.arcsin x)) ^ 2)) * (deriv gC (x : ℂ)).re) x :=
    (hasDerivAt_artanh (abs_arctan_arcsin_lt_one hx)).comp x hgR_re
  rw [hf_hd.deriv, RC_eq_deriv_gC_div hxball0, gC_ofReal hx1]
  have hd_eq : ((deriv gC (x : ℂ)).re : ℂ) = deriv gC (x : ℂ) := by
    apply Complex.ext
    · simp
    · simp [hgR_im]
  push_cast
  rw [hd_eq]
  ring

lemma iteratedDeriv_ofReal_eq {r : ℝ} (F : ℝ → ℝ) (G : ℂ → ℂ)
    (hG : DifferentiableOn ℂ G (Metric.ball 0 r))
    (hFG : ∀ x : ℝ, |x| < r → (F x : ℂ) = G (x : ℂ)) :
    ∀ (n : ℕ) (x : ℝ), |x| < r → ((iteratedDeriv n F x : ℝ) : ℂ) = iteratedDeriv n G (x : ℂ) := by
  have hGn : ∀ n : ℕ, DifferentiableOn ℂ (iteratedDeriv n G) (Metric.ball 0 r) := by
    intro n
    induction n with
    | zero => simpa [iteratedDeriv_zero] using hG
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv Metric.isOpen_ball
  intro n
  induction n with
  | zero =>
    intro x hx
    simpa [iteratedDeriv_zero] using hFG x hx
  | succ k ih =>
    intro x hx
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hxball : (x : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hx
    have hhd : HasDerivAt (fun y : ℝ => iteratedDeriv k G (y : ℂ))
        (deriv (iteratedDeriv k G) (x : ℂ)) x :=
      ((hGn k).differentiableAt (Metric.isOpen_ball.mem_nhds hxball)).hasDerivAt.comp_ofReal
    have hev : (fun y : ℝ => ((iteratedDeriv k F y : ℝ) : ℂ)) =ᶠ[nhds x]
        (fun y : ℝ => iteratedDeriv k G (y : ℂ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hx)] with y hy
      exact ih y (abs_lt.mpr hy)
    have hF_C : HasDerivAt (fun y : ℝ => ((iteratedDeriv k F y : ℝ) : ℂ))
        (deriv (iteratedDeriv k G) (x : ℂ)) x :=
      hhd.congr_of_eventuallyEq hev
    have hF_re : HasDerivAt (iteratedDeriv k F) (deriv (iteratedDeriv k G) (x : ℂ)).re x := by
      simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hF_C
    have hF_im : (deriv (iteratedDeriv k G) (x : ℂ)).im = 0 := by
      have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (deriv (iteratedDeriv k G) (x : ℂ)).im x := by
        simpa only [Function.comp_def, Complex.imCLM_apply, Complex.ofReal_im] using
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hF_C
      exact h0.unique (hasDerivAt_const x (0 : ℝ))
    rw [hF_re.deriv]
    apply Complex.ext
    · simp
    · simp [hF_im]

-- Explicit iterated derivatives of poles and power series bound

lemma iteratedDeriv_inv_complex :
    ∀ (k : ℕ) (z : ℂ), z ≠ 0 →
      iteratedDeriv k (fun w : ℂ => w⁻¹) z = (-1 : ℂ) ^ k * (k.factorial : ℂ) / z ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro z _
    simp [iteratedDeriv_zero]
  | succ m ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun w : ℂ => w⁻¹) =ᶠ[nhds z]
        (fun w : ℂ => (-1 : ℂ) ^ m * (m.factorial : ℂ) * (w ^ (m + 1))⁻¹) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
      rw [ih w hw, div_eq_mul_inv]
    have hpow : HasDerivAt (fun w : ℂ => (w ^ (m + 1))⁻¹)
        (-(((m + 1 : ℕ) : ℂ) * z ^ m) / (z ^ (m + 1)) ^ 2) z :=
      (hasDerivAt_pow (m + 1) z).inv (pow_ne_zero (m + 1) hz)
    have hmul := hpow.const_mul ((-1 : ℂ) ^ m * (m.factorial : ℂ))
    rw [hev.deriv_eq, hmul.deriv]
    rw [Nat.factorial_succ]
    push_cast
    field_simp [hz]
    ring

lemma aSeq_eq_RC_deriv (n : ℕ) :
    (OMA.S_oeis_a012200.aSeq n : ℂ) =
      ((2 * n).factorial : ℂ) / (z0 : ℂ) ^ (2 * n + 1) + iteratedDeriv (2 * n) H 0 := by
  have h1 : OMA.S_oeis_a012200.aSeq n = iteratedDeriv (2 * n) (deriv fR) 0 := by
    unfold OMA.S_oeis_a012200.aSeq fR
    exact congrFun (iteratedDeriv_succ' (n := 2 * n) (f := fR)) 0
  rw [h1]
  have h2 : ((iteratedDeriv (2 * n) (deriv fR) 0 : ℝ) : ℂ) = iteratedDeriv (2 * n) RC 0 := by
    apply iteratedDeriv_ofReal_eq (r := z0) (deriv fR) RC differentiableOn_RC
    · intro x hx; exact deriv_fR_eq_RC hx
    · simpa using z0_pos
  rw [h2]
  have hz0_ne : (z0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt z0_pos)
  have hcd_sub : ContDiffAt ℂ (2 * n : ℕ) (fun w : ℂ => ((z0 : ℂ) - w)⁻¹) 0 := by
    have hd : DifferentiableOn ℂ (fun w : ℂ => ((z0 : ℂ) - w)⁻¹) (Metric.ball 0 z0) := by
      intro w hw
      have hw' : ‖w‖ < z0 := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hne : (z0 : ℂ) - w ≠ 0 := by
        intro h; have : w = (z0 : ℂ) := by linear_combination -h
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos z0_pos] at hw'
        exact lt_irrefl _ hw'
      exact (((differentiableAt_const (z0 : ℂ)).sub differentiableAt_id).inv hne).differentiableWithinAt
    exact (hd.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds (by simpa using z0_pos))
  have hcd_add : ContDiffAt ℂ (2 * n : ℕ) (fun w : ℂ => ((z0 : ℂ) + w)⁻¹) 0 := by
    have hd : DifferentiableOn ℂ (fun w : ℂ => ((z0 : ℂ) + w)⁻¹) (Metric.ball 0 z0) := by
      intro w hw
      have hw' : ‖w‖ < z0 := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hne : (z0 : ℂ) + w ≠ 0 := by
        intro h; have : w = -(z0 : ℂ) := by linear_combination h
        rw [this, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos z0_pos] at hw'
        exact lt_irrefl _ hw'
      exact (((differentiableAt_const (z0 : ℂ)).add differentiableAt_id).inv hne).differentiableWithinAt
    exact (hd.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds (by simpa using z0_pos))
  have hcd_H : ContDiffAt ℂ (2 * n : ℕ) H 0 :=
    (differentiableOn_H.contDiffOn Metric.isOpen_ball).contDiffAt
      (Metric.isOpen_ball.mem_nhds (by simp))
  have hRC_def : RC = (fun w : ℂ => (1 / 2 : ℂ) * (((z0 : ℂ) - w)⁻¹ + ((z0 : ℂ) + w)⁻¹)) + H := rfl
  rw [hRC_def, iteratedDeriv_add (contDiffAt_const.mul (hcd_sub.add hcd_add)) hcd_H,
    iteratedDeriv_const_mul (1 / 2 : ℂ) (hcd_sub.add hcd_add),
    iteratedDeriv_fun_add hcd_sub hcd_add]
  have hd_sub : iteratedDeriv (2 * n) (fun w : ℂ => ((z0 : ℂ) - w)⁻¹) 0 =
      ((2 * n).factorial : ℂ) / (z0 : ℂ) ^ (2 * n + 1) := by
    have h := congrFun (iteratedDeriv_comp_const_sub (2 * n) (fun w : ℂ => w⁻¹) (z0 : ℂ)) 0
    simp only [sub_zero, smul_eq_mul] at h
    rw [h, iteratedDeriv_inv_complex (2 * n) (z0 : ℂ) hz0_ne]
    have heven : (-1 : ℂ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
    rw [heven]
    ring
  have hd_add : iteratedDeriv (2 * n) (fun w : ℂ => ((z0 : ℂ) + w)⁻¹) 0 =
      ((2 * n).factorial : ℂ) / (z0 : ℂ) ^ (2 * n + 1) := by
    have h := congrFun (iteratedDeriv_comp_const_add (2 * n) (fun w : ℂ => w⁻¹) (z0 : ℂ)) 0
    simp only [add_zero] at h
    rw [h, iteratedDeriv_inv_complex (2 * n) (z0 : ℂ) hz0_ne]
    have heven : (-1 : ℂ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
    rw [heven]
    ring
  rw [hd_sub, hd_add]
  ring

lemma norm_iteratedDeriv_div_factorial_mul_pow_tendsto_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun m : ℕ => ‖iteratedDeriv m f 0‖ / (m.factorial : ℝ) * r ^ m) atTop (nhds 0) := by
  let R : NNReal := ⟨(r + 1) / 2, by linarith⟩
  have hR_pos : 0 < R := by
    change (0 : ℝ) < (r + 1) / 2
    linarith
  have hR_lt1 : (R : ℝ) < 1 := by
    change (r + 1) / 2 < 1
    linarith
  have hcb_sub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hR_lt1
  have hp : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 R) 0 R :=
    (hf.mono hcb_sub).hasFPowerSeriesOnBall hR_pos
  generalize hp_eq : cauchyPowerSeries f 0 R = p at hp
  let rNN : NNReal := ⟨r, le_of_lt hr0⟩
  have hrNN_lt_R : rNN < R := by
    change r < (r + 1) / 2
    linarith
  have hrNN_lt_rad : (rNN : ENNReal) < p.radius :=
    lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hrNN_lt_R) hp.r_le
  have hsum : Summable (fun m : ℕ => ‖p m‖ * r ^ m) := by
    have hrNN_coe : (rNN : ℝ) = r := rfl
    have h := FormalMultilinearSeries.summable_norm_mul_pow p hrNN_lt_rad
    simpa only [hrNN_coe] using h
  have htend : Tendsto (fun m : ℕ => ‖p m‖ * r ^ m) atTop (nhds 0) :=
    hsum.tendsto_atTop_zero
  refine squeeze_zero (fun m => by positivity) (fun m => ?_) htend
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hsmul := hp.factorial_smul (1 : ℂ) m
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hsmul
  have hiter_le : ‖iteratedDeriv m f 0‖ ≤ (m.factorial : ℝ) * ‖p m‖ := by
    rw [← hsmul, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
    have hle : ‖p m (fun _ => (1 : ℂ))‖ ≤ ‖p m‖ := by simp
    gcongr
  have hdiv : ‖iteratedDeriv m f 0‖ / (m.factorial : ℝ) ≤ ‖p m‖ := by
    rw [div_le_iff₀ hfac_pos]
    linarith
  exact mul_le_mul_of_nonneg_right hdiv (pow_nonneg (le_of_lt hr0) m)

lemma main_proof :
    Filter.Tendsto
      (fun n : ℕ =>
        OMA.S_oeis_a012200.aSeq n / ((Nat.factorial (2 * n) : ℝ) / z0 ^ (2 * n + 1)))
      Filter.atTop (nhds 1) := by
  have hbase := norm_iteratedDeriv_div_factorial_mul_pow_tendsto_zero differentiableOn_H z0_pos z0_lt_one
  have h2n : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.mul_le_mul_left 2 h)
      (fun b => ⟨b, by omega⟩)
  have htend0 : Tendsto (fun n : ℕ => ‖iteratedDeriv (2 * n) H 0‖ / ((2 * n).factorial : ℝ) * z0 ^ (2 * n) * z0)
      atTop (nhds 0) := by
    simpa using (hbase.comp h2n).mul_const z0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) htend0
  have hfac_pos : (0 : ℝ) < ((2 * n).factorial : ℝ) := by positivity
  have hz0_pow_pos : (0 : ℝ) < z0 ^ (2 * n + 1) := pow_pos z0_pos _
  have hdiff_C :
      (((OMA.S_oeis_a012200.aSeq n / ((2 * n).factorial / z0 ^ (2 * n + 1)) - 1 : ℝ) : ℂ)) =
        iteratedDeriv (2 * n) H 0 * (z0 : ℂ) ^ (2 * n + 1) / ((2 * n).factorial : ℂ) := by
    push_cast
    rw [aSeq_eq_RC_deriv n]
    have h1 : ((2 * n).factorial : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hfac_pos
    have h2 : (z0 : ℂ) ^ (2 * n + 1) ≠ 0 := by exact_mod_cast ne_of_gt hz0_pow_pos
    field_simp [h1, h2]
    ring
  have hnorm_eq :
      ‖OMA.S_oeis_a012200.aSeq n / ((2 * n).factorial / z0 ^ (2 * n + 1)) - 1‖ =
        ‖iteratedDeriv (2 * n) H 0‖ * z0 ^ (2 * n + 1) / ((2 * n).factorial : ℝ) := by
    have hnorm := congrArg norm hdiff_C
    rw [Complex.norm_real] at hnorm
    simpa [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos z0_pos, abs_of_pos hfac_pos] using hnorm
  rw [hnorm_eq, pow_succ]
  apply le_of_eq
  ring

end NeonProof

theorem OMA.solution : type_of% @OMA.S_oeis_a012200.main :=
  NeonProof.main_proof
