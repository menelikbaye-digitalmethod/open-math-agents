import OMAStatements.S_mo_477360

open MeasureTheory Set Metric Function GaussianFourier Filter
open scoped ENNReal FourierTransform Laplacian Pointwise SchwartzMap Convolution LineDeriv

noncomputable section

namespace OMA.Mo477360

open S_mo_477360

private theorem gaussian_mixture_integral (a : ℝ) (ha : 0 ≤ a) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 2 + (a / t) ^ 2))) =
      Real.exp (-2 * a) * (Real.sqrt Real.pi / 2) := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using integral_gaussian_Ioi 1
  let f : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 + (a / t) ^ 2))
  have hf : IntegrableOn f (Ioi 0) := by
    refine (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).integrableOn.mono'
      (by dsimp [f]; fun_prop) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    nlinarith [sq_nonneg (a / t)]
  have hd (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun t => a / t) (-a / t ^ 2) (Ioi 0) t := by
    have H := (hasDerivAt_const t a).div (hasDerivAt_id t) (mem_Ioi.mp ht).ne'
    simpa [Pi.div_def, id] using H.hasDerivWithinAt
  have ha_image : (fun t => a / t) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact div_pos ha (mem_Ioi.mp ht)
    · intro hx
      refine ⟨a / x, div_pos ha (mem_Ioi.mp hx), ?_⟩
      dsimp
      field_simp [ha.ne', (mem_Ioi.mp hx).ne']
  have ha_inj : InjOn (fun t => a / t) (Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    calc
      x = a / (a / x) := by field_simp [ha.ne', (mem_Ioi.mp hx).ne']
      _ = a / (a / y) := by exact congrArg (fun z => a / z) hxy
      _ = y := by field_simp [ha.ne', (mem_Ioi.mp hy).ne']
  have hinv (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      |-a / t ^ 2| • f (a / t) = (a / t ^ 2) * f t := by
    have ht' := (mem_Ioi.mp ht).ne'
    rw [neg_div, abs_neg, abs_of_nonneg (by positivity), smul_eq_mul]
    congr 1
    have : a / (a / t) = t := by field_simp [ha.ne', ht']
    simp [f, this, add_comm]
  have hi : IntegrableOn (fun t => (a / t ^ 2) * f t) (Ioi 0) := by
    have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi hd ha_inj f).mp (ha_image.symm ▸ hf)
    exact h.congr_fun hinv measurableSet_Ioi
  have he : (∫ t in Ioi (0 : ℝ), (a / t ^ 2) * f t) = ∫ t in Ioi (0 : ℝ), f t := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hinv,
      ← integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd ha_inj f, ha_image]
  let g : ℝ → ℝ := fun t => t - a / t
  have hg (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt g (1 + a / t ^ 2) (Ioi 0) t := by
    simpa [g, sub_neg_eq_add, neg_div, Pi.sub_def, id] using (hasDerivWithinAt_id t (Ioi (0 : ℝ))).sub (hd t ht)
  have hg_inj : InjOn g (Ioi (0 : ℝ)) := by
    apply StrictMonoOn.injOn
    intro x hx y hy hxy
    dsimp [g]
    have := div_le_div_of_nonneg_left ha.le (mem_Ioi.mp hx) hxy.le
    linarith
  have hg_image : g '' Ioi (0 : ℝ) = univ := by
    apply eq_univ_of_forall
    intro x
    let d := Real.sqrt (x ^ 2 + 4 * a)
    have hdsq : d ^ 2 = x ^ 2 + 4 * a := Real.sq_sqrt (by positivity)
    have hdpos : 0 ≤ d := Real.sqrt_nonneg _
    have ht : 0 < (x + d) / 2 := by
      by_contra! h
      have hh := mul_self_le_mul_self hdpos (show d ≤ -x by linarith)
      nlinarith
    refine ⟨(x + d) / 2, ht, ?_⟩
    change (x + d) / 2 - a / ((x + d) / 2) = x
    have haux : (x + d) / 2 - x = a / ((x + d) / 2) :=
      (eq_div_iff ht.ne').mpr (by nlinarith only [hdsq])
    linarith
  have H := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hg hg_inj
    (fun x : ℝ => Real.exp (-(x ^ 2)))
  rw [hg_image, setIntegral_univ] at H
  have heq : ∀ t ∈ Ioi (0 : ℝ),
      |1 + a / t ^ 2| • Real.exp (-(g t ^ 2)) =
        Real.exp (2 * a) * (f t + (a / t ^ 2) * f t) := by
    intro t ht
    have hsq : -(g t ^ 2) = 2 * a - (t ^ 2 + (a / t) ^ 2) := by
      dsimp [g]
      field_simp [(mem_Ioi.mp ht).ne']
      ring
    rw [abs_of_nonneg (by positivity), smul_eq_mul, hsq, sub_eq_add_neg, Real.exp_add]
    dsimp [f]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, integral_add hf hi, he,
    show (fun x : ℝ => Real.exp (-(x ^ 2))) = (fun x : ℝ => Real.exp (-1 * x ^ 2)) by
      funext x; ring_nf, integral_gaussian] at H
  change (∫ t in Ioi (0 : ℝ), f t) = _
  rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul]
  have hp := Real.exp_pos (2 * a)
  apply (eq_div_iff hp.ne').mpr
  rw [div_one] at H
  linarith only [H]


private def kernel {n : ℕ} (r : ℝ) (x : Space n) : ℂ :=
  Real.exp (-r * ‖x‖)

private def heatRate (r t : ℝ) : ℝ := (r / (2 * t)) ^ 2

private def heatMix {n : ℕ} (r t : ℝ) (x : Space n) : ℂ :=
  (Real.exp (-(t ^ 2)) : ℂ) * Real.exp (-heatRate r t * ‖x‖ ^ 2)

private def mixC : ℝ := 2 / Real.sqrt Real.pi

private def gaussC (r : ℝ) : ℝ := 2 * Real.sqrt Real.pi / r

private def symbol {n : ℕ} (r : ℝ) (ξ : Space n) : ℝ :=
  1 + (2 * Real.pi / r) ^ 2 * ‖ξ‖ ^ 2

private def mass (n : ℕ) (r : ℝ) : ℝ :=
  mixC * gaussC r ^ n * ∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-(t ^ 2))

private def weight {n : ℕ} (r : ℝ) (ξ : Space n) : ℝ :=
  mass n r / (Real.sqrt (symbol r ξ)) ^ (n + 1)

private theorem symbol_pos {n : ℕ} (r : ℝ) (ξ : Space n) : 0 < symbol r ξ := by
  unfold symbol
  positivity

private theorem heatRate_pos {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    0 < heatRate r t := by unfold heatRate; positivity

private theorem continuous_kernel {n : ℕ} (r : ℝ) : Continuous (kernel (n := n) r) := by
  unfold kernel
  fun_prop

private theorem kernel_mixture {n : ℕ} {r : ℝ} (hr : 0 < r) (x : Space n) :
    kernel r x = (mixC : ℂ) * ∫ t in Ioi (0 : ℝ), heatMix r t x := by
  have heq : ∀ t ∈ Ioi (0 : ℝ), heatMix r t x =
      (Real.exp (-(t ^ 2 + ((r * ‖x‖ / 2) / t) ^ 2)) : ℂ) := by
    intro t ht
    rw [heatMix, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    unfold heatRate
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_complex_ofReal,
    gaussian_mixture_integral (r * ‖x‖ / 2) (by positivity), ← Complex.ofReal_mul]
  unfold kernel
  rw [Complex.ofReal_inj]
  unfold mixC
  rw [show -2 * (r * ‖x‖ / 2) = -r * ‖x‖ by ring]
  field_simp [Real.sqrt_ne_zero'.2 Real.pi_pos]

private theorem heat_prefactor {n : ℕ} {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (Real.pi / heatRate r t) ^ ((n : ℝ) / 2) = gaussC r ^ n * t ^ n := by
  calc
    _ = (Real.sqrt (Real.pi / heatRate r t)) ^ n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (div_nonneg Real.pi_pos.le (heatRate_pos hr ht).le)]
      congr 1
      ring
    _ = _ := by
      rw [Real.sqrt_div Real.pi_pos.le, heatRate, Real.sqrt_sq (by positivity), gaussC, ← mul_pow]
      congr 1
      field_simp

private theorem moment_integrable (n : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-(t ^ 2))) (Ioi 0) := by
  simpa only [Real.rpow_natCast, neg_one_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      (s := (n : ℝ)) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n)))

private theorem moment_pos (n : ℕ) :
    0 < ∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-(t ^ 2)) := by
  apply (integral_pos_iff_support_of_nonneg_ae ?_ (moment_integrable n)).mpr
  · have h : Ioi (0 : ℝ) ⊆ Function.support (fun t : ℝ => t ^ n * Real.exp (-(t ^ 2))) :=
      fun t ht => (mul_pos (pow_pos (mem_Ioi.mp ht) _) (Real.exp_pos _)).ne'
    apply lt_of_lt_of_le _ (measure_mono h)
    rw [Measure.restrict_apply measurableSet_Ioi, inter_self, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (mul_pos (pow_pos (mem_Ioi.mp ht) _) (Real.exp_pos _)).le

private theorem mass_pos (n : ℕ) {r : ℝ} (hr : 0 < r) : 0 < mass n r := by
  unfold mass mixC gaussC
  have := moment_pos n
  positivity

private theorem weight_pos {n : ℕ} {r : ℝ} (hr : 0 < r) (ξ : Space n) :
    0 < weight r ξ :=
  div_pos (mass_pos n hr) (pow_pos (Real.sqrt_pos.2 (symbol_pos r ξ)) _)

private theorem heat_integrable {n : ℕ} {r : ℝ} (hr : 0 < r) :
    Integrable (fun p : ℝ × Space n => heatMix r p.1 p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  apply (integrable_prod_iff (by unfold heatMix heatRate; fun_prop)).mpr
  have hme : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), 0 < t := ae_restrict_mem measurableSet_Ioi
  constructor
  · filter_upwards [hme] with t ht
    have h₀ : 0 < (heatRate r t : ℂ).re := heatRate_pos hr ht
    have h := integrable_cexp_neg_mul_sq_norm_add (V := Space n) h₀ 0 0
    apply (h.const_mul (Real.exp (-(t ^ 2)) : ℂ)).congr
    filter_upwards with x
    simp only [heatMix, zero_mul, add_zero, Complex.ofReal_exp,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
  · refine ((moment_integrable n).const_mul (gaussC r ^ n)).congr ?_
    filter_upwards [hme] with t ht
    simp only [heatMix, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      integral_const_mul]
    rw [integral_rexp_neg_mul_sq_norm (heatRate_pos hr ht), finrank_euclideanSpace, Fintype.card_fin,
      heat_prefactor hr ht]
    ring

private theorem kernel_integrable {n : ℕ} {r : ℝ} (hr : 0 < r) :
    Integrable (kernel (n := n) r) := by
  convert ((heat_integrable (n := n) hr).integral_prod_right.const_mul (mixC : ℂ)) using 1
  funext x
  exact kernel_mixture hr x

private theorem moment_scale (n : ℕ) {A : ℝ} (hA : 0 < A) :
    (∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-A * t ^ 2)) =
      (Real.sqrt A)⁻¹ ^ (n + 1) * ∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-(t ^ 2)) := by
  let c := Real.sqrt A
  have hc : 0 < c := Real.sqrt_pos.2 hA
  have hcc : c ^ 2 = A := Real.sq_sqrt hA.le
  let f : ℝ → ℝ := fun t => t ^ n * Real.exp (-(t ^ 2))
  have heq (t : ℝ) : t ^ n * Real.exp (-A * t ^ 2) = c⁻¹ ^ n * f (c * t) := by
    have ht : c⁻¹ * (c * t) = t := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    unfold f
    rw [← mul_assoc, ← mul_pow, ht, mul_pow c t 2, hcc]
    congr 2
    ring
  simp_rw [heq]
  change (∫ t in Ioi (0 : ℝ), c⁻¹ ^ n * f (c * t)) = c⁻¹ ^ (n + 1) * ∫ t in Ioi (0 : ℝ), f t
  rw [integral_const_mul, integral_comp_mul_left_Ioi f 0 hc, mul_zero, smul_eq_mul,
    pow_succ, mul_assoc]

private def ch {n : ℕ} (x ξ : Space n) : ℂ :=
  Complex.exp ((↑(-2 * Real.pi * inner ℝ x ξ) : ℂ) * Complex.I)

private theorem ch_norm {n : ℕ} (x ξ : Space n) : ‖ch x ξ‖ = 1 := by
  simp [ch, Complex.norm_exp, Complex.mul_re]

private theorem continuous_ch {n : ℕ} : Continuous (fun p : Space n × Space n => ch p.1 p.2) := by
  unfold ch
  fun_prop

private theorem fourier_eq_ch {n : ℕ} (f : Space n → ℂ) (ξ : Space n) :
    (𝓕 f) ξ = ∫ x, ch x ξ * f x := by rw [Real.fourier_eq']; rfl

private theorem fourier_heat {n : ℕ} {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (ξ : Space n) :
    (𝓕 (heatMix r t)) ξ =
      ((gaussC r ^ n * (t ^ n * Real.exp (-symbol r ξ * t ^ 2)) : ℝ) : ℂ) := by
  let b := heatRate r t
  have hb : 0 < b := heatRate_pos hr ht
  have hcast : ∀ x : Space n, heatMix r t x =
      (Real.exp (-(t ^ 2)) : ℂ) * Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    intro x
    unfold heatMix
    rw [Complex.ofReal_exp]
    congr 2
    push_cast
    rfl
  have hpref : ((Real.pi : ℂ) / (b : ℂ)) ^ ((n : ℂ) / 2) =
      ((gaussC r ^ n * t ^ n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_natCast, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_div, ← Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hb.le)]
    exact congrArg Complex.ofReal (heat_prefactor hr ht)
  have he : -(Real.pi ^ 2 * ‖ξ‖ ^ 2 / b) - t ^ 2 = -symbol r ξ * t ^ 2 := by
    unfold b heatRate symbol
    field_simp [hr.ne', ht.ne']
    ring
  calc
    _ = (Real.exp (-(t ^ 2)) : ℂ) *
        (𝓕 (fun x : Space n => Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2))) ξ := by
      simp_rw [fourier_eq_ch, hcast, mul_left_comm (ch _ ξ) _ _, integral_const_mul]
    _ = _ := by
      rw [fourier_gaussian_innerProductSpace (show 0 < (b : ℂ).re from hb), finrank_euclideanSpace,
        Fintype.card_fin, hpref]
      have hce :
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (b : ℂ)) =
            (Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2 / b)) : ℂ) := by
        rw [Complex.ofReal_exp]
        congr 1
        push_cast
        ring
      rw [hce, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj]
      have hex : Real.exp (-(t ^ 2)) * Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2 / b)) =
          Real.exp (-symbol r ξ * t ^ 2) := by
        rw [mul_comm, ← Real.exp_add, ← sub_eq_add_neg, he]
      calc
        _ = gaussC r ^ n * (t ^ n * (Real.exp (-(t ^ 2)) *
            Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2 / b)))) := by ring
        _ = _ := by rw [hex]

private theorem fourier_kernel {n : ℕ} {r : ℝ} (hr : 0 < r) (ξ : Space n) :
    (𝓕 (kernel r)) ξ = (weight r ξ : ℂ) := by
  have hi : Integrable (fun p : ℝ × Space n => ch p.2 ξ * heatMix r p.1 p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine (heat_integrable hr).mono ?_ ?_
    · have hcont : Continuous fun p : ℝ × Space n => ch p.2 ξ :=
        continuous_ch.comp (continuous_snd.prodMk continuous_const)
      exact hcont.aestronglyMeasurable.mul (heat_integrable hr).aestronglyMeasurable
    · filter_upwards with p
      simp [ch_norm]
  calc
    _ = (mixC : ℂ) * ∫ x, ∫ t in Ioi (0 : ℝ), ch x ξ * heatMix r t x := by
      rw [fourier_eq_ch, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [kernel_mixture hr, mul_left_comm, integral_const_mul]
    _ = (mixC : ℂ) * ∫ t in Ioi (0 : ℝ), (𝓕 (heatMix r t)) ξ := by
      simp_rw [fourier_eq_ch]
      exact congrArg ((mixC : ℂ) * ·) (integral_integral_swap hi.swap)
    _ = _ := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => fourier_heat hr ht ξ),
        integral_complex_ofReal, integral_const_mul, ← Complex.ofReal_mul, weight,
        moment_scale n (symbol_pos r ξ), Complex.ofReal_inj]
      unfold mass
      rw [inv_pow]
      ring


private theorem weight_integrable {n : ℕ} {r : ℝ} (hr : 0 < r) :
    Integrable (fun ξ : Space n => (weight r ξ : ℂ)) := by
  let c : ℝ := 2 * Real.pi / r
  have hc : 0 < c := by dsimp [c]; positivity
  have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (Space n)))
    (r := (n : ℝ) + 1) (by simp)
  have h' := (h.comp_smul hc.ne').const_mul (mass n r)
  apply Integrable.ofReal (𝕜 := ℂ)
  convert h' using 1
  funext ξ
  change weight r ξ = mass n r * (1 + ‖c • ξ‖ ^ 2) ^ (-((n : ℝ) + 1) / 2)
  rw [weight, symbol, norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
  change mass n r / (Real.sqrt (1 + c ^ 2 * ‖ξ‖ ^ 2)) ^ (n + 1) = _
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
  congr 2
  push_cast
  ring

private theorem bounded_integrable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → E} {C : ℝ}
    (hm : AEStronglyMeasurable f μ) (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hm (Eventually.of_forall hC)

private theorem norm_kernel_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (x : Space n) :
    ‖kernel r x‖ ≤ 1 := by
  rw [kernel, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (norm_nonneg _)

private theorem signed_jordan {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ν : SignedMeasure α) {f : α → E}
    (hp : Integrable f ν.toJordanDecomposition.posPart)
    (hn : Integrable f ν.toJordanDecomposition.negPart) :
    (∫ᵛ x, f x ∂<•ν) =
      (∫ x, f x ∂ν.toJordanDecomposition.posPart) -
        (∫ x, f x ∂ν.toJordanDecomposition.negPart) := by
  conv_lhs => rw [← ν.toSignedMeasure_toJordanDecomposition, JordanDecomposition.toSignedMeasure]
  rw [VectorMeasure.integral_sub_vectorMeasure]
  · simp
  · simpa [VectorMeasure.Integrable] using hp
  · simpa [VectorMeasure.Integrable] using hn

private def pComplex {n : ℕ} (ν : SignedMeasure (Space n)) (r : ℝ) (x : Space n) : ℂ :=
  ∫ᵛ y, kernel r (x - y) ∂<•ν

private def fComplex {n : ℕ} (ν : SignedMeasure (Space n)) (ξ : Space n) : ℂ :=
  ∫ᵛ x, ch x ξ ∂<•ν

private theorem pComplex_eq {n : ℕ} (ν : SignedMeasure (Space n)) {r : ℝ}
    (hr : 0 ≤ r) (x : Space n) : pComplex ν r x = (potential ν r x : ℂ) := by
  have aux (μ : Measure (Space n)) [IsFiniteMeasure μ] :
      Integrable (fun y => kernel r (x - y)) μ :=
    bounded_integrable ((continuous_kernel r).comp (by fun_prop)).aestronglyMeasurable
      (fun y => norm_kernel_le hr (x - y))
  rw [pComplex, signed_jordan ν (aux _) (aux _)]
  simp only [potential, kernel, dist_eq_norm, integral_complex_ofReal, Complex.ofReal_sub]

private theorem continuous_pComplex {n : ℕ} (ν : SignedMeasure (Space n)) {r : ℝ}
    (hr : 0 ≤ r) : Continuous (pComplex ν r) := by
  apply VectorMeasure.continuous_of_dominated (bound := fun _ => 1)
  · intro x
    exact ((continuous_kernel r).comp (by fun_prop)).aestronglyMeasurable
  · intro x
    exact Eventually.of_forall (fun y => norm_kernel_le hr (x - y))
  · rw [← SignedMeasure.totalVariation_eq_variation]
    exact integrable_const _
  · exact Eventually.of_forall (fun y => (continuous_kernel r).comp (by fun_prop))

private theorem fComplex_eq {n : ℕ} (ν : SignedMeasure (Space n)) (ξ : Space n) :
    fComplex ν ξ =
      charFun ν.toJordanDecomposition.posPart ((-2 * Real.pi) • ξ) -
        charFun ν.toJordanDecomposition.negPart ((-2 * Real.pi) • ξ) := by
  have h (μ : Measure (Space n)) [IsFiniteMeasure μ] :
      Integrable (fun x => ch x ξ) μ :=
    bounded_integrable (continuous_ch.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (fun x => (ch_norm x ξ).le)
  rw [fComplex, signed_jordan ν (h _) (h _)]
  simp [charFun_apply, ch, inner_smul_right]

private theorem continuous_fComplex {n : ℕ} (ν : SignedMeasure (Space n)) :
    Continuous (fComplex ν) := by
  rw [show fComplex ν = _ from funext (fComplex_eq ν)]
  exact (continuous_charFun.comp (by fun_prop)).sub (continuous_charFun.comp (by fun_prop))

private theorem norm_fComplex_le {n : ℕ} (ν : SignedMeasure (Space n)) (ξ : Space n) :
    ‖fComplex ν ξ‖ ≤ ν.toJordanDecomposition.posPart.real univ +
      ν.toJordanDecomposition.negPart.real univ := by
  rw [fComplex_eq]
  exact (norm_sub_le _ _).trans (add_le_add (norm_charFun_le _) (norm_charFun_le _))

private theorem eq_zero_of_fComplex {n : ℕ} (ν : SignedMeasure (Space n))
    (h : ∀ ξ, fComplex ν ξ = 0) : ν = 0 := by
  have hp : (-2 * Real.pi : ℝ) ≠ 0 := by positivity
  have he : ν.toJordanDecomposition.posPart = ν.toJordanDecomposition.negPart := by
    apply Measure.ext_of_charFun
    funext ξ
    have hs := h ((-2 * Real.pi)⁻¹ • ξ)
    rw [fComplex_eq, smul_smul, mul_inv_cancel₀ hp, one_smul, sub_eq_zero] at hs
    exact hs
  calc
    ν = ν.toJordanDecomposition.posPart.toSignedMeasure -
        ν.toJordanDecomposition.negPart.toSignedMeasure := ν.toSignedMeasure_toJordanDecomposition.symm
    _ = 0 := sub_eq_zero.mpr (Measure.toSignedMeasure_congr he)

private theorem ch_add {n : ℕ} (x y ξ : Space n) :
    ch (x + y) ξ = ch x ξ * ch y ξ := by
  rw [ch, ch, ch, inner_add_left, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem ch_conj {n : ℕ} (x ξ : Space n) :
    star (ch x ξ) = ch x (-ξ) := by
  change (starRingEnd ℂ) (ch x ξ) = _
  rw [ch, ch, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I, inner_neg_right]
  push_cast
  ring

private theorem fourierInv_eq_ch {n : ℕ} (f : Space n → ℂ) (x : Space n) :
    (𝓕⁻ f) x = ∫ ξ, star (ch x ξ) * f ξ := by
  rw [Real.fourierInv_eq]
  congr 1
  funext ξ
  rw [ch_conj, ch, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply']
  simp [inner_neg_right, real_inner_comm x ξ]

private theorem kernel_prod_integrable {n : ℕ} (μ : Measure (Space n)) [IsFiniteMeasure μ]
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun p : Space n × Space n => kernel r (p.1 - p.2)) (volume.prod μ) := by
  apply (integrable_prod_iff' ((continuous_kernel r).comp (by fun_prop)).aestronglyMeasurable).mpr
  constructor
  · exact Eventually.of_forall (fun y => (kernel_integrable hr).comp_sub_right y)
  · convert (integrable_const (∫ x : Space n, ‖kernel r x‖) : Integrable _ μ) using 1
    funext y
    exact integral_sub_right_eq_self (fun x : Space n => ‖kernel r x‖) y

private theorem fourier_pMeasure {n : ℕ} (μ : Measure (Space n)) [IsFiniteMeasure μ]
    {r : ℝ} (hr : 0 < r) (ξ : Space n) :
    𝓕 (fun x : Space n => ∫ y, kernel r (x - y) ∂μ) ξ =
      (𝓕 (kernel r)) ξ * ∫ y, ch y ξ ∂μ := by
  have h := kernel_prod_integrable μ hr
  have h' : Integrable (fun p : Space n × Space n => ch p.1 ξ * kernel r (p.1 - p.2))
      (volume.prod μ) := by
    refine h.mono ?_ ?_
    · exact (continuous_ch.comp (continuous_fst.prodMk continuous_const)).aestronglyMeasurable.mul
        h.aestronglyMeasurable
    · exact Eventually.of_forall (fun p => by simp [ch_norm])
  rw [fourier_eq_ch]
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap h', fourier_eq_ch]
  apply integral_congr_ae
  filter_upwards with y
  calc
    _ = ∫ x, ch (x + y) ξ * kernel r x := by
      simpa only [sub_add_cancel] using
        integral_sub_right_eq_self (fun x : Space n => ch (x + y) ξ * kernel r x) y
    _ = _ := by
      simp_rw [ch_add, mul_right_comm (ch _ ξ) (ch y ξ), integral_mul_const]

private theorem pComplex_jordan {n : ℕ} (ν : SignedMeasure (Space n)) {r : ℝ}
    (hr : 0 < r) :
    pComplex ν r =
      (fun x => ∫ y, kernel r (x - y) ∂ν.toJordanDecomposition.posPart) -
        (fun x => ∫ y, kernel r (x - y) ∂ν.toJordanDecomposition.negPart) := by
  funext x
  apply signed_jordan
  all_goals
    exact bounded_integrable ((continuous_kernel r).comp (by fun_prop)).aestronglyMeasurable
      (fun y => norm_kernel_le hr.le (x - y))

private theorem pComplex_integrable {n : ℕ} (ν : SignedMeasure (Space n)) {r : ℝ}
    (hr : 0 < r) : Integrable (pComplex ν r) := by
  rw [pComplex_jordan ν hr]
  exact (kernel_prod_integrable _ hr).integral_prod_left.sub
    (kernel_prod_integrable _ hr).integral_prod_left

private theorem fourier_pComplex {n : ℕ} (ν : SignedMeasure (Space n)) {r : ℝ}
    (hr : 0 < r) (ξ : Space n) :
    (𝓕 (pComplex ν r)) ξ = (weight r ξ : ℂ) * fComplex ν ξ := by
  have hh (μ : Measure (Space n)) [IsFiniteMeasure μ] :
      Integrable (fun x => ch x ξ * ∫ y, kernel r (x - y) ∂μ) := by
    have h := (kernel_prod_integrable μ hr).integral_prod_left
    exact h.mono
      ((continuous_ch.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable.mul
        h.aestronglyMeasurable) (Eventually.of_forall (fun x => by simp [ch_norm]))
  have hch (μ : Measure (Space n)) [IsFiniteMeasure μ] :
      Integrable (fun x => ch x ξ) μ :=
    bounded_integrable (continuous_ch.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (fun x => (ch_norm x ξ).le)
  rw [pComplex_jordan ν hr, fourier_eq_ch, fComplex, signed_jordan ν (hch _) (hch _)]
  simp_rw [Pi.sub_apply, mul_sub]
  rw [integral_sub (hh _) (hh _), ← fourier_eq_ch, ← fourier_eq_ch, fourier_pMeasure _ hr,
    fourier_pMeasure _ hr, fourier_kernel hr]

private theorem fourier_pComplex_integrable {n : ℕ} (ν : SignedMeasure (Space n)) {r : ℝ}
    (hr : 0 < r) : Integrable (𝓕 (pComplex ν r)) := by
  have hw := weight_integrable (n := n) hr
  rw [show 𝓕 (pComplex ν r) = _ from funext (fourier_pComplex ν hr)]
  refine (hw.norm.mul_const (ν.toJordanDecomposition.posPart.real univ +
    ν.toJordanDecomposition.negPart.real univ)).mono'  (hw.aestronglyMeasurable.mul
    (continuous_fComplex ν).aestronglyMeasurable) ?_
  exact Eventually.of_forall (fun ξ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_fComplex_le ν ξ) (norm_nonneg _))

private theorem continuous_fourier_of_integrable {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf

private theorem inv_pair_measure {n : ℕ} (μ : Measure (Space n)) [IsFiniteMeasure μ]
    {f : Space n → ℂ} (hf : Integrable f) (hc : Continuous f) :
    (∫ x, (𝓕⁻ f) x ∂μ) = ∫ ξ, star (∫ x, ch x ξ ∂μ) * f ξ := by
  have hme : AEStronglyMeasurable (fun p : Space n × Space n =>
      star (ch p.1 p.2) * f p.2) (μ.prod volume) :=
    continuous_ch.star.aestronglyMeasurable.mul (hc.comp continuous_snd).aestronglyMeasurable
  have hi : Integrable (fun p : Space n × Space n => star (ch p.1 p.2) * f p.2)
      (μ.prod volume) :=
    (integrable_prod_iff hme).mpr ⟨Eventually.of_forall (fun x => hf.mono
      ((continuous_ch.comp (continuous_const.prodMk continuous_id)).star.aestronglyMeasurable.mul
        hf.aestronglyMeasurable) (Eventually.of_forall (fun ξ => by simp [ch_norm]))),
      by simp [ch_norm]⟩
  simp_rw [fourierInv_eq_ch]
  rw [integral_integral_swap hi]
  simp_rw [integral_mul_const]
  apply integral_congr_ae
  filter_upwards with ξ
  congr 1
  exact integral_conj (𝕜 := ℂ)

private theorem inv_pair_signed {n : ℕ} (ν : SignedMeasure (Space n))
    {f : Space n → ℂ} (hf : Integrable f) (hc : Continuous f) :
    (∫ᵛ x, (𝓕⁻ f) x ∂<•ν) = ∫ ξ, star (fComplex ν ξ) * f ξ := by
  have hh (μ : Measure (Space n)) [IsFiniteMeasure μ] :
      Integrable (fun x => (𝓕⁻ f) x) μ := by
    have ht : Continuous (𝓕⁻ f) := by
      rw [show 𝓕⁻ f = (𝓕 f) ∘ (fun x => -x) from funext (Real.fourierInv_eq_fourier_neg f)]
      exact (continuous_fourier_of_integrable hf).comp continuous_neg
    refine bounded_integrable ht.aestronglyMeasurable (C := ∫ ξ, ‖f ξ‖) ?_
    intro x
    rw [fourierInv_eq_ch]
    simpa [norm_mul, ch_norm] using
      (norm_integral_le_integral_norm (fun ξ => star (ch x ξ) * f ξ))
  have hi (μ : Measure (Space n)) [IsFiniteMeasure μ] :
      Integrable (fun ξ => star (∫ x, ch x ξ ∂μ) * f ξ) := by
    have he (ξ : Space n) : (∫ x, ch x ξ ∂μ) = charFun μ ((-2 * Real.pi) • ξ) := by
      simp [charFun_apply, ch, inner_smul_right]
    simp_rw [he]
    refine (hf.norm.const_mul (μ.real univ)).mono' ?_ ?_
    · exact (continuous_charFun.comp (by fun_prop)).star.aestronglyMeasurable.mul hf.aestronglyMeasurable
    · exact Eventually.of_forall (fun ξ => by
        rw [norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_right (norm_charFun_le _) (norm_nonneg _))
  rw [signed_jordan ν (hh _) (hh _), inv_pair_measure _ hf hc, inv_pair_measure _ hf hc,
    ← integral_sub (hi _) (hi _)]
  apply integral_congr_ae
  filter_upwards with ξ
  have hh' (μ : Measure (Space n)) [IsFiniteMeasure μ] :
      Integrable (fun x => ch x ξ) μ :=
    bounded_integrable (continuous_ch.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (fun x => (ch_norm x ξ).le)
  rw [fComplex, signed_jordan ν (hh' _) (hh' _), star_sub, sub_mul]


private theorem unique_zero {n : ℕ} (ν : SignedMeasure (Space n)) {r : ℝ} (hr : 0 < r)
    {K : Set (Space n)} (hK : ν.variation Kᶜ = 0)
    (h : ∀ x ∈ K, pComplex ν r x = 0) : ν = 0 := by
  have haz : pComplex ν r =ᵐ[ν.variation] 0 := by
    filter_upwards [show ∀ᵐ x ∂ν.variation, x ∈ K from hK] with x hx using h x hx
  have hi := fourier_pComplex_integrable ν hr
  have hp := pComplex_integrable ν hr
  have henergy : (∫ ξ, star (fComplex ν ξ) * (𝓕 (pComplex ν r)) ξ) = 0 := by
    rw [← inv_pair_signed ν hi (continuous_fourier_of_integrable hp),
      (continuous_pComplex ν hr.le).fourierInv_fourier_eq hp hi]
    exact VectorMeasure.integral_eq_zero_of_ae haz
  let C := ν.toJordanDecomposition.posPart.real univ + ν.toJordanDecomposition.negPart.real univ
  have hh : Integrable (fun ξ => star (fComplex ν ξ) * (𝓕 (pComplex ν r)) ξ) := by
    refine (hi.norm.const_mul C).mono' ((continuous_fComplex ν).star.aestronglyMeasurable.mul
      hi.aestronglyMeasurable) ?_
    exact Eventually.of_forall (fun ξ => by
      rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right (norm_fComplex_le ν ξ) (norm_nonneg _))
  have hre (ξ : Space n) :
      (star (fComplex ν ξ) * (𝓕 (pComplex ν r)) ξ).re =
        weight r ξ * ‖fComplex ν ξ‖ ^ 2 := by
    rw [fourier_pComplex ν hr, mul_left_comm,
      show star (fComplex ν ξ) * fComplex ν ξ = (↑(‖fComplex ν ξ‖ ^ 2) : ℂ) by
        exact (Complex.conj_mul' (fComplex ν ξ)).trans (Complex.ofReal_pow _ _).symm,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hrw : (fun ξ => RCLike.re (star (fComplex ν ξ) * (𝓕 (pComplex ν r)) ξ)) =
      (fun ξ => weight r ξ * ‖fComplex ν ξ‖ ^ 2) := funext hre
  have hri : Integrable (fun ξ => weight r ξ * ‖fComplex ν ξ‖ ^ 2) := hrw ▸ hh.re
  have hzi : (∫ ξ, weight r ξ * ‖fComplex ν ξ‖ ^ 2) = 0 := by
    rw [← hrw, integral_re hh, henergy]
    rfl
  have hct : Continuous (fun ξ => weight r ξ * ‖fComplex ν ξ‖ ^ 2) := by
    have hw : Continuous (weight r (n := n)) := by
      unfold weight symbol
      exact continuous_const.div (by fun_prop)
        (fun ξ => pow_ne_zero _ (Real.sqrt_ne_zero'.2 (symbol_pos r ξ)))
    exact hw.mul ((continuous_fComplex ν).norm.pow _)
  have he := (hct.ae_eq_iff_eq volume continuous_const).mp
    ((integral_eq_zero_iff_of_nonneg (fun ξ => mul_nonneg (weight_pos hr ξ).le (sq_nonneg _)) hri).mp hzi)
  apply eq_zero_of_fComplex
  intro ξ
  have hz : weight r ξ * ‖fComplex ν ξ‖ ^ 2 = 0 := congrFun he ξ
  exact norm_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using (mul_eq_zero.mp hz).resolve_left (weight_pos hr ξ).ne'))

private theorem pComplex_sub {n : ℕ} (ν τ : SignedMeasure (Space n)) {r : ℝ}
    (hr : 0 < r) (x : Space n) :
    pComplex (ν - τ) r x = pComplex ν r x - pComplex τ r x := by
  have hi (μ : SignedMeasure (Space n)) : μ.Integrable (fun y => kernel r (x - y)) := by
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
    exact bounded_integrable ((continuous_kernel r).comp (by fun_prop)).aestronglyMeasurable
      (fun y => norm_kernel_le hr.le (x - y))
  exact VectorMeasure.integral_sub_vectorMeasure (hi ν) (hi τ)

private theorem pComplex_smul {n : ℕ} (ν : SignedMeasure (Space n)) (c r : ℝ)
    (x : Space n) : pComplex (c • ν) r x = c • pComplex ν r x :=
  VectorMeasure.integral_smul_vectorMeasure _ _

private theorem pComplex_map {n : ℕ} (ν : SignedMeasure (Space n)) (r : ℝ)
    (T : Space n ≃ₗᵢ[ℝ] Space n) (x : Space n) :
    pComplex (ν.map T) r (T x) = pComplex ν r x := by
  unfold pComplex
  have hT : MeasurableEmbedding (T : Space n → Space n) := T.toHomeomorph.measurableEmbedding
  rw [hT.integral_map_vectorMeasure]
  simp [kernel, ← map_sub]

private theorem unique_on {n : ℕ} (ν τ : SignedMeasure (Space n)) {r : ℝ} (hr : 0 < r)
    {K : Set (Space n)} (hKν : ν.variation Kᶜ = 0) (hKτ : τ.variation Kᶜ = 0)
    (h : ∀ x ∈ K, pComplex ν r x = pComplex τ r x) : ν = τ := by
  apply sub_eq_zero.mp (unique_zero (ν - τ) hr (K := K) ?_ ?_)
  · apply le_antisymm (le_trans (VectorMeasure.variation_sub_le Kᶜ) _) zero_le
    simp [Measure.add_apply, hKν, hKτ]
  · intro x hx
    rw [pComplex_sub ν τ hr, h x hx, sub_self]

private theorem rotInvariant {n : ℕ} (ν : SignedMeasure (Space n)) {R r : ℝ}
    (hr : 0 < r) (hs : ν.variation (closedBall 0 R)ᶜ = 0)
    (he : ∀ x ∈ closedBall 0 R, pComplex ν r x = (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ))
    (T : Space n ≃ₗᵢ[ℝ] Space n) : ν.map T = ν := by
  have hb : (T : Space n → Space n) ⁻¹' closedBall 0 R = closedBall 0 R := by
    ext x
    simp [mem_closedBall, dist_zero_right]
  refine unique_on _ _ hr (K := closedBall 0 R) ?_ hs ?_
  · have hT : MeasurableEmbedding (T : Space n → Space n) := T.toHomeomorph.measurableEmbedding
    rw [hT.variation_map, Measure.map_apply T.continuous.measurable
      isClosed_closedBall.measurableSet.compl, preimage_compl, hb, hs]
  · intro x hx
    have hx' : T.symm x ∈ closedBall 0 R := by
      simpa only [mem_closedBall, dist_zero_right, T.symm.norm_map] using hx
    calc
      _ = pComplex (ν.map T) r (T (T.symm x)) := by rw [T.apply_symm_apply]
      _ = pComplex ν r (T.symm x) := pComplex_map ν r T _
      _ = _ := by rw [he _ hx', he _ hx, T.symm.norm_map]


private def dilate {n : ℕ} (R : ℝ) (u : sphere (0 : Space n) 1) : Space n :=
  R • (u : Space n)

private theorem measurable_dilate (n : ℕ) (R : ℝ) :
    Measurable (dilate (n := n) R) := by
  unfold dilate
  fun_prop

private def shellMeasure (n : ℕ) (R : ℝ) : Measure (Space n) :=
  (volume : Measure (Space n)).toSphere.map (dilate R)

private instance (n : ℕ) (R : ℝ) : IsFiniteMeasure (shellMeasure n R) :=
  Measure.isFiniteMeasure_map _ _

private theorem shell_eq (n : ℕ) (R : ℝ) :
    shell n R = (shellMeasure n R).toSignedMeasure := by
  ext s hs
  change (VectorMeasure.map _ (dilate R)) s = _
  rw [VectorMeasure.map_apply _ (measurable_dilate n R) hs, Measure.toSignedMeasure_apply_measurable hs,
    Measure.toSignedMeasure_apply_measurable (measurable_dilate n R hs), measureReal_def,
    measureReal_def, shellMeasure, Measure.map_apply (measurable_dilate n R) hs]

private theorem mem_sphere_dilate {n : ℕ} {R : ℝ} (hR : 0 < R)
    (u : sphere (0 : Space n) 1) : dilate R u ∈ sphere (0 : Space n) R := by
  have hu : ‖(u : Space n)‖ = 1 := by simp
  simp [dilate, norm_smul, Real.norm_of_nonneg hR.le, hu]

private theorem shell_supported {n : ℕ} {R : ℝ} (hR : 0 < R) :
    (shell n R).variation (sphere (0 : Space n) R)ᶜ = 0 := by
  rw [shell_eq, Measure.variation_toSignedMeasure, shellMeasure,
    Measure.map_apply (measurable_dilate n R) isClosed_sphere.measurableSet.compl]
  have he : dilate R ⁻¹' (sphere (0 : Space n) R)ᶜ = ∅ := by
    ext x
    exact ⟨fun h => h (mem_sphere_dilate hR x), False.elim⟩
  rw [he, measure_empty]

private theorem shell_invariant {n : ℕ} (R : ℝ) (T : Space n ≃ₗᵢ[ℝ] Space n) :
    (shell n R).map T = shell n R := by
  ext s hs
  have hT : MeasurableEmbedding (T : Space n → Space n) := T.toHomeomorph.measurableEmbedding
  have hD := measurable_dilate n R
  rw [shell_eq, VectorMeasure.map_apply _ hT.measurable hs,
    Measure.toSignedMeasure_apply_measurable (hT.measurable hs), Measure.toSignedMeasure_apply_measurable hs,
    measureReal_def, measureReal_def, shellMeasure, Measure.map_apply hD (hT.measurable hs),
    Measure.map_apply hD hs, Measure.toSphere_apply' _ (hD (hT.measurable hs)),
    Measure.toSphere_apply' _ (hD hs)]
  let A : Set (Space n) := Ioo (0 : ℝ) 1 • (Subtype.val '' (dilate R ⁻¹' s))
  have he : Ioo (0 : ℝ) 1 • (Subtype.val '' (dilate R ⁻¹' (T ⁻¹' s))) = T ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨a, ha, _, ⟨u, hu, rfl⟩, rfl⟩
      have hTu : T (u : Space n) ∈ sphere (0 : Space n) 1 := by
        simp
      refine ⟨a, ha, _, ⟨⟨T u, hTu⟩, ?_, rfl⟩, ?_⟩
      · change R • T (u : Space n) ∈ s
        simpa only [dilate, Set.mem_preimage, map_smul] using hu
      · simp
    · rintro ⟨a, ha, _, ⟨u, hu, rfl⟩, hx⟩
      have hTu : T.symm (u : Space n) ∈ sphere (0 : Space n) 1 := by
        simp
      refine ⟨a, ha, _, ⟨⟨T.symm u, hTu⟩, ?_, rfl⟩, T.injective ?_⟩
      · change T (R • T.symm (u : Space n)) ∈ s
        simpa [dilate] using hu
      · simpa only [map_smul, T.apply_symm_apply] using hx
  rw [he, ← hT.map_apply, T.measurePreserving.map_eq]

private theorem shell_potential_pos {n : ℕ} (hn : 0 < n) (R : ℝ) {r : ℝ} (hr : 0 < r)
    (x : Space n) : pComplex (shell n R) r x ≠ 0 := by
  have hmass : 0 < shellMeasure n R univ := by
    unfold shellMeasure
    rw [Measure.map_apply (measurable_dilate n R) MeasurableSet.univ, preimage_univ,
      Measure.toSphere_apply_univ, finrank_euclideanSpace, Fintype.card_fin]
    exact ENNReal.mul_pos (by exact_mod_cast hn.ne')
      (isOpen_ball.measure_ne_zero _ (nonempty_ball.2 zero_lt_one))
  have hi : Integrable (fun y : Space n => Real.exp (-r * ‖x - y‖)) (shellMeasure n R) :=
    bounded_integrable (by fun_prop) (C := 1) (fun y => by
      simpa only [kernel, Complex.norm_real] using norm_kernel_le hr.le (x - y))
  have hp : (0 : ℝ) < ∫ y, Real.exp (-r * ‖x - y‖) ∂shellMeasure n R := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hi).mpr
    simpa [Function.support, Real.exp_ne_zero] using hmass
  rw [pComplex, shell_eq, VectorMeasure.integral_toSignedMeasure]
  simp only [kernel, integral_complex_ofReal, Complex.ofReal_ne_zero]
  exact hp.ne'

private theorem restrict_supported {n : ℕ} (ν : SignedMeasure (Space n))
    {K : Set (Space n)} (hK : MeasurableSet K) : (ν.restrict K).variation Kᶜ = 0 := by
  rw [VectorMeasure.variation_restrict hK, Measure.restrict_apply hK.compl, compl_inter_self, measure_empty]

private theorem pComplex_eq_on_sphere {n : ℕ} (ν : SignedMeasure (Space n))
    (hν : ∀ T : Space n ≃ₗᵢ[ℝ] Space n, ν.map T = ν) (r : ℝ)
    {R : ℝ} {x y : Space n} (hx : x ∈ sphere 0 R) (hy : y ∈ sphere 0 R) :
    pComplex ν r x = pComplex ν r y := by
  have hn : ‖x‖ = ‖y‖ := by
    rw [mem_sphere, dist_zero_right] at hx hy
    exact hx.trans hy.symm
  let T := (ℝ ∙ (x - y))ᗮ.reflection
  have hxy : T x = y := Submodule.reflection_sub hn
  simpa only [hν T, hxy] using (pComplex_map ν r T x).symm

private theorem boundary_eq {n : ℕ} (hn : 0 < n) {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (ν : SignedMeasure (Space n)) (hν : ∀ T : Space n ≃ₗᵢ[ℝ] Space n, ν.map T = ν) :
    ∃ c : ℝ, ν.restrict (sphere 0 R) = c • shell n R := by
  let τ := ν.restrict (sphere 0 R)
  have ht (T : Space n ≃ₗᵢ[ℝ] Space n) : τ.map T = τ := by
    have hs : (T : Space n → Space n) ⁻¹' sphere 0 R = sphere 0 R := by
      ext x
      simp
    change (ν.restrict (sphere 0 R)).map T = _
    rw [← hs, ← VectorMeasure.restrict_map ν T.continuous.measurable isClosed_sphere.measurableSet, hν T]
  have : Nontrivial (Space n) := Module.finrank_pos_iff.mp (by simpa using hn : 0 < Module.finrank ℝ (Space n))
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : Space n)) (r := R)).mpr hR.le
  let c := potential τ r x / potential (shell n R) r x
  have hc : potential (shell n R) r x ≠ 0 := by
    have h := shell_potential_pos hn R hr x
    rwa [pComplex_eq _ hr.le, Complex.ofReal_ne_zero] at h
  refine ⟨c, unique_on _ _ hr (K := sphere 0 R) (restrict_supported _ isClosed_sphere.measurableSet) ?_ ?_⟩
  · rw [VectorMeasure.variation_smul, Measure.smul_apply, shell_supported hR, smul_zero]
  · intro y hy
    rw [pComplex_smul, pComplex_eq_on_sphere τ ht r hy hx,
      pComplex_eq_on_sphere (shell n R) (shell_invariant R) r hy hx,
      pComplex_eq _ hr.le, pComplex_eq _ hr.le, Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    exact (div_mul_cancel₀ _ hc).symm

private theorem restrict_ball_add_sphere {n : ℕ} (ν : SignedMeasure (Space n)) (R : ℝ)
    (hν : ν.variation (closedBall 0 R)ᶜ = 0) :
    ν.restrict (ball 0 R) + ν.restrict (sphere 0 R) = ν := by
  have hC := isClosed_closedBall (x := (0 : Space n)) (ε := R) |>.measurableSet
  have hB := isOpen_ball (x := (0 : Space n)) (ε := R) |>.measurableSet
  have hz : ν.restrict (closedBall 0 R)ᶜ = 0 := by
    rw [← VectorMeasure.variation_eq_zero, VectorMeasure.variation_restrict hC.compl,
      Measure.restrict_eq_zero.mpr hν]
  have hν' : ν.restrict (closedBall 0 R) = ν := by
    simpa only [hz, add_zero] using (ν.restrict_add_restrict_compl hC)
  have heq : (ball (0 : Space n) R)ᶜ ∩ closedBall 0 R = sphere 0 R := by
    ext x
    simp only [mem_inter_iff, mem_compl_iff, mem_ball, mem_closedBall, mem_sphere, not_lt]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  have H := (ν.restrict (closedBall (0 : Space n) R)).restrict_add_restrict_compl hB
  rwa [VectorMeasure.restrict_restrict ν hB hC, VectorMeasure.restrict_restrict ν hB.compl hC,
    inter_eq_left.mpr ball_subset_closedBall, heq, hν'] at H


private def qComplex {n : ℕ} (ν : SignedMeasure (Space n)) (r : ℝ) : Space n → ℂ :=
  pComplex ν r ⋆[ContinuousLinearMap.mul ℂ ℂ] kernel r

private theorem qComplex_integrable {n : ℕ} (ν : SignedMeasure (Space n)) {r : ℝ}
    (hr : 0 < r) : Integrable (qComplex ν r) :=
  (pComplex_integrable ν hr).integrable_convolution _ (kernel_integrable hr)

private theorem fourier_qComplex {n : ℕ} (ν : SignedMeasure (Space n)) {r : ℝ}
    (hr : 0 < r) (ξ : Space n) :
    (𝓕 (qComplex ν r)) ξ = (weight r ξ : ℂ) ^ 2 * fComplex ν ξ := by
  rw [qComplex, Real.fourier_mul_convolution_eq (pComplex_integrable ν hr) (kernel_integrable hr),
    fourier_pComplex ν hr, fourier_kernel hr]
  ring

private def step {n : ℕ} (r : ℝ) (φ : 𝓢(Space n, ℂ)) : 𝓢(Space n, ℂ) :=
  φ - (r⁻¹ ^ 2) • Δ φ

private def operator {n : ℕ} (r : ℝ) (m : ℕ) (φ : 𝓢(Space n, ℂ)) : 𝓢(Space n, ℂ) :=
  (step r)^[m] φ

private theorem fourier_step {n : ℕ} (r : ℝ) (φ : 𝓢(Space n, ℂ)) (ξ : Space n) :
    (𝓕 (step r φ)) ξ = (symbol r ξ : ℂ) * (𝓕 φ) ξ := by
  let g : Space n → ℝ := fun x => ‖x‖ ^ 2
  have H : g.HasTemperateGrowth := hasTemperateGrowth_norm_sq (Space n)
  have Hstep : (𝓕 (step r φ) : 𝓢(Space n, ℂ)) =
      (𝓕 φ) + - ((r⁻¹ ^ 2) • (𝓕 (Δ φ))) := by
    simp only [step, sub_eq_add_neg, FourierTransform.fourier_add,
      FourierTransform.fourier_neg, FourierTransform.fourier_smul]
  have HL : (𝓕 (Δ φ) : 𝓢(Space n, ℂ)) =
      (-(2 * Real.pi) ^ 2 : ℝ) • SchwartzMap.smulLeftCLM ℂ g (𝓕 φ) := by
    rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, FourierTransform.fourier_smul,
      SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
  change ((𝓕 (step r φ) : 𝓢(Space n, ℂ)) : Space n → ℂ) ξ = _
  rw [Hstep, HL]
  simp only [add_apply, neg_apply, smul_apply, SchwartzMap.smulLeftCLM_apply_apply H,
    Complex.real_smul, g, symbol]
  push_cast
  ring

private theorem fourier_operator {n : ℕ} (r : ℝ) (m : ℕ) (φ : 𝓢(Space n, ℂ)) (ξ : Space n) :
    (𝓕 (operator r m φ)) ξ = (symbol r ξ : ℂ) ^ m * (𝓕 φ) ξ := by
  induction m with
  | zero => simp [operator]
  | succ m ih =>
      rw [operator, iterate_succ_apply', ← operator, fourier_step, ih]
      ring

private theorem step_support {n : ℕ} (r : ℝ) (φ : 𝓢(Space n, ℂ)) :
    tsupport (step r φ) ⊆ tsupport φ := by
  have hL : tsupport (Δ φ : 𝓢(Space n, ℂ)) ⊆ tsupport φ := by
    rw [SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ (Space n))]
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra! h
    apply hx
    rw [sum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    have H := (SchwartzMap.tsupport_lineDerivOp_subset (stdOrthonormalBasis ℝ (Space n) i)
      (∂_{stdOrthonormalBasis ℝ (Space n) i} φ)).trans
      (SchwartzMap.tsupport_lineDerivOp_subset (stdOrthonormalBasis ℝ (Space n) i) φ)
    exact image_eq_zero_of_notMem_tsupport (fun hm => h (H hm))
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra! h
  apply hx
  simp [step, image_eq_zero_of_notMem_tsupport h,
    image_eq_zero_of_notMem_tsupport (fun hm => h (hL hm))]

private theorem operator_support {n : ℕ} (r : ℝ) (m : ℕ) (φ : 𝓢(Space n, ℂ)) :
    tsupport (operator r m φ) ⊆ tsupport φ := by
  induction m with
  | zero => exact Subset.rfl
  | succ m ih =>
      rw [operator, iterate_succ_apply', ← operator]
      exact (step_support _ _).trans ih

set_option maxHeartbeats 1000000 in
private theorem step_symmetric {n : ℕ} (r : ℝ) (v φ : 𝓢(Space n, ℂ)) :
    (∫ x, v x * step r φ x) = ∫ x, step r v x * φ x := by
  have h (f g : 𝓢(Space n, ℂ)) : Integrable (fun x => f x * g x) := by
    simpa only [SchwartzMap.bilinLeftCLM_apply, ContinuousLinearMap.mul_apply'] using
      (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) g.hasTemperateGrowth f).integrable
  let c : ℂ := (↑(r⁻¹ ^ 2 : ℝ) : ℂ)
  rw [show (fun x => v x * step r φ x) = fun x => v x * φ x - c * (v x * (Δ φ) x) by
        funext x
        simp only [step, sub_apply, smul_apply, Complex.real_smul, c]
        ring,
      show (fun x => step r v x * φ x) = fun x => v x * φ x - c * ((Δ v) x * φ x) by
        funext x
        simp only [step, sub_apply, smul_apply, Complex.real_smul, c]
        ring,
    integral_sub (h v φ) ((h v (Δ φ)).const_mul c),
    integral_sub (h v φ) ((h (Δ v) φ).const_mul c), integral_const_mul, integral_const_mul,
    SchwartzMap.integral_mul_laplacian_right_eq_left]

private theorem operator_symmetric {n : ℕ} (r : ℝ) (m : ℕ) (v φ : 𝓢(Space n, ℂ)) :
    (∫ x, v x * operator r m φ x) = ∫ x, operator r m v x * φ x := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih =>
      rw [show operator r (m + 1) φ = step r (operator r m φ) by
        simp [operator, iterate_succ_apply'], step_symmetric r v, ih (step r v)]
      rfl

private theorem weight_square_symbol {n : ℕ} (r : ℝ) (ξ : Space n) :
    weight r ξ ^ 2 * symbol r ξ ^ (n + 1) = mass n r ^ 2 := by
  rw [weight, div_pow, ← pow_mul, mul_comm (n + 1), pow_mul, Real.sq_sqrt (symbol_pos r ξ).le,
    div_mul_cancel₀ _ (pow_ne_zero _ (symbol_pos r ξ).ne')]

private theorem fourier_pair {n : ℕ} {f g : Space n → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ ξ, (𝓕 f) ξ * g ξ) = ∫ x, f x * (𝓕 g) x := by
  simpa only [ContinuousLinearMap.mul_apply', flip_innerₗ] using!
    VectorFourier.integral_bilin_fourierIntegral_eq_flip (ContinuousLinearMap.mul ℂ ℂ)
      (L := innerₗ (Space n)) Real.continuous_fourierChar continuous_inner hf hg

private theorem fComplex_neg {n : ℕ} (ν : SignedMeasure (Space n)) (ξ : Space n) :
    fComplex ν (-ξ) = star (fComplex ν ξ) := by
  simp [fComplex_eq, charFun_neg, smul_neg]

private theorem weak_inversion {n : ℕ} (ν : SignedMeasure (Space n)) {r : ℝ}
    (hr : 0 < r) (φ : 𝓢(Space n, ℂ)) :
    (∫ x, qComplex ν r x * operator r (n + 1) φ x) =
      (mass n r : ℂ) ^ 2 * ∫ᵛ x, φ x ∂<•ν := by
  let ψ := operator r (n + 1) φ
  have hFac (ξ : Space n) :
      (𝓕 (qComplex ν r)) ξ * (𝓕⁻ ψ) ξ =
        (mass n r : ℂ) ^ 2 * (fComplex ν ξ * (𝓕⁻ φ) ξ) := by
    have h₁ : ∀ (f : 𝓢(Space n, ℂ)), (𝓕⁻ f) ξ = (𝓕 f) (-ξ) := by
      intro f
      simpa only [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe] using Real.fourierInv_eq_fourier_neg f ξ
    have h₂ : symbol r (-ξ) = symbol r ξ := by simp [symbol]
    rw [fourier_qComplex ν hr, h₁, fourier_operator, h₂, h₁]
    have h₃ := congrArg Complex.ofReal (weight_square_symbol r ξ)
    push_cast at h₃
    rw [← h₃]
    ring
  calc
    _ = ∫ ξ, (𝓕 (qComplex ν r)) ξ * (𝓕⁻ ψ) ξ := by
      rw [fourier_pair (qComplex_integrable ν hr) (𝓕⁻ ψ).integrable]
      simp only [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
      rfl
    _ = (mass n r : ℂ) ^ 2 * ∫ ξ, fComplex ν ξ * (𝓕⁻ φ) ξ := by
      simp_rw [hFac, integral_const_mul]
    _ = _ := by
      congr 1
      rw [← integral_neg_eq_self]
      simp_rw [fComplex_neg, show ∀ ξ : Space n, (𝓕⁻ φ) (-ξ) = (𝓕 φ) ξ by
        intro ξ
        simpa only [neg_neg, SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe] using
          (Real.fourierInv_eq_fourier_neg φ (-ξ))]
      rw [← inv_pair_signed ν (𝓕 φ).integrable (𝓕 φ).continuous]
      simp only [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]


private theorem smooth_cutoff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] [NormedAddCommGroup F] [NormedSpace ℝ F] {c : E}
    (b : ContDiffBump c) {U : Set E} (hU : IsOpen U) (hu : closedBall c b.rOut ⊆ U)
    {f : E → F} (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => b x • f x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact b.contDiff.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
  · have hb : x ∉ tsupport (b : E → ℝ) := fun h => hx (hu (b.tsupport_eq ▸ h))
    rw [notMem_tsupport_iff_eventuallyEq] at hb
    exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq (hb.mono fun y hy => by
      change b y • f y = 0
      rw [show b y = 0 from hy, zero_smul])

private theorem zero_restrict_of_smooth_tests {n : ℕ} (ν : SignedMeasure (Space n))
    {U : Set (Space n)} (hU : IsOpen U)
    (htest : ∀ (f : Space n → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → HasCompactSupport f → tsupport f ⊆ U →
      (∫ᵛ x, f x ∂<•ν) = 0) : ν.restrict U = 0 := by
  let μ := ν.toJordanDecomposition.posPart
  let η := ν.toJordanDecomposition.negPart
  let θ : Measure (Space n) := μ + η
  have hm : μ ≪ θ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have he : η ≪ θ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  let a := fun x => (μ.rnDeriv θ x).toReal
  let b := fun x => (η.rnDeriv θ x).toReal
  have hai : Integrable a θ := Measure.integrable_toReal_rnDeriv
  have hbi : Integrable b θ := Measure.integrable_toReal_rnDeriv
  have hz : ∀ᵐ x ∂θ, x ∈ U → (a - b) x = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hai.sub hbi).locallyIntegrable.locallyIntegrableOn U)
    intro f hf hc hs
    have H := htest f hf hc hs
    rw [signed_jordan ν (hf.continuous.integrable_of_hasCompactSupport hc) (hf.continuous.integrable_of_hasCompactSupport hc)] at H
    have hi (g : Space n → ℝ) (hg : Integrable g θ) : Integrable (fun x => g x * f x) θ := by
      obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf.continuous
      refine (hg.norm.mul_const C).mono' (hg.aestronglyMeasurable.mul hf.continuous.aestronglyMeasurable) ?_
      exact Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
    change (∫ x, f x ∂μ) - (∫ x, f x ∂η) = 0 at H
    rw [← integral_toReal_rnDeriv_mul hm, ← integral_toReal_rnDeriv_mul he] at H
    convert H using 1
    rw [← integral_sub (hi a hai) (hi b hbi)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp [a, b, mul_sub, mul_comm]
  ext s hs
  rw [VectorMeasure.restrict_apply _ hU.measurableSet hs, SignedMeasure.apply_eq_posPart_real_sub_negPart_real _ (hs.inter hU.measurableSet)]
  change μ.real (s ∩ U) - η.real (s ∩ U) = 0
  rw [← Measure.setIntegral_toReal_rnDeriv hm, ← Measure.setIntegral_toReal_rnDeriv he,
    ← integral_sub hai.integrableOn hbi.integrableOn]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae hz, ae_restrict_mem (hs.inter hU.measurableSet)] with x h₁ h₂
  exact h₁ h₂.2

private theorem density_test {n : ℕ} {g f : Space n → ℝ}
    (hg : Integrable g) (hgc : Continuous g) (hf : Continuous f) (hfs : HasCompactSupport f) :
    (∫ᵛ x, f x ∂<•(volume.withDensityᵥ g)) = ∫ x, f x * g x := by
  let μ := (volume : Measure (Space n)).withDensity (fun x => ENNReal.ofReal (g x))
  let η := (volume : Measure (Space n)).withDensity (fun x => ENNReal.ofReal (-g x))
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hg.2
  have : IsFiniteMeasure η := isFiniteMeasure_withDensity_ofReal hg.neg.2
  have hν : (volume : Measure (Space n)).withDensityᵥ g = μ.toSignedMeasure - η.toSignedMeasure :=
    withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hg
  rw [hν, VectorMeasure.integral_sub_vectorMeasure]
  · simp only [VectorMeasure.integral_toSignedMeasure]
    have hfd : ∀ {w : Space n → ℝ}, Continuous w → Integrable w →
        (∫ x, f x ∂(volume.withDensity fun x => ENNReal.ofReal (w x))) =
          ∫ x, max (w x) 0 * f x := by
      intro w hw hwi
      rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp [ENNReal.toReal_ofReal', smul_eq_mul]
    change (∫ x, f x ∂(volume.withDensity fun x => ENNReal.ofReal (g x))) -
      (∫ x, f x ∂(volume.withDensity fun x => ENNReal.ofReal ((-g) x))) = _
    rw [hfd hgc hg, hfd hgc.neg hg.neg]
    have hi (w : Space n → ℝ) (hw : Integrable w) :
        Integrable (fun x => max (w x) 0 * f x) := by
      obtain ⟨C, hC⟩ := hfs.exists_bound_of_continuous hf
      refine (hw.norm.mul_const C).mono' ?_ (Eventually.of_forall fun x => ?_)
      · exact (hw.aestronglyMeasurable.sup aestronglyMeasurable_const).mul hf.aestronglyMeasurable
      · rw [norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
        exact mul_le_mul (max_le (le_abs_self _) (norm_nonneg _)) (hC x) (norm_nonneg _) (norm_nonneg _)
    rw [← integral_sub (hi g hg) (hi (-g) hg.neg)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      rcases le_total 0 (g x) with h | h
      · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h), mul_comm]
      · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h), mul_comm]
  · simpa [VectorMeasure.Integrable] using (hf.integrable_of_hasCompactSupport hfs : Integrable f μ)
  · simpa [VectorMeasure.Integrable] using (hf.integrable_of_hasCompactSupport hfs : Integrable f η)

private theorem smooth_exponential_tail {n : ℕ} {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ G : Space n → ℝ, G.HasTemperateGrowth ∧
      ∀ x, ε ≤ ‖x‖ → G x = Real.exp (-r * ‖x‖) := by
  let a := (Real.sqrt (1 + ε ^ 2))⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.2 (by positivity))
  have ha₁ : a < 1 := by
    apply inv_lt_one_of_one_lt₀
    exact (Real.lt_sqrt (by norm_num)).mpr (by nlinarith [sq_pos_of_pos hε])
  let b : ContDiffBump (0 : ℝ) := ⟨a, (a + 1) / 2, ha, by linarith⟩
  let f : ℝ → ℝ := fun t => expNegInvGlue (r⁻¹ * t / Real.sqrt (1 - t ^ 2))
  have hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (Ioo (-1 : ℝ) 1) := by
    intro t ht
    have ht' : 0 < 1 - t ^ 2 := by
      have hh := mul_pos (show 0 < 1 - t by linarith [ht.2]) (show 0 < 1 + t by linarith [ht.1])
      nlinarith only [hh]
    have hD : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u : ℝ => Real.sqrt (1 - u ^ 2)) t :=
      (Real.contDiffAt_sqrt ht'.ne').comp t (by fun_prop)
    dsimp [f]
    exact (expNegInvGlue.contDiff.contDiffAt.comp t
      ((by fun_prop : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u : ℝ => r⁻¹ * u) t).div
        hD (Real.sqrt_ne_zero'.2 ht'))).contDiffWithinAt
  have hb : closedBall (0 : ℝ) b.rOut ⊆ Ioo (-1 : ℝ) 1 := by
    intro t ht
    rw [mem_closedBall, Real.dist_0_eq_abs] at ht
    have ht' : |t| < 1 := ht.trans_lt (by dsimp [b]; linarith)
    exact abs_lt.mp ht'
  let j : Space n → ℝ := fun x => (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹
  have hj : j.HasTemperateGrowth := by
    have H : (fun x : Space n => (1 + ‖x‖ ^ 2 : ℝ) ^ (-1 / 2 : ℝ)).HasTemperateGrowth :=
      hasTemperateGrowth_one_add_norm_sq_rpow (Space n) (-1 / 2)
    rwa [show (fun x : Space n => (1 + ‖x‖ ^ 2 : ℝ) ^ (-1 / 2 : ℝ)) = j by
      funext x
      simp [j, Real.sqrt_eq_rpow, neg_div, Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖ ^ 2)]] at H
  have hs : HasCompactSupport (fun t => b t • f t) :=
    (isCompact_closedBall (0 : ℝ) b.rOut).of_isClosed_subset (isClosed_tsupport _)
      ((tsupport_smul_subset_left _ _).trans b.tsupport_eq.subset)
  refine ⟨(fun t => b t • f t) ∘ j, (hs.hasTemperateGrowth (smooth_cutoff b isOpen_Ioo hb hf)).comp hj, ?_⟩
  intro x hx
  let D := Real.sqrt (1 + ‖x‖ ^ 2)
  have hD : 0 < D := Real.sqrt_pos.2 (by positivity)
  have hDx : D ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hxn : 0 < ‖x‖ := hε.trans_le hx
  have hjx : j x ∈ closedBall (0 : ℝ) b.rIn := by
    rw [mem_closedBall, Real.dist_0_eq_abs, abs_of_nonneg (inv_nonneg.mpr hD.le)]
    exact (inv_le_inv₀ hD (Real.sqrt_pos.2 (by positivity))).mpr (Real.sqrt_le_sqrt (by gcongr))
  have ht : 1 - (j x) ^ 2 = (‖x‖ / D) ^ 2 := by
    change 1 - D⁻¹ ^ 2 = (‖x‖ / D) ^ 2
    field_simp [hD.ne']
    nlinarith only [hDx]
  have harg : r⁻¹ * j x / Real.sqrt (1 - (j x) ^ 2) = (r * ‖x‖)⁻¹ := by
    rw [ht, Real.sqrt_sq (by positivity : 0 ≤ ‖x‖ / D)]
    change r⁻¹ * D⁻¹ / (‖x‖ / D) = (r * ‖x‖)⁻¹
    field_simp [hr.ne', hD.ne', hxn.ne']
  change b (j x) • f (j x) = _
  rw [b.one_of_mem_closedBall hjx, one_smul]
  simp only [f, harg, expNegInvGlue, not_le.mpr (inv_pos.mpr (mul_pos hr hxn)), if_false, inv_inv, neg_mul]

private theorem weighted_fderiv {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {h : Space n → ℝ} (hc : Continuous h)
    (hm : ∀ k : ℕ, Integrable (fun y => ‖h y‖ * (1 + ‖y‖) ^ k))
    {G : Space n → F} (hG : G.HasTemperateGrowth) (x₀ : Space n) :
    HasFDerivAt (fun x => ∫ y, h y • G (x - y)) (∫ y, h y • fderiv ℝ G (x₀ - y)) x₀ := by
  obtain ⟨k, C, hC, hbound⟩ := hG.norm_iteratedFDeriv_le_uniform 1
  have h₀ (z : Space n) : ‖G z‖ ≤ C * (1 + ‖z‖) ^ k := by simpa using hbound 0 (by omega) z
  have h₁ (z : Space n) : ‖fderiv ℝ G z‖ ≤ C * (1 + ‖z‖) ^ k := by
    simpa [← norm_iteratedFDeriv_fderiv] using hbound 1 le_rfl z
  have hfm (x : Space n) : AEStronglyMeasurable (fun y => h y • G (x - y)) volume :=
    (hc.smul (hG.1.continuous.comp (by fun_prop))).aestronglyMeasurable
  have hfd : Continuous (fderiv ℝ G) := hG.1.continuous_fderiv (by simp)
  have hdm (x : Space n) : AEStronglyMeasurable (fun y => h y • fderiv ℝ G (x - y)) volume :=
    (hc.smul (hfd.comp (by fun_prop))).aestronglyMeasurable
  let B : Space n → ℝ := fun y => (C * (2 + ‖x₀‖) ^ k) * (‖h y‖ * (1 + ‖y‖) ^ k)
  have hBi : Integrable B := (hm k).const_mul _
  have aux (x y : Space n) (hx : x ∈ ball x₀ 1) :
      ‖h y‖ * (C * (1 + ‖x - y‖) ^ k) ≤ B y := by
    have hxx : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have hm' : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using hx
      calc
        ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    have hxy : 1 + ‖x - y‖ ≤ (2 + ‖x₀‖) * (1 + ‖y‖) := by
      nlinarith only [norm_sub_le x y, hxx, norm_nonneg y,
        mul_nonneg (norm_nonneg x₀) (norm_nonneg y)]
    calc
      _ ≤ ‖h y‖ * (C * ((2 + ‖x₀‖) * (1 + ‖y‖)) ^ k) := by gcongr
      _ = _ := by unfold B; rw [mul_pow]; ring
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun x y => h y • fderiv ℝ G (x - y)) (ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall hfm) ?_ (hdm x₀) ?_ hBi ?_
  · refine hBi.mono' (hfm x₀) (Eventually.of_forall (fun y => ?_))
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (h₀ _) (norm_nonneg _)).trans (aux _ _ (mem_ball_self zero_lt_one))
  · exact Eventually.of_forall fun y x hx => by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (h₁ _) (norm_nonneg _)).trans (aux x y hx)
  · refine Eventually.of_forall (fun y x hx => ?_)
    have hd := (hG.1.differentiable (by simp) (x - y)).hasFDerivAt
    change HasFDerivAt (h y • (fun z : Space n => G (z - y))) (h y • fderiv ℝ G (x - y)) x
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      (hd.comp x ((hasFDerivAt_id x).sub_const y)).const_smul (h y)

private theorem weighted_smooth {n : ℕ} {h : Space n → ℝ} (hc : Continuous h)
    (hm : ∀ k : ℕ, Integrable (fun y => ‖h y‖ * (1 + ‖y‖) ^ k)) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {G : Space n → F}, G.HasTemperateGrowth →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ∫ y, h y • G (x - y)) := by
  have aux : ∀ k : ℕ, ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {G : Space n → F}, G.HasTemperateGrowth →
      ContDiff ℝ k (fun x => ∫ y, h y • G (x - y)) := by
    intro k
    induction k with
    | zero =>
        intro F _ _ _ G hG
        exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
          (weighted_fderiv hc hm hG x).continuousAt)
    | succ k ih =>
        intro F _ _ _ G hG
        have hd := weighted_fderiv hc hm hG
        have hTG : (fderiv ℝ G).HasTemperateGrowth := by
          refine ⟨hG.1.fderiv_right (by simp), fun m => ?_⟩
          obtain ⟨i, C, hC⟩ := hG.2 (m + 1)
          exact ⟨i, C, fun x => (norm_iteratedFDeriv_fderiv.trans_le (hC x))⟩
        rw [Nat.cast_succ]
        apply contDiff_succ_iff_fderiv.mpr
        refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
        rw [show fderiv ℝ (fun x => ∫ y, h y • G (x - y)) =
            (fun x => ∫ y, h y • fderiv ℝ G (x - y)) from funext (fun x => (hd x).fderiv)]
        exact ih hTG
  intro F _ _ _ G hG
  exact contDiff_iff_forall_nat_le.mpr fun m _ => aux m hG

private theorem potential_moments {n : ℕ} (ν : SignedMeasure (Space n)) {R r : ℝ}
    (hr : 0 < r) (hs : ν.variation (closedBall 0 R)ᶜ = 0) (k : ℕ) :
    Integrable (fun y => ‖potential ν r y‖ * (1 + ‖y‖) ^ k) := by
  let c := r / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have H : Integrable (fun x : Space n => Real.exp (-c * ‖x‖)) := by
    simpa only [kernel, RCLike.re_eq_complex_re, Complex.ofReal_re] using
      (kernel_integrable (n := n) hc).re
  have hcv : Continuous (potential ν r) := by
    simpa only [Function.comp_def, pComplex_eq _ hr.le, Complex.ofReal_re] using
      Complex.continuous_re.comp (continuous_pComplex ν hr.le)
  let B : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hv : IsFiniteMeasure ν.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  let M := Real.exp (r * R) * ‖B‖ * ν.variation.real univ
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hpot (x : Space n) : ‖potential ν r x‖ ≤ M * Real.exp (-r * ‖x‖) := by
    have hbound : ∀ᵐ y ∂ν.variation, ‖kernel r (x - y)‖ ≤
        Real.exp (r * R) * Real.exp (-r * ‖x‖) := by
      filter_upwards [show ∀ᵐ y ∂ν.variation, y ∈ closedBall 0 R from hs] with y hy
      rw [kernel, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add,
        Real.exp_le_exp]
      have hy' : ‖y‖ ≤ R := by simpa using hy
      have ht : ‖x‖ ≤ ‖x - y‖ + R := by
        calc
          ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
          _ ≤ _ := (norm_add_le _ _).trans (by gcongr)
      linarith only [mul_le_mul_of_nonneg_left ht hr.le]
    have hn := VectorMeasure.norm_integral_le_of_norm_le_const (μ := ν) (B := B) hbound
    change ‖pComplex ν r x‖ ≤ _ at hn
    rw [pComplex_eq ν hr.le, Complex.norm_real] at hn
    convert hn using 1
    unfold M
    ring
  let A := (k.factorial : ℝ) / c ^ k
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine (H.const_mul (M * A * Real.exp c)).mono' (by fun_prop) ?_
  filter_upwards with x
  have hP : (1 + ‖x‖) ^ k ≤ A * Real.exp (c * (1 + ‖x‖)) := by
    calc
      _ = ((c * (1 + ‖x‖)) ^ k / k.factorial) * A := by
        have hne : (k.factorial : ℝ) ≠ 0 := by positivity
        unfold A
        rw [mul_pow]
        field_simp [hc.ne', hne]
      _ ≤ Real.exp (c * (1 + ‖x‖)) * A :=
        mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp (c * (1 + ‖x‖)) (by positivity) k) hA
      _ = _ := mul_comm _ _
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (M * Real.exp (-r * ‖x‖)) * (A * Real.exp (c * (1 + ‖x‖))) :=
      mul_le_mul (hpot x) hP (by positivity) (by positivity)
    _ = _ := by
      rw [show (M * Real.exp (-r * ‖x‖)) * (A * Real.exp (c * (1 + ‖x‖))) =
        (M * A) * (Real.exp (-r * ‖x‖) * Real.exp (c * (1 + ‖x‖))) by ring,
        ← Real.exp_add, show -r * ‖x‖ + c * (1 + ‖x‖) = c + -c * ‖x‖ by dsimp [c]; ring,
        Real.exp_add]
      ring


set_option maxHeartbeats 600000 in
private theorem qComplex_smooth_inside {n : ℕ} (ν : SignedMeasure (Space n)) {R r : ℝ}
    (hr : 0 < r) (hs : ν.variation (closedBall 0 R)ᶜ = 0)
    (he : ∀ x ∈ ball 0 R, pComplex ν r x = (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ)) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (qComplex ν r) (ball 0 R) := by
  let p : Space n → ℝ := potential ν r
  let f : Space n → ℝ := fun y => Real.exp (-(‖y‖ ^ 2) / 2)
  let K : Space n → ℝ := fun y => Real.exp (-r * ‖y‖)
  have hc : Continuous p := by
    have H := Complex.continuous_re.comp (continuous_pComplex ν hr.le)
    simpa only [Function.comp_def, pComplex_eq _ hr.le, Complex.ofReal_re] using H
  have hK : Continuous K := by dsimp [K]; fun_prop
  have hKi : Integrable K := by
    simpa only [kernel, RCLike.re_eq_complex_re, Complex.ofReal_re] using
      (kernel_integrable (n := n) hr).re
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := by
    unfold f
    have hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Space n => ‖y‖ ^ 2) :=
      contDiff_norm_sq (𝕜 := ℝ)
    exact Real.contDiff_exp.comp (hd.neg.div_const 2)
  have hp (y : Space n) (hy : y ∈ ball 0 R) : p y = f y :=
    Complex.ofReal_injective ((pComplex_eq ν hr.le y).symm.trans (he y hy))
  intro x hx
  have hxR : ‖x‖ < R := by simpa using hx
  let ε := (R - ‖x‖) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  let b : ContDiffBump x := ⟨2 * ε, 3 * ε, by linarith, by linarith⟩
  let g : Space n → ℝ := fun y => b y * f y
  have hgc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := b.contDiff.mul hf
  have hgs : HasCompactSupport g := by
    change HasCompactSupport (fun y => b y • f y)
    exact (isCompact_closedBall x b.rOut).of_isClosed_subset
      (isClosed_tsupport _) ((tsupport_smul_subset_left _ _).trans b.tsupport_eq.subset)
  let h := p - g
  have hh : Continuous h := hc.sub hgc.continuous
  have hm (k : ℕ) : Integrable (fun y => ‖h y‖ * (1 + ‖y‖) ^ k) := by
    have H : Integrable (fun y => ‖g y‖ * (1 + ‖y‖) ^ k) :=
      (hgc.continuous.norm.mul (by fun_prop)).integrable_of_hasCompactSupport hgs.norm.mul_right
    refine ((potential_moments ν hr hs k).add H).mono' (by fun_prop) ?_
    exact Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (by positivity)]
      change ‖p y - g y‖ * (1 + ‖y‖) ^ k ≤
        ‖p y‖ * (1 + ‖y‖) ^ k + ‖g y‖ * (1 + ‖y‖) ^ k
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
  have hzero (y : Space n) (hy : y ∈ closedBall x b.rIn) : h y = 0 := by
    have hyR : y ∈ ball (0 : Space n) R := by
      rw [mem_ball, dist_zero_right]
      have hxy : ‖y - x‖ ≤ 2 * ε := by simpa [mem_closedBall, b, dist_eq_norm] using hy
      calc
        ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ < R := by dsimp [ε] at hxy; linarith
    change p y - b y * f y = 0
    rw [b.one_of_mem_closedBall hy, one_mul, hp y hyR, sub_self]
  obtain ⟨G, hG, hGe⟩ := smooth_exponential_tail (n := n) hr hε
  let Q : Space n → ℝ := (g ⋆[ContinuousLinearMap.mul ℝ ℝ] K) +
    (fun z => ∫ y, h y • G (z - y))
  have hQ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Q :=
    (hgs.contDiff_convolution_left _ hgc hKi.locallyIntegrable).add (weighted_smooth hh hm hG)
  have hEq : EqOn (qComplex ν r) (fun z => (Q z : ℂ)) (ball x ε) := by
    intro z hz
    have hI (w : Space n → ℝ) (hw : Integrable w) :
        Integrable (fun y => w y * K (z - y)) := by
      refine hw.mono (hw.aestronglyMeasurable.mul (hK.comp (by fun_prop)).aestronglyMeasurable) ?_
      exact Eventually.of_forall fun y => by
        rw [norm_mul]
        have hb : ‖K (z - y)‖ ≤ 1 := by
          simpa only [K, kernel, Complex.norm_real] using norm_kernel_le hr.le (z - y)
        exact (mul_le_mul_of_nonneg_left hb (norm_nonneg (w y))).trans_eq (mul_one _)
    have hgi : Integrable g := hgc.continuous.integrable_of_hasCompactSupport hgs
    have hhi : Integrable h := (integrable_norm_iff hh.aestronglyMeasurable).mp (by
      simpa only [pow_zero, mul_one] using hm 0)
    have hpoint (y : Space n) : h y * K (z - y) = h y • G (z - y) := by
      by_cases hy : ε ≤ ‖z - y‖
      · rw [hGe _ hy, smul_eq_mul]
      · have hy' : y ∈ closedBall x b.rIn := by
          apply mem_closedBall.mpr
          have hd : dist y z < ε := by rw [dist_comm, dist_eq_norm]; exact lt_of_not_ge hy
          exact (dist_triangle y z x).trans (by have := mem_ball.mp hz; dsimp [b]; linarith)
        rw [hzero y hy', zero_mul, zero_smul]
    have hsplit : (∫ y, p y * K (z - y)) = Q z := by
      change _ = (∫ y, g y * K (z - y)) + ∫ y, h y • G (z - y)
      simp_rw [← hpoint]
      rw [← integral_add (hI g hgi) (hI h hhi)]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        change p y * K (z - y) = g y * K (z - y) + (p y - g y) * K (z - y)
        ring
    change (∫ y, pComplex ν r y * kernel r (z - y)) = ↑(Q z)
    simp_rw [pComplex_eq ν hr.le, kernel, ← Complex.ofReal_mul, integral_complex_ofReal]
    exact congrArg Complex.ofReal hsplit
  apply (Complex.ofRealCLM.contDiff.comp hQ).contDiffWithinAt.congr_of_eventuallyEq_of_mem _ hx
  have H : ∀ᶠ z in nhdsWithin x (ball 0 R), z ∈ ball x ε := nhdsWithin_le_nhds (ball_mem_nhds x hε)
  exact H.mono (fun z hz => hEq hz)


private theorem interior_ac {n : ℕ} (ν : SignedMeasure (Space n)) {R r : ℝ}
    (_hR : 0 < R) (hr : 0 < r) (hs : ν.variation (closedBall 0 R)ᶜ = 0)
    (he : ∀ x ∈ ball 0 R, pComplex ν r x = (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ)) :
    (ν.restrict (ball 0 R)).variation ≪ (volume : Measure (Space n)) := by
  have hq := qComplex_smooth_inside ν hr hs he
  have hinner (a : ℝ) (ha : 0 < a) (haR : a < R) :
      (ν.restrict (ball 0 a)).variation ≪ (volume : Measure (Space n)) := by
    let b : ContDiffBump (0 : Space n) := ⟨a, (a + R) / 2, ha, by linarith⟩
    have hfin : closedBall (0 : Space n) b.rOut ⊆ ball 0 R := by
      intro x hx
      exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by dsimp [b]; linarith))
    have hvc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => b x • qComplex ν r x) :=
      smooth_cutoff b isOpen_ball hfin hq
    have hvs : HasCompactSupport (fun x => b x • qComplex ν r x) :=
      (isCompact_closedBall (0 : Space n) b.rOut).of_isClosed_subset
        (isClosed_tsupport _) ((tsupport_smul_subset_left _ _).trans b.tsupport_eq.subset)
    let v := hvs.toSchwartzMap hvc
    let d := operator r (n + 1) v
    let g : Space n → ℝ := fun x => (d x).re / mass n r ^ 2
    have hg : Integrable g := d.integrable.re.div_const _
    have hgc : Continuous g := (Complex.continuous_re.comp d.continuous).div_const _
    let τ : SignedMeasure (Space n) := volume.withDensityᵥ g
    have heq : ν.restrict (ball 0 a) = τ.restrict (ball 0 a) := by
      apply sub_eq_zero.mp
      rw [← VectorMeasure.restrict_sub]
      apply zero_restrict_of_smooth_tests _ isOpen_ball
      intro f hf hfs hfu
      have hfi (μ : SignedMeasure (Space n)) : μ.Integrable f := by
        rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
        exact hf.continuous.integrable_of_hasCompactSupport hfs
      rw [VectorMeasure.integral_sub_vectorMeasure (hfi ν) (hfi τ), sub_eq_zero, density_test hg hgc hf.continuous hfs]
      have hsc : HasCompactSupport (fun x => (f x : ℂ)) :=
        hfs.comp_left (Complex.ofReal_zero)
      have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
      let φ := hsc.toSchwartzMap hcd
      have hφ : tsupport φ ⊆ ball 0 a := (tsupport_comp_subset Complex.ofReal_zero f).trans hfu
      have hw := weak_inversion ν hr φ
      have hv : (∫ x, qComplex ν r x * operator r (n + 1) φ x) =
          ∫ x, v x * operator r (n + 1) φ x := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          by_cases hx : x ∈ ball (0 : Space n) a
          · have hb := b.one_of_mem_closedBall (ball_subset_closedBall hx)
            change _ = (b x • qComplex ν r x) * _
            rw [hb, one_smul]
          · change qComplex ν r x * operator r (n + 1) φ x = v x * operator r (n + 1) φ x
            rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ (operator_support r _ φ h))),
              mul_zero, mul_zero]
      rw [hv, operator_symmetric] at hw
      have hp := congrArg Complex.re hw
      have hmass := (mass_pos n hr).ne'
      -- Taking real parts identifies the density on the smaller ball.
      have hiφ : Integrable (fun x => d x * φ x) := by
        simpa only [SchwartzMap.bilinLeftCLM_apply, ContinuousLinearMap.mul_apply'] using
          (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) φ.hasTemperateGrowth d).integrable
      have hJ : (∫ᵛ x, φ x ∂<•ν) = (∫ᵛ x, f x ∂<•ν : ℝ) := by
        rw [signed_jordan ν, signed_jordan ν]
        · change (∫ x, (f x : ℂ) ∂ν.toJordanDecomposition.posPart) -
              (∫ x, (f x : ℂ) ∂ν.toJordanDecomposition.negPart) = _
          simp only [integral_complex_ofReal, Complex.ofReal_sub]
        all_goals
          first | exact hf.continuous.integrable_of_hasCompactSupport hfs | exact (hf.continuous.integrable_of_hasCompactSupport hfs).ofReal
      rw [hJ, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at hp
      change RCLike.re (∫ x, d x * φ x) = _ at hp
      rw [← integral_re hiφ] at hp
      have hRe : (fun x => RCLike.re (d x * φ x)) = fun x => f x * (d x).re := by
        funext x
        change (d x * (f x : ℂ)).re = _
        simp [Complex.mul_re, mul_comm]
      rw [hRe] at hp
      change (∫ᵛ x, f x ∂<•ν) = ∫ x, f x * ((d x).re / mass n r ^ 2)
      simp only [← mul_div_assoc, integral_div]
      rw [hp, mul_comm (mass n r ^ 2), mul_div_cancel_right₀ _ (pow_ne_zero _ hmass)]
    rw [heq, VectorMeasure.variation_restrict isOpen_ball.measurableSet]
    change (volume.withDensityᵥ g).variation.restrict (ball 0 a) ≪ _
    rw [Measure.variation_withDensityᵥ hg]
    exact Measure.absolutelyContinuous_restrict.trans (withDensity_absolutelyContinuous _ _)
  have hcover : ball (0 : Space n) R = ⋃ a : {a : ℚ // 0 < (a : ℝ) ∧ (a : ℝ) < R}, ball 0 (a : ℚ) := by
    ext x
    constructor
    · intro hx
      have hx' : ‖x‖ < R := by simpa using hx
      obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hx'
      exact mem_iUnion.mpr ⟨⟨q, (norm_nonneg x).trans_lt hq₁, hq₂⟩, by simpa using hq₁⟩
    · intro hx
      obtain ⟨q, hq⟩ := mem_iUnion.mp hx
      exact ball_subset_ball q.property.2.le hq
  intro s hs'
  rw [VectorMeasure.variation_restrict isOpen_ball.measurableSet, Measure.restrict_apply' isOpen_ball.measurableSet,
    hcover, inter_iUnion, measure_iUnion_null_iff]
  intro a
  simpa only [VectorMeasure.variation_restrict isOpen_ball.measurableSet,
    Measure.restrict_apply' isOpen_ball.measurableSet] using hinner _ a.property.1 a.property.2 hs'

end OMA.Mo477360

open OMA.Mo477360 in
theorem OMA.solution : type_of% @OMA.S_mo_477360.main := by
  intro n hn R r hR hr ν hν he
  rw [SignedMeasure.totalVariation_eq_variation] at hν
  have he' (x : OMA.S_mo_477360.Space n) (hx : x ∈ closedBall 0 R) :
      pComplex ν r x = (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ) := by
    rw [pComplex_eq ν hr.le, he x hx]
  have hrot := rotInvariant ν hr hν he'
  obtain ⟨c, hc⟩ := boundary_eq hn hR hr ν hrot
  refine ⟨hrot, ν.restrict (ball 0 R), c, ?_, ?_⟩
  · rw [SignedMeasure.totalVariation_eq_variation]
    exact interior_ac ν hR hr hν (fun x hx => he' x (ball_subset_closedBall hx))
  · rw [← hc]
    exact (restrict_ball_add_sphere ν R hν).symm
