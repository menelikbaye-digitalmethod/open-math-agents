import OMAStatements.S_mo_279065

namespace HypergeometricAux

open OMA.S_mo_279065
open Set Real MeasureTheory Polynomial
open scoped Topology Interval

noncomputable def poch (a : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval a

lemma poch_succ (a : ℝ) (n : ℕ) : poch a (n + 1) = poch a n * (a + n) :=
  ascPochhammer_succ_eval n a

lemma poch_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < poch a n := by
  induction n with
  | zero => simp [poch]
  | succ n ih => rw [poch_succ]; positivity

lemma poch_shift (a : ℝ) (n : ℕ) : poch a n * (a + n) = a * poch (a + 1) n := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    simp only [poch_succ, Nat.cast_succ]
    linear_combination (a + (n : ℝ) + 1) * ih

lemma gamma_shift {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Gamma (a + n) = poch a n * Gamma a := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Gamma_add_one (by positivity : a + (n : ℝ) ≠ 0), ih, poch_succ]
    ring

noncomputable def binCoeff (a : ℝ) (n : ℕ) : ℝ := poch (-a) n / n.factorial
noncomputable def hgCoeff (a : ℝ) (n : ℕ) : ℝ := binCoeff a n * (a / (a + n))
noncomputable def hg (a z : ℝ) : ℝ := ₂F₁ (-a) a (a + 1) z

lemma hg_coeff_sum {a : ℝ} (ha : 0 < a) (z : ℝ) :
    hg a z = ∑' n, hgCoeff a n * z ^ n := by
  rw [hg, ordinaryHypergeometric_eq_tsum]
  apply tsum_congr
  intro n
  have hp : poch (a + 1) n ≠ 0 := (poch_pos (by positivity) n).ne'
  have hap : a + (n : ℝ) ≠ 0 := by positivity
  change (n.factorial : ℝ)⁻¹ * poch (-a) n * poch a n * (poch (a + 1) n)⁻¹ * z ^ n = _
  have hratio : poch a n / poch (a + 1) n = a / (a + n) :=
    (div_eq_div_iff hp hap).mpr (poch_shift a n)
  unfold hgCoeff binCoeff
  rw [← hratio]
  ring

lemma binomial_series_term (a z : ℝ) (n : ℕ) :
    binomialSeries ℝ a n (fun _ => -z) = binCoeff a n * z ^ n := by
  have hs := binomialSeries_eq_ordinaryHypergeometricSeries (𝔸 := ℝ) (a := a) (b := (1 : ℝ))
    (fun n => ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) n]) :
      ∀ n : ℕ, (n : ℝ) ≠ -1)
  rw [hs]
  rw [FormalMultilinearSeries.compContinuousLinearMap_apply]
  have hfun : ((⇑(-ContinuousLinearMap.id ℝ ℝ)) ∘ (fun _ : Fin n => -z)) = (fun _ => z) := by
    funext i
    simp
  rw [hfun, ordinaryHypergeometricSeries_apply_eq]
  have hp : (ascPochhammer ℝ n).eval 1 ≠ 0 := (poch_pos (by norm_num) n).ne'
  rw [mul_inv_cancel_right₀ hp]
  unfold binCoeff poch
  simp [smul_eq_mul, div_eq_mul_inv, mul_comm]

lemma neg_mem_eball {z : ℝ} (h₀ : 0 ≤ z) (h₁ : z < 1) :
    -z ∈ Metric.eball (0 : ℝ) 1 := by
  simpa [Metric.mem_eball, edist_dist, abs_of_nonneg h₀, ENNReal.ofReal_lt_one] using h₁

lemma binomial_sum {a z : ℝ} (h₀ : 0 ≤ z) (h₁ : z < 1) :
    (1 - z) ^ a = ∑' n, binCoeff a n * z ^ n := by
  have hs := (one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum (neg_mem_eball h₀ h₁)
  simpa only [binomial_series_term, zero_sub, ← sub_eq_add_neg] using hs.tsum_eq.symm

lemma binomial_abs_summable (a : ℝ) {z : ℝ} (h₀ : 0 ≤ z) (h₁ : z < 1) :
    Summable fun n => |binCoeff a n| * z ^ n := by
  have hz := neg_mem_eball h₀ h₁
  have h := (binomialSeries ℝ a).summable_norm_apply
    (lt_of_lt_of_le (Metric.mem_eball.mp hz) (binomialSeries_radius_ge_one (a := a)))
  simpa only [binomial_series_term, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h₀] using h

lemma hg_abs_summable {a z : ℝ} (ha : 0 < a) (h₀ : 0 ≤ z) (h₁ : z < 1) :
    Summable fun n => |hgCoeff a n| * z ^ n := by
  apply (binomial_abs_summable a h₀ h₁).of_nonneg_of_le
  · intro n
    positivity
  · intro n
    unfold hgCoeff
    have hpos : 0 < a + (n : ℝ) := by positivity
    have hle : a / (a + n) ≤ 1 := (div_le_one hpos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [abs_mul, abs_of_pos (div_pos ha hpos)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) hle) (by positivity)

lemma integral_tsum_weighted {u b : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b)
    (w : ℝ → ℝ) (hw : Measurable w) (hwi : IntervalIntegrable w volume 0 u)
    (c : ℕ → ℝ) (hc : Summable fun n => |c n| * (b * u) ^ n) :
    (∫ t in (0 : ℝ)..u, w t * ∑' n, c n * (b * t) ^ n) =
      ∑' n, (c n * b ^ n) * ∫ t in (0 : ℝ)..u, w t * t ^ n := by
  have hN (t : ℝ) (ht : t ∈ Ι (0 : ℝ) u) (n : ℕ) :
      |c n * (b * t) ^ n| ≤ |c n| * (b * u) ^ n := by
    rw [uIoc_of_le hu] at ht
    rw [abs_mul, abs_pow, abs_of_nonneg (mul_nonneg hb ht.1.le)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hb ht.1.le)
      (mul_le_mul_of_nonneg_left ht.2 hb) _) (abs_nonneg _)
  have hS : HasSum (fun n => ∫ t in (0 : ℝ)..u, w t * (c n * (b * t) ^ n))
      (∫ t in (0 : ℝ)..u, w t * ∑' n, c n * (b * t) ^ n) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n t => (|c n| * (b * u) ^ n) * |w t|) ?_ ?_ ?_ ?_ ?_
    · intro n
      exact (hw.mul (by fun_prop)).aestronglyMeasurable
    · intro n
      exact ae_of_all _ (fun t ht => by
        rw [Real.norm_eq_abs, abs_mul]
        calc
          _ ≤ |w t| * (|c n| * (b * u) ^ n) := mul_le_mul_of_nonneg_left (hN t ht n) (abs_nonneg _)
          _ = _ := mul_comm ..)
    · exact ae_of_all _ (fun t _ => hc.mul_right _)
    · simp_rw [tsum_mul_right]
      exact hwi.abs.const_mul _
    · exact ae_of_all _ (fun t ht => by
        have hsum : Summable (fun n => |c n * (b * t) ^ n|) :=
          hc.of_nonneg_of_le (fun _ => abs_nonneg _) fun n => hN t ht n
        exact hsum.of_abs.hasSum.mul_left (w t))
  rw [← hS.tsum_eq]
  apply tsum_congr
  intro n
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  rw [mul_pow]
  ring

lemma beta_real {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (∫ t in (0 : ℝ)..1, t ^ (p - 1) * (1 - t) ^ (q - 1)) = Gamma p * Gamma q / Gamma (p + q) := by
  apply Complex.ofReal_inj.mp
  have hg := Complex.betaIntegral_eq_Gamma_mul_div (p : ℂ) (q : ℂ)
    (by simpa using hp) (by simpa using hq)
  rw [Complex.betaIntegral] at hg
  simp only [Complex.Gamma_ofReal, ← Complex.ofReal_add, ← Complex.ofReal_mul,
    ← Complex.ofReal_div] at hg
  rw [← hg, ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  dsimp
  rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.1, Complex.ofReal_cpow (sub_nonneg.mpr ht.2)]
  push_cast
  rfl

noncomputable def weightFn (a b t : ℝ) := t ^ (a - 1) * (1 - b * t) ^ a

noncomputable def primitive (a b u : ℝ) := ∫ t in (0 : ℝ)..u, weightFn a b t

lemma weight_integrable {a : ℝ} (ha : 0 < a) (b u : ℝ) :
    IntervalIntegrable (weightFn a b) volume 0 u := by
  unfold weightFn
  apply (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1)).mul_continuousOn
  exact ((continuous_const.sub (continuous_const.mul continuous_id)).rpow_const
    (fun _ => Or.inr ha.le)).continuousOn

lemma primitive_eq {a b u : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hu : 0 < u) (hbu : b * u < 1) :
    primitive a b u = u ^ a / a * hg a (b * u) := by
  have heq : primitive a b u =
      ∫ t in (0 : ℝ)..u, t ^ (a - 1) * ∑' n, binCoeff a n * (b * t) ^ n := by
    unfold primitive weightFn
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hu.le] at ht
    dsimp
    rw [binomial_sum (mul_nonneg hb ht.1) ((mul_le_mul_of_nonneg_left ht.2 hb).trans_lt hbu)]
  rw [heq, integral_tsum_weighted hu.le hb _ (by fun_prop)
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1)) _
    (binomial_abs_summable a (by positivity) hbu), hg_coeff_sum ha, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hi : (∫ t in (0 : ℝ)..u, t ^ (a - 1) * t ^ n) = u ^ (a + n) / (a + n) := by
    calc
      _ = ∫ t in (0 : ℝ)..u, t ^ (a + n - 1) := by
        simp only [intervalIntegral.integral_of_le hu.le, integral_Ioc_eq_integral_Ioo]
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        dsimp
        rw [← rpow_natCast t n, ← rpow_add ht.1]
        congr 1
        ring
      _ = _ := by
        rw [integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) n] : -1 < a + (n : ℝ) - 1)), sub_add_cancel]
        rw [zero_rpow (by positivity : a + (n : ℝ) ≠ 0), sub_zero]
  rw [hi, rpow_add hu, rpow_natCast, mul_pow]
  unfold hgCoeff
  field_simp

lemma weight_continuousAt {a b t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ContinuousAt (weightFn a b) t := by
  unfold weightFn
  apply ContinuousAt.mul
  · exact continuousAt_id.rpow_const (Or.inl ht.ne')
  · exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.rpow_const
      (Or.inr ha.le)

lemma primitive_parts {a b : ℝ} (ha : 0 < a) :
    (∫ t in (0 : ℝ)..1, primitive a 1 t * weightFn a b t) =
      primitive a 1 1 * primitive a b 1 - ∫ t in (0 : ℝ)..1, weightFn a 1 t * primitive a b t := by
  have hu (c : ℝ) : ContinuousOn (primitive a c) [[(0 : ℝ), 1]] :=
    intervalIntegral.continuousOn_primitive_interval' (weight_integrable ha c 1) left_mem_uIcc
  have hd (c t : ℝ) (ht : t ∈ Ioo (min (0 : ℝ) 1) (max 0 1)) :
      HasDerivAt (primitive a c) (weightFn a c t) t := by
    have hp : 0 < t := by simpa using ht.1
    have hh := weight_continuousAt (b := c) ha hp
    exact intervalIntegral.integral_hasDerivAt_right (weight_integrable ha c t)
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
        (fun _ hx => weight_continuousAt (b := c) ha hx) t hp) hh
  simpa [primitive] using intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (hu 1) (hu b) (hd 1) (hd b) (weight_integrable ha 1 1) (weight_integrable ha b 1)

lemma lower_weight (a t : ℝ) : weightFn a 1 t = t ^ (a - 1) * (1 - t) ^ a := by
  simp [weightFn]

lemma beta_hg {a b : ℝ} (ha : 0 < a) (hb₀ : 0 ≤ b) (hb₁ : b < 1) :
    (∫ t in (0 : ℝ)..1, (t ^ (2 * a - 1) * (1 - t) ^ a) * hg a (b * t)) =
      Gamma (a + 1) ^ 2 * Gamma (2 * a) *
        regThree (-a) a (2 * a) (a + 1) (3 * a + 1) b := by
  rw [regThree, ← tsum_mul_left]
  simp_rw [hg_coeff_sum ha]
  have hwi : IntervalIntegrable (fun t : ℝ => t ^ (2 * a - 1) * (1 - t) ^ a) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2 * a - 1)).mul_continuousOn
      ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr ha.le)).continuousOn
  rw [integral_tsum_weighted zero_le_one hb₀ _ (by fun_prop) hwi _
    (by simpa using hg_abs_summable ha hb₀ hb₁)]
  apply tsum_congr
  intro n
  have h1 : (∫ t in (0 : ℝ)..1, (t ^ (2 * a - 1) * (1 - t) ^ a) * t ^ n) =
      Gamma (2 * a + n) * Gamma (a + 1) / Gamma ((2 * a + n) + (a + 1)) := by
    rw [← beta_real (by positivity : 0 < 2 * a + n) (by positivity : 0 < a + 1), add_sub_cancel_right]
    simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    dsimp
    rw [mul_right_comm, ← rpow_natCast t n, ← rpow_add ht.1]
    congr 2
    ring
  rw [h1, gamma_shift (by positivity : 0 < 2 * a), show 2 * a + n + (a + 1) = 3 * a + 1 + n by ring]
  unfold hgCoeff binCoeff
  have hratio : a / (a + n) = poch a n / poch (a + 1) n :=
    ((div_eq_div_iff (poch_pos (by positivity) n).ne' (by positivity : a + n ≠ 0)).mpr
      (poch_shift a n)).symm
  rw [hratio, ← poch, ← poch, ← poch, gamma_shift (by positivity : 0 < a + 1)]
  field_simp [(poch_pos (by positivity : 0 < a + 1) n).ne',
    (Gamma_pos_of_pos (by positivity : 0 < a + 1)).ne',
    (Gamma_pos_of_pos (by positivity : 0 < 3 * a + 1 + n)).ne']

lemma substitution {a b : ℝ} :
    (∫ r in (0 : ℝ)..1, r ^ (4 * a - 1) * hg a (r ^ (2 : ℕ)) *
      (1 - b * r ^ (2 : ℕ)) ^ a) =
    1 / 2 * ∫ t in (0 : ℝ)..1, t ^ (2 * a - 1) * hg a t * (1 - b * t) ^ a := by
  let f (r : ℝ) := r ^ (2 : ℕ)
  let g (t : ℝ) := t ^ (2 * a - 1) * hg a t * (1 - b * t) ^ a
  have himg : f '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨sq_pos_of_pos hr.1, by dsimp [f]; nlinarith [mul_pos (sub_pos.mpr hr.2) hr.1]⟩
    · intro ht
      refine ⟨sqrt t, ⟨sqrt_pos.mpr ht.1, ?_⟩, sq_sqrt ht.1.le⟩
      exact (sqrt_lt_sqrt (by linarith [ht.1]) ht.2).trans_le (by simp)
  have hinj : InjOn f (Ioo 0 1) := by
    intro r hr s hs he
    exact (pow_left_inj₀ hr.1.le hs.1.le (by norm_num)).mp he
  have hder (r : ℝ) : HasDerivAt f (2 * r) r := by
    simpa [f] using (hasDerivAt_pow 2 r)
  have his := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
    (fun r _ => (hder r).hasDerivWithinAt) hinj g
  rw [himg] at his
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  change (∫ r in Ioo (0 : ℝ) 1, _) = 1 / 2 * ∫ t in Ioo (0 : ℝ) 1, g t
  rw [his, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have he : (r ^ (2 : ℕ)) ^ (2 * a - 1) = r ^ (4 * a - 2) := by
    rw [← rpow_natCast, ← rpow_mul hr.1.le]
    congr 1
    ring
  have hpow : r ^ (4 * a - 1) = r * r ^ (4 * a - 2) := by
    rw [show 4 * a - 1 = 1 + (4 * a - 2) by ring, rpow_add hr.1, rpow_one]
  simp only [smul_eq_mul, abs_of_pos (mul_pos (by norm_num) hr.1 : 0 < 2 * r), g, f]
  rw [he, hpow]
  ring

lemma evaluated {a b : ℝ} (ha : 0 < a) (hb₀ : 0 ≤ b) (hb₁ : b < 1) :
    (∫ r in (0 : ℝ)..1, r ^ (4 * a - 1) * hg a (r ^ (2 : ℕ)) *
      (1 - b * r ^ (2 : ℕ)) ^ a) =
      Gamma (a + 1) ^ 2 * Gamma (2 * a) / Gamma (2 * a + 1) ^ 2 * hg a b -
        Gamma (a + 1) ^ 2 * Gamma (2 * a) / 2 *
          regThree (-a) a (2 * a) (a + 1) (3 * a + 1) b := by
  have hleft :
      (∫ t in (0 : ℝ)..1, t ^ (2 * a - 1) * hg a t * (1 - b * t) ^ a) =
        a * ∫ t in (0 : ℝ)..1, primitive a 1 t * weightFn a b t := by
    rw [← intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    dsimp
    rw [primitive_eq (b := 1) ha (by norm_num) ht.1 (by simpa using ht.2), one_mul, weightFn,
      show 2 * a - 1 = a + (a - 1) by ring, rpow_add ht.1]
    field_simp
  have hright :
      (∫ t in (0 : ℝ)..1, weightFn a 1 t * primitive a b t) =
        (∫ t in (0 : ℝ)..1, (t ^ (2 * a - 1) * (1 - t) ^ a) * hg a (b * t)) / a := by
    rw [← intervalIntegral.integral_div]
    simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    dsimp
    rw [primitive_eq ha hb₀ ht.1
      ((mul_le_mul_of_nonneg_left ht.2.le hb₀).trans_lt (by simpa using hb₁)), lower_weight,
      show 2 * a - 1 = a + (a - 1) by ring, rpow_add ht.1]
    ring
  have hB : primitive a 1 1 = Gamma a * Gamma (a + 1) / Gamma (2 * a + 1) := by
    unfold primitive
    simp only [lower_weight]
    simpa only [add_sub_cancel_right, show a + (a + 1) = 2 * a + 1 by ring] using
      beta_real ha (by positivity : 0 < a + 1)
  rw [substitution, hleft, primitive_parts ha, hright, beta_hg ha hb₀ hb₁, hB,
    primitive_eq ha hb₀ (by norm_num : (0 : ℝ) < 1) (by simpa using hb₁), one_rpow, mul_one]
  rw [Gamma_add_one ha.ne', Gamma_add_one (by positivity : (2 * a) ≠ 0)]
  field_simp [(Gamma_pos_of_pos (by positivity : 0 < 2 * a)).ne']

end HypergeometricAux

theorem OMA.solution : type_of% @OMA.S_mo_279065.main := by
  intro d ε hd he₀ he₁
  dsimp
  have ha : 0 < d / 2 := by linarith
  have hε : ε ^ 2 < 1 := by nlinarith [mul_pos he₀ (sub_pos.mpr he₁)]
  have h := HypergeometricAux.evaluated ha (sq_nonneg ε) hε
  simp only [HypergeometricAux.hg, show 4 * (d / 2) - 1 = 2 * d - 1 by ring,
    show 2 * (d / 2) = d by ring, show d / 2 + 1 = (d + 2) / 2 by ring,
    show 3 * (d / 2) = 3 * d / 2 by ring] at h
  rw [h]
  field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < d + 1)).ne']
  ring
