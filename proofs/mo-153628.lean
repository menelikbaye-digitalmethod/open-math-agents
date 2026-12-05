import OMAStatements.S_mo_153628

/-!
# An atomless non-Gaussian family with median equal to mean

Use an even density supported on a small central interval and in two tails.
The tails fix a bounded Laplace domain and supply a positive variance lower
bound. The central density is chosen by a contraction so the tilted mass below
the mean is constant in the natural parameter. A gap rules out Gaussian laws.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Mo153628Tail

noncomputable def tail (δ : ℝ) : ℝ → ℝ :=
  Set.indicator {x : ℝ | 1 ≤ |x|} (fun x => Real.exp (-δ * |x|) * (|x| ^ 6)⁻¹)

noncomputable def tailMeasure (δ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (tail δ x))

theorem measurable_tail (δ : ℝ) : Measurable (tail δ) :=
  Measurable.indicator (by fun_prop) (measurableSet_le measurable_const (by fun_prop))

theorem measurable_tail_density (δ : ℝ) : Measurable (fun x => ENNReal.ofReal (tail δ x)) :=
  ENNReal.measurable_ofReal.comp (measurable_tail δ)

theorem tail_nonneg (δ x : ℝ) : 0 ≤ tail δ x := by
  by_cases hx : 1 ≤ |x|
  · rw [tail, indicator_of_mem (show x ∈ {y : ℝ | 1 ≤ |y|} from hx)]
    positivity
  · rw [tail, indicator_of_notMem (show x ∉ {y : ℝ | 1 ≤ |y|} from hx)]

theorem tail_neg (δ x : ℝ) : tail δ (-x) = tail δ x := by
  simp only [tail, indicator, mem_ofPred_eq, abs_neg]

theorem tailMeasure_gap (δ : ℝ) : tailMeasure δ (Ioo (-1) 1) = 0 := by
  rw [tailMeasure, withDensity_apply _ measurableSet_Ioo]
  refine lintegral_eq_zero_iff' (measurable_tail_density δ).aemeasurable |>.2 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h : ¬ 1 ≤ |x| := not_le_of_gt (abs_lt.mpr hx)
  change ENNReal.ofReal (tail δ x) = 0
  rw [tail, indicator_of_notMem (show x ∉ {y : ℝ | 1 ≤ |y|} from h), ENNReal.ofReal_zero]

theorem tail_kernel_eq (δ t x : ℝ) (hx : 1 ≤ x) :
    tail δ x * Real.exp (x * t) = Real.exp ((t - δ) * x) / x ^ 6 := by
  have hpos : 0 < x := zero_lt_one.trans_le hx
  rw [tail, indicator_of_mem (s := {y : ℝ | 1 ≤ |y|}) (a := x) (by simpa [abs_of_pos hpos] using hx), abs_of_pos hpos,
    mul_right_comm, ← Real.exp_add, div_eq_mul_inv]
  congr 2
  ring

theorem tail_lintegral_top_of_lt (δ t : ℝ) (ht : δ < t) :
    (∫⁻ x, ENNReal.ofReal (tail δ x * Real.exp (x * t))) = ∞ := by
  have hlim : Tendsto (fun x : ℝ => Real.exp ((t - δ) * x) / x ^ 6) atTop atTop := by
    have h6 (x : ℝ) : x ^ (6 : ℝ) = x ^ (6 : ℕ) := Real.rpow_natCast x 6
    simpa only [h6] using tendsto_exp_mul_div_rpow_atTop (6 : ℝ) (t - δ) (sub_pos.mpr ht)
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hlim.eventually_ge_atTop 1)
  apply top_unique
  have hle :
      (∫⁻ _x in Ioi (max R 1), (1 : ℝ≥0∞)) ≤
        ∫⁻ x in Ioi (max R 1), ENNReal.ofReal (tail δ x * Real.exp (x * t)) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxR : R ≤ x := (le_max_left R 1).trans hx.le
    have hx1 : 1 ≤ x := (le_max_right R 1).trans hx.le
    rw [tail_kernel_eq δ t x hx1, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hR x hxR)
  rw [setLIntegral_one, Real.volume_Ioi] at hle
  exact hle.trans (setLIntegral_le_lintegral _ _)

theorem tail_lintegral_top_of_abs_gt (δ t : ℝ) (ht : δ < |t|) :
    (∫⁻ x, ENNReal.ofReal (tail δ x * Real.exp (x * t))) = ∞ := by
  by_cases ht0 : 0 ≤ t
  · exact tail_lintegral_top_of_lt δ t (by simpa [abs_of_nonneg ht0] using ht)
  · have hneg : δ < -t := by simpa [abs_of_neg (lt_of_not_ge ht0)] using ht
    have heq :
        (∫⁻ x, ENNReal.ofReal (tail δ x * Real.exp (x * t))) =
          ∫⁻ x, ENNReal.ofReal (tail δ x * Real.exp (x * (-t))) := by
      have hm : Measurable (fun x => ENNReal.ofReal (tail δ x * Real.exp (x * t))) :=
        ENNReal.measurable_ofReal.comp ((measurable_tail δ).mul (by fun_prop))
      conv_lhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ), lintegral_map hm measurable_neg]
      simp only [tail_neg, neg_mul, mul_neg]
    exact heq.trans (tail_lintegral_top_of_lt δ (-t) hneg)

theorem tailMeasure_laplace_top (δ t : ℝ) (ht : δ < |t|) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (x * t)) ∂tailMeasure δ) = ∞ := by
  rw [tailMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_tail_density δ) (by fun_prop)]
  simpa only [Pi.mul_apply, ENNReal.ofReal_mul (tail_nonneg δ _)] using
    tail_lintegral_top_of_abs_gt δ t ht

noncomputable def tailMajorant : ℝ → ℝ :=
  (Ici (1 : ℝ)).indicator (fun x => x ^ (-3 : ℝ))

theorem integrable_tailMajorant :
    Integrable (fun x : ℝ => tailMajorant |x|) volume := by
  have h1 : Integrable tailMajorant volume :=
    (integrable_indicator_iff measurableSet_Ici).2
      ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
        (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one))
  have h2 : Integrable (fun x : ℝ => tailMajorant (-x)) volume :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable h1
  refine (h1.add h2).congr (ae_of_all _ fun x => ?_)
  change tailMajorant x + tailMajorant (-x) = tailMajorant |x|
  rcases le_or_gt 0 x with h | h
  · have hn : -x ∉ Ici (1 : ℝ) := by simp only [mem_Ici]; linarith
    rw [abs_of_nonneg h, show tailMajorant (-x) = 0 by exact indicator_of_notMem hn _, add_zero]
  · have hn : x ∉ Ici (1 : ℝ) := by simp only [mem_Ici]; linarith
    rw [abs_of_neg h, show tailMajorant x = 0 by exact indicator_of_notMem hn _, zero_add]

theorem integral_tailMajorant :
    (∫ x : ℝ, tailMajorant |x|) = 1 := by
  rw [integral_comp_abs]
  have hI : (∫ x in Ioi (0 : ℝ), tailMajorant x) = ∫ x in Ici (1 : ℝ), x ^ (-3 : ℝ) := by
    rw [tailMajorant, integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici, inter_eq_left.mpr]
    exact fun x hx => show x ∈ Ioi (0 : ℝ) from zero_lt_one.trans_le (show 1 ≤ x from hx)
  rw [hI, integral_Ici_eq_integral_Ioi, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num

theorem tail_mul_exp_pow_le_of_le (δ z : ℝ) (j : ℕ) (hj : j ≤ 3) (x : ℝ)
    (hz : z ≤ δ * |x|) :
    tail δ x * (|x| ^ j * Real.exp z) ≤ tailMajorant |x| := by
  by_cases hx : 1 ≤ |x|
  · have ha : 0 < |x| := zero_lt_one.trans_le hx
    have he : Real.exp (-δ * |x| + z) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      linarith
    rw [tail, indicator_of_mem (show x ∈ {y : ℝ | 1 ≤ |y|} from hx),
      tailMajorant, indicator_of_mem (show |x| ∈ Ici (1 : ℝ) from hx),
      show Real.exp (-δ * |x|) * (|x| ^ 6)⁻¹ * (|x| ^ j * Real.exp z) =
        Real.exp (-δ * |x| + z) * (|x| ^ j / |x| ^ 6) by
          rw [Real.exp_add, div_eq_mul_inv]
          ring]
    calc
      _ ≤ 1 * (|x| ^ j / |x| ^ 6) := mul_le_mul_of_nonneg_right he (by positivity)
      _ = |x| ^ (j : ℝ) * |x| ^ (-6 : ℝ) := by
        have h6 : |x| ^ (6 : ℝ) = |x| ^ (6 : ℕ) := Real.rpow_natCast _ 6
        simp only [one_mul, div_eq_mul_inv, Real.rpow_natCast, Real.rpow_neg ha.le, h6]
      _ = |x| ^ ((j : ℝ) - 6) := by rw [← Real.rpow_add ha, sub_eq_add_neg]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by
        have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
        linarith)
  · rw [tail, indicator_of_notMem (show x ∉ {y : ℝ | 1 ≤ |y|} from hx), zero_mul,
      tailMajorant, indicator_of_notMem (show |x| ∉ Ici (1 : ℝ) from hx)]

theorem tail_mul_exp_pow_le (δ t : ℝ) (h : |t| ≤ δ) (j : ℕ) (hj : j ≤ 3) (x : ℝ) :
    tail δ x * (|x| ^ j * Real.exp (x * t)) ≤ tailMajorant |x| := by
  apply tail_mul_exp_pow_le_of_le δ _ j hj
  calc
    x * t ≤ |x * t| := le_abs_self _
    _ = |x| * |t| := abs_mul _ _
    _ ≤ δ * |x| := by rw [mul_comm δ]; exact mul_le_mul_of_nonneg_left h (abs_nonneg x)

theorem tailMeasure_integrable_envelope (δ : ℝ) (j : ℕ) (hj : j ≤ 3) :
    Integrable (fun x : ℝ => |x| ^ j * Real.exp (δ * |x|)) (tailMeasure δ) := by
  rw [tailMeasure, integrable_withDensity_iff_integrable_smul' (measurable_tail_density δ) (by simp)]
  refine integrable_tailMajorant.mono'
    ((measurable_tail_density δ).ennreal_toReal.mul (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [smul_eq_mul, ENNReal.toReal_ofReal (tail_nonneg δ x), Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (tail_nonneg δ x) (mul_nonneg (pow_nonneg (abs_nonneg x) j) (Real.exp_nonneg _)))]
  exact tail_mul_exp_pow_le_of_le δ _ j hj x le_rfl

theorem tailMeasure_integrable_pow_exp (δ t : ℝ) (h : |t| ≤ δ) (j : ℕ) (hj : j ≤ 3) :
    Integrable (fun x : ℝ => |x| ^ j * Real.exp (x * t)) (tailMeasure δ) := by
  rw [tailMeasure, integrable_withDensity_iff_integrable_smul' (measurable_tail_density δ) (by simp)]
  refine integrable_tailMajorant.mono' ((measurable_tail_density δ).ennreal_toReal.mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [smul_eq_mul, ENNReal.toReal_ofReal (tail_nonneg δ x), Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (tail_nonneg δ x) (mul_nonneg (pow_nonneg (abs_nonneg x) j) (Real.exp_nonneg _)))]
  exact tail_mul_exp_pow_le δ t h j hj x

theorem tailMeasure_pow_exp_le (δ t : ℝ) (h : |t| ≤ δ) (j : ℕ) (hj : j ≤ 3) :
    (∫ x, |x| ^ j * Real.exp (x * t) ∂tailMeasure δ) ≤ 1 := by
  rw [tailMeasure, integral_withDensity_eq_integral_toReal_smul (measurable_tail_density δ) (by simp),
    ← integral_tailMajorant]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (tail_nonneg δ _)]
  refine integral_mono ?_ integrable_tailMajorant (tail_mul_exp_pow_le δ t h j hj)
  have hi := tailMeasure_integrable_pow_exp δ t h j hj
  rw [tailMeasure, integrable_withDensity_iff_integrable_smul' (measurable_tail_density δ) (by simp)] at hi
  simpa only [smul_eq_mul, ENNReal.toReal_ofReal (tail_nonneg δ _)] using hi

theorem tail_mul_exp_lower (δ t x : ℝ) (hδ : δ ≤ 1/4) (h : |t| ≤ δ)
    (hx1 : 1 ≤ |x|) (hx2 : |x| ≤ 2) :
    Real.exp (-1) / 64 ≤ tail δ x * Real.exp (x * t) := by
  have hxt : -δ * |x| ≤ x * t := by
    calc
      -δ * |x| ≤ -|x * t| := by
        rw [abs_mul, neg_mul, neg_le_neg_iff, mul_comm δ]
        exact mul_le_mul_of_nonneg_left h (abs_nonneg x)
      _ ≤ x * t := neg_abs_le _
  have hδx : δ * |x| ≤ 1/2 := by
    calc
      δ * |x| ≤ (1/4 : ℝ) * 2 := mul_le_mul hδ hx2 (abs_nonneg x) (by norm_num)
      _ = 1/2 := by norm_num
  have he : Real.exp (-1) ≤ Real.exp (-δ * |x| + x * t) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hpow : |x| ^ 6 ≤ (64 : ℝ) := by
    calc
      |x| ^ 6 ≤ (2 : ℝ) ^ 6 := pow_le_pow_left₀ (abs_nonneg x) hx2 6
      _ = _ := by norm_num
  rw [tail, indicator_of_mem (show x ∈ {y : ℝ | 1 ≤ |y|} from hx1), mul_right_comm,
    ← Real.exp_add, ← div_eq_mul_inv]
  calc
    Real.exp (-1) / (64 : ℝ) ≤ Real.exp (-1) / |x| ^ 6 :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) (pow_pos (zero_lt_one.trans_le hx1) _) hpow
    _ ≤ _ := div_le_div_of_nonneg_right he (by positivity)

theorem tailMeasure_lower_mass (δ t a : ℝ) (hδ : δ ≤ 1/4) (h : |t| ≤ δ)
    (hs : ∀ x ∈ Icc a (a + 1), 1 ≤ |x| ∧ |x| ≤ 2) :
    ENNReal.ofReal (Real.exp (-1) / 64) ≤
      ∫⁻ x in Icc a (a+1), ENNReal.ofReal (Real.exp (x * t)) ∂tailMeasure δ := by
  rw [tailMeasure, setLIntegral_withDensity_eq_setLIntegral_mul _
    (measurable_tail_density δ) (by fun_prop) measurableSet_Icc]
  have hv : volume (Icc a (a + 1)) = 1 := by
    rw [Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one]
  rw [← mul_one (ENNReal.ofReal (Real.exp (-1) / 64)), ← hv, ← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (tail_nonneg δ x)]
  exact ENNReal.ofReal_le_ofReal (tail_mul_exp_lower δ t x hδ h (hs x hx).1 (hs x hx).2)

theorem tailMeasure_lower_integral (δ t a : ℝ) (hδ : δ ≤ 1/4) (h : |t| ≤ δ)
    (hs : ∀ x ∈ Icc a (a + 1), 1 ≤ |x| ∧ |x| ≤ 2) :
    Real.exp (-1) / 64 ≤ ∫ x in Icc a (a+1), Real.exp (x * t) ∂tailMeasure δ := by
  have hb := tailMeasure_lower_mass δ t a hδ h hs
  have hi : Integrable (fun x : ℝ => Real.exp (x * t)) (tailMeasure δ) := by
    simpa using tailMeasure_integrable_pow_exp δ t h 0 (by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (ae_of_all _ fun _ => Real.exp_nonneg _)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => Real.exp_nonneg _)).mp hb

end Mo153628Tail

open Set MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Mo153628

noncomputable def central (r : ℝ) (f : ℝ →ᵇ ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal ((Icc (-r) r).indicator f x))

lemma central_integral (r : ℝ) (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (g : ℝ → ℝ) :
    ∫ x, g x ∂(central r f) = ∫ x in Icc (-r) r, g x * f x := by
  have hmeas : Measurable ((Icc (-r) r).indicator (f : ℝ → ℝ)) :=
    f.continuous.measurable.indicator measurableSet_Icc
  have hn : ∀ x, 0 ≤ (Icc (-r) r).indicator f x :=
    fun x ↦ indicator_nonneg (fun y _ ↦ hf y) x
  unfold central
  rw [integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal (by simp)]
  simp_rw [ENNReal.toReal_ofReal (hn _), smul_eq_mul, mul_comm _ (g _),
    ← indicator_mul_right]
  rw [integral_indicator measurableSet_Icc]

lemma integrable_central (r : ℝ) (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x)
    {g : ℝ → ℝ} (hg : Continuous g) : Integrable g (central r f) := by
  have hmeas : Measurable ((Icc (-r) r).indicator (f : ℝ → ℝ)) :=
    f.continuous.measurable.indicator measurableSet_Icc
  have hn : ∀ x, 0 ≤ (Icc (-r) r).indicator f x :=
    fun x ↦ indicator_nonneg (fun y _ ↦ hf y) x
  unfold central
  rw [integrable_withDensity_iff_integrable_smul' hmeas.ennreal_ofReal (by simp)]
  simp_rw [ENNReal.toReal_ofReal (hn _), smul_eq_mul, ← indicator_mul_left]
  rw [integrable_indicator_iff measurableSet_Icc]
  exact (f.continuous.mul hg).continuousOn.integrableOn_compact isCompact_Icc

lemma central_integral_norm_le {r t : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (ht : |t| ≤ 1)
    {k s : ℝ → ℝ} {K C : ℝ}
    (hk : ∀ z ∈ Icc (-r) r, |k z| ≤ K) (hs : ∀ z ∈ Icc (-r) r, |s z| ≤ C) :
    |∫ z in Icc (-r) r, k z * Real.exp (t * z) * s z| ≤
      2 * Real.exp 1 * r * K * C := by
  have h := norm_setIntegral_le_of_norm_le_const
    (f := fun z ↦ k z * Real.exp (t * z) * s z)
    (μ := volume) (s := Icc (-r) r) (C := K * Real.exp 1 * C) measure_Icc_lt_top (by
      intro z hz
      have hz₁ : |z| ≤ 1 := (abs_le.mpr hz).trans hr₁
      have he : Real.exp (t * z) ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        calc
          t * z ≤ |t * z| := le_abs_self _
          _ = |t| * |z| := abs_mul _ _
          _ ≤ 1 := by simpa using (mul_le_mul ht hz₁ (abs_nonneg _) zero_le_one)
      have hK : 0 ≤ K := (abs_nonneg _).trans (hk z hz)
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (mul_le_mul (hk z hz) he (Real.exp_nonneg _) hK)
        (hs z hz) (abs_nonneg _) (by positivity))
  rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ r - -r),
    Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

lemma central_abs_moment_le {r t B : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (ht : |t| ≤ 1)
    (j : ℕ) (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B) :
    (∫ z, |z| ^ j * Real.exp (t * z) ∂(central r f)) ≤ 2 * Real.exp 1 * r * B := by
  rw [central_integral r f hf]
  apply (le_abs_self _).trans
  simpa only [mul_one] using
    (central_integral_norm_le hr₀ hr₁ ht (k := fun z ↦ |z| ^ j) (s := f) (K := 1)
      (C := B) (by
        intro z hz
        rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
        exact pow_le_one₀ (abs_nonneg _) ((abs_le.mpr hz).trans hr₁))
      (fun z _ ↦ by simpa only [abs_of_nonneg (hf z)] using hB z))

lemma central_test_distance {r t K : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (ht : |t| ≤ 1)
    {k : ℝ → ℝ} (hk : Continuous k) (hK : ∀ z ∈ Icc (-r) r, |k z| ≤ K)
    (f g : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    |(∫ z, k z * Real.exp (t * z) ∂(central r f)) -
       (∫ z, k z * Real.exp (t * z) ∂(central r g))| ≤
      2 * Real.exp 1 * r * K * dist f g := by
  rw [central_integral r f hf, central_integral r g hg]
  have hi (a : ℝ →ᵇ ℝ) : IntegrableOn (fun z : ℝ ↦ k z * Real.exp (t * z) * a z)
    (Icc (-r) r) := ((hk.mul (by fun_prop : Continuous (fun z : ℝ ↦ Real.exp (t * z)))).mul
      a.continuous).continuousOn.integrableOn_compact isCompact_Icc
  rw [← integral_sub (hi f) (hi g)]
  simp_rw [← mul_sub]
  apply central_integral_norm_le hr₀ hr₁ ht hK
  intro z _
  simpa only [← Real.dist_eq] using BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) z

lemma central_apply_null (r : ℝ) (f : ℝ →ᵇ ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    (hdis : Disjoint (Icc (-r) r) s) : central r f s = 0 := by
  rw [central, withDensity_apply _ hs]
  exact lintegral_eq_zero_of_ae_eq_zero (by
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [indicator_of_notMem (fun h ↦ (Set.disjoint_left.mp hdis) h hx), ENNReal.ofReal_zero]
    rfl)

lemma add_central_test_distance (ν : Measure ℝ) {r t K : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (ht : |t| ≤ 1)
    {k : ℝ → ℝ} (hk : Continuous k) (hK : ∀ z ∈ Icc (-r) r, |k z| ≤ K)
    (hν : Integrable (fun z ↦ k z * Real.exp (t * z)) ν)
    (f g : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    |(∫ z, k z * Real.exp (t * z) ∂(ν + central r f)) -
       (∫ z, k z * Real.exp (t * z) ∂(ν + central r g))| ≤
      2 * Real.exp 1 * r * K * dist f g := by
  have hcont : Continuous (fun z ↦ k z * Real.exp (t * z)) :=
    hk.mul (by fun_prop)
  rw [integral_add_measure hν (integrable_central r f hf hcont),
    integral_add_measure hν (integrable_central r g hg hcont), add_sub_add_left_eq_sub]
  exact central_test_distance hr₀ hr₁ ht hk hK f g hf hg

lemma add_central_signed_moment_distance (ν : Measure ℝ) {r t : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (ht : |t| ≤ 1) (j : ℕ)
    (hν : Integrable (fun z ↦ z ^ j * Real.exp (t * z)) ν)
    (f g : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    |(∫ z, z ^ j * Real.exp (t * z) ∂(ν + central r f)) -
       (∫ z, z ^ j * Real.exp (t * z) ∂(ν + central r g))| ≤
      2 * Real.exp 1 * r * dist f g := by
  simpa only [mul_one] using
    add_central_test_distance ν hr₀ hr₁ ht (k := fun z ↦ z ^ j) (K := 1) (by fun_prop)
      (by
        intro z hz
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) ((abs_le.mpr hz).trans hr₁)) hν f g hf hg

lemma add_central_deviation_distance (ν : Measure ℝ) {r t a : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (ht : |t| ≤ 1) (ha : |a| ≤ 1)
    (hν : Integrable (fun z ↦ |z - a| * Real.exp (t * z)) ν)
    (f g : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    |(∫ z, |z - a| * Real.exp (t * z) ∂(ν + central r f)) -
       (∫ z, |z - a| * Real.exp (t * z) ∂(ν + central r g))| ≤
      2 * Real.exp 1 * r * 2 * dist f g := by
  refine add_central_test_distance ν hr₀ hr₁ ht (k := fun z ↦ |z - a|) (by fun_prop) ?_ hν f g hf hg
  intro z hz
  rw [abs_abs]
  exact (abs_sub _ _).trans (by linarith [(abs_le.mpr hz).trans hr₁])

end Mo153628

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal

namespace Mo153628

noncomputable def rawMoment (m : Measure ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  ∫ x, x ^ j * Real.exp (t * x) ∂m

noncomputable def tiltMean (m : Measure ℝ) (t : ℝ) : ℝ :=
  rawMoment m 1 t / rawMoment m 0 t

noncomputable def tiltVariance (m : Measure ℝ) (t : ℝ) : ℝ :=
  rawMoment m 2 t / rawMoment m 0 t - (tiltMean m t) ^ 2

theorem exp_mul_le_endpoint_sum {a b t x : ℝ} (ht : t ∈ Icc a b) :
    Real.exp (t * x) ≤ Real.exp (a * x) + Real.exp (b * x) := by
  by_cases h : 0 ≤ x
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 h)).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right ht.1 (le_of_not_ge h))).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)

theorem norm_power_exp_le_endpoint {a b t x : ℝ} (j : ℕ) (ht : t ∈ Icc a b) :
    ‖x ^ j * Real.exp (t * x)‖ ≤ |x| ^ j * Real.exp (a * x) + |x| ^ j * Real.exp (b * x) := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Real.exp_pos _).le, ← mul_add]
  exact mul_le_mul_of_nonneg_left (exp_mul_le_endpoint_sum ht) (by positivity)

theorem integrable_power_exp_on {m : Measure ℝ} {a b t : ℝ} (j : ℕ) (ht : t ∈ Icc a b)
    (ha : Integrable (fun x ↦ |x| ^ j * Real.exp (a * x)) m)
    (hb : Integrable (fun x ↦ |x| ^ j * Real.exp (b * x)) m) :
    Integrable (fun x ↦ x ^ j * Real.exp (t * x)) m := by
  refine (ha.add hb).mono' (Continuous.aestronglyMeasurable ?_) ?_
  · fun_prop
  · exact ae_of_all _ fun x ↦ norm_power_exp_le_endpoint j ht

theorem continuousOn_rawMoment {m : Measure ℝ} {a b : ℝ} (j : ℕ)
    (ha : Integrable (fun x ↦ |x| ^ j * Real.exp (a * x)) m)
    (hb : Integrable (fun x ↦ |x| ^ j * Real.exp (b * x)) m) :
    ContinuousOn (rawMoment m j) (Icc a b) := by
  intro t ht
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ |x| ^ j * Real.exp (a * x) + |x| ^ j * Real.exp (b * x)) ?_ ?_ (ha.add hb) ?_
  · exact Eventually.of_forall fun s ↦ (by fun_prop : Continuous
      (fun x : ℝ ↦ x ^ j * Real.exp (s * x))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact ae_of_all _ fun x ↦ norm_power_exp_le_endpoint j hs
  · exact ae_of_all _ fun x ↦ (by fun_prop : Continuous
      (fun s : ℝ ↦ x ^ j * Real.exp (s * x))).continuousWithinAt

theorem rawMoment_zero_eq_mgf (m : Measure ℝ) : rawMoment m 0 = mgf id m := by
  ext t
  simp [rawMoment, mgf]

theorem rawMoment_zero_pos {m : Measure ℝ} (hm : m ≠ 0) {t : ℝ}
    (ht : Integrable (fun x ↦ Real.exp (t * x)) m) : 0 < rawMoment m 0 t := by
  rw [rawMoment_zero_eq_mgf]
  exact mgf_pos' hm ht

theorem interior_integrableExpSet_of_Icc {m : Measure ℝ} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (ha : Integrable (fun x ↦ Real.exp (a * x)) m)
    (hb : Integrable (fun x ↦ Real.exp (b * x)) m) :
    t ∈ interior (integrableExpSet id m) := by
  refine interior_maximal ?_ isOpen_Ioo ht
  intro s hs
  simpa [integrableExpSet] using integrable_power_exp_on 0 (Ioo_subset_Icc_self hs)
    (by simpa using ha) (by simpa using hb)

theorem hasDerivAt_rawMoment {m : Measure ℝ} {t : ℝ}
    (ht : t ∈ interior (integrableExpSet id m)) (j : ℕ) :
    HasDerivAt (rawMoment m j) (rawMoment m (j + 1) t) t :=
  hasDerivAt_integral_pow_mul_exp_real ht j

theorem tiltMean_eq_deriv_cgf {m : Measure ℝ} {t : ℝ}
    (ht : t ∈ interior (integrableExpSet id m)) :
    tiltMean m t = deriv (cgf id m) t := by
  rw [tiltMean, rawMoment_zero_eq_mgf, deriv_cgf ht]
  simp [rawMoment]

theorem hasDerivAt_tiltMean {m : Measure ℝ} (hm : m ≠ 0) {t : ℝ}
    (ht : t ∈ interior (integrableExpSet id m)) :
    HasDerivAt (tiltMean m) (tiltVariance m t) t := by
  have hint : Integrable (fun x : ℝ ↦ Real.exp (t * x)) m :=
    interior_subset (s := integrableExpSet id m) ht
  have h0 := (rawMoment_zero_pos hm hint).ne'
  have hh := (hasDerivAt_rawMoment ht 1).div (hasDerivAt_rawMoment ht 0) h0
  change HasDerivAt (tiltMean m)
    ((rawMoment m 2 t * rawMoment m 0 t - rawMoment m 1 t * rawMoment m 1 t) /
      rawMoment m 0 t ^ 2) t at hh
  convert hh using 1
  unfold tiltVariance tiltMean
  field_simp

theorem continuousOn_tiltMean {m : Measure ℝ} (hm : m ≠ 0) {a b : ℝ}
    (ha : ∀ j ≤ 1, Integrable (fun x ↦ |x| ^ j * Real.exp (a * x)) m)
    (hb : ∀ j ≤ 1, Integrable (fun x ↦ |x| ^ j * Real.exp (b * x)) m) :
    ContinuousOn (tiltMean m) (Icc a b) := by
  apply (continuousOn_rawMoment 1 (ha 1 le_rfl) (hb 1 le_rfl)).div
    (continuousOn_rawMoment 0 (ha 0 (by norm_num)) (hb 0 (by norm_num)))
  intro t ht
  have hi := integrable_power_exp_on 0 ht (ha 0 (by norm_num)) (hb 0 (by norm_num))
  have h0 : Integrable (fun x ↦ Real.exp (t * x)) m := by simpa using hi
  exact (rawMoment_zero_pos hm h0).ne'

theorem tiltMean_slopeBounds {m : Measure ℝ} (hm : m ≠ 0) {a b L U : ℝ}
    (ha : ∀ j ≤ 1, Integrable (fun x ↦ |x| ^ j * Real.exp (a * x)) m)
    (hb : ∀ j ≤ 1, Integrable (fun x ↦ |x| ^ j * Real.exp (b * x)) m)
    (hV : ∀ t ∈ Ioo a b, L ≤ tiltVariance m t ∧ tiltVariance m t ≤ U) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      L * (t - s) ≤ tiltMean m t - tiltMean m s ∧ tiltMean m t - tiltMean m s ≤ U * (t - s) := by
  have hdiff : ∀ t ∈ interior (Icc a b), HasDerivAt (tiltMean m) (tiltVariance m t) t := by
    intro t ht
    rw [interior_Icc] at ht
    exact hasDerivAt_tiltMean hm (interior_integrableExpSet_of_Icc ht
      (by simpa using ha 0 (by norm_num)) (by simpa using hb 0 (by norm_num)))
  have hcont := continuousOn_tiltMean hm ha hb
  have hd : DifferentiableOn ℝ (tiltMean m) (interior (Icc a b)) :=
    fun t ht ↦ (hdiff t ht).differentiableAt.differentiableWithinAt
  refine fun s hs t ht hst ↦ ⟨?_, ?_⟩
  · apply (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hcont hd _ s hs t ht hst
    intro x hx
    rw [(hdiff x hx).deriv]
    have hx' : x ∈ Ioo a b := by simpa only [interior_Icc] using hx
    exact (hV x hx').1
  · apply (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hcont hd _ s hs t ht hst
    intro x hx
    rw [(hdiff x hx).deriv]
    have hx' : x ∈ Ioo a b := by simpa only [interior_Icc] using hx
    exact (hV x hx').2

theorem abs_rawMoment_le {m : Measure ℝ} (j : ℕ) (t : ℝ) :
    |rawMoment m j t| ≤ ∫ x, |x| ^ j * Real.exp (t * x) ∂m := by
  simpa [rawMoment, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Real.exp_pos _).le] using
    (norm_integral_le_integral_norm (μ := m) (fun x ↦ x ^ j * Real.exp (t * x)))

theorem rawMoment_neg {m : Measure ℝ} (hm : m.map (fun x : ℝ ↦ -x) = m) (j : ℕ) (t : ℝ) :
    rawMoment m j (-t) = (-1 : ℝ) ^ j * rawMoment m j t := by
  unfold rawMoment
  calc
    _ = ∫ x, (-x) ^ j * Real.exp ((-t) * (-x)) ∂m := by
      conv_lhs => rw [← hm]
      exact integral_map (by fun_prop : Measurable (fun x : ℝ ↦ -x)).aemeasurable
        (by fun_prop : Continuous (fun x : ℝ ↦ x ^ j * Real.exp ((-t) * x))).aestronglyMeasurable
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by
        dsimp only
        rw [neg_mul_neg, neg_eq_neg_one_mul x, mul_pow, mul_assoc]

theorem tiltMean_neg {m : Measure ℝ} (hm : m.map (fun x : ℝ ↦ -x) = m) (t : ℝ) :
    tiltMean m (-t) = -tiltMean m t := by
  simp [tiltMean, rawMoment_neg hm, neg_div]

theorem tiltMean_zero {m : Measure ℝ} (hm : m.map (fun x : ℝ ↦ -x) = m) : tiltMean m 0 = 0 := by
  have he := tiltMean_neg hm 0
  rw [neg_zero] at he
  linarith

theorem tiltVariance_neg {m : Measure ℝ} (hm : m.map (fun x : ℝ ↦ -x) = m) (t : ℝ) :
    tiltVariance m (-t) = tiltVariance m t := by
  simp [tiltVariance, tiltMean_neg hm, rawMoment_neg hm]

theorem tiltVariance_eq_centered {m : Measure ℝ} (hm : m ≠ 0) {t : ℝ}
    (h0 : Integrable (fun x ↦ Real.exp (t*x)) m)
    (h1 : Integrable (fun x ↦ x * Real.exp (t*x)) m)
    (h2 : Integrable (fun x ↦ x ^ 2 * Real.exp (t*x)) m) :
    tiltVariance m t =
      (∫ x, (x - tiltMean m t) ^ 2 * Real.exp (t*x) ∂m) / rawMoment m 0 t := by
  have h_expand : (fun x : ℝ ↦ (x - tiltMean m t) ^ 2 * Real.exp (t*x)) =
      fun x ↦ x ^ 2 * Real.exp (t*x) - (2 * tiltMean m t) * (x * Real.exp (t*x))
        + tiltMean m t ^ 2 * Real.exp (t*x) := by
    funext x
    ring
  have he0 : (∫ x, Real.exp (t * x) ∂m) = rawMoment m 0 t := by simp [rawMoment]
  have he1 : (∫ x, x * Real.exp (t * x) ∂m) = rawMoment m 1 t := by simp [rawMoment]
  have he2 : (∫ x, x ^ 2 * Real.exp (t * x) ∂m) = rawMoment m 2 t := rfl
  have hn := (rawMoment_zero_pos hm h0).ne'
  have hadd : (∫ x, x ^ 2 * Real.exp (t*x) - (2 * tiltMean m t) * (x * Real.exp (t*x))
      + tiltMean m t ^ 2 * Real.exp (t*x) ∂m) =
    (∫ x, x ^ 2 * Real.exp (t*x) - (2 * tiltMean m t) * (x * Real.exp (t*x)) ∂m)
      + ∫ x, tiltMean m t ^ 2 * Real.exp (t*x) ∂m :=
    integral_add (h2.sub (h1.const_mul _)) (h0.const_mul _)
  rw [h_expand, hadd, integral_sub h2 (h1.const_mul _), integral_const_mul,
    integral_const_mul, he0, he1, he2, tiltVariance, tiltMean]
  field_simp
  ring

theorem lipschitzOnWith_rawMoment_of_abs_bound {m : Measure ℝ} {a b : ℝ} (j : ℕ) (A : ℝ≥0)
    (ha0 : Integrable (fun x ↦ Real.exp (a * x)) m)
    (hb0 : Integrable (fun x ↦ Real.exp (b * x)) m)
    (ha : Integrable (fun x ↦ |x| ^ j * Real.exp (a * x)) m)
    (hb : Integrable (fun x ↦ |x| ^ j * Real.exp (b * x)) m)
    (hA : ∀ t ∈ Ioo a b, |rawMoment m (j + 1) t| ≤ A) :
    LipschitzOnWith A (rawMoment m j) (Icc a b) := by
  have hdiff : ∀ t ∈ interior (Icc a b), HasDerivAt (rawMoment m j) (rawMoment m (j + 1) t) t := by
    intro t ht
    rw [interior_Icc] at ht
    exact hasDerivAt_rawMoment (interior_integrableExpSet_of_Icc ht ha0 hb0) j
  have hcont := continuousOn_rawMoment j ha hb
  have hd : DifferentiableOn ℝ (rawMoment m j) (interior (Icc a b)) :=
    fun t ht ↦ (hdiff t ht).differentiableAt.differentiableWithinAt
  have hlo : ∀ t ∈ interior (Icc a b), -(A : ℝ) ≤ deriv (rawMoment m j) t := by
    intro t ht
    rw [(hdiff t ht).deriv]
    have ht' : t ∈ Ioo a b := by simpa only [interior_Icc] using ht
    exact (abs_le.mp (hA t ht')).1
  have hup : ∀ t ∈ interior (Icc a b), deriv (rawMoment m j) t ≤ A := by
    intro t ht
    rw [(hdiff t ht).deriv]
    have ht' : t ∈ Ioo a b := by simpa only [interior_Icc] using ht
    exact (abs_le.mp (hA t ht')).2
  have hordered (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      dist (rawMoment m j t) (rawMoment m j s) ≤ A * dist t s := by
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst), abs_le]
    have h₁ := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hcont hd hlo s hs t ht hst
    have h₂ := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hcont hd hup s hs t ht hst
    exact ⟨by simpa only [neg_mul] using h₁, h₂⟩
  apply (lipschitzOnWith_iff_dist_le_mul).2
  intro s hs t ht
  rcases le_total s t with hst | hts
  · simpa only [dist_comm] using hordered s t hs ht hst
  · exact hordered t s ht hs hts

end Mo153628

open Set MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction

namespace Mo153628

noncomputable def candidate (δ r : ℝ) (f : ℝ →ᵇ ℝ) : Measure ℝ :=
  Mo153628Tail.tailMeasure δ + central r f

lemma candidate_abs_moment_integrable {δ r t : ℝ} (ht : |t| ≤ δ) {j : ℕ} (hj : j ≤ 3)
    (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) :
    Integrable (fun x ↦ |x| ^ j * Real.exp (t * x)) (candidate δ r f) := by
  have htail := Mo153628Tail.tailMeasure_integrable_pow_exp δ t ht j hj
  simp_rw [mul_comm _ t] at htail
  exact htail.add_measure (integrable_central r f hf (by fun_prop))

lemma candidate_moment_integrable {δ r t : ℝ} (ht : |t| ≤ δ) {j : ℕ} (hj : j ≤ 3)
    (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) :
    Integrable (fun x ↦ x ^ j * Real.exp (t * x)) (candidate δ r f) := by
  refine (candidate_abs_moment_integrable ht hj f hf).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]

lemma candidate_abs_moment_le {δ r t B : ℝ} (hδ : δ ≤ 1 / 4) (ht : |t| ≤ δ)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hrB : r * B ≤ 1) {j : ℕ} (hj : j ≤ 3)
    (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B) :
    (∫ x, |x| ^ j * Real.exp (t * x) ∂(candidate δ r f)) ≤ 8 := by
  have ht₁ : |t| ≤ 1 := ht.trans (hδ.trans (by norm_num))
  have htail := Mo153628Tail.tailMeasure_integrable_pow_exp δ t ht j hj
  have htail_le := Mo153628Tail.tailMeasure_pow_exp_le δ t ht j hj
  simp_rw [mul_comm _ t] at htail htail_le
  rw [candidate, integral_add_measure htail (integrable_central r f hf (by fun_prop))]
  have hcentral := central_abs_moment_le hr hr₁ ht₁ j f hf hB
  have he := Real.exp_one_lt_three.le
  have hcentral_le : 2 * Real.exp 1 * r * B ≤ 6 := by
    calc
      _ = 2 * Real.exp 1 * (r * B) := by ring
      _ ≤ 2 * Real.exp 1 * 1 := mul_le_mul_of_nonneg_left hrB (by positivity)
      _ ≤ _ := by linarith
  linarith [hcentral.trans hcentral_le]

lemma candidate_norm_rawMoment_le {δ r t B : ℝ} (hδ : δ ≤ 1 / 4) (ht : |t| ≤ δ)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hrB : r * B ≤ 1) {j : ℕ} (hj : j ≤ 3)
    (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B) :
    |rawMoment (candidate δ r f) j t| ≤ 8 := by
  have hnorm := norm_integral_le_integral_norm (μ := candidate δ r f)
    (f := fun x ↦ x ^ j * Real.exp (t * x))
  simp_rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)] at hnorm
  exact hnorm.trans (candidate_abs_moment_le hδ ht hr hr₁ hrB hj f hf hB)

lemma candidate_exp_integrable {δ r t : ℝ} (ht : |t| ≤ δ)
    (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) :
    Integrable (fun x ↦ Real.exp (t * x)) (candidate δ r f) := by
  simpa using candidate_abs_moment_integrable (δ := δ) (r := r) ht (j := 0) (by norm_num) f hf

lemma candidate_block_lower {δ r t a : ℝ} (hδ : δ ≤ 1 / 4) (ht : |t| ≤ δ)
    (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x)
    (hs : ∀ x ∈ Icc a (a + 1), 1 ≤ |x| ∧ |x| ≤ 2) :
    Real.exp (-1) / 64 ≤ ∫ x in Icc a (a+1), Real.exp (t * x) ∂(candidate δ r f) := by
  have htail : Integrable (fun x ↦ Real.exp (t * x)) (Mo153628Tail.tailMeasure δ) := by
    simpa [mul_comm] using Mo153628Tail.tailMeasure_integrable_pow_exp δ t ht 0 (by norm_num)
  have hlower := Mo153628Tail.tailMeasure_lower_integral δ t a hδ ht hs
  simp_rw [mul_comm _ t] at hlower
  rw [candidate, Measure.restrict_add,
    integral_add_measure htail.integrableOn
      (integrable_central r f hf (by fun_prop)).integrableOn]
  exact hlower.trans (le_add_of_nonneg_right (integral_nonneg fun x ↦ Real.exp_nonneg _))

lemma candidate_pos_block_lower {δ r t : ℝ} (hδ : δ ≤ 1 / 4) (ht : |t| ≤ δ)
    (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) :
    Real.exp (-1) / 64 ≤ ∫ x in Icc (1 : ℝ) 2, Real.exp (t * x) ∂(candidate δ r f) := by
  convert candidate_block_lower (δ := δ) (r := r) (t := t) (a := 1) hδ ht f hf ?_ using 1
  · norm_num
  · intro x hx
    rw [abs_of_nonneg (zero_le_one.trans hx.1)]
    exact ⟨hx.1, by linarith [hx.2]⟩

lemma candidate_neg_block_lower {δ r t : ℝ} (hδ : δ ≤ 1 / 4) (ht : |t| ≤ δ)
    (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) :
    Real.exp (-1) / 64 ≤ ∫ x in Icc (-2 : ℝ) (-1), Real.exp (t * x) ∂(candidate δ r f) := by
  convert candidate_block_lower (δ := δ) (r := r) (t := t) (a := -2) hδ ht f hf ?_ using 1
  · norm_num
  · intro x hx
    rw [abs_of_nonpos (show x ≤ 0 by linarith [hx.2])]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

lemma candidate_rawMoment_zero_lower {δ r t : ℝ} (hδ : δ ≤ 1 / 4) (ht : |t| ≤ δ)
    (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) :
    Real.exp (-1) / 64 ≤ rawMoment (candidate δ r f) 0 t := by
  have hi := candidate_exp_integrable (δ := δ) (r := r) ht f hf
  have hle := setIntegral_le_integral (s := Icc (1 : ℝ) 2) hi
    (ae_of_all _ fun x ↦ Real.exp_nonneg (t * x))
  simpa [rawMoment] using (candidate_pos_block_lower (r := r) hδ ht f hf).trans hle

lemma centered_kernel {a t : ℝ} :
    (fun x : ℝ ↦ (x - a) ^ 2 * Real.exp (t * x)) =
    (fun x ↦ x ^ 2 * Real.exp (t * x) -
      (2 * a) * (x * Real.exp (t * x)) + a ^ 2 * Real.exp (t * x)) := by
  funext x
  ring

lemma centered_integrable {m : Measure ℝ} {a t : ℝ}
    (h0 : Integrable (fun x ↦ Real.exp (t * x)) m)
    (h1 : Integrable (fun x ↦ x * Real.exp (t * x)) m)
    (h2 : Integrable (fun x ↦ x ^ 2 * Real.exp (t * x)) m) :
    Integrable (fun x ↦ (x - a) ^ 2 * Real.exp (t * x)) m := by
  rw [centered_kernel]
  exact (h2.sub (h1.const_mul _)).add (h0.const_mul _)

lemma candidate_centered_lower {δ r t a : ℝ} (hδ : δ ≤ 1 / 4) (ht : |t| ≤ δ)
    (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) :
    Real.exp (-1) / 64 ≤ ∫ x, (x - a) ^ 2 * Real.exp (t * x) ∂(candidate δ r f) := by
  have h0 := candidate_exp_integrable (δ := δ) (r := r) ht f hf
  have h1 : Integrable (fun x ↦ x * Real.exp (t * x)) (candidate δ r f) := by
    simpa using candidate_moment_integrable (δ := δ) (r := r) ht (j := 1) (by norm_num) f hf
  have h2 := candidate_moment_integrable (δ := δ) (r := r) ht (j := 2) (by norm_num) f hf
  have hc := centered_integrable (a := a) h0 h1 h2
  have hblock (s : Set ℝ) (hs : MeasurableSet s) (h : ∀ x ∈ s, (1 : ℝ) ≤ (x - a) ^ 2) :
      (∫ x in s, Real.exp (t * x) ∂(candidate δ r f)) ≤
        ∫ x, (x - a) ^ 2 * Real.exp (t * x) ∂(candidate δ r f) := by
    calc
      _ ≤ ∫ x in s, (x - a) ^ 2 * Real.exp (t * x) ∂(candidate δ r f) := by
        refine setIntegral_mono_on h0.integrableOn hc.integrableOn hs fun x hx ↦ ?_
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (h x hx) (Real.exp_nonneg _)
      _ ≤ _ := setIntegral_le_integral hc (ae_of_all _ fun x ↦ by positivity)
  rcases le_total a 0 with ha | ha
  · refine (candidate_pos_block_lower (r := r) hδ ht f hf).trans (hblock _ measurableSet_Icc ?_)
    intro x hx
    have h1x : 1 ≤ x - a := by linarith [hx.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1x) (show 0 ≤ x - a from by linarith)]
  · refine (candidate_neg_block_lower (r := r) hδ ht f hf).trans (hblock _ measurableSet_Icc ?_)
    intro x hx
    have h1x : x - a ≤ -1 := by linarith [hx.2]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1x) (show 0 ≤ -(x - a) from by linarith)]

lemma candidate_tiltVariance_bounds {δ r t B : ℝ} (hδ : δ ≤ 1 / 4) (ht : |t| ≤ δ)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hrB : r * B ≤ 1)
    (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B) :
    (Real.exp (-1) / 64) / 8 ≤ tiltVariance (candidate δ r f) t ∧
      tiltVariance (candidate δ r f) t ≤ 8 / (Real.exp (-1) / 64) := by
  let m := candidate δ r f
  let c := Real.exp (-1) / 64
  change c / 8 ≤ tiltVariance m t ∧ tiltVariance m t ≤ 8 / c
  have hc : 0 < c := by dsimp [c]; positivity
  have hZlo : c ≤ rawMoment m 0 t := candidate_rawMoment_zero_lower hδ ht f hf
  have hZpos := hc.trans_le hZlo
  have hMle (j : ℕ) (hj : j ≤ 3) : rawMoment m j t ≤ 8 :=
    (le_abs_self _).trans (candidate_norm_rawMoment_le hδ ht hr hr₁ hrB hj f hf hB)
  have h0 := candidate_exp_integrable (δ := δ) (r := r) ht f hf
  have h1 : Integrable (fun x ↦ x * Real.exp (t * x)) m := by
    simpa [m] using candidate_moment_integrable (δ := δ) (r := r) ht (j := 1) (by norm_num) f hf
  have h2 : Integrable (fun x ↦ x ^ 2 * Real.exp (t * x)) m :=
    candidate_moment_integrable ht (by norm_num) f hf
  have hm : m ≠ 0 := by
    intro hh
    simp [hh, rawMoment] at hZpos
  constructor
  · rw [tiltVariance_eq_centered hm h0 h1 h2]
    exact (div_le_div_of_nonneg_left hc.le hZpos (hMle 0 (by norm_num))).trans
      (div_le_div_of_nonneg_right (candidate_centered_lower (r := r) hδ ht f hf) hZpos.le)
  · calc
      tiltVariance m t ≤ rawMoment m 2 t / rawMoment m 0 t := by
        unfold tiltVariance
        exact sub_le_self _ (sq_nonneg _)
      _ ≤ 8 / rawMoment m 0 t := div_le_div_of_nonneg_right (hMle 2 (by norm_num)) hZpos.le
      _ ≤ 8 / c := div_le_div_of_nonneg_left (by norm_num) hc hZlo

lemma candidate_secondRatio_abs_le {δ r t B : ℝ} (hδ : δ ≤ 1 / 4) (ht : |t| ≤ δ)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hrB : r * B ≤ 1)
    (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B) :
    |rawMoment (candidate δ r f) 2 t / rawMoment (candidate δ r f) 0 t| ≤
      8 / (Real.exp (-1) / 64) := by
  have hZ := candidate_rawMoment_zero_lower (r := r) hδ ht f hf
  have hc : 0 < Real.exp (-1) / (64 : ℝ) := by positivity
  have hpos := hc.trans_le hZ
  rw [abs_div, abs_of_nonneg hpos.le]
  exact (div_le_div_of_nonneg_right (candidate_norm_rawMoment_le hδ ht hr hr₁ hrB
    (j := 2) (by norm_num) f hf hB) hpos.le).trans
      (div_le_div_of_nonneg_left (by norm_num) hc hZ)

lemma candidate_rawMoment_distance {δ r t : ℝ} (hδ : δ ≤ 1 / 4)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) (ht : |t| ≤ δ) {j : ℕ} (hj : j ≤ 3)
    (f g : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    |rawMoment (candidate δ r f) j t - rawMoment (candidate δ r g) j t| ≤
      2 * Real.exp 1 * r * dist f g := by
  have htail := Mo153628Tail.tailMeasure_integrable_pow_exp δ t ht j hj
  simp_rw [mul_comm _ t] at htail
  have hi : Integrable (fun z ↦ z ^ j * Real.exp (t * z)) (Mo153628Tail.tailMeasure δ) := by
    refine htail.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  exact add_central_signed_moment_distance _ hr hr₁ (ht.trans (hδ.trans (by norm_num)))
    j hi f g hf hg

end Mo153628

open Set
open scoped NNReal BoundedContinuousFunction

namespace Mo153628

variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]

/-- Nonnegative symmetric continuous densities bounded by B. -/
def densities (flip : X → X) (B : ℝ) : Set (X →ᵇ ℝ) :=
  {f | ∀ x, f x ∈ Icc 0 B ∧ f (flip x) = f x}

theorem isClosed_densities (flip : X → X) (B : ℝ) : IsClosed (densities flip B) := by
  have heq : densities flip B = ⋂ x : X,
      ((fun f : X →ᵇ ℝ ↦ f x) ⁻¹' Icc 0 B) ∩ {f | f (flip x) = f x} := by
    ext f
    simp [densities]
  rw [heq]
  have hcont (x : X) : Continuous (fun f : X →ᵇ ℝ ↦ f x) := by
    apply (LipschitzWith.of_dist_le_mul (K := 1) _).continuous
    intro f g
    simpa using (BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) x)
  exact isClosed_iInter fun x ↦
    (isClosed_Icc.preimage (hcont x)).inter (isClosed_eq (hcont (flip x)) (hcont x))

theorem exists_density_fixedPoint (flip : X → X) (B : ℝ) (hB : 0 ≤ B)
    (q : densities flip B → C(X, Y))
    (H : densities flip B → C(Y, ℝ))
    (hqH : ∀ f x, H f (q f (flip x)) = H f (q f x))
    (hHrange : ∀ f y, H f y ∈ Icc 0 B)
    (Kq KH Kt : ℝ≥0) (hK : Kt * Kq + KH < 1)
    (hq : ∀ f g x, dist (q f x) (q g x) ≤ Kq * dist f g)
    (hH : ∀ f g y, dist (H f y) (H g y) ≤ KH * dist f g)
    (ht : ∀ f, LipschitzWith Kt (H f)) :
    ∃ f : densities flip B, ∀ x, f.val x = H f (q f x) := by
  classical
  let T : densities flip B → densities flip B := fun f ↦
    ⟨⟨(H f).comp (q f), B, by
        intro x y
        change dist (H f (q f x)) (H f (q f y)) ≤ B
        rw [Real.dist_eq, abs_le]
        have hx := hHrange f (q f x)
        have hy := hHrange f (q f y)
        exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩⟩,
      fun x ↦ ⟨hHrange f (q f x), hqH f x⟩⟩
  have hTc : ContractingWith (Kt * Kq + KH) T := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
    change dist (T f).val (T g).val ≤ (↑(Kt * Kq + KH) : ℝ) * dist f g
    apply (BoundedContinuousFunction.dist_le (by positivity)).2
    intro x
    change dist (H f (q f x)) (H g (q g x)) ≤ _
    calc
      _ ≤ dist (H f (q f x)) (H f (q g x)) + dist (H f (q g x)) (H g (q g x)) :=
        dist_triangle _ _ _
      _ ≤ Kt * (Kq * dist f g) + KH * dist f g := by
        exact add_le_add ((ht f).dist_le_mul _ _ |>.trans
          (mul_le_mul_of_nonneg_left (hq f g x) Kt.coe_nonneg)) (hH f g _)
      _ = _ := by push_cast; ring
  have : CompleteSpace (densities flip B : Type _) :=
    (isClosed_densities flip B).isComplete.completeSpace_coe
  have : Nonempty (densities flip B : Type _) :=
    ⟨⟨BoundedContinuousFunction.const X 0, by intro x; simpa using hB⟩⟩
  let f := hTc.fixedPoint T
  have heq : T f = f := hTc.fixedPoint_isFixedPt.eq
  refine ⟨f, fun x ↦ ?_⟩
  exact (congrArg (fun d : densities flip B ↦ d.val x) heq).symm

end Mo153628

namespace Mo153628

/-- A weak inverse that can saturate at the two ends of its domain. -/
def IsClippedInverseAt (μ : ℝ → ℝ) (a b x : ℝ) (q : Icc a b) : Prop :=
  (q.val < b → x ≤ μ q) ∧ (a < q.val → μ q ≤ x)

theorem exists_clippedInverseAt {μ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn μ (Icc a b)) (x : ℝ) :
    ∃ q, IsClippedInverseAt μ a b x q := by
  by_cases hx : x ≤ μ a
  · exact ⟨⟨a, left_mem_Icc.2 hab⟩, (fun _ ↦ hx), fun h ↦ False.elim (lt_irrefl _ h)⟩
  by_cases hy : μ b ≤ x
  · exact ⟨⟨b, right_mem_Icc.2 hab⟩, (fun h ↦ False.elim (lt_irrefl _ h)), fun _ ↦ hy⟩
  obtain ⟨q, hq, he⟩ := intermediate_value_Icc hab hcont
    (show x ∈ Icc (μ a) (μ b) from ⟨le_of_lt (not_le.mp hx), le_of_lt (not_le.mp hy)⟩)
  exact ⟨⟨q, hq⟩, (fun _ ↦ he.ge), fun _ ↦ he.le⟩

noncomputable def clippedInverse {μ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn μ (Icc a b)) (x : ℝ) : Icc a b :=
  (exists_clippedInverseAt hab hcont x).choose

theorem clippedInverse_spec {μ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn μ (Icc a b)) (x : ℝ) :
    IsClippedInverseAt μ a b x (clippedInverse hab hcont x) :=
  (exists_clippedInverseAt hab hcont x).choose_spec

def LowerSlope (μ : ℝ → ℝ) (a b L : ℝ) : Prop :=
  ∀ ⦃s t⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t → L * (t - s) ≤ μ t - μ s

theorem clippedInverse_sub_le {μ ν : ℝ → ℝ} {a b L D x y : ℝ}
    {q p : Icc a b} (hL : 0 < L) (hD : 0 ≤ D)
    (hμ : LowerSlope μ a b L) (hclose : ∀ t ∈ Icc a b, dist (μ t) (ν t) ≤ D)
    (hq : IsClippedInverseAt μ a b x q) (hp : IsClippedInverseAt ν a b y p) :
    L * (p.val - q.val) ≤ dist x y + D := by
  by_cases hlt : q.val < p.val
  · have hqx : x ≤ μ q := hq.1 (hlt.trans_le p.property.2)
    have hpy : ν p ≤ y := hp.2 (q.property.1.trans_lt hlt)
    have hdist := hclose p p.property
    rw [Real.dist_eq] at hdist ⊢
    have ht := hμ q.property p.property hlt.le
    have htd := (abs_le.mp hdist).2
    have hxy := neg_abs_le (x - y)
    linarith
  · have hqp : p.val - q.val ≤ 0 := sub_nonpos.mpr (not_lt.mp hlt)
    have hpq := mul_nonpos_of_nonneg_of_nonpos hL.le hqp
    exact hpq.trans (add_nonneg dist_nonneg hD)

theorem clippedInverse_dist_le {μ ν : ℝ → ℝ} {a b L D x y : ℝ}
    {q p : Icc a b} (hL : 0 < L) (hD : 0 ≤ D)
    (hμ : LowerSlope μ a b L) (hν : LowerSlope ν a b L)
    (hclose : ∀ t ∈ Icc a b, dist (μ t) (ν t) ≤ D)
    (hq : IsClippedInverseAt μ a b x q) (hp : IsClippedInverseAt ν a b y p) :
    dist q p ≤ (dist x y + D) / L := by
  have h₁ := clippedInverse_sub_le hL hD hμ hclose hq hp
  have h₂ := clippedInverse_sub_le hL hD hν
    (fun t ht ↦ (dist_comm (ν t) (μ t)) ▸ hclose t ht) hp hq
  rw [dist_comm y x] at h₂
  change dist q.val p.val ≤ _
  rw [Real.dist_eq, abs_le]
  constructor
  · have hh : p.val - q.val ≤ (dist x y + D) / L :=
      (le_div_iff₀ hL).2 (by simpa [mul_comm] using h₁)
    linarith
  · exact (le_div_iff₀ hL).2 (by simpa [mul_comm] using h₂)

theorem clippedInverse_eq_of_spec {μ : ℝ → ℝ} {a b L x : ℝ}
    {q p : Icc a b} (hL : 0 < L) (hμ : LowerSlope μ a b L)
    (hq : IsClippedInverseAt μ a b x q) (hp : IsClippedInverseAt μ a b x p) : q = p := by
  have hh := clippedInverse_dist_le (D := 0) hL le_rfl hμ hμ (by simp) hq hp
  exact dist_le_zero.mp (by simpa using hh)

theorem clippedInverse_leftInverse {μ : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn μ (Icc a b)) (hL : 0 < L) (hμ : LowerSlope μ a b L)
    (t : Icc a b) : clippedInverse hab hcont (μ t) = t :=
  clippedInverse_eq_of_spec hL hμ (clippedInverse_spec hab hcont _) ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

theorem lipschitzWith_clippedInverse {μ : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn μ (Icc a b)) (hL : 0 < L) (hμ : LowerSlope μ a b L) :
    LipschitzWith ⟨1 / L, by positivity⟩ (clippedInverse hab hcont) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (clippedInverse hab hcont x) (clippedInverse hab hcont y) ≤ (1 / L) * dist x y
  simpa [div_eq_mul_inv, mul_comm] using
    clippedInverse_dist_le (D := 0) hL le_rfl hμ hμ (by simp)
      (clippedInverse_spec hab hcont x) (clippedInverse_spec hab hcont y)

noncomputable def clippedInverseMap {μ : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn μ (Icc a b)) (hL : 0 < L) (hμ : LowerSlope μ a b L) : C(ℝ, Icc a b) :=
  ⟨clippedInverse hab hcont, (lipschitzWith_clippedInverse hab hcont hL hμ).continuous⟩

theorem clippedInverse_neg {μ : ℝ → ℝ} {a L : ℝ} (ha : -a ≤ a)
    (hcont : ContinuousOn μ (Icc (-a) a)) (hL : 0 < L) (hμ : LowerSlope μ (-a) a L)
    (hodd : ∀ t ∈ Icc (-a) a, μ (-t) = -μ t) (x : ℝ) :
    (clippedInverse ha hcont (-x)).val = -(clippedInverse ha hcont x).val := by
  let q := clippedInverse ha hcont x
  let p : Icc (-a) a := ⟨-q.val, ⟨by linarith [q.property.2], by linarith [q.property.1]⟩⟩
  have hq := clippedInverse_spec ha hcont x
  have hp : IsClippedInverseAt μ (-a) a (-x) p := by
    constructor
    · intro hp
      change -q.val < a at hp
      change -x ≤ μ (-q.val)
      rw [hodd q.val q.property]
      have hq' : -a < q.val := by linarith
      exact neg_le_neg (hq.2 hq')
    · intro hp
      change -a < -q.val at hp
      change μ (-q.val) ≤ -x
      rw [hodd q.val q.property]
      have hq' : q.val < a := by linarith
      exact neg_le_neg (hq.1 hq')
  exact congrArg Subtype.val (clippedInverse_eq_of_spec hL hμ (clippedInverse_spec ha hcont (-x)) hp)

end Mo153628

namespace Mo153628

theorem exists_density_eq_of_clipped (ε B : ℝ) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (μ : densities (Neg.neg : ℝ → ℝ) B → ℝ → ℝ)
    (H : densities (Neg.neg : ℝ → ℝ) B → ℝ → ℝ)
    (L Kμ KH Kt : ℝ≥0) (hL : 0 < L) (hK : Kt * (Kμ / L) + KH < 1)
    (hμcont : ∀ f, ContinuousOn (μ f) (Icc (-ε) ε))
    (hμslope : ∀ f, LowerSlope (μ f) (-ε) ε L)
    (hμodd : ∀ f t, t ∈ Icc (-ε) ε → μ f (-t) = - μ f t)
    (hHsymm : ∀ f t, t ∈ Icc (-ε) ε → H f (-t) = H f t)
    (hHrange : ∀ f t, t ∈ Icc (-ε) ε → H f t ∈ Icc 0 B)
    (hμ : ∀ f g t, t ∈ Icc (-ε) ε → dist (μ f t) (μ g t) ≤ Kμ * dist f g)
    (hH : ∀ f g t, t ∈ Icc (-ε) ε → dist (H f t) (H g t) ≤ KH * dist f g)
    (ht : ∀ f, LipschitzOnWith Kt (H f) (Icc (-ε) ε)) :
    ∃ f : densities (Neg.neg : ℝ → ℝ) B, ∀ t ∈ Icc (-ε) ε, f.val (μ f t) = H f t := by
  have hε' : -ε ≤ ε := by linarith
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have h_t (f : densities (Neg.neg : ℝ → ℝ) B) :
      LipschitzWith Kt (fun t : Icc (-ε) ε ↦ H f t) := by
    apply LipschitzWith.of_dist_le_mul
    intro t s
    exact ((lipschitzOnWith_iff_dist_le_mul).1 (ht f)) t t.property s s.property
  let hmap (f : densities (Neg.neg : ℝ → ℝ) B) : C(Icc (-ε) ε, ℝ) :=
    ⟨fun t ↦ H f t, (h_t f).continuous⟩
  let qmap (f : densities (Neg.neg : ℝ → ℝ) B) : C(ℝ, Icc (-ε) ε) :=
    clippedInverseMap hε' (hμcont f) hL' (hμslope f)
  have hs f x : hmap f (qmap f (-x)) = hmap f (qmap f x) := by
    change H f (clippedInverse hε' (hμcont f) (-x)).val =
      H f (clippedInverse hε' (hμcont f) x).val
    rw [clippedInverse_neg hε' (hμcont f) hL' (hμslope f) (hμodd f)]
    exact hHsymm f _ (clippedInverse hε' (hμcont f) x).property
  have hq f g x : dist (qmap f x) (qmap g x) ≤ (↑(Kμ / L) : ℝ) * dist f g := by
    have h := clippedInverse_dist_le (D := Kμ * dist f g) hL' (by positivity)
      (hμslope f) (hμslope g) (fun t ht ↦ hμ f g t ht)
      (clippedInverse_spec hε' (hμcont f) x) (clippedInverse_spec hε' (hμcont g) x)
    change dist (clippedInverse hε' (hμcont f) x) (clippedInverse hε' (hμcont g) x) ≤ _
    convert h using 1
    rw [dist_self, zero_add]
    push_cast
    ring
  obtain ⟨f, hf⟩ := exists_density_fixedPoint Neg.neg B hB qmap hmap hs
    (fun f t ↦ hHrange f t t.property) (Kμ / L) KH Kt hK hq
    (fun f g t ↦ hH f g t t.property) h_t
  refine ⟨f, fun t ht ↦ ?_⟩
  have heq := hf (μ f t)
  change f.val (μ f t) = H f (clippedInverse hε' (hμcont f) (μ f t)).val at heq
  have hr : clippedInverse hε' (hμcont f) (μ f t) = ⟨t, ht⟩ :=
    clippedInverse_leftInverse hε' (hμcont f) hL' (hμslope f) ⟨t, ht⟩
  rwa [hr] at heq

end Mo153628

namespace Mo153628

theorem abs_sub_div_le_of_abs_div_le {a a' b b' c U da db : ℝ}
    (hc : 0 < c) (hb : c ≤ b) (hb' : c ≤ b')
    (ha : |a - a'| ≤ da) (hd : |b - b'| ≤ db)
    (hU : |a' / b'| ≤ U) :
    |a / b - a' / b'| ≤ (da + U * db) / c := by
  have hbpos : 0 < b := hc.trans_le hb
  have hb'pos : 0 < b' := hc.trans_le hb'
  have hU0 : 0 ≤ U := (abs_nonneg _).trans hU
  have hda : 0 ≤ da := (abs_nonneg _).trans ha
  have hdb : 0 ≤ db := (abs_nonneg _).trans hd
  have heq : a / b - a' / b' = ((a - a') - (a' / b') * (b - b')) / b := by
    field_simp
    ring
  rw [heq, abs_div, abs_of_pos hbpos]
  calc
    _ ≤ (|a - a'| + |a' / b'| * |b - b'|) / b := by
      apply div_le_div_of_nonneg_right _ hbpos.le
      rw [← abs_mul]
      simpa [sub_eq_add_neg] using abs_add_le (a - a') (-((a' / b') * (b - b')))
    _ ≤ (da + U * db) / b := by
      apply div_le_div_of_nonneg_right _ hbpos.le
      exact add_le_add ha (mul_le_mul hU hd (abs_nonneg _) hU0)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hc hb

theorem abs_normalized_mean_sub_le {M M' Z Z' c D : ℝ} (hc : 0 < c)
    (hZ : c ≤ Z) (hZ' : c ≤ Z') (hM : |M - M'| ≤ D)
    (hZZ : |Z - Z'| ≤ D) (hmean : |M' / Z'| ≤ 1) :
    |M / Z - M' / Z'| ≤ (2 / c) * D := by
  calc
    _ ≤ (D + 1 * D) / c := abs_sub_div_le_of_abs_div_le hc hZ hZ' hM hZZ hmean
    _ = _ := by ring

theorem abs_normalized_variance_sub_le {M1 M1' M2 M2' Z Z' c U D : ℝ}
    (hc : 0 < c) (hZ : c ≤ Z) (hZ' : c ≤ Z')
    (hM1 : |M1 - M1'| ≤ D) (hM2 : |M2 - M2'| ≤ D) (hZZ : |Z - Z'| ≤ D)
    (hmean : |M1 / Z| ≤ 1) (hmean' : |M1' / Z'| ≤ 1)
    (hsecond' : |M2' / Z'| ≤ U) :
    |(M2 / Z - (M1 / Z)^2) - (M2' / Z' - (M1' / Z')^2)| ≤ ((5 + U) / c) * D := by
  have hmeans := abs_normalized_mean_sub_le hc hZ hZ' hM1 hZZ hmean'
  have hseconds := abs_sub_div_le_of_abs_div_le hc hZ hZ' hM2 hZZ hsecond'
  have hsum : |M1 / Z + M1' / Z'| ≤ 2 := by
    linarith [abs_add_le (M1 / Z) (M1' / Z')]
  have hsquares : |(M1 / Z)^2 - (M1' / Z')^2| ≤ ((2 / c) * D) * 2 := by
    rw [sq_sub_sq, abs_mul]
    have h := mul_le_mul hsum hmeans (abs_nonneg _) (show (0 : ℝ) ≤ 2 by norm_num)
    exact mul_comm (2 : ℝ) ((2 / c) * D) ▸ h
  calc
    _ = |(M2 / Z - M2' / Z') - ((M1 / Z)^2 - (M1' / Z')^2)| := by ring_nf
    _ ≤ |M2 / Z - M2' / Z'| + |(M1 / Z)^2 - (M1' / Z')^2| := by
      rw [sub_eq_add_neg (M2 / Z - M2' / Z') ((M1 / Z)^2 - (M1' / Z')^2)]
      simpa only [abs_neg] using
        abs_add_le (M2 / Z - M2' / Z') (-((M1 / Z)^2 - (M1' / Z')^2))
    _ ≤ (D + U * D) / c + ((2 / c) * D) * 2 := add_le_add hseconds hsquares
    _ = _ := by ring

theorem abs_sub_div_le_of_pos_lower {N N' V V' L K dN dV : ℝ}
    (hL : 0 < L) (hV : L ≤ V) (hV' : L ≤ V')
    (hN' : |N'| ≤ K) (hdN : |N - N'| ≤ dN) (hdV : |V - V'| ≤ dV) :
    |N / V - N' / V'| ≤ dN / L + K * dV / L^2 := by
  have hNV : |N' / V'| ≤ K / L := by
    rw [abs_div, abs_of_pos (hL.trans_le hV')]
    exact (div_le_div_of_nonneg_right hN' (hL.trans_le hV').le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans hN') hL hV')
  calc
    _ ≤ (dN + K / L * dV) / L := abs_sub_div_le_of_abs_div_le hL hV hV' hdN hdV hNV
    _ = _ := by ring

theorem abs_exp_sub_exp_le_upper {x y M : ℝ} (hx : x ≤ M) (hy : y ≤ M) :
    |Real.exp x - Real.exp y| ≤ Real.exp M * |x - y| := by
  have h := (convex_Iic M).norm_image_sub_le_of_norm_deriv_le
    (f := Real.exp) (fun z _ => (Real.hasDerivAt_exp z).differentiableAt)
    (fun z hz => by
      rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]
      exact Real.exp_le_exp.mpr hz) hy hx
  simpa only [Real.norm_eq_abs] using h

theorem abs_mul_sub_mul_le {x x' y y' A B dx dy : ℝ}
    (hx : |x| ≤ A) (hy' : |y'| ≤ B) (hdx : |x - x'| ≤ dx) (hdy : |y - y'| ≤ dy) :
    |x * y - x' * y'| ≤ A * dy + B * dx := by
  have heq : x * y - x' * y' = x * (y - y') + y' * (x - x') := by ring
  rw [heq]
  calc
    _ ≤ |x * (y - y')| + |y' * (x - x')| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hx hdy (abs_nonneg _) ((abs_nonneg _).trans hx))
        (mul_le_mul hy' hdx (abs_nonneg _) ((abs_nonneg _).trans hy'))

theorem abs_weighted_J_le {t μ J K : ℝ}
    (ht : |t| ≤ 1) (hμ : |μ| ≤ 1) (hJ : |J| ≤ K) :
    |Real.exp (-t * μ) * J| ≤ Real.exp 1 * K := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have htm : -t * μ ≤ 1 := by
    calc
      _ ≤ |-t * μ| := le_abs_self _
      _ = |t| * |μ| := by rw [abs_mul, abs_neg]
      _ ≤ 1 := by nlinarith [mul_le_mul ht hμ (abs_nonneg _) (show (0:ℝ) ≤ 1 by norm_num)]
  exact mul_le_mul (Real.exp_le_exp.mpr htm) hJ (abs_nonneg _) (Real.exp_pos 1).le

theorem abs_weighted_J_sub_le {t t' μ μ' J J' K dt dμ dJ : ℝ}
    (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) (hμ : |μ| ≤ 1) (hμ' : |μ'| ≤ 1)
    (hJ' : |J'| ≤ K)
    (hdt : |t - t'| ≤ dt) (hdμ : |μ - μ'| ≤ dμ) (hdJ : |J - J'| ≤ dJ) :
    |Real.exp (-t * μ) * J - Real.exp (-t' * μ') * J'| ≤
      Real.exp 1 * (dJ + K * (dt + dμ)) := by
  have htm (s m : ℝ) (hs : |s| ≤ 1) (hm : |m| ≤ 1) : -s * m ≤ 1 := by
    calc
      _ ≤ |-s * m| := le_abs_self _
      _ = |s| * |m| := by rw [abs_mul, abs_neg]
      _ ≤ 1 := by nlinarith [mul_le_mul hs hm (abs_nonneg _) (show (0:ℝ) ≤ 1 by norm_num)]
  have hδ : |-t * μ - -t' * μ'| ≤ dt + dμ := by
    calc
      _ = |t * μ - t' * μ'| := by
        rw [show -t * μ - -t' * μ' = -(t * μ - t' * μ') by ring, abs_neg]
      _ ≤ 1 * dμ + 1 * dt := abs_mul_sub_mul_le ht hμ' hdt hdμ
      _ = _ := by ring
  have hexp : |Real.exp (-t * μ) - Real.exp (-t' * μ')| ≤ Real.exp 1 * (dt + dμ) :=
    (abs_exp_sub_exp_le_upper (htm t μ ht hμ) (htm t' μ' ht' hμ')).trans
      (mul_le_mul_of_nonneg_left hδ (Real.exp_pos 1).le)
  have hexp1 : |Real.exp (-t * μ)| ≤ Real.exp 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (htm t μ ht hμ)
  calc
    _ ≤ Real.exp 1 * dJ + K * (Real.exp 1 * (dt + dμ)) :=
      abs_mul_sub_mul_le hexp1 hJ' hexp hdJ
    _ = _ := by ring

theorem abs_fixed_point_ratio_sub_le {t t' μ μ' J J' V V' L K dt dμ dJ dV : ℝ}
    (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) (hμ : |μ| ≤ 1) (hμ' : |μ'| ≤ 1)
    (hJ' : |J'| ≤ K) (hL : 0 < L) (hV : L ≤ V) (hV' : L ≤ V')
    (hdt : |t - t'| ≤ dt) (hdμ : |μ - μ'| ≤ dμ) (hdJ : |J - J'| ≤ dJ)
    (hdV : |V - V'| ≤ dV) :
    |Real.exp (-t * μ) * J / V - Real.exp (-t' * μ') * J' / V'| ≤
      Real.exp 1 * (dJ + K * (dt + dμ)) / L + Real.exp 1 * K * dV / L^2 := by
  apply abs_sub_div_le_of_pos_lower hL hV hV' (abs_weighted_J_le ht' hμ' hJ') _ hdV
  exact abs_weighted_J_sub_le ht ht' hμ hμ' hJ' hdt hdμ hdJ

theorem exists_radius_for_contraction (B K U : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hU : 1 ≤ U) :
    ∃ r ε : ℝ, 0 < r ∧ r < 1 ∧ 0 < ε ∧ ε ≤ 1 ∧
      r * B ≤ 1 ∧ U * ε = r / 2 ∧ 2 * Real.exp 1 * r * K < 1 := by
  let Q := 1 + B + 2 * Real.exp 1 * K
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hden : 0 < 2 * Q := by positivity
  have hU0 : 0 < U := by linarith
  let r := 1 / (2 * Q)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := (div_lt_iff₀ hden).mpr (by
    dsimp [Q]
    nlinarith [mul_nonneg (Real.exp_pos 1).le hK])
  let ε := r / (2 * U)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2 * U)).mpr (by linarith)
  have hrB : r * B ≤ 1 := by
    dsimp only [r]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).2
    dsimp [Q]
    nlinarith [mul_nonneg (Real.exp_pos 1).le hK]
  have hUε : U * ε = r / 2 := by dsimp only [ε]; field_simp
  have hrK : 2 * Real.exp 1 * r * K < 1 := by
    calc
      _ = (2 * Real.exp 1 * K) / (2 * Q) := by dsimp only [r]; ring
      _ < 1 := (div_lt_iff₀ hden).mpr (by
        dsimp [Q]
        nlinarith [mul_nonneg (Real.exp_pos 1).le hK])
  exact ⟨r, ε, hr, hr1, hε, hε1, hrB, hUε, hrK⟩

theorem fixed_point_ratio_density_bound {A L Cμ CV D t μ μ' J J' V V' : ℝ}
    (hA : 0 ≤ A) (hL : 0 < L) (hV : L ≤ V) (hV' : L ≤ V')
    (ht : |t| ≤ 1) (hμ : |μ| ≤ 1) (hμ' : |μ'| ≤ 1) (hJ' : |J'| ≤ 2 * A)
    (hmean : |μ - μ'| ≤ Cμ * D) (hvariance : |V - V'| ≤ CV * D)
    (hJ : |J - J'| ≤ A * |μ - μ'| + 2 * D) :
    |Real.exp (-t * μ) * J / V - Real.exp (-t * μ') * J' / V'| ≤
      (Real.exp 1 * (3 * A * Cμ + 2) / L + 2 * A * Real.exp 1 * CV / L^2) * D := by
  have hj : |J - J'| ≤ A * (Cμ * D) + 2 * D :=
    hJ.trans (add_le_add (mul_le_mul_of_nonneg_left hmean hA) le_rfl)
  calc
    _ ≤ Real.exp 1 * ((A * (Cμ * D) + 2 * D) + (2 * A) * (0 + Cμ * D)) / L +
        Real.exp 1 * (2 * A) * (CV * D) / L^2 :=
      abs_fixed_point_ratio_sub_le ht ht hμ hμ' hJ' hL hV hV'
        (by simp) hmean hj hvariance
    _ = _ := by ring

theorem fixed_point_ratio_parameter_bound {A L U CV t t' μ μ' J J' V V' : ℝ}
    (hA : 0 ≤ A) (hL : 0 < L) (hV : L ≤ V) (hV' : L ≤ V')
    (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) (hμ : |μ| ≤ 1) (hμ' : |μ'| ≤ 1)
    (hJ' : |J'| ≤ 2 * A) (hmean : |μ - μ'| ≤ U * |t - t'|)
    (hvariance : |V - V'| ≤ (A * CV) * |t - t'|)
    (hJ : |J - J'| ≤ A * |μ - μ'| + 2 * A * |t - t'|) :
    |Real.exp (-t * μ) * J / V - Real.exp (-t' * μ') * J' / V'| ≤
      (Real.exp 1 * (3 * A * U + 4 * A) / L + 2 * A^2 * Real.exp 1 * CV / L^2) * |t - t'| := by
  have hj : |J - J'| ≤ A * (U * |t - t'|) + 2 * A * |t - t'| :=
    hJ.trans (add_le_add (mul_le_mul_of_nonneg_left hmean hA) le_rfl)
  calc
    _ ≤ Real.exp 1 * ((A * (U * |t - t'|) + 2 * A * |t - t'|) +
          (2 * A) * (|t - t'| + U * |t - t'|)) / L +
        Real.exp 1 * (2 * A) * ((A * CV) * |t - t'|) / L^2 :=
      abs_fixed_point_ratio_sub_le ht ht' hμ hμ' hJ' hL hV hV' le_rfl hmean hj hvariance
    _ = _ := by ring

end Mo153628

open MeasureTheory ProbabilityTheory Set

namespace Mo153628

theorem abs_tiltVariance_sub_le_parameter {m : Measure ℝ} {a b c U : ℝ} {A : NNReal}
    (hc : 0 < c)
    (ha : ∀ j ≤ 2, Integrable (fun x ↦ |x| ^ j * Real.exp (a * x)) m)
    (hb : ∀ j ≤ 2, Integrable (fun x ↦ |x| ^ j * Real.exp (b * x)) m)
    (hbound : ∀ t ∈ Ioo a b, ∀ j ≤ 3, |rawMoment m j t| ≤ A)
    (hZ : ∀ t ∈ Icc a b, c ≤ rawMoment m 0 t)
    (hmean : ∀ t ∈ Icc a b, |tiltMean m t| ≤ 1)
    (hsecond : ∀ t ∈ Icc a b, |rawMoment m 2 t / rawMoment m 0 t| ≤ U)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    |tiltVariance m s - tiltVariance m t| ≤ (A * ((5 + U) / c)) * |s - t| := by
  have hraw (j : ℕ) (hj : j ≤ 2) : |rawMoment m j s - rawMoment m j t| ≤ A * |s - t| := by
    have hlip := lipschitzOnWith_rawMoment_of_abs_bound j A
      (by simpa using ha 0 (by omega)) (by simpa using hb 0 (by omega))
      (ha j hj) (hb j hj) (fun u hu ↦ hbound u hu (j + 1) (by omega))
    simpa only [Real.dist_eq] using (lipschitzOnWith_iff_dist_le_mul.mp hlip) s hs t ht
  unfold tiltVariance tiltMean
  calc
    _ ≤ ((5 + U) / c) * (A * |s - t|) :=
      abs_normalized_variance_sub_le hc (hZ s hs) (hZ t ht)
        (hraw 1 (by omega)) (hraw 2 (by omega)) (hraw 0 (by omega))
        (hmean s hs) (hmean t ht) (hsecond t ht)
    _ = _ := by ring

end Mo153628

open MeasureTheory Set
open scoped ENNReal BoundedContinuousFunction

namespace Mo153628Tail

theorem tailMeasure_envelope_le (δ : ℝ) (j : ℕ) (hj : j ≤ 3) :
    (∫ x, |x| ^ j * Real.exp (δ * |x|) ∂tailMeasure δ) ≤ 1 := by
  rw [tailMeasure, integral_withDensity_eq_integral_toReal_smul (measurable_tail_density δ) (by simp),
    ← integral_tailMajorant]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (tail_nonneg δ _)]
  refine integral_mono ?_ integrable_tailMajorant fun x => tail_mul_exp_pow_le_of_le δ _ j hj x le_rfl
  have hi := tailMeasure_integrable_envelope δ j hj
  rw [tailMeasure, integrable_withDensity_iff_integrable_smul' (measurable_tail_density δ) (by simp)] at hi
  simpa only [smul_eq_mul, ENNReal.toReal_ofReal (tail_nonneg δ _)] using hi

end Mo153628Tail

namespace Mo153628

theorem integrable_candidate_envelope (δ r : ℝ) (j : ℕ) (hj : j ≤ 3)
    (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) :
    Integrable (fun x : ℝ => |x| ^ j * Real.exp (δ * |x|))
      (Mo153628Tail.tailMeasure δ + central r f) :=
  (Mo153628Tail.tailMeasure_integrable_envelope δ j hj).add_measure
    (integrable_central r f hf (by fun_prop))

theorem central_envelope_le {r δ B : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hδ : δ ≤ 1)
    (j : ℕ) (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B) :
    (∫ x, |x| ^ j * Real.exp (δ * |x|) ∂central r f) ≤ 2 * Real.exp 1 * (r * B) := by
  rw [central_integral r f hf]
  have hB₀ : 0 ≤ B := (hf 0).trans (hB 0)
  have h := norm_setIntegral_le_of_norm_le_const
    (f := fun x : ℝ => |x| ^ j * Real.exp (δ * |x|) * f x)
    (μ := volume) (s := Icc (-r) r) (C := Real.exp 1 * B) measure_Icc_lt_top (by
      intro x hx
      have hx₁ : |x| ≤ 1 := (abs_le.mpr hx).trans hr₁
      have he : Real.exp (δ * |x|) ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        exact (mul_le_mul_of_nonneg_right hδ (abs_nonneg x)).trans (by simpa using hx₁)
      have hpow : |x| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg _) hx₁
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg
        (pow_nonneg (abs_nonneg _) _) (Real.exp_nonneg _)) (hf x))]
      calc
        _ ≤ (1 * Real.exp 1) * B :=
          mul_le_mul (mul_le_mul hpow he (Real.exp_nonneg _) zero_le_one) (hB x) (hf x)
            (by positivity)
        _ = Real.exp 1 * B := by rw [one_mul])
  rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ r - -r),
    Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans_eq (by ring))

theorem candidate_envelope_le {δ r B : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hδ : δ ≤ 1)
    (hrB : r * B ≤ 1) (j : ℕ) (hj : j ≤ 3)
    (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B) :
    (∫ x, |x| ^ j * Real.exp (δ * |x|)
      ∂(Mo153628Tail.tailMeasure δ + central r f)) ≤ 8 := by
  rw [integral_add_measure (Mo153628Tail.tailMeasure_integrable_envelope δ j hj)
    (integrable_central r f hf (by fun_prop))]
  calc
    _ ≤ 1 + 2 * Real.exp 1 * (r * B) := add_le_add
      (Mo153628Tail.tailMeasure_envelope_le δ j hj) (central_envelope_le hr₀ hr₁ hδ j f hf hB)
    _ ≤ 1 + 2 * Real.exp 1 := by
      have hscale := mul_le_mul_of_nonneg_left hrB (show 0 ≤ 2 * Real.exp 1 by positivity)
      linarith
    _ ≤ 8 := by linarith [Real.exp_one_lt_three]

end Mo153628

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Mo153628

noncomputable def deviation (m : Measure ℝ) (t x : ℝ) : ℝ :=
  ∫ y, |y - x| * Real.exp (t * y) ∂m

theorem deviation_neg {m : Measure ℝ}
    (hm : Measure.map (fun y : ℝ => -y) m = m) (t x : ℝ) :
    deviation m (-t) (-x) = deviation m t x := by
  unfold deviation
  have hmap := integral_map_of_stronglyMeasurable
    (μ := m) (φ := fun y : ℝ => -y) (f := fun y => |y - -x| * Real.exp (-t * y))
    (by fun_prop) (by fun_prop)
  rw [hm] at hmap
  rw [hmap]
  apply integral_congr_ae
  filter_upwards with y
  rw [neg_mul_neg, neg_sub_neg, abs_sub_comm]

theorem exp_mul_le_exp_abs {u δ y : ℝ} (hu : u ∈ Icc (-δ) δ) :
    Real.exp (u * y) ≤ Real.exp (δ * |y|) := by
  apply Real.exp_le_exp.mpr
  calc
    u * y ≤ |u * y| := le_abs_self _
    _ = |u| * |y| := abs_mul _ _
    _ ≤ δ * |y| := mul_le_mul_of_nonneg_right (abs_le.mpr hu) (abs_nonneg _)

theorem abs_exp_sub_le {δ t s y : ℝ} (ht : t ∈ Icc (-δ) δ) (hs : s ∈ Icc (-δ) δ) :
    |Real.exp (t * y) - Real.exp (s * y)| ≤ (|y| * Real.exp (δ * |y|)) * |t - s| := by
  have hd (u : ℝ) (_ : u ∈ Icc (-δ) δ) :
      HasDerivWithinAt (fun u => Real.exp (u * y)) (Real.exp (u * y) * y) (Icc (-δ) δ) u := by
    have h := (Real.hasDerivAt_exp (u * y)).comp u ((hasDerivAt_id u).mul_const y)
    simpa only [Function.comp_def, id_eq, one_mul] using h.hasDerivWithinAt
  have hbound (u : ℝ) (hu : u ∈ Icc (-δ) δ) :
      ‖Real.exp (u * y) * y‖ ≤ |y| * Real.exp (δ * |y|) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_left (exp_mul_le_exp_abs hu) (abs_nonneg _)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-δ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound hs ht

theorem integral_exp_mul_dist_le {m : Measure ℝ} {w D : ℝ → ℝ} {δ t s : ℝ}
    (ht : t ∈ Icc (-δ) δ) (hs : s ∈ Icc (-δ) δ)
    (hJt : Integrable (fun y => w y * Real.exp (t * y)) m)
    (hJs : Integrable (fun y => w y * Real.exp (s * y)) m)
    (hD : Integrable D m)
    (hdom : ∀ y : ℝ, |w y| * (|y| * Real.exp (δ * |y|)) ≤ D y) :
    |(∫ y, w y * Real.exp (t * y) ∂m) - (∫ y, w y * Real.exp (s * y) ∂m)| ≤
      (∫ y, D y ∂m) * |t - s| := by
  rw [← integral_sub hJt hJs, ← Real.norm_eq_abs, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (hJt.sub hJs).norm
    (hD.mul_const _) fun y => ?_)
  change ‖w y * Real.exp (t * y) - w y * Real.exp (s * y)‖ ≤ D y * |t - s|
  rw [← mul_sub, Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul_of_nonneg_left (abs_exp_sub_le ht hs) (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hdom y) (abs_nonneg _)

theorem deviation_integrable {m : Measure ℝ} {t : ℝ}
    (hE : Integrable (fun y : ℝ => Real.exp (t * y)) m)
    (hA : Integrable (fun y : ℝ => |y| * Real.exp (t * y)) m) (x : ℝ) :
    Integrable (fun y => |y - x| * Real.exp (t * y)) m := by
  refine (hA.add (hE.const_mul |x|)).mono' (by fun_prop) ?_
  filter_upwards with y
  have htri : |y - x| ≤ |y| + |x| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le y (-x)
  simpa only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _),
    Pi.add_apply, add_mul] using mul_le_mul_of_nonneg_right htri (Real.exp_nonneg (t * y))

theorem deviation_le {m : Measure ℝ} {t : ℝ}
    (hE : Integrable (fun y : ℝ => Real.exp (t * y)) m)
    (hA : Integrable (fun y : ℝ => |y| * Real.exp (t * y)) m) (x : ℝ) :
    deviation m t x ≤ (∫ y, |y| * Real.exp (t * y) ∂m) + |x| * mgf id m t := by
  unfold deviation
  change _ ≤ (∫ y, |y| * Real.exp (t * y) ∂m) + |x| * (∫ y, Real.exp (t * y) ∂m)
  rw [← integral_const_mul, ← integral_add hA (hE.const_mul |x|)]
  exact integral_mono (deviation_integrable hE hA x) (hA.add (hE.const_mul |x|)) fun y => by
    have htri : |y - x| ≤ |y| + |x| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le y (-x)
    simpa only [Pi.add_apply, add_mul] using mul_le_mul_of_nonneg_right htri (Real.exp_nonneg (t * y))

theorem deviation_sub_right_le {m : Measure ℝ} {t : ℝ}
    (hE : Integrable (fun y : ℝ => Real.exp (t * y)) m)
    (hA : Integrable (fun y : ℝ => |y| * Real.exp (t * y)) m) (x z : ℝ) :
    |deviation m t x - deviation m t z| ≤ |x - z| * mgf id m t := by
  unfold deviation
  change _ ≤ |x - z| * (∫ y, Real.exp (t * y) ∂m)
  have hx := deviation_integrable hE hA x
  have hz := deviation_integrable hE hA z
  rw [← integral_sub hx hz, ← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (hx.sub hz).norm
    (hE.const_mul _) fun y => ?_)
  change ‖|y - x| * Real.exp (t * y) - |y - z| * Real.exp (t * y)‖ ≤ |x - z| * Real.exp (t * y)
  rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_right ((abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_)
    (Real.exp_nonneg _)
  rw [show (y - x) - (y - z) = z - x by ring, abs_sub_comm]

theorem deviation_sub_left_le {m : Measure ℝ} {δ t s x r : ℝ}
    (ht : t ∈ Icc (-δ) δ) (hs : s ∈ Icc (-δ) δ) (hx : |x| ≤ r)
    (hE : Integrable (fun y : ℝ => Real.exp (δ * |y|)) m)
    (hA : Integrable (fun y : ℝ => |y| * Real.exp (δ * |y|)) m)
    (hQ : Integrable (fun y : ℝ => |y|^2 * Real.exp (δ * |y|)) m) :
    |deviation m t x - deviation m s x| ≤
      ((∫ y, |y|^2 * Real.exp (δ * |y|) ∂m) + r * (∫ y, |y| * Real.exp (δ * |y|) ∂m)) * |t - s| := by
  have hJ (u : ℝ) (hu : u ∈ Icc (-δ) δ) : Integrable (fun y => |y - x| * Real.exp (u * y)) m := by
    apply deviation_integrable
    · refine hE.mono' (by fun_prop) ?_
      filter_upwards with y
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using exp_mul_le_exp_abs (y := y) hu
    · refine hA.mono' (by fun_prop) ?_
      filter_upwards with y
      simpa only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)] using
        mul_le_mul_of_nonneg_left (exp_mul_le_exp_abs (y := y) hu) (abs_nonneg y)
  let D : ℝ → ℝ := fun y => |y|^2 * Real.exp (δ * |y|) + r * (|y| * Real.exp (δ * |y|))
  have hD : Integrable D m := hQ.add (hA.const_mul r)
  have hdom (y : ℝ) : abs (|y - x|) * (|y| * Real.exp (δ * |y|)) ≤ D y := by
    rw [abs_abs]
    have htri : |y - x| ≤ |y| + r := by
      exact (show |y - x| ≤ |y| + |x| by simpa [sub_eq_add_neg] using abs_add_le y (-x)).trans
        (by gcongr)
    calc
      _ ≤ (|y| + r) * (|y| * Real.exp (δ * |y|)) := by gcongr
      _ = D y := by unfold D; ring
  have hLip := integral_exp_mul_dist_le ht hs (hJ t ht) (hJ s hs) hD hdom
  change |deviation m t x - deviation m s x| ≤ (∫ y, D y ∂m) * |t - s| at hLip
  unfold D at hLip
  rw [integral_add hQ (hA.const_mul r), integral_const_mul] at hLip
  exact hLip

theorem deviation_nonneg {m : Measure ℝ} {t x : ℝ} : 0 ≤ deviation m t x := by
  exact integral_nonneg fun _ => by positivity

end Mo153628

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Interval

namespace Mo153628

theorem moving_cutoff {m : Measure ℝ} [NullSingletonClass m] {f c : ℝ → ℝ} {t v : ℝ}
    (hm : m = volume.withDensity (fun y => ENNReal.ofReal (f y)))
    (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y) (hfc : ContinuousAt f (c t))
    (ht : t ∈ interior (integrableExpSet id m)) (hc : HasDerivAt c v t) :
    HasDerivAt (fun u => ∫ y in Iio (c u), Real.exp (u * y) ∂m)
      ((∫ y in Iio (c t), y * Real.exp (t * y) ∂m) + v * (f (c t) * Real.exp (t * c t))) t := by
  let G : ℝ → ℝ → ℝ := fun u y => f y * Real.exp (u * y)
  let J : ℝ → ℝ → ℝ := fun u q => G u (c t + (c u - c t) * q)
  let A : ℝ → ℝ := fun u => ∫ q in (0 : ℝ)..1, J u q
  have hbase : ContinuousAt (fun p : ℝ × ℝ => f p.2) (t, c t) :=
    ContinuousAt.comp (f := Prod.snd) (g := f) hfc continuousAt_snd
  have hG : ContinuousAt (fun p : ℝ × ℝ => G p.1 p.2) (t, c t) :=
    hbase.mul (by fun_prop)
  have hA : Tendsto A (𝓝 t) (𝓝 (G t (c t))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hG (ε / 2) (by positivity)
    have hu : ∀ᶠ u in 𝓝 t, dist u t < δ := Metric.tendsto_nhds.mp tendsto_id δ hδ
    have hcu : ∀ᶠ u in 𝓝 t, dist (c u) (c t) < δ :=
      Metric.tendsto_nhds.mp hc.continuousAt δ hδ
    filter_upwards [hu, hcu] with u hu hcu
    have hjclose (q : ℝ) (hq : q ∈ Ioc (0 : ℝ) 1) :
        ‖J u q - G t (c t)‖ ≤ ε / 2 := by
      apply le_of_lt
      change dist (G u (c t + (c u - c t) * q)) (G t (c t)) < ε / 2
      apply hclose (x := (u, c t + (c u - c t) * q))
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨hu, ?_⟩
      simp only [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg hq.1.le]
      exact (mul_le_of_le_one_right (abs_nonneg _) hq.2).trans_lt hcu
    have hjInt : IntervalIntegrable (J u) volume (0 : ℝ) 1 := by
      rw [intervalIntegrable_iff, uIoc_of_le zero_le_one]
      refine (integrableOn_const (C := ‖G t (c t)‖ + ε / 2) (by simp)).mono' ?_ ?_
      · apply Measurable.aestronglyMeasurable
        exact (hf.comp (by fun_prop)).mul (by fun_prop)
      · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
          with q hq
        exact (norm_le_norm_sub_add (J u q) (G t (c t))).trans (by linarith [hjclose q hq])
    rw [Real.dist_eq, ← Real.norm_eq_abs]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun q => J u q - G t (c t)) (a := 0) (b := 1)
      (by simpa only [uIoc_of_le zero_le_one] using hjclose)
    rw [intervalIntegral.integral_sub hjInt intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul, abs_one, mul_one] at hbound
    exact hbound.trans_lt (by linarith)
  let R : ℝ → ℝ := fun u => (c u - c t) * A u
  have hR : HasDerivAt R (v * G t (c t)) t := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (hc.tendsto_slope.mul (hA.mono_left inf_le_left)).congr' (Eventually.of_forall ?_)
    intro u
    simp only [R, slope_def_field, sub_self, zero_mul, sub_zero]
    ring
  have ht' : t ∈ interior (integrableExpSet id (m.restrict (Iio (c t)))) := by
    apply interior_mono _ ht
    intro u hu
    exact (integrable_of_mem_integrableExpSet hu).mono_measure Measure.restrict_le_self
  have hfixed : HasDerivAt (fun u => ∫ y in Iio (c t), Real.exp (u * y) ∂m)
      (∫ y in Iio (c t), y * Real.exp (t * y) ∂m) t := by
    simpa using hasDerivAt_integral_pow_mul_exp_real ht' 0
  refine (hfixed.add hR).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_interior.eventually_mem ht] with u hu
  have hint : Integrable (fun y : ℝ => Real.exp (u * y)) m :=
    integrable_of_mem_integrableExpSet (interior_subset hu)
  change (∫ y in Iio (c u), Real.exp (u * y) ∂m) =
    (∫ y in Iio (c t), Real.exp (u * y) ∂m) + R u
  rw [← sub_eq_iff_eq_add',
    intervalIntegral.integral_Iio_sub_Iio' hint.integrableOn hint.integrableOn]
  have hvol : (∫ y in c t..c u, Real.exp (u * y) ∂m) = ∫ y in c t..c u, G u y := by
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc,
      intervalIntegral.intervalIntegral_eq_integral_uIoc, hm,
      setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hf.ennreal_ofReal.aemeasurable
        (by simp) _ measurableSet_uIoc]
    simp only [ENNReal.toReal_ofReal (hf0 _), smul_eq_mul, G]
  rw [hvol]
  have hsubst := intervalIntegral.smul_integral_comp_add_mul
    (a := 0) (b := 1) (G u) (c u - c t) (c t)
  have huend : c t + (c u - c t) = c u := by ring
  simpa only [smul_eq_mul, mul_zero, mul_one, add_zero, huend, R, A, J] using hsubst.symm

theorem median_of_balance {m : Measure ℝ} [NullSingletonClass m] {f c v : ℝ → ℝ} {δ : ℝ}
    (hm : m = volume.withDensity (fun y => ENNReal.ofReal (f y))) (hm0 : m ≠ 0)
    (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y)
    (hδ : 0 < δ) (hdomain : Ioo (-δ) δ ⊆ interior (integrableExpSet id m))
    (hfc : ∀ t ∈ Ioo (-δ) δ, ContinuousAt f (c t))
    (hc : ∀ t ∈ Ioo (-δ) δ, HasDerivAt c (v t) t)
    (hmean : ∀ t ∈ Ioo (-δ) δ,
      c t = (∫ y, y * Real.exp (t * y) ∂m) / mgf id m t)
    (hbal : ∀ t ∈ Ioo (-δ) δ,
      v t * (f (c t) * Real.exp (t * c t)) = ∫ y in Iio (c t), (c t - y) * Real.exp (t * y) ∂m)
    (hzero : (∫ y in Iio (c 0), Real.exp ((0 : ℝ) * y) ∂m) / mgf id m 0 = 1 / 2) :
      ∀ t ∈ Ioo (-δ) δ, (∫ y in Iio (c t), Real.exp (t * y) ∂m) / mgf id m t = 1 / 2 := by
  let I : ℝ → ℝ := fun t => ∫ y in Iio (c t), Real.exp (t * y) ∂m
  let F : ℝ → ℝ := fun t => I t / mgf id m t
  have hDF : ∀ t ∈ Ioo (-δ) δ, HasDerivAt F 0 t := by
    intro t ht
    have hti := hdomain ht
    have hE : Integrable (fun y : ℝ => Real.exp (t * y)) m :=
      integrable_of_mem_integrableExpSet (interior_subset hti)
    have hY : Integrable (fun y : ℝ => y * Real.exp (t * y)) m := by
      simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet hti 1
    have hmpos := mgf_pos' (X := id) hm0 hE
    have hD := moving_cutoff hm hf hf0 (hfc t ht) hti (hc t ht)
    have hBal := hbal t ht
    simp_rw [sub_mul] at hBal
    rw [integral_sub ((hE.const_mul _).integrableOn) hY.integrableOn, integral_const_mul] at hBal
    have hD' : HasDerivAt I (c t * I t) t := by
      convert hD using 1
      dsimp [I]
      linarith [hBal]
    have hmeanmul := (eq_div_iff hmpos.ne').mp (hmean t ht)
    have hderivzero : (c t * I t * mgf id m t -
        I t * (∫ y, y * Real.exp (t * y) ∂m)) / (mgf id m t)^2 = 0 := by
      rw [← hmeanmul]
      ring
    have hDquot := hD'.fun_div (hasDerivAt_mgf hti) hmpos.ne'
    simpa only [id_eq, hderivzero] using hDquot
  intro t ht
  have hconst : F t = F 0 := isOpen_Ioo.is_const_of_deriv_eq_zero
    isPreconnected_Ioo
    (fun t ht => (hDF t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hDF t ht).deriv) ht ⟨by linarith, hδ⟩
  exact hconst.trans hzero

theorem integral_centered_left {m : Measure ℝ} {t x : ℝ}
    (hm0 : m ≠ 0) (ht : t ∈ interior (integrableExpSet id m))
    (hmean : x = (∫ y, y * Real.exp (t * y) ∂m) / mgf id m t) :
    (∫ y in Iio x, (x - y) * Real.exp (t * y) ∂m) =
      (∫ y, |y - x| * Real.exp (t * y) ∂m) / 2 := by
  have hE : Integrable (fun y : ℝ => Real.exp (t * y)) m :=
    integrable_of_mem_integrableExpSet (interior_subset ht)
  have hY : Integrable (fun y : ℝ => y * Real.exp (t * y)) m := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht 1
  have hc : Integrable (fun y : ℝ => (y - x) * Real.exp (t * y)) m := by
    rw [show (fun y : ℝ => (y - x) * Real.exp (t * y)) =
        (fun y : ℝ => y * Real.exp (t * y)) - (fun y : ℝ => x * Real.exp (t * y)) by
      funext y; simp only [Pi.sub_apply, sub_mul] ]
    exact hY.sub (hE.const_mul x)
  have ha : Integrable (fun y : ℝ => |y - x| * Real.exp (t * y)) m := by
    simpa only [abs_mul, abs_of_pos (Real.exp_pos _)] using hc.abs
  have hcenter : (∫ y, (y - x) * Real.exp (t * y) ∂m) = 0 := by
    have hmeanmul := (eq_div_iff (mgf_pos' (X := id) hm0 hE).ne').mp hmean
    simp_rw [sub_mul]
    rw [integral_sub hY (hE.const_mul x), integral_const_mul]
    change (∫ y, y * Real.exp (t * y) ∂m) - x * mgf id m t = 0
    linarith
  have hpt : (fun y : ℝ => 2 * (Iio x).indicator (fun z => (x - z) * Real.exp (t * z)) y) =
      fun y => |y - x| * Real.exp (t * y) - (y - x) * Real.exp (t * y) := by
    funext y
    by_cases hy : y < x
    · simp only [indicator_of_mem (show y ∈ Iio x from hy), abs_of_neg (sub_neg.mpr hy)]
      ring
    · simp only [indicator_of_notMem (show y ∉ Iio x from hy), mul_zero, abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hy)),
        sub_self]
  have hkey := congrArg (fun g : ℝ → ℝ => ∫ y, g y ∂m) hpt
  rw [integral_const_mul, integral_indicator measurableSet_Iio, integral_sub ha hc,
    hcenter, sub_zero] at hkey
  linarith

theorem median_of_fixed_point {m : Measure ℝ} [NullSingletonClass m]
    {f c v : ℝ → ℝ} {δ : ℝ}
    (hm : m = volume.withDensity (fun y => ENNReal.ofReal (f y))) (hm0 : m ≠ 0)
    (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y)
    (hδ : 0 < δ) (hdomain : Ioo (-δ) δ ⊆ interior (integrableExpSet id m))
    (hfc : ∀ t ∈ Ioo (-δ) δ, ContinuousAt f (c t))
    (hc : ∀ t ∈ Ioo (-δ) δ, HasDerivAt c (v t) t)
    (hmean : ∀ t ∈ Ioo (-δ) δ,
      c t = (∫ y, y * Real.exp (t * y) ∂m) / mgf id m t)
    (hv : ∀ t ∈ Ioo (-δ) δ, v t ≠ 0)
    (hfix : ∀ t ∈ Ioo (-δ) δ, f (c t) =
      Real.exp (-t * c t) * (∫ y, |y - c t| * Real.exp (t * y) ∂m) / (2 * v t))
    (hzero : (∫ y in Iio (c 0), Real.exp ((0 : ℝ) * y) ∂m) / mgf id m 0 = 1 / 2) :
    ∀ t ∈ Ioo (-δ) δ, (∫ y in Iio (c t), Real.exp (t * y) ∂m) / mgf id m t = 1 / 2 := by
  refine median_of_balance hm hm0 hf hf0 hδ hdomain hfc hc hmean ?_ hzero
  intro t ht
  rw [integral_centered_left hm0 (hdomain ht) (hmean t ht), hfix t ht]
  have he : Real.exp (-t * c t) * Real.exp (t * c t) = 1 := by
    rw [← Real.exp_add, show -t * c t + t * c t = 0 by ring, Real.exp_zero]
  calc
    _ = ((∫ y, |y - c t| * Real.exp (t * y) ∂m) / 2) *
        (Real.exp (-t * c t) * Real.exp (t * c t)) := by
      field_simp [hv t ht]
    _ = _ := by rw [he, mul_one]

end Mo153628

open MeasureTheory ProbabilityTheory Set

namespace Mo153628

open OMA.S_mo_153628 (laplace k P)

lemma laplace_ne_top_iff {m : Measure ℝ} {t : ℝ} :
    laplace m t ≠ ⊤ ↔ Integrable (fun x : ℝ ↦ Real.exp (t * x)) m := by
  unfold laplace
  simpa only [mul_comm t] using
    (lintegral_ofReal_ne_top_iff_integrable
      (μ := m) (f := fun x ↦ Real.exp (t * x))
      (by fun_prop) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le))

lemma laplace_eq_ofReal_mgf {m : Measure ℝ} {t : ℝ}
    (ht : Integrable (fun x : ℝ ↦ Real.exp (t * x)) m) :
    laplace m t = ENNReal.ofReal (mgf id m t) := by
  unfold laplace mgf
  simp only [id_eq, mul_comm _ t]
  exact (ofReal_integral_eq_lintegral_ofReal ht
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm

lemma k_eq_cgf {m : Measure ℝ} {t : ℝ}
    (ht : Integrable (fun x : ℝ ↦ Real.exp (t * x)) m) : k m t = cgf id m t := by
  rw [k, laplace_eq_ofReal_mgf ht, ENNReal.toReal_ofReal (mgf_nonneg (X := id) (μ := m) (t := t)), cgf]

lemma deriv_k_eq_deriv_cgf {m : Measure ℝ} {t : ℝ}
    (ht : t ∈ interior (integrableExpSet id m)) : deriv (k m) t = deriv (cgf id m) t := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [isOpen_interior.mem_nhds ht] with u hu
  have hmem : u ∈ integrableExpSet id m := interior_subset hu
  exact k_eq_cgf hmem

lemma P_eq_tilted {m : Measure ℝ} {t : ℝ}
    (ht : Integrable (fun x : ℝ ↦ Real.exp (t * x)) m) :
    P m t = m.tilted (fun x ↦ t * x) := by
  ext s hs
  change P m t s = (m.tilted (fun x ↦ t * id x)) s
  rw [P, withDensity_apply _ hs, tilted_mul_apply_cgf' (X := id) hs ht, k_eq_cgf ht]
  simp only [id_eq, mul_comm t]

lemma P_apply_eq_ofReal_ratio {m : Measure ℝ} {t : ℝ}
    (ht : Integrable (fun x : ℝ ↦ Real.exp (t * x)) m) {s : Set ℝ} (hs : MeasurableSet s) :
    P m t s = ENNReal.ofReal ((∫ x in s, Real.exp (t * x) ∂m) / mgf id m t) := by
  rw [P_eq_tilted ht]
  change (m.tilted (fun x ↦ t * id x)) s = _
  rw [tilted_mul_apply_eq_ofReal_integral_mgf' (X := id) hs]
  simp only [id_eq, integral_div]

lemma map_neg_withDensity_even {w : ℝ → ℝ}
    (hw : Measurable w) (heven : ∀ x, w (-x) = w x) :
    Measure.map (fun x : ℝ ↦ -x) (volume.withDensity (fun x ↦ ENNReal.ofReal (w x))) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (w x)) := by
  have hn : Measurable (fun x : ℝ ↦ -x) := by fun_prop
  ext s hs
  rw [Measure.map_apply hn hs, withDensity_apply _ (hn hs), withDensity_apply _ hs]
  have hm : Measurable (s.indicator (fun x ↦ ENNReal.ofReal (w x))) :=
    hw.ennreal_ofReal.indicator hs
  rw [← lintegral_indicator (hn hs), ← lintegral_indicator hs,
    ← Measure.map_neg_eq_self (volume : Measure ℝ), lintegral_map hm hn,
    Measure.map_neg_eq_self (volume : Measure ℝ)]
  apply lintegral_congr
  intro x
  by_cases hx : -x ∈ s <;> simp [hx, heven]

lemma even_measure_half {m : Measure ℝ} [IsProbabilityMeasure m] [NullSingletonClass m]
    (hm : Measure.map (fun x : ℝ ↦ -x) m = m) : m (Iio 0) = 1 / 2 := by
  have heq : m (Iio 0) = m (Ioi 0) := by
    have heq := congrArg (fun ν : Measure ℝ ↦ ν (Iio 0)) hm
    rw [Measure.map_apply (by fun_prop) measurableSet_Iio] at heq
    exact heq.symm.trans (congrArg m (by ext x; simp))
  have hsum : m (Iio 0) + m (Ioi 0) = 1 := by
    have hd : Disjoint (Iio (0 : ℝ)) (Ioi 0) := by
      rw [Set.disjoint_left]
      intro x hx hy
      exact (not_lt_of_ge (le_of_lt (show x < 0 from hx))) (show 0 < x from hy)
    rw [← measure_union hd measurableSet_Ioi,
      Iio_union_Ioi, measure_compl (measurableSet_singleton _) (by simp), measure_singleton, tsub_zero,
      measure_univ]
  rw [← heq, ← two_mul] at hsum
  exact (ENNReal.eq_div_iff (by norm_num) (by norm_num)).2 hsum

lemma anchor_ratio {m : Measure ℝ} [NullSingletonClass m] (hm0 : m ≠ 0)
    (h0 : Integrable (fun x : ℝ ↦ Real.exp ((0 : ℝ) * x)) m)
    (hm : Measure.map (fun x : ℝ ↦ -x) m = m) :
    (∫ x in Iio 0, Real.exp ((0 : ℝ) * x) ∂m) / mgf id m 0 = 1 / 2 := by
  have : NeZero m := ⟨hm0⟩
  have : IsProbabilityMeasure (P m 0) := by
    rw [P_eq_tilted h0]
    exact isProbabilityMeasure_tilted h0
  have hP : Measure.map (fun x : ℝ ↦ -x) (P m 0) = P m 0 := by
    unfold P
    simp only [mul_zero, zero_sub, withDensity_const, Measure.map_smul, hm]
  have : NullSingletonClass (P m 0) := by unfold P; infer_instance
  have hhalf := even_measure_half hP
  rw [P_apply_eq_ofReal_ratio h0 measurableSet_Iio] at hhalf
  have hr : 0 ≤ (∫ x in Iio 0, Real.exp ((0 : ℝ) * x) ∂m) / mgf id m 0 := by
    exact div_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) mgf_nonneg
  have heq := congrArg ENNReal.toReal hhalf
  rw [ENNReal.toReal_ofReal hr] at heq
  rw [heq]
  norm_num

lemma P_zero_of_zero {m : Measure ℝ} {s : Set ℝ} (h : m s = 0) (t : ℝ) :
    P m t s = 0 := withDensity_absolutelyContinuous _ _ h

lemma no_gaussian_of_gap (Q : Measure ℝ) {r : ℝ} (hr : r < 1)
    (hgap : Q (Ioo r 1) = 0) :
    ¬ ∃ μ v, v ≠ 0 ∧ Q = gaussianReal μ v := by
  rintro ⟨μ, v, hv, rfl⟩
  have hvol : volume (Ioo r 1) = 0 := gaussianReal_absolutelyContinuous' μ hv hgap
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol
  linarith

lemma refute_from_median_and_gap {m : Measure ℝ} [NullSingletonClass m] {ε r : ℝ}
    (hε : 0 < ε) (hr : r < 1)
    (hfin : ∀ t ∈ Ioo (-ε) ε, Integrable (fun x : ℝ ↦ Real.exp (t * x)) m)
    (hinf : ∀ t, t < -ε ∨ ε < t → laplace m t = ⊤)
    (hmed : ∀ t ∈ Ioo (-ε) ε,
      (∫ x in Iio (deriv (cgf id m) t), Real.exp (t * x) ∂m) / mgf id m t = 1 / 2)
    (hgap : m (Ioo r 1) = 0) :
    ¬ (type_of% @OMA.S_mo_153628.main) := by
  have hinterval : Ioo (-ε) ε ⊆ interior (integrableExpSet id m) :=
    interior_maximal (fun t ht ↦ hfin t ht) isOpen_Ioo
  have hneg : -ε < (0 : ℝ) := by linarith
  intro h
  have hGauss := h m (↑(-ε)) (↑ε) (by exact_mod_cast (show -ε < ε by linarith))
    (fun t ha hb ↦ lt_top_iff_ne_top.2 <| laplace_ne_top_iff.2 <|
      hfin t ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩)
    (fun t ht ↦ hinf t (by exact_mod_cast ht)) inferInstance
    (fun t ha hb ↦ by
      have ht : t ∈ Ioo (-ε) ε := ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩
      rw [deriv_k_eq_deriv_cgf (hinterval ht),
        P_apply_eq_ofReal_ratio (hfin t ht) measurableSet_Iio, hmed t ht]
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num)
    0 (by exact_mod_cast hneg) (by exact_mod_cast hε)
  exact no_gaussian_of_gap _ hr (P_zero_of_zero hgap 0) hGauss

end Mo153628

open MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction

namespace Mo153628

open Mo153628Tail
open OMA.S_mo_153628 (laplace)

noncomputable def candidateDensity (δ r : ℝ) (f : ℝ →ᵇ ℝ) (x : ℝ) : ℝ :=
  tail δ x + (Icc (-r) r).indicator f x

lemma candidateDensity_measurable (δ r : ℝ) (f : ℝ →ᵇ ℝ) :
    Measurable (candidateDensity δ r f) :=
  (measurable_tail δ).add (f.continuous.measurable.indicator measurableSet_Icc)

lemma candidateDensity_nonneg (δ r : ℝ) (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x)
    (x : ℝ) : 0 ≤ candidateDensity δ r f x :=
  add_nonneg (tail_nonneg δ x) (indicator_nonneg (fun y _ ↦ hf y) x)

lemma candidateDensity_eq {δ r : ℝ} (f : ℝ →ᵇ ℝ) (hr : r < 1)
    {x : ℝ} (hx : x ∈ Ioo (-r) r) : candidateDensity δ r f x = f x := by
  have habs : |x| < 1 := (abs_lt.mpr hx).trans hr
  rw [candidateDensity, tail, indicator_of_notMem
    (show x ∉ {z : ℝ | 1 ≤ |z|} from not_le_of_gt habs),
    indicator_of_mem (Ioo_subset_Icc_self hx), zero_add]

lemma candidateDensity_continuousAt {δ r : ℝ} (f : ℝ →ᵇ ℝ) (hr : r < 1)
    {x : ℝ} (hx : x ∈ Ioo (-r) r) : ContinuousAt (candidateDensity δ r f) x := by
  apply f.continuous.continuousAt.congr
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact (candidateDensity_eq f hr hy).symm

lemma candidate_eq_withDensity (δ r : ℝ) (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) :
    candidate δ r f = volume.withDensity (fun x ↦ ENNReal.ofReal (candidateDensity δ r f x)) := by
  have heq : (fun x ↦ ENNReal.ofReal (candidateDensity δ r f x)) =
      (fun x ↦ ENNReal.ofReal (tail δ x)) +
      (fun x ↦ ENNReal.ofReal ((Icc (-r) r).indicator f x)) := by
    funext x
    exact ENNReal.ofReal_add (tail_nonneg δ x) (indicator_nonneg (fun y _ ↦ hf y) x)
  rw [heq, withDensity_add_right _ ((f.continuous.measurable.indicator measurableSet_Icc).ennreal_ofReal)]
  rfl

lemma candidateDensity_even {δ r : ℝ} {f : ℝ →ᵇ ℝ} (hf : ∀ x, f (-x) = f x)
    (x : ℝ) : candidateDensity δ r f (-x) = candidateDensity δ r f x := by
  have hm : -x ∈ Icc (-r) r ↔ x ∈ Icc (-r) r := by
    simp only [mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  simp only [candidateDensity, tail_neg, Set.indicator_apply, hm, hf]

lemma candidate_even {δ r : ℝ} {f : ℝ →ᵇ ℝ} (hf : ∀ x, 0 ≤ f x)
    (hfe : ∀ x, f (-x) = f x) :
    Measure.map (fun x : ℝ ↦ -x) (candidate δ r f) = candidate δ r f := by
  rw [candidate_eq_withDensity δ r f hf]
  exact map_neg_withDensity_even (candidateDensity_measurable δ r f) (candidateDensity_even hfe)

lemma candidate_gap {δ r : ℝ} {f : ℝ →ᵇ ℝ} (hr : 0 ≤ r) :
    candidate δ r f (Ioo r 1) = 0 := by
  have htail : tailMeasure δ (Ioo r 1) = 0 := by
    apply le_antisymm _ bot_le
    change tailMeasure δ (Ioo r 1) ≤ 0
    rw [← tailMeasure_gap δ]
    exact measure_mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hcore : central r f (Ioo r 1) = 0 :=
    central_apply_null _ _ measurableSet_Ioo (Set.disjoint_left.mpr fun _ hx hy ↦
      (not_lt_of_ge hx.2) hy.1)
  simp only [candidate, Measure.add_apply, htail, hcore, add_zero]

lemma candidate_laplace_top {δ r : ℝ} {f : ℝ →ᵇ ℝ} {t : ℝ} (ht : δ < |t|) :
    laplace (candidate δ r f) t = ⊤ := by
  unfold laplace candidate
  rw [lintegral_add_measure, tailMeasure_laplace_top δ t ht, top_add]

lemma candidate_ne_zero {δ r : ℝ} {f : ℝ →ᵇ ℝ} (hδ : 0 < δ) :
    candidate δ r f ≠ 0 := by
  intro h
  have he := candidate_laplace_top (r := r) (f := f) (t := δ + 1)
    (show δ < |δ + 1| by rw [abs_of_pos (by linarith)]; linarith)
  rw [h, laplace, lintegral_zero_measure] at he
  exact ENNReal.zero_ne_top he

end Mo153628

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Mo153628

private noncomputable abbrev expOne : ℝ := Real.exp 1
private noncomputable abbrev momentBound : ℝ := (8 : ℝ)
private noncomputable abbrev minimumMass : ℝ := (Real.exp (-1) / 64)
private noncomputable abbrev varianceUpper : ℝ := (momentBound / minimumMass)
private noncomputable abbrev varianceLower : ℝ := (minimumMass / momentBound)
private noncomputable abbrev densityBound : ℝ := (2 * momentBound * expOne / varianceLower)
private noncomputable abbrev meanSensitivity : ℝ := (2 / minimumMass)
private noncomputable abbrev varianceSensitivity : ℝ := ((5 + varianceUpper) / minimumMass)
private noncomputable abbrev densitySensitivity : ℝ := (expOne * (3 * momentBound * meanSensitivity + 2) / varianceLower + 2 * momentBound * expOne * varianceSensitivity / varianceLower ^ 2)
private noncomputable abbrev parameterSensitivity : ℝ := (expOne * (3 * momentBound * varianceUpper + 4 * momentBound) / varianceLower + 2 * momentBound ^ 2 * expOne * varianceSensitivity / varianceLower ^ 2)

private lemma eps_scale :
    ∃ r ε : ℝ, 0 < r ∧ r < 1 ∧ 0 < ε ∧ ε ≤ 1/4 ∧ r * densityBound ≤ 1 ∧ varianceUpper * ε = r / 2 ∧
      2 * expOne * r * (densitySensitivity + parameterSensitivity * meanSensitivity / varianceLower) < 1 := by
  have hc : 0 < minimumMass := by positivity
  have hc1 : minimumMass ≤ 1 := by
    have he : Real.exp (-1 : ℝ) ≤ 1 :=
      (Real.exp_le_exp.mpr (by norm_num : (-1 : ℝ) ≤ 0)).trans_eq Real.exp_zero
    change Real.exp (-1) / 64 ≤ 1
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 64)).2 (by linarith)
  have hu : 2 ≤ varianceUpper := (le_div_iff₀ hc).2 (by linarith)
  obtain ⟨r, ε, hr, hr1, hε, _, hrB, hεr, hK⟩ :=
    exists_radius_for_contraction densityBound (densitySensitivity + parameterSensitivity * meanSensitivity / varianceLower) varianceUpper
      (by positivity) (by positivity) (by linarith)
  refine ⟨r, ε, hr, hr1, hε, ?_, hrB, hεr, hK⟩
  have h := mul_le_mul_of_nonneg_right hu hε.le
  rw [hεr] at h
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2 (by linarith only [h, hr1])

private lemma deviation_half_density_bound
    {m n : Measure ℝ} {t x z D Z : ℝ}
    (hE : Integrable (fun y : ℝ ↦ Real.exp (t*y)) m)
    (hA : Integrable (fun y : ℝ ↦ |y| *Real.exp (t*y)) m)
    (hZ : mgf id m t ≤ Z) (hD : |deviation m t z - deviation n t z| ≤ 2 * D) :
    |deviation m t x / 2 - deviation n t z / 2| ≤ Z * |x - z| + 2 * D := by
  have hD0 : 0 ≤ D := by linarith [abs_nonneg (deviation m t z - deviation n t z)]
  have hM0 : 0 ≤ Z := mgf_nonneg.trans hZ
  have hX := (deviation_sub_right_le hE hA x z).trans
    (mul_le_mul_of_nonneg_left hZ (abs_nonneg _))
  have hsum : |deviation m t x - deviation n t z| ≤ |x - z| * Z + 2 * D :=
    (abs_sub_le _ _ _).trans (add_le_add hX hD)
  rw [← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hprod := mul_nonneg hM0 (abs_nonneg (x-z))
  nlinarith

private lemma deviation_half_parameter_bound {m : Measure ℝ} {δ t s x z Z : ℝ}
    (ht : t ∈ Icc (-δ) δ) (hs : s ∈ Icc (-δ) δ) (hz : |z| ≤ 1)
    (hEt : Integrable (fun y : ℝ ↦ Real.exp (t*y)) m)
    (hAt : Integrable (fun y : ℝ ↦ |y| *Real.exp (t*y)) m)
    (hZ : mgf id m t ≤ Z) (hZ0 : 0 ≤ Z)
    (hE : Integrable (fun y : ℝ ↦ Real.exp (δ * |y|)) m)
    (hA : Integrable (fun y : ℝ ↦ |y| * Real.exp (δ * |y|)) m)
    (hQ : Integrable (fun y : ℝ ↦ |y|^2 * Real.exp (δ * |y|)) m)
    (hA_le : (∫ y, |y| * Real.exp (δ * |y|) ∂m) ≤ Z)
    (hQ_le : (∫ y, |y|^2 * Real.exp (δ * |y|) ∂m) ≤ Z) :
    |deviation m t x / 2 - deviation m s z / 2| ≤ Z * |x - z| + 2 * Z * |t-s| := by
  have hX := (deviation_sub_right_le hEt hAt x z).trans
    (mul_le_mul_of_nonneg_left hZ (abs_nonneg _))
  have hT := (deviation_sub_left_le ht hs hz hE hA hQ).trans (show _ ≤ 4 * Z * |t-s| by
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith)
  have hsum : |deviation m t x - deviation m s z| ≤ |x-z| * Z + 4 * Z * |t-s| :=
    (abs_sub_le _ _ _).trans (add_le_add hX hT)
  rw [← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [mul_nonneg hZ0 (abs_nonneg (x-z))]

private lemma halfDeviation_range {m : Measure ℝ} {t x Z : ℝ} (hx : |x| ≤ 1)
    (hE : Integrable (fun y : ℝ ↦ Real.exp (t*y)) m)
    (hA : Integrable (fun y : ℝ ↦ |y| *Real.exp (t*y)) m)
    (hZ : mgf id m t ≤ Z)
    (habs : (∫ y, |y| * Real.exp (t*y) ∂m) ≤ Z) :
    0 ≤ deviation m t x / 2 ∧ deviation m t x / 2 ≤ Z := by
  have hnon : 0 ≤ deviation m t x := integral_nonneg (fun _ ↦ by positivity)
  have he := (deviation_le hE hA x).trans <| add_le_add habs
    ((mul_le_mul_of_nonneg_left hZ (abs_nonneg _)).trans
      (mul_le_of_le_one_left (mgf_nonneg.trans hZ) hx))
  constructor <;> linarith

private lemma mean_distance_of_slope {μ : ℝ → ℝ} {ε V : ℝ}
    (hslope : ∀ s ∈ Icc (-ε) ε, ∀ t ∈ Icc (-ε) ε, s ≤ t →
      (0 : ℝ) ≤ μ t - μ s ∧ μ t - μ s ≤ V * (t-s))
    {t s : ℝ} (ht : t ∈ Icc (-ε) ε) (hs : s ∈ Icc (-ε) ε) :
    |μ t - μ s| ≤ V * |t-s| := by
  rcases le_total s t with h | h
  · have hd := hslope s hs t ht h
    rw [abs_of_nonneg hd.1, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hd.2
  · rw [abs_sub_comm (μ t), abs_sub_comm t]
    have hd := hslope t ht s hs h
    rw [abs_of_nonneg hd.1, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hd.2


set_option maxHeartbeats 2000000 in
private lemma exists_candidate_balance :
    ∃ r ε : ℝ, 0 < r ∧ r < 1 ∧ 0 < ε ∧ ε ≤ 1/4 ∧ r * densityBound ≤ 1 ∧
      ∃ f : ℝ →ᵇ ℝ,
        (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ densityBound) ∧ (∀ x, f (-x) = f x) ∧
        ∀ t ∈ Icc (-ε) ε,
          let m := candidate ε r f
          let μ := tiltMean m t
          |μ| ≤ r/2 ∧
            f μ = Real.exp (-t * μ) * (deviation m t μ / 2) / tiltVariance m t := by
  obtain ⟨r, ε, hr, hr1, hε, hε4, hrB, hεr, hK⟩ := eps_scale
  have hc : 0 < minimumMass := by positivity
  have hL : 0 < varianceLower := by positivity
  have hU : 0 ≤ varianceUpper := by positivity
  have hB : 0 ≤ densityBound := by positivity
  have heps : -ε ≤ ε := by linarith
  have ht1 : ∀ t ∈ Icc (-ε) ε, |t| ≤ 1 := fun t ht ↦ (abs_le.mpr ht).trans (by linarith)
  let F := ↥(densities (Neg.neg : ℝ → ℝ) densityBound)
  let m (f : F) := candidate ε r f.val
  let μ (f : F) := tiltMean (m f)
  let V (f : F) := tiltVariance (m f)
  let J (f : F) (t : ℝ) := deviation (m f) t (μ f t) / 2
  let H (f : F) (t : ℝ) := Real.exp (-t * μ f t) * J f t / V f t
  have hf0 (f : F) (x : ℝ) : 0 ≤ f.val x := (f.property x).1.1
  have hfB (f : F) (x : ℝ) : f.val x ≤ densityBound := (f.property x).1.2
  have hfe (f : F) (x : ℝ) : f.val (-x) = f.val x := (f.property x).2
  have hm0 (f : F) : m f ≠ 0 := candidate_ne_zero hε
  have hsymm (f : F) : Measure.map (fun x : ℝ ↦ -x) (m f) = m f :=
    candidate_even (hf0 f) (hfe f)
  have habs (f : F) (t : ℝ) (ht : t ∈ Icc (-ε) ε) (j : ℕ) (hj : j ≤ 3) :
      Integrable (fun x ↦ |x| ^ j * Real.exp (t * x)) (m f) :=
    candidate_abs_moment_integrable (abs_le.mpr ht) hj f.val (hf0 f)
  have habs_le (f : F) (t : ℝ) (ht : t ∈ Icc (-ε) ε) (j : ℕ) (hj : j ≤ 3) :
      (∫ x, |x| ^ j * Real.exp (t * x) ∂(m f)) ≤ momentBound :=
    candidate_abs_moment_le hε4 (abs_le.mpr ht) hr.le hr1.le hrB hj f.val (hf0 f) (hfB f)
  have hE (f : F) (t : ℝ) (ht : t ∈ Icc (-ε) ε) :
      Integrable (fun x ↦ Real.exp (t * x)) (m f) := by
    simpa using habs f t ht 0 (by norm_num)
  have hA (f : F) (t : ℝ) (ht : t ∈ Icc (-ε) ε) :
      Integrable (fun x ↦ |x| * Real.exp (t * x)) (m f) := by
    simpa using habs f t ht 1 (by norm_num)
  have hA_le (f : F) (t : ℝ) (ht : t ∈ Icc (-ε) ε) :
      (∫ x, |x| * Real.exp (t * x) ∂(m f)) ≤ momentBound := by
    simpa using habs_le f t ht 1 (by norm_num)
  have hraw (f : F) (t : ℝ) (ht : t ∈ Icc (-ε) ε) (j : ℕ) (hj : j ≤ 3) :
      |rawMoment (m f) j t| ≤ momentBound :=
    (abs_rawMoment_le j t).trans (habs_le f t ht j hj)
  have hz_lower (f : F) (t : ℝ) (ht : t ∈ Icc (-ε) ε) :
      minimumMass ≤ rawMoment (m f) 0 t :=
    candidate_rawMoment_zero_lower hε4 (abs_le.mpr ht) f.val (hf0 f)
  have hz_upper (f : F) (t : ℝ) (ht : t ∈ Icc (-ε) ε) : mgf id (m f) t ≤ momentBound := by
    rw [← rawMoment_zero_eq_mgf]
    exact (le_abs_self _).trans (hraw f t ht 0 (by norm_num))
  have hsecond (f : F) (t : ℝ) (ht : t ∈ Icc (-ε) ε) :
      |rawMoment (m f) 2 t / rawMoment (m f) 0 t| ≤ varianceUpper :=
    candidate_secondRatio_abs_le hε4 (abs_le.mpr ht) hr.le hr1.le hrB f.val (hf0 f) (hfB f)
  have hV (f : F) (t : ℝ) (ht : t ∈ Icc (-ε) ε) : varianceLower ≤ V f t ∧ V f t ≤ varianceUpper :=
    candidate_tiltVariance_bounds hε4 (abs_le.mpr ht) hr.le hr1.le hrB f.val (hf0 f) (hfB f)
  have hneg : -ε ∈ Icc (-ε) ε := ⟨le_rfl, heps⟩
  have hpos : ε ∈ Icc (-ε) ε := ⟨heps, le_rfl⟩
  have hzero : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε.le⟩
  have hslope (f : F) := tiltMean_slopeBounds (m := m f) (a := -ε) (b := ε) (hm0 f)
    (fun j hj ↦ habs f _ hneg j (by omega)) (fun j hj ↦ habs f _ hpos j (by omega))
    (fun t ht ↦ hV f t (Ioo_subset_Icc_self ht))
  have hμtime (f : F) (t s : ℝ) (ht : t ∈ Icc (-ε) ε) (hs : s ∈ Icc (-ε) ε) :
      |μ f t - μ f s| ≤ varianceUpper * |t-s| :=
    mean_distance_of_slope
      (fun a ha b hb hab ↦
        ⟨(mul_nonneg hL.le (sub_nonneg.mpr hab)).trans (hslope f a ha b hb hab).1,
          (hslope f a ha b hb hab).2⟩) ht hs
  have hμsmall (f : F) (t : ℝ) (ht : t ∈ Icc (-ε) ε) : |μ f t| ≤ r/2 := by
    have hb := hμtime f t 0 ht hzero
    change |μ f t - tiltMean (m f) 0| ≤ _ at hb
    rw [tiltMean_zero (hsymm f), sub_zero, sub_zero] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left (abs_le.mpr ht) hU).trans_eq hεr)
  have hμone (f : F) (t : ℝ) (ht : t ∈ Icc (-ε) ε) : |μ f t| ≤ 1 :=
    (hμsmall f t ht).trans (by linarith)
  have hJ (f : F) (t : ℝ) (ht : t ∈ Icc (-ε) ε) : 0 ≤ J f t ∧ J f t ≤ momentBound :=
    halfDeviation_range (hμone f t ht) (hE f t ht) (hA f t ht) (hz_upper f t ht) (hA_le f t ht)
  have hJ_abs (f : F) (t : ℝ) (ht : t ∈ Icc (-ε) ε) : |J f t| ≤ 2 * momentBound := by
    rw [abs_of_nonneg (hJ f t ht).1]
    exact (hJ f t ht).2.trans (by norm_num)
  let D (f g : F) := 2 * expOne * r * dist f g
  have hrawDiff (f g : F) (t : ℝ) (ht : t ∈ Icc (-ε) ε) (j : ℕ) (hj : j ≤ 2) :
      |rawMoment (m f) j t - rawMoment (m g) j t| ≤ D f g := by
    exact candidate_rawMoment_distance hε4 hr.le hr1.le (abs_le.mpr ht) (by omega)
      f.val g.val (hf0 f) (hf0 g)
  have hμDiff (f g : F) (t : ℝ) (ht : t ∈ Icc (-ε) ε) :
      |μ f t - μ g t| ≤ meanSensitivity * D f g :=
    abs_normalized_mean_sub_le hc (hz_lower f t ht) (hz_lower g t ht)
      (hrawDiff f g t ht 1 (by norm_num)) (hrawDiff f g t ht 0 (by norm_num)) (hμone g t ht)
  have hVDiff (f g : F) (t : ℝ) (ht : t ∈ Icc (-ε) ε) :
      |V f t - V g t| ≤ varianceSensitivity * D f g :=
    abs_normalized_variance_sub_le hc (hz_lower f t ht) (hz_lower g t ht)
      (hrawDiff f g t ht 1 (by norm_num)) (hrawDiff f g t ht 2 (by norm_num))
      (hrawDiff f g t ht 0 (by norm_num)) (hμone f t ht) (hμone g t ht) (hsecond g t ht)
  have hJDiff (f g : F) (t : ℝ) (ht : t ∈ Icc (-ε) ε) :
      |J f t - J g t| ≤ momentBound * |μ f t - μ g t| + 2 * D f g := by
    apply deviation_half_density_bound (hE f t ht) (hA f t ht) (hz_upper f t ht)
    have htailE : Integrable (fun x ↦ Real.exp (t*x)) (Mo153628Tail.tailMeasure ε) := by
      simpa [mul_comm] using Mo153628Tail.tailMeasure_integrable_pow_exp ε t (abs_le.mpr ht) 0 (by norm_num)
    have htailA : Integrable (fun x ↦ |x| *Real.exp (t*x)) (Mo153628Tail.tailMeasure ε) := by
      simpa [mul_comm t] using Mo153628Tail.tailMeasure_integrable_pow_exp ε t (abs_le.mpr ht) 1 (by norm_num)
    have hb := add_central_deviation_distance (Mo153628Tail.tailMeasure ε) hr.le hr1.le
      (ht1 t ht) (hμone g t ht) (deviation_integrable htailE htailA (μ g t)) f.val g.val
        (hf0 f) (hf0 g)
    change |deviation (m f) t (μ g t) - deviation (m g) t (μ g t)| ≤ _
    refine hb.trans_eq ?_
    change 2 * Real.exp 1 * r * 2 * dist f.val g.val =
      2 * (2 * Real.exp 1 * r * dist f.val g.val)
    ring
  have hJTime (f : F) (t s : ℝ) (ht : t ∈ Icc (-ε) ε) (hs : s ∈ Icc (-ε) ε) :
      |J f t - J f s| ≤ momentBound * |μ f t - μ f s| + 2 * momentBound * |t-s| := by
    apply deviation_half_parameter_bound ht hs (hμone f s hs) (hE f t ht) (hA f t ht)
      (hz_upper f t ht) (by positivity)
    · simpa only [m, candidate, pow_zero, one_mul, pow_one] using integrable_candidate_envelope ε r 0 (by norm_num) f.val (hf0 f)
    · simpa only [m, candidate, pow_zero, one_mul, pow_one] using integrable_candidate_envelope ε r 1 (by norm_num) f.val (hf0 f)
    · exact integrable_candidate_envelope ε r 2 (by norm_num) f.val (hf0 f)
    · simpa only [m, candidate, momentBound, pow_one] using candidate_envelope_le hr.le hr1.le (by linarith : ε ≤ 1) hrB 1 (by norm_num)
        f.val (hf0 f) (hfB f)
    · exact candidate_envelope_le hr.le hr1.le (by linarith : ε ≤ 1) hrB 2 (by norm_num)
        f.val (hf0 f) (hfB f)
  have hVTime (f : F) (t s : ℝ) (ht : t ∈ Icc (-ε) ε) (hs : s ∈ Icc (-ε) ε) :
      |V f t - V f s| ≤ (momentBound * varianceSensitivity) * |t-s| :=
    abs_tiltVariance_sub_le_parameter (A := 8) hc (fun j hj ↦ habs f _ hneg j (by omega))
      (fun j hj ↦ habs f _ hpos j (by omega))
      (fun u hu j hj ↦ hraw f u (Ioo_subset_Icc_self hu) j hj)
      (hz_lower f) (hμone f) (hsecond f) ht hs
  let Kμ : ℝ≥0 := ⟨meanSensitivity * (2 * expOne * r), by positivity⟩
  let KH : ℝ≥0 := ⟨densitySensitivity * (2 * expOne * r), by positivity⟩
  let Kt : ℝ≥0 := ⟨parameterSensitivity, by positivity⟩
  let vLower : ℝ≥0 := ⟨varianceLower, hL.le⟩
  have hcontract : Kt * (Kμ / vLower) + KH < 1 := by
    change parameterSensitivity * (meanSensitivity * (2 * expOne * r) / varianceLower) +
      densitySensitivity * (2 * expOne * r) < 1
    convert hK using 1
    ring
  have hHr (f : F) (t : ℝ) (ht : t ∈ Icc (-ε) ε) : H f t ∈ Icc 0 densityBound := by
    have hz := (hJ f t ht).1
    have hVp := hL.trans_le (hV f t ht).1
    refine ⟨by dsimp [H]; positivity, ?_⟩
    have hN := abs_weighted_J_le (ht1 t ht) (hμone f t ht) (hJ_abs f t ht)
    have hN' := (le_abs_self _).trans hN
    change Real.exp (-t * μ f t) * J f t / V f t ≤ _
    calc
      _ ≤ Real.exp 1 * (2 * momentBound) / V f t := div_le_div_of_nonneg_right hN' hVp.le
      _ ≤ Real.exp 1 * (2 * momentBound) / varianceLower :=
        div_le_div_of_nonneg_left (by positivity) hL (hV f t ht).1
      _ = _ := by ring
  have hcont (f : F) : ContinuousOn (μ f) (Icc (-ε) ε) :=
    continuousOn_tiltMean (hm0 f) (fun j hj ↦ habs f _ hneg j (by omega))
      (fun j hj ↦ habs f _ hpos j (by omega))
  have hodd (f : F) (t : ℝ) : μ f (-t) = -μ f t := tiltMean_neg (hsymm f) t
  have hHeven (f : F) (t : ℝ) : H f (-t) = H f t := by
    dsimp only [H, J, V]
    rw [hodd, deviation_neg (hsymm f), tiltVariance_neg (hsymm f)]
    congr 3
    ring
  obtain ⟨f, hfix⟩ := exists_density_eq_of_clipped ε densityBound hε.le hB μ H
    vLower Kμ KH Kt hL hcontract hcont
    (fun f s t hs ht hst ↦ (hslope f s hs t ht hst).1)
    (fun f t _ ↦ hodd f t) (fun f t _ ↦ hHeven f t) hHr
    (fun f g t ht ↦ by
      change |μ f t - μ g t| ≤ meanSensitivity * (2 * expOne * r) * dist f g
      refine (hμDiff f g t ht).trans_eq ?_
      dsimp only [D]
      ring)
    (fun f g t ht ↦ by
      rw [Real.dist_eq]
      have hb := fixed_point_ratio_density_bound (A := momentBound) (L := varianceLower)
        (Cμ := meanSensitivity) (CV := varianceSensitivity) (D := D f g)
        (by positivity) hL (hV f t ht).1 (hV g t ht).1 (ht1 t ht)
        (hμone f t ht) (hμone g t ht) (hJ_abs g t ht)
        (hμDiff f g t ht) (hVDiff f g t ht) (hJDiff f g t ht)
      change |H f t - H g t| ≤ densitySensitivity * (2 * expOne * r) * dist f g
      refine hb.trans_eq ?_
      dsimp only [D]
      ring)
    (fun f ↦ by
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro t ht s hs
      rw [Real.dist_eq, Real.dist_eq]
      exact fixed_point_ratio_parameter_bound (A := momentBound) (L := varianceLower)
        (U := varianceUpper) (CV := varianceSensitivity)
        (by positivity) hL (hV f t ht).1 (hV f s hs).1 (ht1 t ht) (ht1 s hs)
        (hμone f t ht) (hμone f s hs) (hJ_abs f s hs) (hμtime f t s ht hs)
        (hVTime f t s ht hs) (hJTime f t s ht hs))
  exact ⟨r, ε, hr, hr1, hε, hε4, hrB, f.val, hf0 f, hfB f, hfe f, fun t ht ↦
    ⟨hμsmall f t ht, hfix t ht⟩⟩

end Mo153628

open MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction

namespace Mo153628

private lemma refutation : ¬ (type_of% @OMA.S_mo_153628.main) := by
  obtain ⟨r, ε, hr, hr1, hε, hε4, hrB, f, hf, hfB, hfe, hfixed⟩ := exists_candidate_balance
  let m := candidate ε r f
  have hmeq := candidate_eq_withDensity ε r f hf
  have : NullSingletonClass m := by
    change NullSingletonClass (candidate ε r f)
    rw [hmeq]
    infer_instance
  have hm0 : m ≠ 0 := candidate_ne_zero hε
  have hfinite (t : ℝ) (ht : t ∈ Icc (-ε) ε) :
      Integrable (fun x : ℝ ↦ Real.exp (t * x)) m :=
    candidate_exp_integrable (abs_le.mpr ht) f hf
  have hdom : Ioo (-ε) ε ⊆ interior (integrableExpSet id m) :=
    interior_maximal (fun t ht ↦ hfinite t (Ioo_subset_Icc_self ht)) isOpen_Ioo
  have hmean (t : ℝ) :
      tiltMean m t = (∫ y, y * Real.exp (t * y) ∂m) / mgf id m t := by
    rw [tiltMean, rawMoment_zero_eq_mgf]
    simp only [rawMoment, pow_one]
  have hcenter (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : tiltMean m t ∈ Ioo (-r) r := by
    apply abs_lt.mp
    exact (hfixed t (Ioo_subset_Icc_self ht)).1.trans_lt (by linarith)
  have h0 := anchor_ratio hm0 (hfinite 0 ⟨by linarith, hε.le⟩) (candidate_even hf hfe)
  have hmedian := median_of_fixed_point
    (c := tiltMean m) (v := tiltVariance m) hmeq hm0 (candidateDensity_measurable ε r f)
    (candidateDensity_nonneg ε r f hf) hε hdom
    (fun t ht ↦ candidateDensity_continuousAt f hr1 (hcenter t ht))
    (fun t ht ↦ hasDerivAt_tiltMean hm0 (hdom ht))
    (fun t _ ↦ hmean t)
    (fun t ht ↦ ((show 0 < (Real.exp (-1) / 64) / 8 by positivity).trans_le
      (candidate_tiltVariance_bounds hε4 (abs_le.mpr (Ioo_subset_Icc_self ht)) hr.le hr1.le
        hrB f hf hfB).1).ne')
    (fun t ht ↦ by
      rw [candidateDensity_eq f hr1 (hcenter t ht), (hfixed t (Ioo_subset_Icc_self ht)).2]
      unfold deviation
      ring)
    (by
      rw [tiltMean_zero (m := m) (candidate_even hf hfe)]
      exact h0)
  apply refute_from_median_and_gap hε hr1 (fun t ht ↦ hfinite t (Ioo_subset_Icc_self ht))
  · intro t ht
    exact candidate_laplace_top (lt_abs.mpr (ht.elim (fun hh ↦ Or.inr (by linarith)) Or.inl))
  · intro t ht
    rw [← tiltMean_eq_deriv_cgf (hdom ht)]
    exact hmedian t ht
  · exact candidate_gap hr.le

end Mo153628

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_153628.main) :=
  Mo153628.refutation
