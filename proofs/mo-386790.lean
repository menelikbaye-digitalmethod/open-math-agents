import OMAStatements.S_mo_386790

/-! Substituting `u = k r^n` gives `I = (n k^(2/n))⁻¹ ∫_0^∞ u^(a-1) Γ(b,u) e^(-u) du` with
`a = 2/n`, `b = 3/n`. Writing `Γ(b,u)` as an integral and swapping (Fubini) gives
`∫_0^∞ t^(b-1) e^(-t) ∫_0^t u^(a-1) e^(-u) du dt`; the substitution `u = t v/(1-v)`,
`v ∈ (0, 1/2)`, and a second swap give `Γ(a+b) ∫_0^(1/2) v^(a-1) (1-v)^(b-1) dv`. -/

namespace OMA.P_mo_386790

open Real MeasureTheory Set OMA.S_mo_386790

lemma stepA (k n b : ℝ) (hk : 0 < k) (hn : 0 < n) :
    ∫ r in Ioi (0:ℝ), upperGamma b (k * r ^ n) * r * exp (-(k * r ^ n)) =
      (n * k ^ (2 / n))⁻¹ * ∫ u in Ioi (0:ℝ), u ^ (2 / n - 1) * (upperGamma b u * exp (-u)) := by
  have h1 := integral_comp_rpow_Ioi_of_pos
    (g := fun y : ℝ => n⁻¹ * (y ^ (2 / n - 1) * (upperGamma b (k * y) * exp (-(k * y))))) hn
  have h2 := integral_comp_mul_left_Ioi
    (fun u : ℝ => n⁻¹ * ((u / k) ^ (2 / n - 1) * (upperGamma b u * exp (-u)))) 0 hk
  have e1 : ∫ r in Ioi (0:ℝ), upperGamma b (k * r ^ n) * r * exp (-(k * r ^ n)) =
      ∫ x in Ioi (0:ℝ), (n * x ^ (n - 1)) •
        (fun y : ℝ => n⁻¹ * (y ^ (2 / n - 1) * (upperGamma b (k * y) * exp (-(k * y))))) (x ^ n) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx' : (0:ℝ) < x := hx
    have key : x ^ (n - 1) * (x ^ n) ^ (2 / n - 1) = x := by
      rw [← rpow_mul hx'.le, ← rpow_add hx']
      have : n - 1 + n * (2 / n - 1) = 1 := by field_simp; ring
      rw [this, rpow_one]
    simp only [smul_eq_mul]
    rw [show n * x ^ (n - 1) * (n⁻¹ * ((x ^ n) ^ (2 / n - 1) * (upperGamma b (k * x ^ n) *
        exp (-(k * x ^ n))))) = (n * n⁻¹) * (x ^ (n - 1) * (x ^ n) ^ (2 / n - 1)) *
        (upperGamma b (k * x ^ n) * exp (-(k * x ^ n))) by ring, key, mul_inv_cancel₀ hn.ne']
    ring
  rw [e1, h1]
  have e2 : ∫ y in Ioi (0:ℝ), n⁻¹ * (y ^ (2 / n - 1) * (upperGamma b (k * y) * exp (-(k * y)))) =
      ∫ y in Ioi (0:ℝ), n⁻¹ * ((k * y / k) ^ (2 / n - 1) * (upperGamma b (k * y) * exp (-(k * y)))) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
    rw [mul_div_cancel_left₀ _ hk.ne']
  rw [e2, h2, mul_zero, smul_eq_mul]
  have e3 : ∫ u in Ioi (0:ℝ), n⁻¹ * ((u / k) ^ (2 / n - 1) * (upperGamma b u * exp (-u))) =
      ∫ u in Ioi (0:ℝ), (n⁻¹ * (k ^ (2 / n - 1))⁻¹) * (u ^ (2 / n - 1) * (upperGamma b u * exp (-u))) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    have hu' : (0:ℝ) < u := hu
    rw [div_rpow hu'.le hk.le]
    field_simp
  rw [e3, integral_const_mul, ← mul_assoc]
  congr 1
  rw [rpow_sub_one hk.ne']
  field_simp

lemma stepFub (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ u in Ioi (0:ℝ), u ^ (a - 1) * (upperGamma b u * exp (-u)) =
      ∫ t in Ioi (0:ℝ), t ^ (b - 1) * exp (-t) * ∫ u in Ioo 0 t, u ^ (a - 1) * exp (-u) := by
  set f : ℝ → ℝ := fun u => u ^ (a - 1) * exp (-u) with hfdef
  set g : ℝ → ℝ := fun t => t ^ (b - 1) * exp (-t) with hgdef
  have hf : IntegrableOn f (Ioi 0) :=
    (GammaIntegral_convergent ha).congr_fun (fun x _ => mul_comm _ _) measurableSet_Ioi
  have hg : IntegrableOn g (Ioi 0) :=
    (GammaIntegral_convergent hb).congr_fun (fun x _ => mul_comm _ _) measurableSet_Ioi
  set F : ℝ → ℝ → ℝ := fun u t =>
    {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p => f p.1 * g p.2) (u, t) with hFdef
  have hF : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) :=
    (hf.mul_prod hg).indicator (measurableSet_lt measurable_fst measurable_snd)
  have hswap := integral_integral_swap hF
  calc ∫ u in Ioi (0:ℝ), u ^ (a - 1) * (upperGamma b u * exp (-u))
      = ∫ u in Ioi (0:ℝ), ∫ t in Ioi (0:ℝ), F u t := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
        have hu' : (0:ℝ) < u := hu
        have hFu : ∀ t, F u t = f u * (Ioi u).indicator g t := by
          intro t
          simp only [hFdef, Set.indicator_apply, mem_ofPred_eq, mem_Ioi]
          split_ifs <;> simp
        simp_rw [hFu]
        rw [integral_const_mul, setIntegral_indicator measurableSet_Ioi,
          inter_eq_right.mpr (Ioi_subset_Ioi hu'.le)]
        simp only [hfdef, hgdef, upperGamma]
        ring
    _ = ∫ t in Ioi (0:ℝ), ∫ u in Ioi (0:ℝ), F u t := hswap
    _ = _ := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
        have hFt : ∀ u, F u t = (Iio t).indicator f u * g t := by
          intro u
          simp only [hFdef, Set.indicator_apply, mem_ofPred_eq, mem_Iio]
          split_ifs <;> simp
        simp_rw [hFt]
        rw [integral_mul_const, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
        simp only [hfdef, hgdef]
        ring

lemma stepSub (a t : ℝ) (ht : 0 < t) :
    ∫ u in Ioo 0 t, u ^ (a - 1) * exp (-u) =
      ∫ v in Ioo (0:ℝ) (1 / 2), t / (1 - v) ^ 2 *
        ((t * v / (1 - v)) ^ (a - 1) * exp (-(t * v / (1 - v)))) := by
  have himg : (fun v : ℝ => t * v / (1 - v)) '' Ioo 0 (1 / 2) = Ioo 0 t := by
    ext u
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨v, ⟨hv0, hv1⟩, rfl⟩
      have h1 : 0 < 1 - v := by linarith
      refine ⟨by positivity, ?_⟩
      rw [div_lt_iff₀ h1]
      nlinarith [mul_pos ht (by linarith : (0:ℝ) < 1 - 2 * v)]
    · rintro ⟨hu0, hut⟩
      have htu : 0 < t + u := by linarith
      refine ⟨u / (t + u), ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_lt_iff₀ htu]; linarith
      · have : 1 - u / (t + u) = t / (t + u) := by field_simp; ring
        rw [this]
        field_simp
  have hderiv : ∀ v ∈ Ioo (0:ℝ) (1 / 2),
      HasDerivWithinAt (fun v : ℝ => t * v / (1 - v)) (t / (1 - v) ^ 2) (Ioo 0 (1 / 2)) v := by
    intro v hv
    have h1 : (1:ℝ) - v ≠ 0 := by linarith [hv.2]
    have hd : HasDerivAt (fun v : ℝ => t * v / (1 - v))
        ((t * 1 * (1 - v) - t * v * (0 - 1)) / (1 - v) ^ 2) v :=
      ((hasDerivAt_id' v).const_mul t).div ((hasDerivAt_const v (1:ℝ)).sub (hasDerivAt_id' v)) h1
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    congr 1
    ring
  have hinj : InjOn (fun v : ℝ => t * v / (1 - v)) (Ioo 0 (1 / 2)) := by
    intro x hx y hy hxy
    have hx1 : (1:ℝ) - x ≠ 0 := by linarith [hx.2]
    have hy1 : (1:ℝ) - y ≠ 0 := by linarith [hy.2]
    simp only at hxy
    rw [div_eq_div_iff hx1 hy1] at hxy
    have : t * x = t * y := by linear_combination hxy
    exact mul_left_cancel₀ ht.ne' this
  have := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun u : ℝ => u ^ (a - 1) * exp (-u))
  rw [himg] at this
  rw [this]
  refine setIntegral_congr_fun measurableSet_Ioo (fun v hv => ?_)
  have h1 : 0 < (1:ℝ) - v := by linarith [hv.2]
  simp only [smul_eq_mul]
  rw [abs_of_pos (by positivity)]

lemma stepB (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ u in Ioi (0:ℝ), u ^ (a - 1) * (upperGamma b u * exp (-u)) =
      Gamma (a + b) * ∫ v in Ioo (0:ℝ) (1 / 2), v ^ (a - 1) * (1 - v) ^ (b - 1) := by
  have hab : 0 < a + b := by linarith
  set w : ℝ → ℝ := fun v => v ^ (a - 1) / ((1 - v) ^ 2 * (1 - v) ^ (a - 1)) with hw
  set K : ℝ → ℝ → ℝ := fun t v => w v * (t ^ ((a + b) - 1) * exp (-((1 - v)⁻¹ * t))) with hK
  have hinner : ∀ t : ℝ, 0 < t → ∀ v ∈ Ioo (0:ℝ) (1 / 2),
      t ^ (b - 1) * exp (-t) * (t / (1 - v) ^ 2 *
        ((t * v / (1 - v)) ^ (a - 1) * exp (-(t * v / (1 - v))))) = K t v := by
    intro t ht v hv
    have hv0 : 0 < v := hv.1
    have h1 : 0 < 1 - v := by linarith [hv.2]
    have ht' : t ^ ((a + b) - 1) = t ^ (b - 1) * t * t ^ (a - 1) := by
      rw [show (a + b) - 1 = (b - 1) + 1 + (a - 1) by ring, rpow_add ht, rpow_add ht, rpow_one]
    have he : exp (-((1 - v)⁻¹ * t)) = exp (-t) * exp (-(t * v / (1 - v))) := by
      rw [← exp_add]; congr 1; field_simp; ring
    simp only [hK, hw]
    rw [ht', he, div_rpow (by positivity) h1.le, mul_rpow ht.le hv0.le]
    field_simp
  have hgam : ∀ v ∈ Ioo (0:ℝ) (1 / 2),
      ∫ t in Ioi (0:ℝ), K t v = Gamma (a + b) * (v ^ (a - 1) * (1 - v) ^ (b - 1)) := by
    intro v hv
    have h1 : 0 < 1 - v := by linarith [hv.2]
    simp only [hK]
    rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi hab (inv_pos.mpr h1), one_div, inv_inv]
    have : (1 - v) ^ (a + b) = (1 - v) ^ (b - 1) * (1 - v) ^ 2 * (1 - v) ^ (a - 1) := by
      rw [show a + b = (b - 1) + 2 + (a - 1) by ring, rpow_add h1, rpow_add h1, rpow_two]
    rw [this, hw]
    field_simp
  have hbeta : IntegrableOn (fun v : ℝ => v ^ (a - 1) * (1 - v) ^ (b - 1)) (Ioo 0 (1 / 2)) := by
    have i1 : IntervalIntegrable (fun v : ℝ => v ^ (a - 1)) volume 0 (1 / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have c2 : ContinuousOn (fun v : ℝ => (1 - v) ^ (b - 1)) (uIcc 0 (1 / 2)) := by
      refine (continuousOn_const.sub continuousOn_id).rpow_const (fun x hx => Or.inl ?_)
      rw [uIcc_of_le (by norm_num)] at hx
      have := hx.2
      exact (show (0:ℝ) < 1 - x by linarith).ne'
    have i3 := i1.mul_continuousOn c2
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at i3
    exact i3.mono_set Ioo_subset_Ioc_self
  have hKint : Integrable (Function.uncurry K)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (0:ℝ) (1 / 2)))) := by
    have hmeas : Measurable (Function.uncurry K) := by
      simp only [hK, hw]
      fun_prop
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    constructor
    · rw [ae_restrict_iff' measurableSet_Ioo]
      refine Filter.Eventually.of_forall (fun v hv => ?_)
      have h1 : 0 < 1 - v := by linarith [hv.2]
      have hi : Integrable (fun t : ℝ => t ^ ((a + b) - 1) * exp (-((1 - v)⁻¹ * t)))
          (volume.restrict (Ioi 0)) := by
        apply Integrable.of_integral_ne_zero
        rw [integral_rpow_mul_exp_neg_mul_Ioi hab (inv_pos.mpr h1)]
        positivity
      exact hi.const_mul (w v)
    · refine IntegrableOn.congr_fun (hbeta.const_mul (Gamma (a + b))) (fun v hv => ?_)
        measurableSet_Ioo
      have hv0 : 0 < v := hv.1
      have h1 : 0 < 1 - v := by linarith [hv.2]
      rw [← hgam v hv]
      refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      have ht0 : (0:ℝ) < t := ht
      have hpos : 0 ≤ K t v :=
        mul_nonneg (div_nonneg (rpow_nonneg hv0.le _)
          (mul_nonneg (pow_two_nonneg _) (rpow_nonneg h1.le _)))
          (mul_nonneg (rpow_nonneg ht0.le _) (exp_pos _).le)
      rw [Function.uncurry_apply_pair, Real.norm_of_nonneg hpos]
  rw [stepFub a b ha hb]
  calc ∫ t in Ioi (0:ℝ), t ^ (b - 1) * exp (-t) * ∫ u in Ioo 0 t, u ^ (a - 1) * exp (-u)
      = ∫ t in Ioi (0:ℝ), ∫ v in Ioo (0:ℝ) (1 / 2), K t v := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
        rw [stepSub a t ht, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo (fun v hv => hinner t ht v hv)
    _ = ∫ v in Ioo (0:ℝ) (1 / 2), ∫ t in Ioi (0:ℝ), K t v := integral_integral_swap hKint
    _ = ∫ v in Ioo (0:ℝ) (1 / 2), Gamma (a + b) * (v ^ (a - 1) * (1 - v) ^ (b - 1)) :=
        setIntegral_congr_fun measurableSet_Ioo hgam
    _ = _ := integral_const_mul _ _

end OMA.P_mo_386790

open Real MeasureTheory Set OMA.S_mo_386790 OMA.P_mo_386790 in
theorem OMA.solution : type_of% @OMA.S_mo_386790.main := by
  intro k n hk hn
  have ha : 0 < 2 / n := by positivity
  have hb : 0 < 3 / n := by positivity
  unfold I incBeta
  rw [stepA k n (3 / n) hk hn, stepB (2 / n) (3 / n) ha hb,
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    show 2 / n + 3 / n = 5 / n by ring]
  field_simp
