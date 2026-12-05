import OMAStatements.S_mo_368626

open MeasureTheory ENNReal NNReal

namespace HilbertComplexification

/-- The circle of angles, with its Haar measure of total mass `2π`. -/
private abbrev Ang : Type := AddCircle (2 * Real.pi)

private local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The real part, as an `ℝ`-linear endomorphism of `ℂ`. -/
private noncomputable def R : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM

/-- The rotation `e^{-iθ}`. -/
private noncomputable def rot (θ : Ang) : ℂ := (AddCircle.toCircle (-θ) : Circle)

private lemma rot_mul (θ : Ang) (z : ℂ) : rot θ * z = ‖z‖ * rot (θ - (z.arg : Ang)) := by
  have h : ((AddCircle.toCircle ((z.arg : ℝ) : Ang) : Circle) : ℂ)
      = Complex.exp (z.arg * Complex.I) := by
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]; congr 1; push_cast; field_simp
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [rot, rot, neg_sub, sub_eq_add_neg, AddCircle.toCircle_add, Circle.coe_mul, h]; ring

private lemma rot_cont : Continuous rot :=
  continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_neg)

/-- `|z|^q` is a fixed multiple of the average of `|Re (e^{-iθ} z)|^q` over `θ`. -/
private lemma circ {q : ℝ} (hq : 0 ≤ q) (z : ℂ) :
    ∫⁻ θ : Ang, ‖(rot θ * z).re‖ₑ ^ q = (∫⁻ θ : Ang, ‖(rot θ).re‖ₑ ^ q) * ‖z‖ₑ ^ q := by
  have h : ∀ θ : Ang, ‖(rot θ * z).re‖ₑ ^ q
      = ‖z‖ₑ ^ q * ‖(rot (θ - (z.arg : Ang))).re‖ₑ ^ q := fun θ => by
    rw [rot_mul, Complex.re_ofReal_mul, enorm_mul, enorm_norm, mul_rpow_of_nonneg _ _ hq]
  simp_rw [h]
  rw [lintegral_const_mul' _ _ (by simp [hq]),
    lintegral_sub_right_eq_self (fun θ : Ang => ‖(rot θ).re‖ₑ ^ q), mul_comm]

private lemma R_apply (w : ℂ) : R w = (w.re : ℂ) := rfl

private lemma enorm_R (w : ℂ) : ‖R w‖ₑ = ‖w.re‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, R_apply, Complex.norm_real]

/-- The `L^p` norm of `g` is a fixed multiple of the average of those of `Re (e^{-iθ} g)`. -/
private lemma avg {Z : Type} [MeasurableSpace Z] {m : Measure Z} [SFinite m] {p : ℝ≥0}
    (hp : p ≠ 0) (g : Lp ℂ p m) :
    ∫⁻ θ : Ang, ‖R.compLp (rot θ • g)‖ₑ ^ (p : ℝ)
      = (∫⁻ θ : Ang, ‖(rot θ).re‖ₑ ^ (p : ℝ)) * ‖g‖ₑ ^ (p : ℝ) := by
  have hg : Measurable g := (Lp.stronglyMeasurable g).measurable
  have hr : Measurable rot := rot_cont.measurable
  have h : ∀ θ : Ang, ‖R.compLp (rot θ • g)‖ₑ ^ (p : ℝ)
      = ∫⁻ x, ‖(rot θ * g x).re‖ₑ ^ (p : ℝ) ∂m := fun θ => by
    rw [Lp.enorm_def, eLpNorm_nnreal_pow_eq_lintegral hp]
    refine lintegral_congr_ae ?_
    filter_upwards [R.coeFn_compLp (rot θ • g), Lp.coeFn_smul (rot θ) g] with x h1 h2
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, enorm_R]
  simp_rw [h]
  rw [lintegral_lintegral_swap (by fun_prop)]
  simp_rw [circ p.coe_nonneg]
  rw [lintegral_const_mul _ (by fun_prop), Lp.enorm_def, eLpNorm_nnreal_pow_eq_lintegral hp]

end HilbertComplexification

open HilbertComplexification in
theorem OMA.solution : type_of% @OMA.S_mo_368626.main := by
  intro X Y _ _ μ ν _ _ p _ hp T A hreal
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  refine ⟨fun hbound f => ?_, fun h u _ => h u⟩
  lift p to ℝ≥0 using hp
  have hp1 : (0 : ℝ) < p := by
    have := Fact.out (p := 1 ≤ (p : ℝ≥0∞)); exact_mod_cast lt_of_lt_of_le one_pos this
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp1
  -- Real parts are real-valued, and `g = Re g + i Re (-i g)`.
  have real : ∀ g : Lp ℂ p μ, ∀ᵐ x ∂μ, ((R.compLp g : Lp ℂ p μ) x).im = 0 := fun g => by
    filter_upwards [R.coeFn_compLp g] with x h; rw [h, R_apply, Complex.ofReal_im]
  have dec : ∀ g : Lp ℂ p μ, g = R.compLp g + Complex.I • R.compLp (-Complex.I • g) := fun g => by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (R.compLp g) (Complex.I • R.compLp (-Complex.I • g)),
      Lp.coeFn_smul Complex.I (R.compLp (-Complex.I • g)), R.coeFn_compLp g,
      R.coeFn_compLp (-Complex.I • g), Lp.coeFn_smul (-Complex.I) g] with x h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, h5]
    apply Complex.ext <;> simp [R_apply]
  -- Hence `T` commutes with taking real parts.
  have key : ∀ g : Lp ℂ p μ, T (R.compLp g) = R.compLp (T g) := fun g => by
    have ha := hreal _ (real g)
    have hb := hreal _ (real (-Complex.I • g))
    have e : T g = T (R.compLp g) + Complex.I • T (R.compLp (-Complex.I • g)) := by
      conv_lhs => rw [dec g, map_add, map_smul]
    generalize T (R.compLp g) = a at ha e ⊢
    generalize T (R.compLp (-Complex.I • g)) = b at hb e
    rw [e]
    refine Lp.ext ?_
    filter_upwards [R.coeFn_compLp (a + Complex.I • b), ha, hb, Lp.coeFn_add a (Complex.I • b),
      Lp.coeFn_smul Complex.I b] with y h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h5]
    apply Complex.ext <;> simp [R_apply, h2, h3]
  -- A negative constant forces the domain to be trivial.
  rcases lt_or_ge A 0 with hA | hA
  · have h0 : ∀ g : Lp ℂ p μ, R.compLp g = 0 := fun g => norm_eq_zero.1 (by
      nlinarith [hbound _ (real g), norm_nonneg (T (R.compLp g)),
        norm_nonneg (R.compLp g : Lp ℂ p μ)])
    rw [dec f, h0, h0]; simp
  -- Apply the real bound in every direction `θ` and average.
  have hθ : ∀ θ : Ang, ‖R.compLp (rot θ • T f)‖ₑ ^ (p : ℝ)
      ≤ ENNReal.ofReal A ^ (p : ℝ) * ‖R.compLp (rot θ • f)‖ₑ ^ (p : ℝ) := fun θ => by
    rw [← T.map_smul, ← key, ← mul_rpow_of_nonneg _ _ p.coe_nonneg, ← ofReal_norm,
      ← ofReal_norm, ← ENNReal.ofReal_mul hA]
    exact rpow_le_rpow (ofReal_le_ofReal (hbound _ (real _))) p.coe_nonneg
  have hle : ∀ θ : Ang, ‖(rot θ).re‖ₑ ^ (p : ℝ) ≤ 1 := fun θ => rpow_le_one (by
    rw [← ofReal_norm, ofReal_le_one, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (Circle.norm_coe _).le) p.coe_nonneg
  have hCt : ∫⁻ θ : Ang, ‖(rot θ).re‖ₑ ^ (p : ℝ) ≠ ⊤ :=
    ((lintegral_mono hle).trans_lt (by rw [lintegral_one]; exact measure_lt_top _ _)).ne
  have hcont : Continuous fun θ : Ang => ‖(rot θ).re‖ₑ ^ (p : ℝ) :=
    ENNReal.continuous_rpow_const.comp
      (continuous_enorm.comp (Complex.continuous_re.comp rot_cont))
  have hC0 : ∫⁻ θ : Ang, ‖(rot θ).re‖ₑ ^ (p : ℝ) ≠ 0 := fun h => by
    have := congr_fun ((Continuous.ae_eq_iff_eq volume hcont continuous_const).1
      ((lintegral_eq_zero_iff hcont.measurable).1 h)) 0
    simp [rot] at this
  have H := lintegral_mono (μ := volume) hθ
  rw [avg hp0, lintegral_const_mul' _ _ (by simp), avg hp0, mul_left_comm,
    ENNReal.mul_le_mul_iff_right hC0 hCt, ← mul_rpow_of_nonneg _ _ p.coe_nonneg,
    ENNReal.rpow_le_rpow_iff hp1, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hA,
    ofReal_le_ofReal_iff (mul_nonneg hA (norm_nonneg _))] at H
  exact H
