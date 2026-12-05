import OMAStatements.S_mo_475125

open Matrix MeasureTheory ProbabilityTheory Set Metric WithLp OMA.S_mo_475125
open scoped MatrixOrder ENNReal BigOperators

private theorem norm_four_sq (x : E) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs, add_assoc]

private theorem nuclear_max (x : E) : nuclear x = max (planar₁ x) (planar₂ x) := by
  unfold nuclear planar₁ planar₂
  rw [norm_four_sq]
  by_cases hd : 0 ≤ x 0 * x 3 - x 1 * x 2
  · rw [abs_of_nonneg hd, max_eq_left (Real.sqrt_le_sqrt (by nlinarith))]
    congr 1
    ring
  · have hd' := le_of_not_ge hd
    rw [abs_of_nonpos hd', max_eq_right (Real.sqrt_le_sqrt (by nlinarith))]
    congr 1
    ring

private theorem nuclear_continuous : Continuous nuclear := by
  unfold nuclear
  fun_prop

private theorem nuclear_smul (r : ℝ) (hr : 0 ≤ r) (x : E) :
    nuclear (r • x) = r * nuclear x := by
  unfold nuclear
  simp only [norm_smul, Real.norm_of_nonneg hr, PiLp.smul_apply, smul_eq_mul]
  have hdet :
      ((r * x 0) * (r * x 3) - (r * x 1) * (r * x 2)) =
        r ^ 2 * (x 0 * x 3 - x 1 * x 2) := by ring
  rw [hdet, abs_mul, abs_of_nonneg (sq_nonneg r)]
  rw [show (r * ‖x‖) ^ 2 + 2 * (r ^ 2 * |x 0 * x 3 - x 1 * x 2|) =
    r ^ 2 * (‖x‖ ^ 2 + 2 * |x 0 * x 3 - x 1 * x 2|) by ring]
  rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

private theorem product_gaussian :
    Measure.pi (fun _ : Fin 4 => gaussianReal 0 1) =
      (volume : Measure (Fin 4 → ℝ)).withDensity
        (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  let f (i : Fin 4) : ℝ → ℝ := (s i).indicator (gaussianPDFReal 0 1)
  have hprod (x : Fin 4 → ℝ) :
      (univ.pi s).indicator (fun z : Fin 4 → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (z i))) x =
        ENNReal.ofReal (∏ i, f i (x i)) := by
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      congr 1
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (by simpa using hx i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hx]
      have h : ∃ i, x i ∉ s i := by
        simpa [mem_univ_pi, not_forall] using hx
      obtain ⟨i, hi⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _), ENNReal.ofReal_zero]
  have hfi (i : Fin 4) : Integrable (f i) volume :=
    (integrable_gaussianPDFReal 0 1).indicator (hs i)
  have hfn (i : Fin 4) (x : ℝ) : 0 ≤ f i x :=
    (indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _)) x
  have hfin : Integrable (fun x : Fin 4 → ℝ => ∏ i, f i (x i)) volume :=
    Integrable.fintype_prod hfi
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hprod]
  rw [← ofReal_integral_eq_lintegral_ofReal hfin
    (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hfn i (x i)),
    integral_fintype_prod_volume_eq_prod, ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hfn i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ (hs i),
    ← lintegral_indicator (hs i), ofReal_integral_eq_lintegral_ofReal (hfi i)
      (Filter.Eventually.of_forall (hfn i))]
  exact lintegral_congr fun x => by
    by_cases hx : x ∈ s i <;> simp [f, hx, gaussianPDF]

private noncomputable def gaussDensity (x : E) : ℝ :=
  ((2 * Real.pi) ^ 2)⁻¹ * Real.exp (-‖x‖ ^ 2 / 2)

private theorem gauss_density_pullback (x : Fin 4 → ℝ) :
    (∏ i, gaussianPDFReal 0 1 (x i)) = gaussDensity (WithLp.toLp 2 x) := by
  rw [gaussDensity, EuclideanSpace.norm_sq_eq]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
    Real.norm_eq_abs, sq_abs]
  have hfour : (Real.sqrt (2 * Real.pi)) ^ (4 : ℕ) = (2 * Real.pi) ^ 2 := by
    calc
      _ = ((Real.sqrt (2 * Real.pi)) ^ 2) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]
  rw [inv_pow, hfour]
  congr 1
  simp only [div_eq_mul_inv, ← Finset.sum_neg_distrib]
  rw [Finset.sum_mul]

private theorem gaussDensity_cont : Continuous gaussDensity := by
  unfold gaussDensity
  fun_prop

private theorem std_gauss_density :
    stdGaussian E = (volume : Measure E).withDensity (fun x => ENNReal.ofReal (gaussDensity x)) := by
  rw [← map_pi_eq_stdGaussian, product_gaussian]
  let e : (Fin 4 → ℝ) ≃ᵐ E := MeasurableEquiv.toLp 2 (Fin 4 → ℝ)
  let f (x : E) : ℝ≥0∞ := ENNReal.ofReal (gaussDensity x)
  refine Measure.ext fun s hs => ?_
  change ((volume : Measure (Fin 4 → ℝ)).withDensity
    (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)))).map e s = _
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs,
    ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs]
  simp_rw [gauss_density_pullback]
  have h (x : Fin 4 → ℝ) : (e ⁻¹' s).indicator (fun y => f (e y)) x = (s.indicator f) (e x) := by
    by_cases hx : e x ∈ s <;> simp [hx]
  change (∫⁻ x, (e ⁻¹' s).indicator (fun y => f (e y)) x) = ∫⁻ x, s.indicator f x
  simp only [h]
  exact (PiLp.volume_preserving_toLp (Fin 4)).lintegral_comp_emb e.measurableEmbedding _

private theorem polar (F : E → ℝ) :
    (∫ z, F z) = ∫ p : Sphere × Set.Ioi (0 : ℝ), F ((p.2 : ℝ) • (p.1 : E))
      ∂(sphereMeasure.prod (Measure.volumeIoiPow 3)) := by
  let μ : Measure E := volume
  let H := homeomorphUnitSphereProd E
  let S : Set E := {0}ᶜ
  let g : Sphere × Set.Ioi (0 : ℝ) → ℝ := fun p => F ((p.2 : ℝ) • (p.1 : E))
  have hs : MeasurableSet S := (measurableSet_singleton _).compl
  have he (z : S) : g (H z) = F (z : E) := by
    have hh := congrArg Subtype.val (H.symm_apply_apply z)
    exact congrArg F hh
  have hn : Module.finrank ℝ E - 1 = 3 := by
    simp [E, finrank_euclideanSpace]
  calc
    (∫ z, F z) = ∫ z : S, F (z : E) ∂(μ.comap Subtype.val) := by
      rw [integral_subtype_comap hs F, restrict_compl_singleton]
    _ = ∫ z : S, g (H z) ∂(μ.comap Subtype.val) := by simp only [he]
    _ = _ := by
      simpa only [sphereMeasure, hn] using
        (μ.measurePreserving_homeomorphUnitSphereProd.integral_comp H.measurableEmbedding g)

private theorem sphere_norm (u : Sphere) : ‖(u : E)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp u.property

private theorem gaussDensity_nonneg (x : E) : 0 ≤ gaussDensity x := by
  unfold gaussDensity
  positivity

private theorem radial_weight (k : ℕ) :
    (∫ r : Set.Ioi (0 : ℝ), (r : ℝ) ^ k * Real.exp (-(r : ℝ) ^ 2 / 2)
      ∂Measure.volumeIoiPow 3) =
      ∫ r in Set.Ioi (0 : ℝ), r ^ (k + 3) * Real.exp (-r ^ 2 / 2) := by
  rw [Measure.volumeIoiPow]
  change (∫ r : Set.Ioi (0 : ℝ), (r : ℝ) ^ k * Real.exp (-(r : ℝ) ^ 2 / 2)
    ∂((volume.comap Subtype.val).withDensity
      (fun r : Set.Ioi (0 : ℝ) => (Real.toNNReal ((r : ℝ) ^ 3) : ℝ≥0∞)))) = _
  rw [integral_withDensity_eq_integral_smul]
  · rw [integral_subtype_comap measurableSet_Ioi (fun r : ℝ =>
      Real.toNNReal (r ^ 3) • (r ^ k * Real.exp (-r ^ 2 / 2)))]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr' : 0 ≤ r := (mem_Ioi.mp hr).le
    change Real.toNNReal (r ^ 3) • (r ^ k * Real.exp (-r ^ 2 / 2)) = _
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr' _), smul_eq_mul, pow_add]
    ring
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

private theorem homogeneous_integral (k : ℕ) (F : E → ℝ)
    (hF : ∀ (r : ℝ), 0 < r → ∀ x, F (r • x) = r ^ k * F x) :
    (∫ x, F x ∂(stdGaussian E)) =
      ((2 * Real.pi) ^ 2)⁻¹ * (∫ u : Sphere, F u ∂sphereMeasure) *
        ∫ r in Set.Ioi (0 : ℝ), r ^ (k + 3) * Real.exp (-r ^ 2 / 2) := by
  rw [std_gauss_density]
  change (∫ x, F x ∂((volume : Measure E).withDensity
    (fun x => (Real.toNNReal (gaussDensity x) : ℝ≥0∞)))) = _
  rw [integral_withDensity_eq_integral_smul gaussDensity_cont.measurable.real_toNNReal]
  simp_rw [NNReal.smul_def, fun x => Real.coe_toNNReal _ (gaussDensity_nonneg x), gaussDensity, smul_eq_mul, mul_assoc]
  rw [integral_const_mul, polar]
  have h (p : Sphere × Set.Ioi (0 : ℝ)) :
      Real.exp (-‖(p.2 : ℝ) • (p.1 : E)‖ ^ 2 / 2) * F ((p.2 : ℝ) • (p.1 : E)) =
        F (p.1 : E) * ((p.2 : ℝ) ^ k * Real.exp (-(p.2 : ℝ) ^ 2 / 2)) := by
    have hr : 0 < (p.2 : ℝ) := p.2.property
    rw [norm_smul, Real.norm_of_nonneg hr.le, sphere_norm, mul_one, hF _ hr]
    ring
  simp_rw [h]
  let _ : IsFiniteMeasure sphereMeasure := by unfold sphereMeasure; infer_instance
  have hprod := integral_prod_mul (μ := sphereMeasure) (ν := Measure.volumeIoiPow 3)
    (fun u : Sphere => F u) (fun r : Set.Ioi (0 : ℝ) => (r : ℝ) ^ k * Real.exp (-(r : ℝ) ^ 2 / 2))
  rw [hprod, radial_weight]

private theorem radial_gamma (k : ℕ) :
    (∫ r in Set.Ioi (0 : ℝ), r ^ k * Real.exp (-r ^ 2 / 2)) =
      (1 / 2 : ℝ) ^ (-((k : ℝ) + 1) / 2) * (1 / 2) *
        Real.Gamma (((k : ℝ) + 1) / 2) := by
  rw [← integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (k : ℝ)) (b := 1 / 2)
    (by norm_num) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg k)) (by norm_num)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [Real.rpow_natCast, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  ring

private theorem radial3 : (∫ r in Set.Ioi (0 : ℝ), r ^ (3 : ℕ) * Real.exp (-r ^ 2 / 2)) = 2 := by
  rw [radial_gamma]
  norm_num [show (-2 : ℝ) = -(2 : ℕ) by norm_num,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.rpow_natCast, Real.Gamma_two]

private theorem radial4 :
    (∫ r in Set.Ioi (0 : ℝ), r ^ (4 : ℕ) * Real.exp (-r ^ 2 / 2)) =
      3 * Real.sqrt (2 * Real.pi) / 2 := by
  rw [radial_gamma]
  have hGamma : Real.Gamma (5 / 2) = 3 * Real.sqrt Real.pi / 4 := by
    rw [show (5 / 2 : ℝ) = (3 / 2) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = (1 / 2) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  norm_num [hGamma]
  rw [show (-(5 / 2) : ℝ) = (-(2 : ℕ) : ℝ) + -(1 / 2) by norm_num]
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.rpow_natCast,
    ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one,
    inv_div, div_one]
  ring

private theorem sphere_mass : sphereMeasure.real Set.univ = 2 * Real.pi ^ 2 := by
  have h := homogeneous_integral 0 (fun _ => 1) (by simp)
  have hc : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
  simp [radial3, integral_const, Measure.real] at h
  field_simp [hc] at h
  exact h.symm

private theorem sphere_expectation (T : E →L[ℝ] E) :
    (∫ x, nuclear (T x) ∂(stdGaussian E)) =
      (3 * Real.sqrt (2 * Real.pi) / 4) * sphereMean T := by
  rw [homogeneous_integral 1 (fun x => nuclear (T x)) (by
    intro r hr x
    rw [map_smul, nuclear_smul r hr.le, pow_one])]
  change _ * _ * (∫ r in Set.Ioi (0 : ℝ), r ^ (4 : ℕ) * Real.exp (-r ^ 2 / 2)) = _
  rw [radial4, sphereMean, sphere_mass]
  field_simp [Real.pi_ne_zero]
  ring

private theorem nuclear_covariance_map (S : Matrix (Fin 4) (Fin 4) ℝ) :
    (∫ x, nuclear x ∂(multivariateGaussian (0 : E) S)) =
      ∫ x, nuclear (rootMap S x) ∂(stdGaussian E) := by
  simp only [multivariateGaussian, zero_add]
  exact integral_map (rootMap S).continuous.measurable.aemeasurable
    nuclear_continuous.stronglyMeasurable.aestronglyMeasurable

private noncomputable def plane (s : ℝ) (x : E) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 + s * x 3, x 1 - s * x 2]

private theorem plane_square (s : ℝ) (x : E) :
    ‖plane s x‖ ^ 2 = (x 0 + s * x 3) ^ 2 + (x 1 - s * x 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [plane, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]

private theorem plane_norm (s : ℝ) (x : E) :
    ‖plane s x‖ = Real.sqrt ((x 0 + s * x 3) ^ 2 + (x 1 - s * x 2) ^ 2) := by
  rw [← plane_square, Real.sqrt_sq (norm_nonneg _)]

private theorem plane_sub (s : ℝ) (x y : E) :
    plane s x - plane s y = plane s (x - y) := by
  ext i
  fin_cases i <;>
    simp [plane, PiLp.sub_apply, WithLp.ofLp_toLp] <;> ring

private theorem plane_bound (s : ℝ) (hs : s ^ 2 = 1) (x : E) :
    ‖plane s x‖ ≤ Real.sqrt 2 * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [plane_square, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_four_sq]
  have h0 : (s * x 3) ^ 2 = x 3 ^ 2 := by rw [mul_pow, hs, one_mul]
  have h1 : (s * x 2) ^ 2 = x 2 ^ 2 := by rw [mul_pow, hs, one_mul]
  have hA : (x 0 + s * x 3) ^ 2 ≤ 2 * (x 0 ^ 2 + x 3 ^ 2) := by
    nlinarith [sq_nonneg (x 0 - s * x 3)]
  have hB : (x 1 - s * x 2) ^ 2 ≤ 2 * (x 1 ^ 2 + x 2 ^ 2) := by
    nlinarith [sq_nonneg (x 1 + s * x 2)]
  convert add_le_add hA hB using 1
  ring

private theorem max_distance (a b c d t : ℝ) (ha : |a - c| ≤ t) (hb : |b - d| ≤ t) :
    |max a b - max c d| ≤ t := by
  rcases abs_le.mp ha with ⟨ha₀, ha₁⟩
  rcases abs_le.mp hb with ⟨hb₀, hb₁⟩
  have h₁ : max a b ≤ max c d + t := max_le
    (by linarith [le_max_left c d]) (by linarith [le_max_right c d])
  have h₂ : max c d ≤ max a b + t := max_le
    (by linarith [le_max_left a b]) (by linarith [le_max_right a b])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem nuclear_lipschitz (x y : E) : |nuclear x - nuclear y| ≤ Real.sqrt 2 * ‖x - y‖ := by
  have h₁ (z : E) : planar₁ z = ‖plane 1 z‖ := by rw [plane_norm, planar₁, one_mul, one_mul]
  have h₂ (z : E) : planar₂ z = ‖plane (-1) z‖ := by
    rw [plane_norm, planar₂]
    ring_nf
  rw [nuclear_max x, nuclear_max y]
  refine max_distance _ _ _ _ _ ?_ ?_
  · rw [h₁, h₁]
    exact (abs_norm_sub_norm_le _ _).trans ((plane_sub 1 x y).symm ▸ plane_bound 1 (by norm_num) (x - y))
  · rw [h₂, h₂]
    exact (abs_norm_sub_norm_le _ _).trans
      ((plane_sub (-1) x y).symm ▸ plane_bound (-1) (by norm_num) (x - y))

private theorem angular_lipschitz (T U : E →L[ℝ] E) :
    |sphereMean T - sphereMean U| ≤ Real.sqrt 2 * ‖T - U‖ := by
  let _ : CompactSpace Sphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let _ : IsFiniteMeasure sphereMeasure := by unfold sphereMeasure; infer_instance
  have hInt (F : E →L[ℝ] E) : Integrable (fun u : Sphere => nuclear (F u)) sphereMeasure :=
    (nuclear_continuous.comp (F.continuous.comp continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpoint (u : Sphere) : |nuclear (T u) - nuclear (U u)| ≤ Real.sqrt 2 * ‖T - U‖ := by
    apply (nuclear_lipschitz (T u) (U u)).trans
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    change ‖(T - U) u‖ ≤ ‖T - U‖
    simpa [sphere_norm] using (T - U).le_opNorm (u : E)
  have hpos : 0 < sphereMeasure.real Set.univ := by rw [sphere_mass]; positivity
  unfold sphereMean
  rw [← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, ← integral_sub (hInt T) (hInt U)]
  calc
    _ ≤ ∫ u : Sphere, |nuclear (T u) - nuclear (U u)| ∂sphereMeasure := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Sphere, Real.sqrt 2 * ‖T - U‖ ∂sphereMeasure :=
      integral_mono ((hInt T).sub (hInt U)).abs (integrable_const _) hpoint
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_475125.main := by
  refine ⟨nuclear_max, ?_, ?_⟩
  · intro S _
    rw [nuclear_covariance_map, sphere_expectation]
  · intro S₁ S₂ _ _
    simp only [nuclear_covariance_map, sphere_expectation]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * Real.sqrt (2 * Real.pi) / 4)]
    calc
      _ ≤ (3 * Real.sqrt (2 * Real.pi) / 4) * (Real.sqrt 2 * ‖rootMap S₁ - rootMap S₂‖) :=
        mul_le_mul_of_nonneg_left (angular_lipschitz _ _) (by positivity)
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        calc
          _ = (3 / 4) * Real.sqrt 2 ^ 2 * Real.sqrt Real.pi * ‖rootMap S₁ - rootMap S₂‖ := by ring
          _ = _ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
