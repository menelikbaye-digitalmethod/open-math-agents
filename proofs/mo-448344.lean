import OMAStatements.S_mo_448344

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal BigOperators

noncomputable section

/- Characteristic functions determine all finite evaluation marginals. -/

namespace TorusNoise

open OMA.S_mo_448344

def toEvaluations (T : Distribution) : Test → ℝ := eval T

theorem measurable_evaluations : Measurable toEvaluations :=
  measurable_iff_comap_le.mpr le_rfl

theorem measurable_eval (f : Test) : Measurable fun T : Distribution ↦ T f :=
  (measurable_pi_apply f).comp measurable_evaluations

theorem measurable_from_eval {α : Type*} [MeasurableSpace α] (g : α → Distribution)
    (h : ∀ f : Test, Measurable fun x ↦ g x f) : Measurable g :=
  measurable_comap_iff.mpr (measurable_pi_iff.mpr h)

theorem characteristic_unique {μ ν : Measure Distribution}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : CharacteristicEquation μ) (hν : CharacteristicEquation ν) : μ = ν := by
  classical
  have hproj (s : Finset Test) :
      (μ.map toEvaluations).map s.restrict = (ν.map toEvaluations).map s.restrict := by
    have hπ : Measurable (s.restrict : (Test → ℝ) → (s → ℝ)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    let π : Distribution → (s → ℝ) := s.restrict ∘ toEvaluations
    have hπ' : Measurable π := hπ.comp measurable_evaluations
    rw [Measure.map_map hπ measurable_evaluations, Measure.map_map hπ measurable_evaluations]
    change μ.map π = ν.map π
    apply Measure.ext_of_charFunDual
    funext L
    let f : Test := ∑ i : s, L (Pi.single i 1) • i.1
    have heq (T : Distribution) : L (π T) = eval T f := by
      have hd : π T = ∑ i : s, (T i.1) • Pi.single i (1 : ℝ) := by
        ext j
        simp [π, toEvaluations, eval, Pi.single_apply]
      rw [hd, map_sum]
      simp only [f, eval, map_sum, map_smul, smul_eq_mul, mul_comm]
    simp only [charFunDual_apply]
    rw [integral_map hπ'.aemeasurable (by fun_prop),
      integral_map hπ'.aemeasurable (by fun_prop)]
    simp only [heq, mul_comm _ Complex.I]; rw [← hμ f, ← hν f]
  let P (s : Finset Test) := (μ.map toEvaluations).map s.restrict
  have hfinite (s : Finset Test) : IsFiniteMeasure (P s) := inferInstance
  have hmap : μ.map toEvaluations = ν.map toEvaluations :=
    IsProjectiveLimit.unique (P := P) (fun _ ↦ rfl) fun s ↦ (hproj s).symm
  ext t ht
  obtain ⟨u, hu, rfl⟩ := ht
  change μ (toEvaluations ⁻¹' u) = ν (toEvaluations ⁻¹' u)
  simpa only [Measure.map_apply measurable_evaluations hu] using
    congrArg (fun m : Measure (Test → ℝ) ↦ m u) hmap

theorem evaluation_gaussian {μ : Measure Distribution} [IsFiniteMeasure μ]
    (hμ : CharacteristicEquation μ) (f : Test) (hn : 0 ≤ energy f) :
    μ.map (fun T ↦ eval T f) = gaussianReal 0 (energy f).toNNReal := by
  have he : Measurable (fun T : Distribution ↦ eval T f) := measurable_eval f
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map he.aemeasurable (by fun_prop), charFun_gaussianReal]
  have h1 (T : Distribution) : eval T (t • f) = t * eval T f := map_smul T t f
  have h2 : energy (t • f) = t ^ 2 * energy f := by
    unfold energy
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by
      change (t * f.1 x) ^ 2 = t ^ 2 * f.1 x ^ 2
      ring
  have h3 := (hμ (t • f)).symm
  simp only [h1, phi, h2] at h3
  simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
    Real.coe_toNNReal _ hn] at *
  calc
    _ = (Real.exp (-(t ^ 2 * energy f) / 2) : ℂ) := by
      convert h3 using 2
      ext T
      congr 1
      push_cast
      ring
    _ = _ := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring

set_option maxHeartbeats 1000000 in
theorem gaussian_of_equation {μ : Measure Distribution} [IsFiniteMeasure μ]
    (hμ : CharacteristicEquation μ) : IsGaussian μ := by
  constructor
  intro L
  let L' : StrongDual ℝ (WeakBilin (topDualPairing ℝ Test)) :=
    { toLinearMap := L.toLinearMap, cont := L.continuous }
  obtain ⟨f, hf⟩ := LinearMap.dualEmbedding_surjective (𝕜 := ℝ) (E := StrongDual ℝ Test) (F := Test)
    (topDualPairing ℝ Test) L'
  have hf' : (L : Distribution → ℝ) = (fun T ↦ eval T f) :=
    (congrArg (fun (g : StrongDual ℝ (WeakBilin (topDualPairing ℝ Test))) ↦
      (g : Distribution → ℝ)) hf).symm
  simp only [hf']
  have he : Measurable (fun T : Distribution ↦ eval T f) := measurable_eval f
  have hn : 0 ≤ energy f := integral_nonneg fun _ ↦ sq_nonneg _
  have h := evaluation_gaussian hμ f hn
  change μ.map (fun T ↦ eval T f) =
    gaussianReal (∫ T, eval T f ∂μ) (variance (fun T ↦ eval T f) μ).toNNReal
  have hMean : (∫ T, eval T f ∂μ) = 0 := by
    rw [← integral_id_gaussianReal (μ := 0) (v := (energy f).toNNReal), ← h]
    exact (integral_map he.aemeasurable aestronglyMeasurable_id).symm
  have hVar : variance (fun T ↦ eval T f) μ = ((energy f).toNNReal : ℝ) := by
    rw [← variance_id_gaussianReal (μ := 0) (v := (energy f).toNNReal), ← h]
    exact (variance_map aemeasurable_id he.aemeasurable).symm
  rw [hMean, hVar, Real.toNNReal_coe]
  exact h

end TorusNoise

/- The derivatives of a periodic lift descend to the torus. -/

namespace TorusNoise

open OMA.S_mo_448344 UnitAddTorus
open scoped Interval

theorem projection_q : IsQuotientMap projection :=
  (IsOpenQuotientMap.piMap (fun _ : Fin 3 ↦
    QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ)))).isQuotientMap

theorem projection_add (x y : Cover) : projection (x + y) = projection x + projection y := by
  funext i
  exact AddCircle.coe_add 1 (x i) (y i)

def reps (z : Torus) : Cover :=
  (UnitAddTorus.measurableEquivPiIoc (0 : Cover) z).1

theorem reps_spec (z : Torus) : projection (reps z) = z :=
  (UnitAddTorus.measurableEquivPiIoc (0 : Cover)).symm_apply_apply z

theorem reps_mem (z : Torus) : reps z ∈ cube := by
  have h := (UnitAddTorus.measurableEquivPiIoc (0 : Cover) z).2
  exact ⟨fun i ↦ (h i).1.le, fun i ↦ by
    change reps z i ≤ (1 : ℝ)
    have hle : reps z i ≤ (0 : ℝ) + 1 := (h i).2
    rwa [zero_add] at hle⟩

theorem iteratedLift_congr (f : Test) (k : ℕ) (x y : Cover)
    (h : projection x = projection y) :
    iteratedFDeriv ℝ k (f.1 ∘ projection) x =
      iteratedFDeriv ℝ k (f.1 ∘ projection) y := by
  have he : (fun z : Cover ↦ (f.1 ∘ projection) (z + (x - y))) = f.1 ∘ projection := by
    funext z
    change f.1 (projection (z + (x - y))) = f.1 (projection z)
    have hy : projection ((x - y) + y) = projection y := by rw [sub_add_cancel, h]
    rw [projection_add, add_eq_right] at hy
    rw [projection_add, hy, add_zero]
  have hd := iteratedFDeriv_comp_add_right (𝕜 := ℝ) k (x - y) y (f := f.1 ∘ projection)
  rw [he, show y + (x - y) = x by abel] at hd
  exact hd.symm

abbrev Frequency := Fin 3 → ℤ

def coordVec (i : Fin 3) : Cover := Pi.single i 1

def shift (i : Fin 3) (t : UnitAddCircle) : Torus := Pi.single i t

theorem shift_continuous (i : Fin 3) : Continuous (shift i) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j
    simp only [shift, Pi.single_eq_same]
    exact continuous_id
  · simpa [shift, Pi.single_eq_of_ne h] using
      (continuous_const : Continuous fun _ : UnitAddCircle ↦ (0 : UnitAddCircle))

theorem projection_line (i : Fin 3) (r : Cover) (t : ℝ) :
    projection (r + t • coordVec i) = projection r + shift i (t : UnitAddCircle) := by
  rw [projection_add]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp [projection, coordVec, shift]
  · simp [projection, coordVec, shift, Pi.single_eq_of_ne h]

def direction (f : Test) (i : Fin 3) (k : ℕ) : C(Torus, ℂ) where
  toFun z := (iteratedFDeriv ℝ k (f.1 ∘ projection) (reps z) (fun _ ↦ coordVec i) : ℝ)
  continuous_toFun := by
    apply projection_q.continuous_iff.mpr
    have hh (x : Cover) :
        iteratedFDeriv ℝ k (f.1 ∘ projection) (reps (projection x)) =
          iteratedFDeriv ℝ k (f.1 ∘ projection) x :=
      iteratedLift_congr f k _ _ (reps_spec (projection x))
    have hcont : Continuous fun x : Cover ↦
        iteratedFDeriv ℝ k (f.1 ∘ projection) x (fun _ ↦ coordVec i) :=
      (ContinuousMultilinearMap.apply ℝ _ _ _).continuous.comp
        ((liftTest f).2.continuous_iteratedFDeriv (m := k) (WithTop.coe_le_coe.mpr le_top))
    change Continuous (fun x : Cover ↦
      ((iteratedFDeriv ℝ k (f.1 ∘ projection) (reps (projection x)) _ : ℝ) : ℂ))
    simp_rw [hh]
    exact Complex.continuous_ofReal.comp hcont

theorem direction_at_proj (f : Test) (i : Fin 3) (k : ℕ) (r : Cover) :
    direction f i k (projection r) =
      (iteratedFDeriv ℝ k (f.1 ∘ projection) r (fun _ ↦ coordVec i) : ℝ) := by
  change ((iteratedFDeriv ℝ k (f.1 ∘ projection) (reps (projection r)) _ : ℝ) : ℂ) = _
  rw [iteratedLift_congr f k _ r (reps_spec (projection r))]

theorem direction_zero (f : Test) (i : Fin 3) (z : Torus) :
    direction f i 0 z = (f.1 z : ℂ) := by
  change ((iteratedFDeriv ℝ 0 (f.1 ∘ projection) (reps z) _ : ℝ) : ℂ) = _
  simp [iteratedFDeriv_zero_apply, reps_spec]

theorem direction_line_deriv (f : Test) (i : Fin 3) (k : ℕ) (z : Torus) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ direction f i k (z + shift i (u : UnitAddCircle)))
      (direction f i (k + 1) (z + shift i (t : UnitAddCircle))) t := by
  let r : Cover := reps z
  let e : Cover := coordVec i
  have hp (u : ℝ) : z + shift i (u : UnitAddCircle) = projection (r + u • e) := by
    rw [projection_line, reps_spec]
  simp_rw [hp, direction_at_proj]
  apply HasDerivAt.ofReal_comp
  let x : Cover := r + t • e
  let derivs : Cover → ℝ := fun y ↦ iteratedFDeriv ℝ k (f.1 ∘ projection) y (fun _ ↦ e)
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k (f.1 ∘ projection)) x :=
    ((liftTest f).2.differentiable_iteratedFDeriv (m := k) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))).differentiableAt
  have hD : DifferentiableAt ℝ derivs x := hd.continuousMultilinear_apply_const _
  have hcurve : HasDerivAt (fun u : ℝ ↦ r + u • e) e t := by
    simpa using (((hasDerivAt_id t).smul_const e).const_add r)
  have hh := hD.hasFDerivAt.comp_hasDerivAt t hcurve
  have hh' : HasDerivAt (fun u : ℝ ↦ derivs (r + u • e))
      ((fderiv ℝ derivs x) e) t := hh
  have heq : iteratedFDeriv ℝ (k + 1) (f.1 ∘ projection) x (fun _ ↦ e) =
      (fderiv ℝ derivs x) e := hd.iteratedFDeriv_succ_apply_left' (m := fun _ ↦ e)
  change HasDerivAt (fun u ↦ derivs (r + u • e))
    (iteratedFDeriv ℝ (k + 1) (f.1 ∘ projection) x (fun _ ↦ e)) t
  rwa [heq]

theorem direction_bound (f : Test) (i : Fin 3) (k : ℕ) (z : Torus) :
    ‖direction f i k z‖ ≤ testSeminorm k f := by
  have he : ‖coordVec i‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
    by_cases h : j = i
    · simp [coordVec, h]
    · simp [coordVec, Pi.single_eq_of_ne h]
  have hb := (derivatives k f).norm_coe_le_norm ⟨reps z, reps_mem z⟩
  change ‖iteratedFDeriv ℝ k (f.1 ∘ projection) (reps z)‖ ≤ testSeminorm k f at hb
  change ‖((iteratedFDeriv ℝ k (f.1 ∘ projection) (reps z) _ : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real]
  refine ((iteratedFDeriv ℝ k (f.1 ∘ projection) (reps z)).le_opNorm _).trans ?_
  have hp : (∏ _ : Fin k, ‖coordVec i‖) ≤ 1 := by
    simpa using Finset.prod_le_prod (s := Finset.univ)
      (fun (_ : Fin k) _ ↦ norm_nonneg (coordVec i)) (fun _ _ ↦ he)
  exact (mul_le_of_le_one_right (norm_nonneg _) hp).trans hb

end TorusNoise

/- Translation invariance reduces integration by parts to a circle slice. -/

namespace TorusNoise

open OMA.S_mo_448344 UnitAddTorus AddCircle
open scoped Interval

theorem torusVolume_prob : IsProbabilityMeasure torusVolume :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun (_ : Fin 3) ↦
    AddCircle.haarAddCircle (T := 1)))

instance : IsProbabilityMeasure torusVolume := torusVolume_prob

local instance : Measure.IsAddRightInvariant torusVolume :=
  inferInstanceAs (Measure.IsAddRightInvariant (Measure.pi fun (_ : Fin 3) ↦
    AddCircle.haarAddCircle (T := 1)))

theorem fourier_shift (n : Frequency) (z : Torus) (i : Fin 3) (t : UnitAddCircle) :
    mFourier n (z + shift i t) = mFourier n z * fourier (n i) t := by
  have h (j : Fin 3) : fourier (n j) ((z + shift i t) j) =
      fourier (n j) (z j) * fourier (n j) (shift i t j) := by
    simp only [Pi.add_apply, fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
  simp only [mFourier, ContinuousMap.coe_mk, h, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp [shift]
  · intro j _ hj
    simp [shift, Pi.single_eq_of_ne hj]
  · simp

def slice (F : C(Torus, ℂ)) (z : Torus) (i : Fin 3) (t : UnitAddCircle) : ℂ :=
  F (z + shift i t)

theorem slice_averaged (F : C(Torus, ℂ)) (n : Frequency) (i : Fin 3) :
    mFourierCoeff F n = ∫ z : Torus, mFourier (-n) z *
      fourierCoeff (slice F z i) (n i) ∂torusVolume := by
  let Q (z : Torus) (t : UnitAddCircle) := mFourier (-n) (z + shift i t) * F (z + shift i t)
  have hc : Continuous (Function.uncurry Q) := by
    have h := shift_continuous i
    unfold Q Function.uncurry
    fun_prop
  have hprod : Integrable (Function.uncurry Q)
      (torusVolume.prod (AddCircle.haarAddCircle (T := 1))) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh (t : UnitAddCircle) : ∫ z : Torus, Q z t ∂torusVolume = mFourierCoeff F n :=
    integral_add_right_eq_self (μ := torusVolume) (fun z ↦ mFourier (-n) z * F z) (shift i t)
  calc
    _ = ∫ t : UnitAddCircle, (∫ z : Torus, Q z t ∂torusVolume) ∂AddCircle.haarAddCircle := by
      simp_rw [hh, integral_const, probReal_univ, one_smul]
    _ = ∫ z : Torus, (∫ t : UnitAddCircle, Q z t ∂AddCircle.haarAddCircle) ∂torusVolume :=
      (integral_integral_swap hprod).symm
    _ = _ := by
      congr 1
      funext z
      simp only [Q, fourier_shift, Pi.neg_apply, mul_assoc, fourierCoeff, smul_eq_mul, slice]
      rw [integral_const_mul]

theorem slice_coeff_step (f : Test) (i : Fin 3) (k : ℕ) (z : Torus)
    (j : ℤ) (hj : j ≠ 0) :
    fourierCoeff (slice (direction f i (k + 1)) z i) j =
      (2 * (Real.pi : ℂ) * Complex.I * j) * fourierCoeff (slice (direction f i k) z i) j := by
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  let F (t : ℝ) := slice (direction f i k) z i (t : UnitAddCircle)
  let G (t : ℝ) := slice (direction f i (k+1)) z i (t : UnitAddCircle)
  have H (t : ℝ) : HasDerivAt F (G t) t := direction_line_deriv f i k z t
  have hG : Continuous G := by
    have h₁ := shift_continuous i
    have h₂ := AddCircle.continuous_mk' (1 : ℝ)
    unfold G slice
    fun_prop
  have eqF : fourierCoeffOn h01 F j = fourierCoeff (slice (direction f i k) z i) j := by
    rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral _ _ 0]
    simp [F]
  have eqG : fourierCoeffOn h01 G j = fourierCoeff (slice (direction f i (k+1)) z i) j := by
    rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral _ _ 0]
    simp [G]
  have hEnds : F 1 = F 0 := by
    change slice (direction f i k) z i ((1 : ℝ) : UnitAddCircle) =
      slice (direction f i k) z i ((0 : ℝ) : UnitAddCircle)
    rw [coe_period, coe_zero]
  rw [← eqF, ← eqG]
  rw [fourierCoeffOn_of_hasDerivAt h01 hj (fun t _ ↦ H t) (hG.intervalIntegrable _ _), hEnds]
  have hFactor : (2 * (Real.pi : ℂ) * Complex.I * j) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by simp [Real.pi_ne_zero]))
      Complex.I_ne_zero) (by exact_mod_cast hj)
  push_cast
  simp only [sub_self, mul_zero, zero_sub, sub_zero, one_mul]
  field_simp

theorem fourier_derivative (f : Test) (n : Frequency) (i : Fin 3) (hi : n i ≠ 0) (k : ℕ) :
    mFourierCoeff (direction f i k) n =
      (2 * (Real.pi : ℂ) * Complex.I * n i)^k * mFourierCoeff (direction f i 0) n := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = (2 * (Real.pi : ℂ) * Complex.I * n i) * mFourierCoeff (direction f i k) n := by
        rw [slice_averaged _ n i, slice_averaged _ n i, ← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun z ↦ by
          dsimp only
          rw [slice_coeff_step f i k z (n i) hi]
          ring
      _ = _ := by rw [ih, pow_succ]; ring

theorem mFourier_apply_norm (n : Frequency) (z : Torus) : ‖mFourier n z‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply, Circle.norm_coe,
    Finset.prod_const_one]

theorem derivative_coefficient_bound (f : Test) (n : Frequency) (i : Fin 3) (k : ℕ) :
    ‖mFourierCoeff (direction f i k) n‖ ≤ testSeminorm k f := by
  unfold mFourierCoeff
  refine (norm_integral_le_of_norm_le_const (μ := torusVolume) (C := testSeminorm k f) (ae_of_all _ fun z ↦ ?_)).trans_eq ?_
  · rw [smul_eq_mul, norm_mul, mFourier_apply_norm, one_mul]
    exact direction_bound f i k z
  · rw [probReal_univ, mul_one]

end TorusNoise

/- Summably bounded coefficients give a measure on the continuous dual. -/

namespace TorusNoise

open OMA.S_mo_448344

variable {ι : Type*}

def gaussianProduct (ι : Type*) : Measure (ι → ℝ) :=
  Measure.infinitePi fun _ ↦ gaussianReal 0 1

instance : IsProbabilityMeasure (gaussianProduct ι) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun (_ : ι) ↦ gaussianReal 0 1))

theorem gaussianCoordinate (j : ι) :
    MeasurePreserving (fun sample : ι → ℝ ↦ sample j) (gaussianProduct ι) (gaussianReal 0 1) :=
  measurePreserving_eval_infinitePi (fun _ ↦ gaussianReal 0 1) j

variable [Countable ι]

def weightedMass (w : ι → ℝ) (sample : ι → ℝ) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (w j * ‖sample j‖)

theorem measurable_mass (w : ι → ℝ) : Measurable (weightedMass w) := by
  unfold weightedMass
  exact Measurable.tsum fun j ↦ by fun_prop

theorem ae_finite_mass (w : ι → ℝ) (hw₀ : ∀ j, 0 ≤ w j) (hw : Summable w) :
    ∀ᵐ sample ∂(gaussianProduct ι), weightedMass w sample < (⊤ : ℝ≥0∞) := by
  apply ae_lt_top (measurable_mass w)
  have hMoment : (∫⁻ z : ℝ, ENNReal.ofReal ‖z‖ ∂(gaussianReal 0 1)) ≠ (⊤ : ℝ≥0∞) := by
    have hh : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) := by
      apply memLp_one_iff_integrable.mp
      simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 1)
    simpa only [ofReal_norm, id_eq] using hh.hasFiniteIntegral.ne
  unfold weightedMass
  rw [lintegral_tsum (fun j ↦ Measurable.aemeasurable (by fun_prop)),
    tsum_congr (fun j ↦ ?_)]
  · rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top hw.tsum_ofReal_ne_top hMoment
  · simp_rw [ENNReal.ofReal_mul (hw₀ j)]
    rw [lintegral_const_mul _ (by fun_prop)]
    congr 1
    exact (gaussianCoordinate j).lintegral_comp (f := fun z : ℝ ↦ ENNReal.ofReal ‖z‖) (by fun_prop)

omit [Countable ι] in
theorem mass_summable (w : ι → ℝ) (hw₀ : ∀ j, 0 ≤ w j) (sample : ι → ℝ)
    (hsample : weightedMass w sample < (⊤ : ℝ≥0∞)) : Summable fun j ↦ w j * ‖sample j‖ := by
  have h : Summable (fun j ↦ (ENNReal.ofReal (w j * ‖sample j‖)).toReal) :=
    (ENNReal.hasSum_toReal hsample.ne).summable
  exact h.congr fun j ↦ ENNReal.toReal_ofReal (mul_nonneg (hw₀ j) (norm_nonneg _))

theorem test_withSeminorms : WithSeminorms testSeminorm := ⟨rfl⟩

omit [Countable ι] in
theorem normal_finite_char (a : ι → ℝ) (s : Finset ι) :
    (∫ sample : ι → ℝ, Complex.exp (Complex.I * ((∑ j ∈ s, a j * sample j : ℝ) : ℂ))
      ∂(gaussianProduct ι)) =
        Complex.exp (-((∑ j ∈ s, a j ^ 2 : ℝ) : ℂ) / 2) := by
  let X (j : ι) (sample : ι → ℝ) := sample j
  have hX : iIndepFun X (gaussianProduct ι) :=
    iIndepFun_infinitePi (P := fun _ ↦ gaussianReal 0 1)
      (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  have hInd := hX.restrict s
  have hintegral (j : s) :
      (∫ z : ℝ, Complex.exp (Complex.I * (↑(a j.1 * z) : ℂ)) ∂(gaussianReal 0 1)) =
        Complex.exp (-(↑(a j.1 ^ 2) : ℂ) / 2) := by
    calc
      _ = charFun (gaussianReal 0 1) (a j.1) := by
        rw [charFun_apply]
        apply integral_congr_ae
        exact ae_of_all _ fun z ↦ by
          simp only [RCLike.inner_apply, conj_trivial]
          push_cast
          ring_nf
      _ = _ := by
        rw [charFun_gaussianReal]
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
          one_mul, zero_sub, Complex.ofReal_pow]
        ring_nf
  let H (j : s) (z : ℝ) := Complex.exp (Complex.I * (↑(a j.1 * z) : ℂ))
  have hH (j : s) : Continuous (H j) := by
    unfold H
    fun_prop
  have hproduct (sample : ι → ℝ) :
      Complex.exp (Complex.I * ((∑ j ∈ s, a j * sample j : ℝ) : ℂ)) =
        ∏ j : s, H j ((s.restrict X) j sample) := by
    rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_attach]
    rfl
  simp_rw [hproduct]
  rw [hInd.integral_fun_prod_comp (f := H)
    (fun j ↦ (measurable_pi_apply j.1).aemeasurable)
    (fun j ↦ (hH j).measurable.aestronglyMeasurable)]
  calc
    _ = ∏ j : s, Complex.exp (-(↑(a j.1 ^ 2) : ℂ) / 2) := by
      congr 1
      ext j
      have hmap := integral_map (μ := gaussianProduct ι) (gaussianCoordinate j.1).measurable.aemeasurable
        (hH j).measurable.aestronglyMeasurable
      rw [(gaussianCoordinate j.1).map_eq] at hmap
      exact hmap.symm.trans (hintegral j)
    _ = _ := by
      have hsum : (∑ j : s, (↑(a j.1 ^ 2) : ℂ)) = ∑ j ∈ s, (↑(a j ^ 2) : ℂ) := by
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach s (fun j ↦ (↑(a j ^ 2) : ℂ))
      rw [← Complex.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib, hsum, Complex.ofReal_sum]

theorem char_from_coefficients (a : ι → Test →ₗ[ℝ] ℝ) (w : ι → ℝ)
    (hw₀ : ∀ j, 0 ≤ w j) (hw : Summable w) (K : Finset ℕ) (C : ℝ≥0)
    (ha : ∀ j f, ‖a j f‖ ≤ w j * (C • K.sup testSeminorm) f)
    (hsq : ∀ f, HasSum (fun j ↦ (a j f) ^ 2) (energy f)) :
    ∃ μ : Measure Distribution, IsProbabilityMeasure μ ∧ CharacteristicEquation μ := by
  classical
  let B : Seminorm ℝ Test := C • K.sup testSeminorm
  have hB (f : Test) : 0 ≤ B f := apply_nonneg B f
  have hcontrol (sample : ι → ℝ) (j : ι) (f : Test) :
      ‖a j f * sample j‖ ≤ (w j * ‖sample j‖) * B f := by
    rw [norm_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (ha j f) (norm_nonneg _)
  have hsum (sample : ι → ℝ) (hsample : weightedMass w sample < (⊤ : ℝ≥0∞)) (f : Test) :
      Summable (fun j ↦ a j f * sample j) :=
    Summable.of_norm_bounded ((mass_summable w hw₀ sample hsample).mul_right _) (fun j ↦ hcontrol sample j f)
  let asLinear (sample : ι → ℝ) (hsample : weightedMass w sample < (⊤ : ℝ≥0∞)) : Test →ₗ[ℝ] ℝ := {
    toFun f := ∑' j, a j f * sample j
    map_add' f g := by
      simp only [map_add, add_mul]
      exact (hsum sample hsample f).tsum_add (hsum sample hsample g)
    map_smul' r f := by
      simp only [map_smul, RingHom.id_apply, smul_eq_mul, mul_assoc]
      exact tsum_mul_left
  }
  let goodDist (sample : ι → ℝ) (hsample : weightedMass w sample < (⊤ : ℝ≥0∞)) : Distribution :=
    StrongDual.toWeakDual {
      toLinearMap := asLinear sample hsample
      cont := by
        apply test_withSeminorms.continuous_normedSpace_rng ℝ
        let c : ℝ := ∑' j, w j * ‖sample j‖
        have hc : 0 ≤ c := tsum_nonneg fun j ↦ mul_nonneg (hw₀ j) (norm_nonneg _)
        refine ⟨K, ⟨c * C, mul_nonneg hc C.2⟩, fun f ↦ ?_⟩
        change ‖∑' j, a j f * sample j‖ ≤ (c * C) * (K.sup testSeminorm) f
        have h := norm_tsum_le_tsum_norm ((hsum sample hsample f).norm)
        refine h.trans ?_
        calc
          _ ≤ ∑' j, (w j * ‖sample j‖) * B f :=
            (hsum sample hsample f).norm.tsum_le_tsum (fun j ↦ hcontrol sample j f)
              ((mass_summable w hw₀ sample hsample).mul_right _)
          _ = _ := by rw [tsum_mul_right]; change c * (C * _) = _; ring
    }
  let mapping (sample : ι → ℝ) : Distribution :=
    if hsample : weightedMass w sample < (⊤ : ℝ≥0∞) then goodDist sample hsample else 0
  have hg (sample : ι → ℝ) (f : Test) :
      eval (mapping sample) f =
        if weightedMass w sample < (⊤ : ℝ≥0∞) then ∑' j, a j f * sample j else 0 := by
    unfold mapping
    split_ifs with h <;> rfl
  have hm : Measurable mapping := by
    apply measurable_from_eval
    intro f
    change Measurable (fun sample ↦ eval (mapping sample) f)
    simp_rw [hg]
    exact (Measurable.tsum (fun j ↦ by fun_prop)).ite
      (measurableSet_lt (measurable_mass w) measurable_const) measurable_const
  refine ⟨(gaussianProduct ι).map mapping, Measure.isProbabilityMeasure_map hm.aemeasurable, ?_⟩
  intro f
  rw [integral_map hm.aemeasurable (by
    exact Measurable.aestronglyMeasurable (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_eval f)))))]
  let integrand (s : Finset ι) (sample : ι → ℝ) :=
    Complex.exp (Complex.I * (↑(∑ j ∈ s, a j f * sample j) : ℂ))
  have hDCT : Tendsto (fun s ↦ ∫ sample, integrand s sample ∂(gaussianProduct ι)) atTop
      (𝓝 (∫ sample, Complex.exp (Complex.I * (eval (mapping sample) f : ℂ)) ∂(gaussianProduct ι))) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ 1)
    · exact Eventually.of_forall fun s ↦ Measurable.aestronglyMeasurable (by unfold integrand; fun_prop)
    · exact Eventually.of_forall fun s ↦ ae_of_all _ fun sample ↦ by
        simp [integrand, Complex.norm_exp, Complex.mul_re]
    · exact integrable_const _
    · filter_upwards [ae_finite_mass w hw₀ hw] with sample hsample
      rw [hg, if_pos hsample]
      exact (Complex.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (hsum sample hsample f).hasSum)))
  have hLimit : Tendsto (fun s ↦ ∫ sample, integrand s sample ∂(gaussianProduct ι)) atTop
      (𝓝 (phi f : ℂ)) := by
    simp_rw [integrand, normal_finite_char]
    rw [phi, Complex.ofReal_exp]
    have hT : Tendsto (fun s : Finset ι ↦ (∑ j ∈ s, (a j f)^2))
        atTop (𝓝 (energy f)) := hsq f
    apply Complex.continuous_exp.continuousAt.tendsto.comp
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
      using ((Complex.continuous_ofReal.continuousAt.tendsto.comp hT).neg.div_const (2 : ℂ))
  exact tendsto_nhds_unique hLimit hDCT

end TorusNoise

/- Fourier decay and Parseval give the needed bounds and variances. -/

namespace TorusNoise

open OMA.S_mo_448344 UnitAddTorus

def complexTest : Test →ₗ[ℝ] C(Torus, ℂ) where
  toFun f := direction f 0 0
  map_add' f g := by
    ext1 z
    simp only [ContinuousMap.add_apply, direction_zero]
    exact Complex.ofReal_add _ _
  map_smul' r f := by
    ext1 z
    simp only [ContinuousMap.smul_apply, RingHom.id_apply, direction_zero]
    exact Complex.ofReal_mul _ _

def complexCoefficient (n : Frequency) : C(Torus, ℂ) →ₗ[ℂ] ℂ where
  toFun g := mFourierCoeff g n
  map_add' g h := by
    unfold mFourierCoeff
    have hG := ((mFourier (-n)).continuous.mul g.continuous).integrable_of_hasCompactSupport
      (μ := torusVolume) (HasCompactSupport.of_compactSpace _)
    have hH := ((mFourier (-n)).continuous.mul h.continuous).integrable_of_hasCompactSupport
      (μ := torusVolume) (HasCompactSupport.of_compactSpace _)
    change (∫ z : Torus, mFourier (-n) z * (g z + h z) ∂torusVolume) =
      (∫ z : Torus, mFourier (-n) z * g z ∂torusVolume) +
      (∫ z : Torus, mFourier (-n) z * h z ∂torusVolume)
    simp_rw [mul_add]
    exact integral_add hG hH
  map_smul' c g := by
    unfold mFourierCoeff
    simp_rw [RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm _ c,
      integral_const_mul]

abbrev Index := Frequency × Bool

def coefficients (j : Index) : Test →ₗ[ℝ] ℝ :=
  (if j.2 then Complex.reCLM.toLinearMap else Complex.imCLM.toLinearMap).comp
    (((complexCoefficient j.1).restrictScalars ℝ).comp complexTest)

def decay1 (n : ℤ) : ℝ := (↑(max 1 n.natAbs) ^ 2)⁻¹

def decay (n : Frequency) : ℝ := ∏ i, decay1 (n i)

def weights (j : Index) : ℝ := decay j.1

theorem decay1_nonneg (n : ℤ) : 0 ≤ decay1 n :=
  inv_nonneg.mpr (sq_nonneg _)

theorem decay_nonneg (n : Frequency) : 0 ≤ decay n :=
  Finset.prod_nonneg fun i _ ↦ decay1_nonneg (n i)

theorem decay1_summable : Summable decay1 := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hp := (Real.summable_nat_pow_inv (p := 2)).mpr (by decide)
  have hn : Summable (fun n : ℕ ↦ decay1 n) := by
    apply (summable_nat_add_iff 1).mp
    convert (summable_nat_add_iff 1).mpr hp using 1
    funext n
    simp only [decay1, Int.natAbs_natCast, max_eq_right (show 1 ≤ n + 1 by omega)]
  exact ⟨hn, by simpa only [decay1, Int.natAbs_neg] using hn⟩

theorem summable_mul_pair {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) (hf : Summable f) (hg : Summable g) :
    Summable (fun p : α × β ↦ f p.1 * g p.2) := by
  refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (hf₀ p.1) (hg₀ p.2)).mpr ⟨?_, ?_⟩
  · exact fun x ↦ hg.mul_left (f x)
  · simpa only [tsum_mul_left] using hf.mul_right (∑' y, g y)

theorem decay_summable : Summable decay := by
  let e : (ℤ × ℤ × ℤ) ≃ Frequency :=
    { toFun := fun n ↦ ![n.1, n.2.1, n.2.2]
      invFun := fun n ↦ (n 0, n 1, n 2)
      left_inv := fun _ ↦ rfl
      right_inv := fun n ↦ by ext i; fin_cases i <;> rfl }
  apply e.summable_iff.mp
  have hh := summable_mul_pair decay1_nonneg decay1_nonneg decay1_summable decay1_summable
  have hhh := summable_mul_pair decay1_nonneg
    (fun p : ℤ × ℤ ↦ mul_nonneg (decay1_nonneg p.1) (decay1_nonneg p.2)) decay1_summable hh
  apply hhh.congr
  intro n
  change _ = (∏ i, decay1 (e n i))
  rw [Fin.prod_univ_three, mul_assoc]
  rfl

theorem weights_summable : Summable weights := by
  apply (summable_prod_of_nonneg (f := weights) fun j ↦ decay_nonneg j.1).mpr
  refine ⟨fun _ ↦ summable_of_hasFiniteSupport (Set.toFinite _), ?_⟩
  simpa only [weights, tsum_fintype, Fintype.sum_bool, ← two_mul] using decay_summable.mul_left 2

def seminormsUsed : Finset ℕ := {0, 6}

theorem fourier_decay (f : Test) (n : Frequency) :
    ‖mFourierCoeff (complexTest f) n‖ ≤ decay n * (seminormsUsed.sup testSeminorm) f := by
  classical
  have h0 (i : Fin 3) : direction f i 0 = complexTest f := by
    ext1 z
    change direction f i 0 z = direction f 0 0 z
    rw [direction_zero, direction_zero]
  have hp (k : ℕ) (hk : k ∈ seminormsUsed) :
      testSeminorm k f ≤ (seminormsUsed.sup testSeminorm) f :=
    (Finset.le_sup (f := testSeminorm) hk) f
  by_cases hz : n = 0
  · have hw : decay n = 1 := by subst n; simp [decay, decay1]
    rw [hw, one_mul, ← h0 0]
    exact (derivative_coefficient_bound f n 0 0).trans (hp 0 (by simp [seminormsUsed]))
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun j ↦ (n j).natAbs) Finset.univ_nonempty
  have hi : n i ≠ 0 := by
    intro he
    apply hz
    funext j
    have h := hmax j (Finset.mem_univ j)
    simpa [he] using h
  let m : ℝ := (n i).natAbs
  have hm : 1 ≤ m := by
    have h : (n i).natAbs ≠ 0 := by simpa using hi
    change (1 : ℝ) ≤ ((n i).natAbs : ℝ)
    exact_mod_cast (show 1 ≤ (n i).natAbs by omega)
  let B : ℝ := ∏ j : Fin 3, (↑(max 1 (n j).natAbs) : ℝ)^2
  have hBpos : 0 < B := Finset.prod_pos fun j _ ↦ by
    have h : 0 < (max 1 (n j).natAbs : ℕ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have hB : B ≤ m^6 := by
    calc
      B ≤ ∏ _ : Fin 3, m^2 := by
        apply Finset.prod_le_prod (fun _ _ ↦ sq_nonneg _)
        intro j hj
        apply pow_le_pow_left₀ (by positivity) _ 2
        push_cast
        apply max_le hm
        change ((n j).natAbs : ℝ) ≤ ((n i).natAbs : ℝ)
        exact_mod_cast hmax j hj
      _ = _ := by simp [Finset.prod_const, ← pow_mul]
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * n i
  have hc : ‖c‖ = 2 * Real.pi * m := by
    simp [c, m, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg Real.pi_pos.le]
  have hmc : m ≤ ‖c‖ := by
    rw [hc]
    exact le_mul_of_one_le_left (zero_le_one.trans hm) (by linarith [Real.pi_gt_three])
  have hdc := derivative_coefficient_bound f n i 6
  rw [fourier_derivative f n i hi 6, h0 i, norm_mul, norm_pow] at hdc
  have hW : decay n = B⁻¹ := by simp only [decay, decay1, B, Finset.prod_inv_distrib]
  rw [hW, ← div_eq_inv_mul, le_div_iff₀ hBpos]
  rw [mul_comm]
  apply le_trans _ (hdc.trans (hp 6 (by simp [seminormsUsed])))
  exact mul_le_mul_of_nonneg_right (hB.trans (pow_le_pow_left₀ (zero_le_one.trans hm) hmc 6))
    (norm_nonneg _)

theorem coefficient_bound (j : Index) (f : Test) :
    ‖coefficients j f‖ ≤ weights j * ((1 : ℝ≥0) • seminormsUsed.sup testSeminorm) f := by
  rw [one_smul]
  refine le_trans ?_ (fourier_decay f j.1)
  rcases j with ⟨n, b⟩
  cases b
  · exact Complex.abs_im_le_norm _
  · exact Complex.abs_re_le_norm _

theorem coefficient_energy (f : Test) :
    HasSum (fun j : Index ↦ (coefficients j f)^2) (energy f) := by
  let F := complexTest f
  let g : Lp ℂ 2 torusVolume := F.toLp 2 torusVolume ℂ
  have hP := hasSum_sq_mFourierCoeff g
  have hE : (∫ z : Torus, ‖g z‖^2 ∂torusVolume) = energy f := by
    apply integral_congr_ae
    filter_upwards [F.coeFn_toLp (p := 2) (𝕜 := ℂ) torusVolume] with z hz
    change g z = F z at hz
    rw [hz]
    change ‖direction f 0 0 z‖^2 = f.1 z^2
    rw [direction_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change HasSum _ (∫ z : Torus, ‖g z‖^2 ∂torusVolume) at hP
  rw [hE] at hP
  have hc (n : Frequency) : mFourierCoeff g n = mFourierCoeff F n :=
    UnitAddTorus.mFourierCoeff_toLp F n
  have hPF : HasSum (fun n ↦ ‖mFourierCoeff F n‖^2) (energy f) :=
    hP.congr_fun fun n ↦ congrArg (fun z : ℂ ↦ ‖z‖^2) (hc n).symm
  have hsum (n : Frequency) :
      (∑' b : Bool, (coefficients (n, b) f)^2) = ‖mFourierCoeff F n‖^2 := by
    rw [tsum_fintype, Fintype.sum_bool, Complex.sq_norm, Complex.normSq_apply]
    change (mFourierCoeff F n).re^2 + (mFourierCoeff F n).im^2 = _
    ring
  let a (j : Index) : ℝ := (coefficients j f)^2
  have hS : Summable a :=
    (summable_prod_of_nonneg (f := a) fun _ ↦ sq_nonneg _).mpr
      ⟨fun _ ↦ summable_of_hasFiniteSupport (Set.toFinite _), by simp_rw [a, hsum]; exact hPF.summable⟩
  have heq : (∑' j, a j) = energy f := by
    rw [hS.tsum_prod' (fun _ ↦ summable_of_hasFiniteSupport (Set.toFinite _))]
    simp_rw [a, hsum]
    exact hPF.tsum_eq
  simpa only [heq] using hS.hasSum

end TorusNoise

open OMA.S_mo_448344 TorusNoise in
theorem OMA.solution : type_of% @OMA.S_mo_448344.main := by
  obtain ⟨μ, hμ, h⟩ := char_from_coefficients coefficients weights
    (fun j ↦ decay_nonneg j.1) weights_summable seminormsUsed 1 coefficient_bound coefficient_energy
  let : IsProbabilityMeasure μ := hμ
  refine ⟨μ, ⟨gaussian_of_equation h, h⟩, ?_⟩
  intro ν hν
  let : IsGaussian ν := hν.1
  exact characteristic_unique hν.2 h
