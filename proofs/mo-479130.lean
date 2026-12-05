import OMAStatements.S_mo_479130

namespace OMA.S_mo_479130

open Matrix MeasureTheory ProbabilityTheory Set Unitary
open scoped ENNReal

private theorem le_smallest_iff_posSemidef {n : ℕ} (hn : 0 < n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) (r : ℝ) :
    r ≤ smallestEigenvalue hn hB ↔ (B - r • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  -- In the eigenbasis of B, subtracting r times the identity shifts every diagonal entry.
  let U := conjStarAlgAut ℝ _ hB.eigenvectorUnitary
  have hB' : B = U (diagonal hB.eigenvalues) := by
    simpa [U] using hB.spectral_theorem
  have hdiag :
      diagonal hB.eigenvalues - r • (1 : Matrix (Fin n) (Fin n) ℝ) =
        diagonal (fun i ↦ hB.eigenvalues i - r) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [smul_eq_mul]
    · simp [diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hshift :
      B - r • (1 : Matrix (Fin n) (Fin n) ℝ) =
        U (diagonal (fun i ↦ hB.eigenvalues i - r)) := by
    calc
      B - r • (1 : Matrix (Fin n) (Fin n) ℝ) = U (diagonal hB.eigenvalues) - r • 1 :=
        congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M - r • 1) hB'
      _ = U (diagonal hB.eigenvalues - r • 1) := by rw [map_sub, map_smul, map_one]
      _ = U (diagonal (fun i ↦ hB.eigenvalues i - r)) := congrArg (fun M ↦ U M) hdiag
  rw [hshift]
  change r ≤ smallestEigenvalue hn hB ↔
    (conjStarAlgAut ℝ _ hB.eigenvectorUnitary (diagonal (fun i ↦ hB.eigenvalues i - r))).PosSemidef
  rw [conjStarAlgAut_apply,
    isUnit_coe.posSemidef_star_right_conjugate_iff, posSemidef_diagonal_iff]
  unfold smallestEigenvalue
  rw [Finset.le_min'_iff]
  simp [Finset.mem_image, sub_nonneg]

private theorem measurableSet_spectral_tail {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (b : Fin n → ℝ) (r : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n) |
      r ≤ smallestEigenvalue hn (updateHermitian hA (x.ofLp + b))} := by
  let M := fun x : EuclideanSpace ℝ (Fin n) ↦ rankOneUpdate A (x.ofLp + b) - r • 1
  have hM (x : EuclideanSpace ℝ (Fin n)) : (M x).IsHermitian :=
    (updateHermitian hA (x.ofLp + b)).sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  have hset :
      {x : EuclideanSpace ℝ (Fin n) | r ≤ smallestEigenvalue hn (updateHermitian hA (x.ofLp + b))} =
        ⋂ w : Fin n → ℝ, {x | 0 ≤ star w ⬝ᵥ (M x *ᵥ w)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    exact (le_smallest_iff_posSemidef hn (updateHermitian hA (x.ofLp + b)) r).trans
      ⟨fun h ↦ h.dotProduct_mulVec_nonneg, PosSemidef.of_dotProduct_mulVec_nonneg (hM x)⟩
  rw [hset]
  refine (isClosed_iInter fun w ↦ isClosed_le continuous_const ?_).measurableSet
  dsimp only [M, rankOneUpdate]
  fun_prop

private def exampleMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal ![2, 1]

private theorem exampleMatrix_psd : exampleMatrix.PosSemidef := by
  rw [exampleMatrix, posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

private noncomputable def thresholdMatrix (y : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  rankOneUpdate exampleMatrix y - (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private theorem threshold_det (y : Fin 2 → ℝ) :
    (thresholdMatrix y).det = (y 1 ^ 2 - y 0 ^ 2 - 1 / 2) / 2 := by
  rw [det_fin_two]
  norm_num [thresholdMatrix, rankOneUpdate, exampleMatrix, Matrix.one_apply,
    Matrix.diagonal_apply, vecMulVec_apply, smul_eq_mul]
  ring

private theorem threshold_psd (y : Fin 2 → ℝ) :
    (thresholdMatrix y).PosSemidef ↔ y 0 ^ 2 + 1 / 2 ≤ y 1 ^ 2 := by
  constructor
  · intro h
    have hd := h.det_nonneg
    rw [threshold_det] at hd
    linarith
  · intro h
    have hs : (thresholdMatrix y).IsHermitian := by
      apply (updateHermitian exampleMatrix_psd.isHermitian y).sub
      exact isHermitian_one.smul (by simp [IsSelfAdjoint])
    refine PosSemidef.of_dotProduct_mulVec_nonneg hs fun w ↦ ?_
    have hquad : star w ⬝ᵥ (thresholdMatrix y *ᵥ w) =
        (1 / 2 + y 0 ^ 2) * w 0 ^ 2 + 2 * (y 0 * y 1) * w 0 * w 1 +
          (y 1 ^ 2 - 1 / 2) * w 1 ^ 2 := by
      norm_num [dotProduct, mulVec, Fin.sum_univ_two, thresholdMatrix, rankOneUpdate,
        exampleMatrix, Matrix.one_apply, Matrix.diagonal_apply, vecMulVec_apply, smul_eq_mul,
        Pi.star_apply]
      ring
    rw [hquad]
    have ha : 0 < 1 / 2 + y 0 ^ 2 := by positivity
    apply nonneg_of_mul_nonneg_right _ ha
    -- Complete the square after multiplying by the positive first diagonal entry.
    calc
      0 ≤ ((1 / 2 + y 0 ^ 2) * w 0 + (y 0 * y 1) * w 1) ^ 2 +
          ((y 1 ^ 2 - y 0 ^ 2 - 1 / 2) / 2) * w 1 ^ 2 := by
        exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
      _ = (1 / 2 + y 0 ^ 2) *
          ((1 / 2 + y 0 ^ 2) * w 0 ^ 2 + 2 * (y 0 * y 1) * w 0 * w 1 +
            (y 1 ^ 2 - 1 / 2) * w 1 ^ 2) := by ring

private noncomputable def coordinateGaussian : Measure (Fin 2 → ℝ) :=
  Measure.pi (fun _ ↦ gaussianReal 0 1)

private def coordinateEvent (b : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {x | (x 0 + b 0) ^ 2 + 1 / 2 ≤ (x 1 + b 1) ^ 2}

private theorem measure_spectral_event (b : Fin 2 → ℝ) :
    stdGaussian (EuclideanSpace ℝ (Fin 2))
      {x | 3 / 2 ≤ smallestEigenvalue (by decide : 0 < 2)
        (updateHermitian exampleMatrix_psd.isHermitian (x.ofLp + b))} =
    coordinateGaussian (coordinateEvent b) := by
  rw [← map_pi_eq_stdGaussian, Measure.map_apply (WithLp.measurable_toLp _ _)
    (measurableSet_spectral_tail (by decide : 0 < 2) exampleMatrix_psd.isHermitian b (3 / 2))]
  change coordinateGaussian _ = coordinateGaussian _
  congr 1
  ext x
  exact (le_smallest_iff_posSemidef _ _ _).trans (threshold_psd (x + b))

private theorem density_normalization_bound : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  have hs : Real.sqrt (2 * Real.pi) ≤ 3 := by
    calc
      Real.sqrt (2 * Real.pi) ≤ Real.sqrt 9 := Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
      _ = 3 := by norm_num
  simpa [one_div] using one_div_le_one_div_of_le
    (Real.sqrt_pos.2 (by positivity : 0 < 2 * Real.pi)) hs

private theorem exp_neg_one_bound : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
  rw [Real.exp_neg]
  simpa [one_div] using one_div_le_one_div_of_le (Real.exp_pos 1) Real.exp_one_lt_three.le

private theorem gaussian_interval_lower {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c)
    (hd : ∀ x ∈ Icc a b, c ≤ Real.exp (-(x ^ 2) / 2)) :
    ENNReal.ofReal ((b - a) * (c / 3)) ≤ gaussianReal 0 1 (Icc a b) := by
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
  apply ENNReal.ofReal_le_ofReal
  have hvol : volume (Icc a b) ≠ ∞ := by simp [Real.volume_Icc]
  have h := setIntegral_mono_on
    (integrableOn_const hvol : IntegrableOn (fun _ : ℝ ↦ c / 3) (Icc a b))
    (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc
    (fun x hx ↦ by
      have hmul := mul_le_mul density_normalization_bound (hd x hx) hc
        (inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi)))
      rw [show c / 3 = (1 / 3) * c by ring]
      simpa only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one, neg_sq] using hmul)
  simpa [setIntegral_const, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul] using h

private theorem left_interval :
    ENNReal.ofReal (2 * (1 / 9) : ℝ) ≤ gaussianReal 0 1 (Icc (-1) 1) := by
  have h := gaussian_interval_lower (a := -1) (b := 1) (c := 1 / 3) (by norm_num) (by norm_num)
    (fun x hx ↦ exp_neg_one_bound.trans (Real.exp_le_exp.mpr (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1] : 0 ≤ 1 + x)])))
  norm_num at h ⊢
  exact h

private theorem right_interval :
    ENNReal.ofReal ((1 / 2) * (1 / 27) : ℝ) ≤ gaussianReal 0 1 (Icc (3 / 2) 2) := by
  have he : (1 / 9 : ℝ) ≤ Real.exp (-2) := by
    rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add]
    have h := mul_le_mul exp_neg_one_bound exp_neg_one_bound (by norm_num) (Real.exp_pos _).le
    norm_num at h ⊢
    exact h
  have h := gaussian_interval_lower (a := 3 / 2) (b := 2) (c := 1 / 9) (by norm_num) (by norm_num)
    (fun x hx ↦ he.trans (Real.exp_le_exp.mpr (by
      have hx0 : 0 ≤ x := by linarith [hx.1]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 2 + x by positivity)])))
  norm_num at h ⊢
  exact h

private theorem unshifted_lower :
    ENNReal.ofReal (1 / 243) ≤ coordinateGaussian (coordinateEvent 0) := by
  let sides : Fin 2 → Set ℝ := ![Icc (-1) 1, Icc (3 / 2) 2]
  have hbox : Set.pi univ sides ⊆ coordinateEvent 0 := by
    intro x hx
    have hx0 : x 0 ∈ Icc (-1 : ℝ) 1 := hx 0 (mem_univ _)
    have hx1 : x 1 ∈ Icc (3 / 2 : ℝ) 2 := hx 1 (mem_univ _)
    change (x 0 + 0) ^ 2 + 1 / 2 ≤ (x 1 + 0) ^ 2
    simp only [add_zero]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx0.2) (by linarith [hx0.1] : 0 ≤ 1 + x 0),
      mul_nonneg (sub_nonneg.mpr hx1.1) (by linarith [hx1.1] : 0 ≤ x 1 + 3 / 2)]
  apply le_trans _ (measure_mono hbox)
  rw [coordinateGaussian, Measure.pi_pi, Fin.prod_univ_two]
  change _ ≤ gaussianReal 0 1 (Icc (-1) 1) * gaussianReal 0 1 (Icc (3 / 2) 2)
  have h := mul_le_mul' left_interval right_interval
  rw [← ENNReal.ofReal_mul (by norm_num)] at h
  norm_num at h ⊢
  exact h

private def largeCoordinate (i : Fin 2) : Set (Fin 2 → ℝ) :=
  {x | 32 ≤ |x i|}

private theorem largeCoordinate_upper (i : Fin 2) :
    coordinateGaussian (largeCoordinate i) ≤ ENNReal.ofReal (1 / 1024) := by
  change (Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1))
    (Function.eval i ⁻¹' {z | 32 ≤ |z|}) ≤ _
  have hmeas : MeasurableSet {z : ℝ | 32 ≤ |z|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  rw [(measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) i).measure_preimage
    hmeas.nullMeasurableSet]
  have h := meas_ge_le_variance_div_sq
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2) (c := 32) (by norm_num)
  simpa [integral_id_gaussianReal, variance_id_gaussianReal, show (32 : ℝ) ^ 2 = 1024 by norm_num]
    using h

private def exampleShift : Fin 2 → ℝ := ![64, 0]

private theorem shifted_upper :
    coordinateGaussian (coordinateEvent exampleShift) ≤ ENNReal.ofReal (1 / 512) := by
  have hsub : coordinateEvent exampleShift ⊆ largeCoordinate 0 ∪ largeCoordinate 1 := by
    intro x hx
    by_contra h
    have h₀ : |x 0| < 32 := lt_of_not_ge (fun h₀ ↦ h (Or.inl h₀))
    have h₁ : |x 1| < 32 := lt_of_not_ge (fun h₁ ↦ h (Or.inr h₁))
    have hshift : 32 < x 0 + 64 := by linarith [(abs_lt.mp h₀).1]
    have hlt : |x 1| < x 0 + 64 := h₁.trans hshift
    have hs : x 1 ^ 2 ≤ (x 0 + 64) ^ 2 := by
      rw [← sq_abs (x 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) hlt.le _
    change (x 0 + 64) ^ 2 + 1 / 2 ≤ (x 1 + 0) ^ 2 at hx
    simp only [add_zero] at hx
    linarith
  calc
    coordinateGaussian (coordinateEvent exampleShift) ≤
        coordinateGaussian (largeCoordinate 0 ∪ largeCoordinate 1) := measure_mono hsub
    _ ≤ coordinateGaussian (largeCoordinate 0) + coordinateGaussian (largeCoordinate 1) :=
      measure_union_le _ _
    _ ≤ ENNReal.ofReal (1 / 1024) + ENNReal.ofReal (1 / 1024) :=
      add_le_add (largeCoordinate_upper 0) (largeCoordinate_upper 1)
    _ = ENNReal.ofReal (1 / 512) := by rw [← ENNReal.ofReal_add] <;> norm_num

end OMA.S_mo_479130

open OMA.S_mo_479130 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479130.main) := by
  intro h
  have hle := h 2 (by decide) exampleMatrix exampleMatrix_psd exampleShift (3 / 2) (by norm_num)
  have hzero := measure_spectral_event 0
  simp only [add_zero] at hzero
  rw [hzero, measure_spectral_event] at hle
  have hbounds := unshifted_lower.trans (hle.trans shifted_upper)
  have hstrict : ENNReal.ofReal (1 / 512) < ENNReal.ofReal (1 / 243) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  exact (not_lt_of_ge hbounds) hstrict
