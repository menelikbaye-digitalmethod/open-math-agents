import OMAStatements.S_mo_344191

open MeasureTheory ProbabilityTheory WithLp
open scoped RealInnerProductSpace

namespace OMA.S_mo_344191

private theorem range_lt_iff {n : ℕ} (hn : 0 < n)
    (z : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    coordinateRange hn z < t ↔ ∀ i j, z i - z j < t := by
  classical
  let s := Finset.univ.image (fun i : Fin n => z i)
  have hs : s.Nonempty := ⟨z ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  change s.max' hs - s.min' hs < t ↔ _
  constructor
  · intro h i j
    have hi := s.le_max' (z i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hj := s.min'_le (z j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    exact (sub_le_sub hi hj).trans_lt h
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (s.max'_mem hs)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (s.min'_mem hs)
    rw [← hi, ← hj]
    exact h i j

private abbrev Source := EuclideanSpace ℝ (Fin 3)
private abbrev Target := EuclideanSpace ℝ (Fin 4)

private theorem measurable_small (t : ℝ) :
    MeasurableSet {z : Target | coordinateRange (by decide) z < t} := by
  have heq : {z : Target | coordinateRange (by decide) z < t} =
      ⋂ i : Fin 4, ⋂ j : Fin 4, {z : Target | z i - z j < t} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, range_lt_iff]
  rw [heq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    measurableSet_lt (by fun_prop) measurable_const

/- The two maps send (A, B, C) to (A, -A, B, -B) and (A, -A, B, C). -/
private def indicesX : Fin 4 → Fin 3 := ![0, 0, 1, 1]
private def indicesY : Fin 4 → Fin 3 := ![0, 0, 1, 2]
private def signsX : Fin 4 → ℝ := ![1, -1, 1, -1]
private def signsY : Fin 4 → ℝ := ![1, -1, 1, 1]

private noncomputable def signedMap (indices : Fin 4 → Fin 3) (signs : Fin 4 → ℝ) :
    Source →L[ℝ] Target :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => signs i • PiLp.proj 2 (fun _ : Fin 3 => ℝ) (indices i)))

private theorem signedMap_apply (indices : Fin 4 → Fin 3) (signs : Fin 4 → ℝ)
    (z : Source) (i : Fin 4) : signedMap indices signs z i = signs i * z (indices i) := by
  rfl

private noncomputable def law (f : Source →L[ℝ] Target) : Measure Target :=
  (stdGaussian Source).map f

private theorem gaussian_law (f : Source →L[ℝ] Target) : IsGaussian (law f) := by
  unfold law
  infer_instance

private theorem centered_law (f : Source →L[ℝ] Target) (i : Fin 4) :
    (∫ z : Target, z i ∂law f) = 0 := by
  let L : StrongDual ℝ Source := (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i).comp f
  rw [law, integral_map (by fun_prop) (by fun_prop)]
  exact integral_strongDual_stdGaussian L

private theorem std_covariance (i j : Fin 3) :
    covariance (fun z : Source => z i) (fun z => z j) (stdGaussian Source) =
      if i = j then 1 else 0 := by
  have h := covarianceBilin_apply_eq_cov
    (IsGaussian.memLp_two_id (μ := stdGaussian Source))
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  rw [covarianceBilin_stdGaussian] at h
  change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ = _ at h
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul] at h
  rw [← h, PiLp.single_apply, eq_comm]

private theorem signed_covariance (indices : Fin 4 → Fin 3) (signs : Fin 4 → ℝ)
    (i j : Fin 4) :
    covariance (fun z => z i) (fun z => z j) (law (signedMap indices signs)) =
      signs i * (signs j * (if indices i = indices j then 1 else 0)) := by
  rw [law, covariance_map_fun (by fun_prop) (by fun_prop) (by fun_prop)]
  simp only [signedMap_apply, covariance_const_mul_left, covariance_const_mul_right,
    std_covariance]
  ring

private noncomputable def threshold : ℝ := 1 / 64

private theorem pdf_upper (u : ℝ) : gaussianPDFReal 0 1 u ≤ 1 := by
  have hs : 1 ≤ Real.sqrt (2 * Real.pi) := Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
  have hi : 1 / Real.sqrt (2 * Real.pi) ≤ 1 :=
    (div_le_iff₀ (by linarith : 0 < Real.sqrt (2 * Real.pi))).2 (by simpa using hs)
  have he : Real.exp (-u ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg u])
  simpa [gaussianPDFReal] using
    (mul_le_mul hi he (Real.exp_pos _).le zero_le_one)

private theorem pdf_lower (u : ℝ) (hu : u ∈ Set.Ioo (-(threshold / 2)) (threshold / 2)) :
    1 / 8 ≤ gaussianPDFReal 0 1 u := by
  have hs : Real.sqrt (2 * Real.pi) ≤ 4 := Real.sqrt_le_iff.mpr
    ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have hspos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by linarith [Real.pi_gt_three])
  have hi : 1 / 4 ≤ 1 / Real.sqrt (2 * Real.pi) :=
    (div_le_div_iff₀ (by norm_num) hspos).2 (by simpa using hs)
  obtain ⟨hl, hr⟩ := Set.mem_Ioo.mp hu
  have huv : u ^ 2 ≤ 1 := by
    have hl' : 0 ≤ 1 + u := by unfold threshold at hl; linarith
    have hr' : 0 ≤ 1 - u := by unfold threshold at hr; linarith
    nlinarith [mul_nonneg hl' hr']
  have he : 1 / 2 ≤ Real.exp (-u ^ 2 / 2) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  calc
    1 / 8 = (1 / 4) * (1 / 2) := by norm_num
    _ ≤ gaussianPDFReal 0 1 u := by
      simpa [gaussianPDFReal] using
        (mul_le_mul hi he (by norm_num) (by positivity : 0 ≤ 1 / Real.sqrt (2 * Real.pi)))

private def interval (r : ℝ) : Set ℝ := Set.Ioo (-r) r

private noncomputable def b : ℝ := (gaussianReal 0 1 (interval (threshold / 2))).toReal
private noncomputable def p : ℝ := (gaussianReal 0 1 (interval threshold)).toReal

private theorem p_upper : p ≤ 1 / 32 := by
  unfold p
  have h : gaussianReal 0 1 (interval threshold) ≤ ENNReal.ofReal (1 / 32) := by
    rw [gaussianReal_apply _ one_ne_zero]
    calc
      _ ≤ (∫⁻ _ in interval threshold, (1 : ENNReal)) := by
        apply setLIntegral_mono measurable_const
        intro u _
        simpa [gaussianPDF] using ENNReal.ofReal_le_ofReal (pdf_upper u)
      _ = _ := by
        rw [lintegral_const, one_mul, Measure.restrict_apply_univ, interval, Real.volume_Ioo]
        congr 1
        norm_num [threshold]
  simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

private theorem b_lower : 1 / 512 ≤ b := by
  unfold b
  have h : ENNReal.ofReal (1 / 512) ≤ gaussianReal 0 1 (interval (threshold / 2)) := by
    rw [gaussianReal_apply _ one_ne_zero]
    calc
      _ = ∫⁻ _ in interval (threshold / 2), ENNReal.ofReal (1 / 8) := by
        rw [lintegral_const, Measure.restrict_apply_univ, interval, Real.volume_Ioo,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        norm_num [threshold]
      _ ≤ _ := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro u hu
        exact ENNReal.ofReal_le_ofReal (pdf_lower u hu)
  simpa using ENNReal.toReal_mono (measure_ne_top _ _) h

private noncomputable def xBox : Fin 3 → Set ℝ :=
  ![interval (threshold / 2), interval (threshold / 2), Set.univ]

private noncomputable def yBox : Fin 3 → Set ℝ :=
  ![interval (threshold / 2), interval threshold, interval threshold]

private def small : Set Target := {z | coordinateRange (by decide) z < threshold}

/- Both opposite-sign pairs in X must fit inside the same interval of length t. -/
private theorem x_preimage :
    ((fun z : Fin 3 → ℝ => signedMap indicesX signsX (toLp 2 z)) ⁻¹' small) =
      Set.univ.pi xBox := by
  ext z
  change coordinateRange (by decide) (signedMap indicesX signsX (toLp 2 z)) < threshold ↔ _
  rw [range_lt_iff]
  simp only [signedMap_apply, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h i
    have h01 := h 0 1
    have h10 := h 1 0
    have h23 := h 2 3
    have h32 := h 3 2
    simp [indicesX, signsX] at h01 h10 h23 h32
    fin_cases i
    · simp [xBox, interval]
      constructor <;> linarith
    · simp [xBox, interval]
      constructor <;> linarith
    · simp [xBox]
  · intro h i j
    have h0 := h 0
    have h1 := h 1
    simp [xBox, interval] at h0 h1
    obtain ⟨h0l, h0u⟩ := h0
    obtain ⟨h1l, h1u⟩ := h1
    fin_cases i <;> fin_cases j <;> simp [indicesX, signsX] <;>
      linarith [show 0 < threshold by norm_num [threshold]]

/- In Y the pair (A, -A) forces |A| < t/2. Comparing B and C to both ends bounds them by t. -/
private theorem y_preimage_subset :
    ((fun z : Fin 3 → ℝ => signedMap indicesY signsY (toLp 2 z)) ⁻¹' small) ⊆
      Set.univ.pi yBox := by
  intro z hz
  change coordinateRange (by decide) (signedMap indicesY signsY (toLp 2 z)) < threshold at hz
  rw [range_lt_iff] at hz
  simp only [signedMap_apply] at hz
  have h01 := hz 0 1
  have h10 := hz 1 0
  have h20 := hz 2 0
  have h21 := hz 2 1
  have h02 := hz 0 2
  have h12 := hz 1 2
  have h30 := hz 3 0
  have h31 := hz 3 1
  have h03 := hz 0 3
  have h13 := hz 1 3
  simp [indicesY, signsY] at h01 h10 h20 h21 h02 h12 h30 h31 h03 h13
  simp only [Set.mem_pi, Set.mem_univ, true_implies]
  intro i
  fin_cases i <;> simp [yBox, interval] <;> constructor <;> linarith

private noncomputable def productGaussian : Measure (Fin 3 → ℝ) :=
  Measure.pi fun _ : Fin 3 => gaussianReal 0 1

private theorem law_small (f : Source →L[ℝ] Target) :
    law f small = productGaussian ((fun z : Fin 3 → ℝ => f (toLp 2 z)) ⁻¹' small) := by
  have hs : MeasurableSet small := measurable_small threshold
  have hf : Measurable f := f.continuous.measurable
  have hz : Measurable (toLp 2 : (Fin 3 → ℝ) → Source) := by fun_prop
  rw [law, Measure.map_apply hf hs, ← map_pi_eq_stdGaussian, Measure.map_apply hz (hf hs)]
  rfl

private theorem p_nonneg : 0 ≤ p := ENNReal.toReal_nonneg

private theorem small_gap :
    (law (signedMap indicesY signsY) small).toReal <
      (law (signedMap indicesX signsX) small).toReal := by
  simp only [law_small]
  rw [x_preimage]
  have hX : (productGaussian (Set.univ.pi xBox)).toReal = b * b := by
    simp [productGaussian, Measure.pi_pi, Fin.prod_univ_three, xBox, b, ENNReal.toReal_mul]
  have hY : (productGaussian (Set.univ.pi yBox)).toReal = b * (p * p) := by
    simp [productGaussian, Measure.pi_pi, Fin.prod_univ_three, yBox, b, p, ENNReal.toReal_mul,
      mul_assoc]
  have : IsProbabilityMeasure productGaussian := by unfold productGaussian; infer_instance
  have hy := ENNReal.toReal_mono (measure_ne_top productGaussian (Set.univ.pi yBox))
    (measure_mono y_preimage_subset)
  rw [hX]
  rw [hY] at hy
  have hp : p * p ≤ (1 / 32 : ℝ) * (1 / 32) :=
    mul_le_mul p_upper p_upper p_nonneg (by norm_num)
  have hpb : p * p < b := by linarith [b_lower]
  exact hy.trans_lt (mul_lt_mul_of_pos_left hpb (by linarith [b_lower]))

private theorem prob_sum_compl (μ : Measure Target) [IsProbabilityMeasure μ] :
    (μ small).toReal + (μ {z | threshold ≤ coordinateRange (by decide) z}).toReal = 1 := by
  have h := congrArg ENNReal.toReal
    (measure_add_measure_compl (μ := μ) (measurable_small threshold))
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), measure_univ,
    ENNReal.toReal_one] at h
  simpa [small, Set.compl_ofPred, not_lt] using h

end OMA.S_mo_344191

open OMA.S_mo_344191 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344191.main) := by
  intro h
  let X := signedMap indicesX signsX
  let Y := signedMap indicesY signsY
  have hgaussX : IsGaussian (law X) := gaussian_law X
  have hgaussY : IsGaussian (law Y) := gaussian_law Y
  have hdiag (i : Fin 4) :
      covariance (fun z => z i) (fun z => z i) (law X) =
      covariance (fun z => z i) (fun z => z i) (law Y) := by
    dsimp only [X, Y]
    rw [signed_covariance, signed_covariance]
    fin_cases i <;> norm_num [indicesX, indicesY, signsX, signsY, Fin.ext_iff]
  have hoff (i j : Fin 4) (_ : i ≠ j) :
      covariance (fun z => z i) (fun z => z j) (law X) ≤
      covariance (fun z => z i) (fun z => z j) (law Y) := by
    dsimp only [X, Y]
    rw [signed_covariance, signed_covariance]
    fin_cases i <;> fin_cases j <;> norm_num [indicesX, indicesY, signsX, signsY, Fin.ext_iff]
  have htail := h 4 (by decide) (law X) (law Y) hgaussX hgaussY
    (centered_law X) (centered_law Y) hdiag hoff threshold
  have hreal := ENNReal.toReal_mono (measure_ne_top (law X) _) htail
  linarith [prob_sum_compl (law X), prob_sum_compl (law Y),
    show (law Y small).toReal < (law X small).toReal from small_gap]
