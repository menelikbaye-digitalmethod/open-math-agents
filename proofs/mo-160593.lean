import OMAStatements.S_mo_160593

open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped ENNReal NNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder Matrix Topology

namespace OMA.S_mo_160593

local instance : IsProbabilityMeasure realGaussian := by
  unfold realGaussian
  infer_instance

local instance : IsProbabilityMeasure complexGaussian := by
  unfold complexGaussian
  exact Measure.isProbabilityMeasure_map (by fun_prop)

local instance (n : ℕ) : IsProbabilityMeasure (vectorLaw n) := by
  unfold vectorLaw
  infer_instance

local instance (n m : ℕ) : IsProbabilityMeasure (sampleLaw n m) := by
  unfold sampleLaw
  infer_instance

private theorem realProjection :
    MeasurePreserving Complex.re complexGaussian realGaussian := by
  refine ⟨by fun_prop, ?_⟩
  rw [complexGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  exact (measurePreserving_fst (μ := realGaussian) (ν := realGaussian)).map_eq

private theorem realGaussian_memLp (p : ℝ≥0) : MemLp (fun x : ℝ ↦ x) p realGaussian :=
  memLp_id_gaussianReal p

private theorem complexGaussian_memLp_four : MemLp (fun z : ℂ ↦ z) 4 complexGaussian := by
  rw [complexGaussian, memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  have h := realGaussian_memLp 4
  have hPair : MemLp (fun z : ℝ × ℝ ↦ z) 4 (realGaussian.prod realGaussian) :=
    memLp_prod_iff.mpr ⟨h.comp_measurePreserving measurePreserving_fst,
      h.comp_measurePreserving measurePreserving_snd⟩
  exact Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp_memLp' hPair

private theorem complexGaussian_neg :
    MeasurePreserving (fun z : ℂ ↦ -z) complexGaussian complexGaussian := by
  refine ⟨by fun_prop, ?_⟩
  have hReal : realGaussian.map (fun x : ℝ ↦ -x) = realGaussian := by
    simpa [realGaussian] using
      (gaussianReal_map_neg (μ := 0) (v := (1 / 2 : ℝ≥0)))
  have hProd : (realGaussian.prod realGaussian).map (fun z : ℝ × ℝ ↦ -z) =
      realGaussian.prod realGaussian := by
    rw [show (fun z : ℝ × ℝ ↦ -z) = Prod.map Neg.neg Neg.neg from rfl,
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), hReal]
  unfold complexGaussian
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have hComm : (fun z : ℂ ↦ -z) ∘ Complex.equivRealProdCLM.symm =
      Complex.equivRealProdCLM.symm ∘ (fun z : ℝ × ℝ ↦ -z) := by
    funext z
    exact (map_neg Complex.equivRealProdCLM.symm z).symm
  rw [hComm, ← Measure.map_map (by fun_prop) (by fun_prop), hProd]

private theorem sampleEntry_measurable {n : ℕ} (i j : Fin (n + 1)) :
    Measurable (fun a : Fin (n + 1) → ℂ ↦ sampleMatrix a i j) := by
  simp only [sampleMatrix, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, Complex.star_def]
  fun_prop

private theorem coordinate_fourth_integrable {n : ℕ} (k : Fin (n + 1)) :
    Integrable (fun a : Fin (n + 1) → ℂ ↦ ‖a k‖ ^ 4) (vectorLaw n) :=
  (complexGaussian_memLp_four.comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin (n + 1) ↦ complexGaussian) k)).integrable_norm_pow
      (by decide : (4 : ℕ) ≠ 0)

private theorem sampleEntry_integrable {n : ℕ} (i j : Fin (n + 1)) :
    Integrable (fun a : Fin (n + 1) → ℂ ↦ sampleMatrix a i j) (vectorLaw n) := by
  have h :=
    ((coordinate_fourth_integrable (0 : Fin (n + 1))).add
      (coordinate_fourth_integrable i)).add (coordinate_fourth_integrable j)
  apply h.mono' (sampleEntry_measurable i j).aestronglyMeasurable
  filter_upwards with a
  rw [sampleMatrix, Matrix.smul_apply, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
    vecMulVec_apply, norm_mul, Pi.star_apply, norm_star]
  change ‖a 0‖ ^ 2 * (‖a i‖ * ‖a j‖) ≤ ‖a 0‖ ^ 4 + ‖a i‖ ^ 4 + ‖a j‖ ^ 4
  nlinarith [mul_nonneg (sq_nonneg ‖a 0‖) (sq_nonneg (‖a i‖ - ‖a j‖)),
    sq_nonneg (‖a 0‖ ^ 2 - ‖a i‖ ^ 2), sq_nonneg (‖a 0‖ ^ 2 - ‖a j‖ ^ 2),
    pow_nonneg (norm_nonneg (a 0)) 4, pow_nonneg (norm_nonneg (a i)) 4,
    pow_nonneg (norm_nonneg (a j)) 4]

-- Flipping one coordinate leaves the law invariant and reverses the sign of the off-diagonal entry.
set_option maxHeartbeats 800000 in
private theorem meanMatrix_offDiagonal {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) :
    meanMatrix n i j = 0 := by
  classical
  let f : Fin (n + 1) → ℂ → ℂ := fun k z ↦ if k = i then -z else z
  let flip : (Fin (n + 1) → ℂ) → (Fin (n + 1) → ℂ) := fun a k ↦ f k (a k)
  have hflip : MeasurePreserving flip (vectorLaw n) (vectorLaw n) := by
    apply measurePreserving_pi
    intro k
    by_cases h : k = i
    · simpa [f, h] using complexGaussian_neg
    · have hid : f k = id := by
        ext z
        simp [f, h]
      rw [hid]
      exact MeasurePreserving.id complexGaussian
  have hAnti (a : Fin (n + 1) → ℂ) :
      sampleMatrix (flip a) i j = -sampleMatrix a i j := by
    have h0 : ‖flip a 0‖ = ‖a 0‖ := by
      by_cases hi : (0 : Fin (n + 1)) = i <;> simp [flip, f, hi]
    simp only [sampleMatrix, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, h0]
    change ‖a 0‖ ^ 2 • (f i (a i) * star (f j (a j))) =
      -(‖a 0‖ ^ 2 • (a i * star (a j)))
    simp [f, hij.symm]
  have heq := integral_map (μ := vectorLaw n) hflip.measurable.aemeasurable
    (f := fun a ↦ sampleMatrix a i j)
    (sampleEntry_measurable i j).aestronglyMeasurable
  rw [hflip.map_eq] at heq
  change meanMatrix n i j = _ at heq
  simp_rw [hAnti, integral_neg] at heq
  exact CharZero.eq_neg_self_iff.mp heq

private noncomputable def fourthMoment : ℝ :=
  ∫ z : ℂ, ‖z‖ ^ 4 ∂complexGaussian

private theorem fourthMoment_nonneg : 0 ≤ fourthMoment :=
  integral_nonneg fun _ ↦ by positivity

private theorem meanMatrix_norm_le (n : ℕ) : ‖meanMatrix n‖ ≤ fourthMoment := by
  have hd : meanMatrix n = diagonal (fun i ↦ meanMatrix n i i) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · simp [diagonal_apply_ne _ h, meanMatrix_offDiagonal h]
  rw [hd, l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg fourthMoment_nonneg).2
  intro i
  change ‖∫ a, sampleMatrix a i i ∂vectorLaw n‖ ≤ fourthMoment
  refine (norm_integral_le_integral_norm _).trans ?_
  let g : (Fin (n + 1) → ℂ) → ℝ := fun a ↦ (‖a 0‖ ^ 4 + ‖a i‖ ^ 4) / 2
  have hg : Integrable g (vectorLaw n) := ((coordinate_fourth_integrable 0).add (coordinate_fourth_integrable i)).div_const 2
  calc
    _ ≤ ∫ a, g a ∂vectorLaw n := by
      apply integral_mono_ae (sampleEntry_integrable i i).norm hg
      filter_upwards with a
      change ‖sampleMatrix a i i‖ ≤ g a
      rw [sampleMatrix, Matrix.smul_apply, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
        vecMulVec_apply, norm_mul, Pi.star_apply, norm_star]
      dsimp [g]
      nlinarith [sq_nonneg (‖a 0‖ ^ 2 - ‖a i‖ ^ 2)]
    _ = fourthMoment := by
      simp only [g, integral_div, integral_add (coordinate_fourth_integrable 0) (coordinate_fourth_integrable i)]
      unfold vectorLaw
      simp_rw [integral_comp_eval (μ := fun _ : Fin (n + 1) ↦ complexGaussian)
        (f := fun z ↦ ‖z‖ ^ 4) (by fun_prop)]
      change (fourthMoment + fourthMoment) / 2 = fourthMoment
      ring

private theorem sampleMatrix_nonneg {n : ℕ} (a : Fin (n + 1) → ℂ) :
    0 ≤ sampleMatrix a :=
  ((Matrix.posSemidef_vecMulVec_self_star a).smul (sq_nonneg _)).nonneg

private theorem sampleMatrix_norm_ge {n : ℕ} (a : Fin (n + 1) → ℂ) :
    ‖a 0‖ ^ 2 * (∑ j, ‖a j‖ ^ 2) ≤ ‖sampleMatrix a‖ := by
  let x : EuclideanSpace ℂ (Fin (n + 1)) := toLp 2 a
  have hd : star a ⬝ᵥ a = ((∑ j, ‖a j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, ← starRingEnd_apply, RCLike.conj_mul, Complex.ofReal_sum,
      Complex.ofReal_pow]
    rfl
  have hx : sampleMatrix a *ᵥ a =
      ((‖a 0‖ ^ 2 * (∑ j, ‖a j‖ ^ 2) : ℝ) : ℂ) • a := by
    rw [sampleMatrix, smul_mulVec, vecMulVec_mulVec, hd]
    ext j
    simp [smul_eq_mul, mul_left_comm, mul_comm]
  by_cases hzero : ‖x‖ = 0
  · have hs : (∑ j, ‖a j‖ ^ 2) = 0 := by
      change (∑ j, ‖x.ofLp j‖ ^ 2) = 0
      rw [← EuclideanSpace.norm_sq_eq, hzero]
      norm_num
    simp [hs]
  · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    have h := (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) (sampleMatrix a)).le_opNorm x
    rw [l2_opNorm_toEuclideanCLM, show x = toLp 2 a from rfl, toEuclideanCLM_toLp, hx] at h
    change ‖((‖a 0‖ ^ 2 * (∑ j, ‖a j‖ ^ 2) : ℝ) : ℂ) • x‖ ≤ _ at h
    rw [norm_smul, Complex.norm_of_nonneg (by positivity)] at h
    exact le_of_mul_le_mul_right h hpos

-- The positive semidefinite sum has norm at least that of any summand.
private theorem oneSample_bound {n m : ℕ} (a : Fin m → Fin (n + 1) → ℂ) (r : Fin m)
    (hm : 0 < m) (δ : ℝ)
    (h : ‖(m : ℝ)⁻¹ • (∑ s, sampleMatrix (a s)) - meanMatrix n‖ ≤ δ) :
    ‖a r 0‖ ^ 2 * (∑ j, ‖a r j‖ ^ 2) ≤ (m : ℝ) * (δ + fourthMoment) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hle : sampleMatrix (a r) ≤ ∑ s, sampleMatrix (a s) :=
    Finset.single_le_sum (fun s _ ↦ sampleMatrix_nonneg (a s)) (Finset.mem_univ r)
  have hsample := (sampleMatrix_norm_ge (a r)).trans
    (CStarAlgebra.norm_le_norm_of_nonneg_of_le (sampleMatrix_nonneg _) hle)
  have hsum : ‖∑ s, sampleMatrix (a s)‖ ≤ (m : ℝ) * (δ + fourthMoment) := by
    let B := (m : ℝ)⁻¹ • (∑ s, sampleMatrix (a s))
    have hB : ‖B‖ ≤ δ + fourthMoment :=
      (norm_le_norm_sub_add B (meanMatrix n)).trans (add_le_add h (meanMatrix_norm_le n))
    rw [show (∑ s, sampleMatrix (a s)) = (m : ℝ) • B by
      simp [B, smul_smul, hm'.ne'], norm_smul, Real.norm_of_nonneg hm'.le]
    exact mul_le_mul_of_nonneg_left hB hm'.le
  exact hsample.trans hsum

private noncomputable def restLaw (n : ℕ) : Measure (Fin n → ℂ) :=
  Measure.pi fun _ ↦ complexGaussian

local instance (n : ℕ) : IsProbabilityMeasure (restLaw n) := by
  unfold restLaw
  infer_instance

private noncomputable def restEnergy (n : ℕ) (z : Fin n → ℂ) : ℝ :=
  ∑ j, (z j).re ^ 2

private def restGood (n : ℕ) : Set (Fin n → ℂ) :=
  {z | (n : ℝ) / 4 ≤ restEnergy n z}

private theorem measurableSet_restGood (n : ℕ) : MeasurableSet (restGood n) := by
  apply measurableSet_le measurable_const
  unfold restEnergy
  fun_prop

private theorem reSq_memLp : MemLp (fun z : ℂ ↦ z.re ^ 2) 2 complexGaussian := by
  have hSq : MemLp (fun x : ℝ ↦ x ^ 2) 2 realGaussian := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    simpa [← pow_mul, Real.norm_eq_abs, Even.pow_abs (by decide : Even (4 : ℕ))] using
      (realGaussian_memLp 4).integrable_norm_pow (p := 4) (by decide)
  exact hSq.comp_measurePreserving realProjection

private theorem reSq_mean : ∫ z : ℂ, z.re ^ 2 ∂complexGaussian = 1 / 2 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := (1 / 2 : ℝ≥0))
  rw [variance_eq_integral (X := fun x : ℝ ↦ x) (by fun_prop), integral_id_gaussianReal] at h
  have h' : ∫ x : ℝ, x ^ 2 ∂realGaussian = 1 / 2 := by
    simpa [realGaussian] using h
  calc
    _ = ∫ x : ℝ, x ^ 2 ∂(complexGaussian.map Complex.re) :=
      (integral_map realProjection.measurable.aemeasurable (by fun_prop)).symm
    _ = _ := by rw [realProjection.map_eq, h']

private theorem restGood_eventually :
    ∀ᶠ n in atTop, (1 / 2 : ℝ≥0∞) ≤ restLaw n (restGood n) := by
  let V := variance (fun z : ℂ ↦ z.re ^ 2) complexGaussian
  have hV : 0 ≤ V := variance_nonneg _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (32 * V)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnV : 32 * V ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast (show N ≤ n by omega))
  have hLp (j : Fin n) : MemLp (fun z : Fin n → ℂ ↦ (z j).re ^ 2) 2 (restLaw n) :=
    reSq_memLp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ complexGaussian) j)
  have hEnergyLp : MemLp (restEnergy n) 2 (restLaw n) :=
    memLp_finsetSum Finset.univ fun j _ ↦ hLp j
  have hMean : ∫ z, restEnergy n z ∂restLaw n = (n : ℝ) / 2 := by
    unfold restEnergy
    rw [integral_finsetSum _ (fun j _ ↦ (hLp j).integrable (by norm_num))]
    unfold restLaw
    simp_rw [integral_comp_eval (μ := fun _ : Fin n ↦ complexGaussian)
      (f := fun z ↦ z.re ^ 2) (by fun_prop), reSq_mean]
    simp [div_eq_mul_inv]
  have hVar : variance (restEnergy n) (restLaw n) = (n : ℝ) * V := by
    have heq : restEnergy n = ∑ j : Fin n, fun z : Fin n → ℂ ↦ (z j).re ^ 2 := by
      ext z
      simp [restEnergy, Finset.sum_apply]
    rw [heq]
    simpa [restLaw, V] using
      (variance_sum_pi (μ := fun _ : Fin n ↦ complexGaussian)
        (X := fun _ z ↦ z.re ^ 2) fun _ ↦ reSq_memLp)
  have hCheb := meas_ge_le_variance_div_sq hEnergyLp (c := (n : ℝ) / 4) (by positivity)
  rw [hMean, hVar] at hCheb
  have hb : restLaw n (restGood n)ᶜ ≤ (1 / 2 : ℝ≥0∞) := by
    calc
      _ ≤ restLaw n {z | (n : ℝ) / 4 ≤ |restEnergy n z - (n : ℝ) / 2|} := by
        apply measure_mono
        intro z hz
        have hz' : restEnergy n z < (n : ℝ) / 4 := lt_of_not_ge hz
        change (n : ℝ) / 4 ≤ |restEnergy n z - (n : ℝ) / 2|
        rw [abs_of_nonpos (by linarith)]
        linarith
      _ ≤ ENNReal.ofReal ((n : ℝ) * V / ((n : ℝ) / 4) ^ 2) := hCheb
      _ ≤ (1 / 2 : ℝ≥0∞) := by
        rw [← show ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2 : ℝ))]
          norm_num]
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg hnpos.le (sub_nonneg.mpr hnV)]
  calc
    1 / 2 = (1 : ℝ≥0∞) - 1 / 2 := (ENNReal.sub_half ENNReal.one_ne_top).symm
    _ ≤ 1 - restLaw n (restGood n)ᶜ := tsub_le_tsub_left hb _
    _ = restLaw n (restGood n) := by
      rw [← prob_compl_eq_one_sub (measurableSet_restGood n).compl, compl_compl]

private def firstGood (T : ℝ) : Set ℂ :=
  Complex.re ⁻¹' Set.Ioi T

private theorem firstGood_pos (T : ℝ) : 0 < complexGaussian (firstGood T) := by
  rw [firstGood, realProjection.measure_preimage measurableSet_Ioi.nullMeasurableSet]
  by_contra! h
  have hz : realGaussian (Set.Ioi T) = 0 := le_antisymm h bot_le
  have := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) hz
  simp at this

private def rowGood (n : ℕ) (T : ℝ) : Set (Fin (n + 1) → ℂ) :=
  {z | z 0 ∈ firstGood T ∧ (fun j : Fin n ↦ z j.succ) ∈ restGood n}

private theorem rowGood_preimage (n : ℕ) (T : ℝ) :
    rowGood n T = MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0 ⁻¹'
      (firstGood T ×ˢ restGood n) := rfl

private theorem measurableSet_firstGood (T : ℝ) : MeasurableSet (firstGood T) :=
  Complex.continuous_re.measurable measurableSet_Ioi

private theorem measurableSet_rowGood (n : ℕ) (T : ℝ) : MeasurableSet (rowGood n T) := by
  rw [rowGood_preimage]
  exact (MeasurableEquiv.piFinSuccAbove _ _).measurable
    ((measurableSet_firstGood T).prod (measurableSet_restGood n))

private theorem rowGood_measure (n : ℕ) (T : ℝ) :
    vectorLaw n (rowGood n T) = complexGaussian (firstGood T) * restLaw n (restGood n) := by
  rw [rowGood_preimage]
  unfold vectorLaw
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ complexGaussian) 0
  rw [h.measure_preimage (((measurableSet_firstGood T).prod (measurableSet_restGood n)).nullMeasurableSet)]
  exact Measure.prod_prod _ _

private theorem rowGood_forces_failure {n K : ℕ} (hn : 0 < n) (hK : 0 < K)
    (δ : ℝ) (hδ : 0 < δ) (a : Fin (K * (n + 1)) → Fin (n + 1) → ℂ)
    (r : Fin (K * (n + 1)))
    (hr : a r ∈ rowGood n (8 * (K : ℝ) * (δ + fourthMoment) + 1)) :
    δ < ‖((K * (n + 1) : ℕ) : ℝ)⁻¹ • (∑ s, sampleMatrix (a s)) - meanMatrix n‖ := by
  by_contra! h
  have hm : 0 < K * (n + 1) := Nat.mul_pos hK (by omega)
  have hBound := oneSample_bound a r hm δ h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNonneg : 0 ≤ (K : ℝ) * (δ + fourthMoment) := by
    exact mul_nonneg (by positivity) (add_nonneg hδ.le fourthMoment_nonneg)
  have hFirst : 8 * (K : ℝ) * (δ + fourthMoment) + 1 < (a r 0).re := hr.1
  have hNorm : 8 * (K : ℝ) * (δ + fourthMoment) + 1 < ‖a r 0‖ :=
    hFirst.trans_le (Complex.re_le_norm _)
  have hNormSq : 8 * (K : ℝ) * (δ + fourthMoment) < ‖a r 0‖ ^ 2 := by
    have hNormOne : 1 < ‖a r 0‖ := by linarith
    nlinarith [mul_nonneg (show 0 ≤ ‖a r 0‖ - 1 by linarith) (norm_nonneg (a r 0))]
  have hRest : (n : ℝ) / 4 ≤ ∑ j : Fin n, (a r j.succ).re ^ 2 := hr.2
  have hEnergy : (n : ℝ) / 4 ≤ ∑ j, ‖a r j‖ ^ 2 := by
    apply hRest.trans
    rw [Fin.sum_univ_succ]
    calc
      _ ≤ ∑ j : Fin n, ‖a r j.succ‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [sq_abs] using
          (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 (Complex.abs_re_le_norm (a r j.succ))
      _ ≤ _ := le_add_of_nonneg_left (sq_nonneg _)
  have hProduct := mul_lt_mul_of_pos_right hNormSq (show 0 < (n : ℝ) / 4 by positivity)
  have hProduct' := hProduct.trans_le (mul_le_mul_of_nonneg_left hEnergy (sq_nonneg ‖a r 0‖))
  have hCast : ((K * (n + 1) : ℕ) : ℝ) = (K : ℝ) * ((n : ℝ) + 1) := by push_cast; rfl
  rw [hCast] at hBound
  nlinarith [mul_nonneg hNonneg (show 0 ≤ (n : ℝ) - 1 by linarith)]

-- Success requires every independent row to miss the event that forces failure.
private theorem successProbability_upper (n K : ℕ) (hn : 0 < n) (hK : 0 < K)
    (δ : ℝ) (hδ : 0 < δ)
    (hRest : (1 / 2 : ℝ≥0∞) ≤ restLaw n (restGood n)) :
    let T := 8 * (K : ℝ) * (δ + fourthMoment) + 1
    successProbability n (K * (n + 1)) δ ≤
      (1 - complexGaussian (firstGood T) / 2) ^ n := by
  dsimp only
  let T := 8 * (K : ℝ) * (δ + fourthMoment) + 1
  let m := K * (n + 1)
  change successProbability n m δ ≤ (1 - complexGaussian (firstGood T) / 2) ^ n
  have hGood : complexGaussian (firstGood T) / 2 ≤ vectorLaw n (rowGood n T) := by
    rw [rowGood_measure, div_eq_mul_inv, ← one_div]
    gcongr
  have hSub : {a : Fin m → Fin (n + 1) → ℂ |
      ‖(m : ℝ)⁻¹ • (∑ r, sampleMatrix (a r)) - meanMatrix n‖ ≤ δ} ⊆
      Set.univ.pi (fun _ : Fin m ↦ (rowGood n T)ᶜ) := by
    intro a ha r _
    exact fun hr ↦ (not_lt_of_ge ha) (rowGood_forces_failure hn hK δ hδ a r hr)
  calc
    successProbability n m δ ≤ sampleLaw n m (Set.univ.pi (fun _ ↦ (rowGood n T)ᶜ)) :=
      measure_mono hSub
    _ = (vectorLaw n (rowGood n T)ᶜ) ^ m := by
      simp [sampleLaw, Measure.pi_pi]
    _ ≤ (1 - complexGaussian (firstGood T) / 2) ^ m := by
      gcongr
      exact prob_compl_le_one_sub_of_le_prob hGood (measurableSet_rowGood n T)
    _ ≤ _ := pow_le_pow_right_of_le_one' tsub_le_self
      (le_trans (Nat.le_succ n) (Nat.le_mul_of_pos_left _ hK))

/-- At every fixed positive integer sampling ratio the success probability tends to zero. -/
private theorem linearSample_failure {K : ℕ} (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ successProbability n (K * (n + 1)) δ) atTop (𝓝 0) := by
  let T := 8 * (K : ℝ) * (δ + fourthMoment) + 1
  have hbase : 1 - complexGaussian (firstGood T) / 2 < 1 :=
    ENNReal.sub_lt_self (a := 1) (b := complexGaussian (firstGood T) / 2)
      ENNReal.one_ne_top (by simp)
      (ENNReal.div_pos (b := (2 : ℝ≥0∞)) (firstGood_pos T).ne' (by simp)).ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hbase) (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop 1, restGood_eventually] with n hn hRest
  exact successProbability_upper n K hn hK δ hδ hRest

end OMA.S_mo_160593

open OMA.S_mo_160593 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160593.main) := by
  intro h
  obtain ⟨c, hc, p, hp, hbound⟩ := h (1 / 4) (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt c
  have hKpos : 0 < K := by exact_mod_cast hc.trans hK
  have hConcentration := linearSample_failure hKpos (show (0 : ℝ) < 1 / 4 by norm_num)
  have hEventually := (hp.eventually_const_lt (show (1 / 2 : ℝ≥0∞) < 1 by norm_num)).and
    (hConcentration.eventually_lt_const (show (0 : ℝ≥0∞) < 1 / 2 by norm_num))
  obtain ⟨n, hpn, hsn⟩ := hEventually.exists
  have hm : 0 < K * (n + 1) := Nat.mul_pos hKpos (by omega)
  have hRatio : c * ((n : ℝ) + 1) ≤ ((K * (n + 1) : ℕ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right hK.le (by positivity)
  exact (not_lt_of_ge (hbound n (K * (n + 1)) hm hRatio)) (hsn.trans hpn)
