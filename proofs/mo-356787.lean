import OMAStatements.S_mo_356787

open MeasureTheory ProbabilityTheory

private def counterA : Matrix (Fin 4) (Fin 2) ℝ :=
  ![![0, 1], ![-5, -2], ![-2, 3], ![-1, 4]]

private def counterEps : Fin 4 → ℝ := ![-1, 1, 1, -1]

private def counterEta : Fin 4 → ℝ := ![-1, -1, 1, 1]

private lemma counterA_tA :
    counterA.transpose * counterA = (30 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [counterA] <;> norm_num

private lemma counterA_gram_00 :
    OMA.S_mo_356787.gram counterA 0 0 = 1 := by
  simp only [OMA.S_mo_356787.gram, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  simp [counterA]

private lemma counterA_hasTwoEigenvalues :
    OMA.S_mo_356787.hasTwoEigenvalues (OMA.S_mo_356787.gram counterA) 30 0 := by
  refine ⟨le_refl 0, by norm_num, ?_, ?_, ?_⟩
  · simp only [OMA.S_mo_356787.gram, zero_smul, sub_zero, sub_mul, smul_mul_assoc, one_mul]
    calc
      counterA * counterA.transpose * (counterA * counterA.transpose) -
          (30 : ℝ) • (counterA * counterA.transpose)
        = counterA * (counterA.transpose * counterA) * counterA.transpose -
          (30 : ℝ) • (counterA * counterA.transpose) := by
          simp only [Matrix.mul_assoc]
      _ = counterA * ((30 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * counterA.transpose -
          (30 : ℝ) • (counterA * counterA.transpose) := by
          rw [counterA_tA]
      _ = 0 := by
          simp [Matrix.mul_smul, Matrix.smul_mul]
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    rw [counterA_gram_00] at h00
    simp at h00
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    rw [counterA_gram_00] at h00
    simp at h00

private lemma counterEps_isSign : OMA.S_mo_356787.isSign counterEps := by
  intro i
  fin_cases i <;> simp [counterEps]

private lemma counterEta_isSign : OMA.S_mo_356787.isSign counterEta := by
  intro i
  fin_cases i <;> simp [counterEta]

private lemma counter_score_lt :
    OMA.S_mo_356787.eigScore (OMA.S_mo_356787.gram counterA) counterEps <
    OMA.S_mo_356787.eigScore (OMA.S_mo_356787.gram counterA) counterEta := by
  simp only [OMA.S_mo_356787.eigScore, OMA.S_mo_356787.gram, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  simp [counterA, counterEps, counterEta]
  norm_num

private lemma gaussianReal_singleton_zero :
    gaussianReal 0 1 ({0} : Set ℝ) = 0 := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0),
    withDensity_apply _ (measurableSet_singleton 0)]
  exact setLIntegral_measure_zero _ _ (by simp)

private lemma gaussianReal_Ioo_pos {a b : ℝ} (hab : a < b) :
    0 < gaussianReal 0 1 (Set.Ioo a b) := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0),
    withDensity_apply _ measurableSet_Ioo]
  rw [lintegral_pos_iff_support (measurable_gaussianPDF 0 1)]
  have hsupp : Function.support (gaussianPDF 0 1) = Set.univ := by
    ext x
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (gaussianPDF_pos (by norm_num : (1 : NNReal) ≠ 0) (μ := 0) (x := x)).ne'
  rw [hsupp, Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

private lemma counterEta_prob_zero :
    OMA.S_mo_356787.orthantProbability counterA counterEta = 0 := by
  unfold OMA.S_mo_356787.orthantProbability OMA.S_mo_356787.normalProduct
  have hsub :
      {z : Fin 2 → ℝ | ∀ i : Fin 4, 0 ≤ counterEta i * (counterA.mulVec z) i} ⊆
        Set.univ.pi (fun _ : Fin 2 => ({0} : Set ℝ)) := by
    intro z hz
    have h0 := hz 0
    have h1 := hz 1
    have h2 := hz 2
    simp [counterEta, counterA, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2
    have hz1 : z 1 = 0 := by linarith
    have hz0 : z 0 = 0 := by linarith
    intro j _
    fin_cases j <;> simp [hz0, hz1]
  have hzero :
      (Measure.pi (fun _ : Fin 2 => gaussianReal 0 1))
        (Set.univ.pi (fun _ : Fin 2 => ({0} : Set ℝ))) = 0 := by
    rw [Measure.pi_pi]
    simp [gaussianReal_singleton_zero]
  exact measure_mono_null hsub hzero

private lemma counterEps_prob_pos :
    0 < OMA.S_mo_356787.orthantProbability counterA counterEps := by
  unfold OMA.S_mo_356787.orthantProbability OMA.S_mo_356787.normalProduct
  let box : Set (Fin 2 → ℝ) :=
    Set.univ.pi ![Set.Ioo (-5 / 2 : ℝ) (-2), Set.Ioo (-1 : ℝ) (-3 / 4)]
  have hsub :
      box ⊆ {z : Fin 2 → ℝ | ∀ i : Fin 4, 0 ≤ counterEps i * (counterA.mulVec z) i} := by
    intro z hz i
    have hx : z 0 ∈ Set.Ioo (-5 / 2 : ℝ) (-2) := hz 0 (Set.mem_univ 0)
    have hy : z 1 ∈ Set.Ioo (-1 : ℝ) (-3 / 4) := hz 1 (Set.mem_univ 1)
    fin_cases i <;>
      simp [counterEps, counterA, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
      linarith [hx.1, hx.2, hy.1, hy.2]
  have hbox_pos : 0 < (Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)) box := by
    rw [Measure.pi_pi]
    simp [Fin.prod_univ_succ]
    exact ⟨gaussianReal_Ioo_pos (by norm_num), gaussianReal_Ioo_pos (by norm_num)⟩
  exact lt_of_lt_of_le hbox_pos (measure_mono hsub)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356787.main) := by
  intro hmain
  have hle := hmain 4 2 counterA 30 0 counterA_hasTwoEigenvalues
    counterEps counterEta counterEps_isSign counterEta_isSign counter_score_lt
  rw [counterEta_prob_zero] at hle
  exact not_lt_of_ge hle counterEps_prob_pos
