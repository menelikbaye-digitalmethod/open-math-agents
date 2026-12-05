import OMAStatements.S_mo_364052

open MeasureTheory Matrix
open OMA.S_mo_364052

private lemma ortho_det_eq_one_or_neg_one {n : ℕ} (U : Ortho n) :
    U.val.det = 1 ∨ U.val.det = -1 := by
  have hmul : U.val * U.valᵀ = 1 := U.2.2
  have hdet : U.val.det * U.val.det = 1 := by
    calc U.val.det * U.val.det
        = U.val.det * U.valᵀ.det := by rw [Matrix.det_transpose]
      _ = (U.val * U.valᵀ).det := by rw [← Matrix.det_mul]
      _ = (1 : Matrix (Idx n) (Idx n) ℝ).det := by rw [hmul]
      _ = 1 := Matrix.det_one
  exact sq_eq_one_iff.mp (by nlinarith)

private lemma ortho_entry_norm_le_one {n : ℕ} (U : Ortho n) (a b : Idx n) :
    ‖U.val a b‖ ≤ 1 := by
  have hmul : U.val * U.valᵀ = 1 := U.2.2
  have hdiag : (U.val * U.valᵀ) a a = 1 := by
    rw [hmul, Matrix.one_apply_eq]
  have hsum : ∑ c : Idx n, U.val a c ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hdiag
  have hle : U.val a b ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun c => U.val a c ^ 2)
      (fun c _ => sq_nonneg _) (Finset.mem_univ b)
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma continuous_ortho_entry {n : ℕ} (a b : Idx n) :
    Continuous (fun U : Ortho n => U.val a b) := by
  have h1 : Continuous (fun M : Matrix (Idx n) (Idx n) ℝ => M a b) :=
    (continuous_apply b).comp (continuous_apply a)
  exact h1.comp continuous_subtype_val

private lemma continuous_monomial {n m : ℕ} (i j : Fin m → Idx n) :
    Continuous (monomial i j) :=
  continuous_finsetProd _ fun l _ => continuous_ortho_entry (i l) (j l)

private lemma norm_monomial_le_one {n m : ℕ} (i j : Fin m → Idx n) (U : Ortho n) :
    ‖monomial i j U‖ ≤ 1 := by
  unfold monomial
  rw [norm_prod]
  exact Finset.prod_le_one (fun l _ => norm_nonneg _)
    (fun l _ => ortho_entry_norm_le_one U (i l) (j l))

private lemma measurableSet_positive (n : ℕ) : MeasurableSet (positive n) := by
  have hcont : Continuous (fun U : Ortho n => U.val.det) := by
    have : (fun U : Ortho n => U.val.det) =
        fun U => ∑ σ : Equiv.Perm (Idx n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a, U.val (σ a) a := by
      ext U
      rw [Matrix.det_apply]
      congr 1
      ext σ
      rw [Units.smul_def, zsmul_eq_mul]
    rw [this]
    exact continuous_finsetSum _ fun σ _ =>
      continuous_const.mul (continuous_finsetProd _ fun a _ =>
        continuous_ortho_entry (σ a) a)
  exact (isClosed_singleton.preimage hcont).measurableSet

private def reflection (n : ℕ) : Ortho n :=
  ⟨Matrix.diagonal (fun a : Idx n => if a = 0 then (-1 : ℝ) else 1), by
    constructor <;>
    · rw [star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one with a
      by_cases ha : a = 0 <;> simp [ha]⟩

private lemma reflection_det (n : ℕ) : (reflection n).val.det = -1 := by
  simp [reflection, Matrix.det_diagonal]

private lemma measureReal_positive (n : ℕ) (μ : Measure (Ortho n))
    [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] :
    μ.real (positive n) = 1 / 2 := by
  have hpre : (reflection n * ·) ⁻¹' positive n = (positive n)ᶜ := by
    ext U
    simp only [Set.mem_preimage, Set.mem_compl_iff, positive, Set.mem_ofPred_eq,
      Submonoid.coe_mul, Matrix.det_mul, reflection_det]
    rcases ortho_det_eq_one_or_neg_one U with h | h <;> norm_num [h]
  have hinv : μ (positive n)ᶜ = μ (positive n) := by
    rw [← hpre, measure_preimage_mul]
  have hreal_eq : μ.real (positive n)ᶜ = μ.real (positive n) := by
    simp [Measure.real, hinv]
  have hcompl : μ.real (positive n)ᶜ = 1 - μ.real (positive n) := by
    rw [measureReal_compl (measurableSet_positive n)]
    simp [Measure.real, measure_univ]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_364052.main := by
  intro n μ _ _ k i j
  have hmeas : MeasurableSet (positive n) := measurableSet_positive n
  have hpos_real : μ.real (positive n) = 1 / 2 := measureReal_positive n μ
  have hint_mono : Integrable (monomial i j) μ :=
    Integrable.of_bound (continuous_monomial i j).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (norm_monomial_le_one i j))
  have hint_term : ∀ σ : Equiv.Perm (Idx n),
      Integrable (fun U : Ortho n => monomial i j U * ∏ a, U.val (σ a) a) μ := by
    intro σ
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun U => ?_)
    · exact ((continuous_monomial i j).mul
        (continuous_finsetProd _ fun a _ => continuous_ortho_entry (σ a) a)).aestronglyMeasurable
    · rw [norm_mul, norm_prod]
      have h1 : ‖monomial i j U‖ ≤ 1 := norm_monomial_le_one i j U
      have h2 : ∏ a : Idx n, ‖U.val (σ a) a‖ ≤ 1 :=
        Finset.prod_le_one (fun a _ => norm_nonneg _)
          (fun a _ => ortho_entry_norm_le_one U (σ a) a)
      nlinarith [norm_nonneg (monomial i j U),
        Finset.prod_nonneg (s := Finset.univ) (f := fun a : Idx n => ‖U.val (σ a) a‖)
          (fun a _ => norm_nonneg _)]
  have hrhs : (∫ U, monomial i j U ∂μ) +
      ∑ σ : Equiv.Perm (Idx n), (Equiv.Perm.sign σ : ℤ) *
        ∫ U : Ortho n, monomial i j U * (∏ a, U.val (σ a) a) ∂μ =
      ∫ U : Ortho n, (positive n).indicator (fun U => 2 * monomial i j U) U ∂μ := by
    have hsum : ∑ σ : Equiv.Perm (Idx n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∫ U : Ortho n, monomial i j U * (∏ a, U.val (σ a) a) ∂μ =
        ∫ U : Ortho n, ∑ σ : Equiv.Perm (Idx n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * (monomial i j U * ∏ a, U.val (σ a) a) ∂μ := by
      rw [integral_finsetSum _ (fun σ _ => (hint_term σ).const_mul _)]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [integral_const_mul]
    rw [hsum, ← integral_add hint_mono
      (integrable_finsetSum _ fun σ _ => (hint_term σ).const_mul _)]
    congr 1
    ext U
    have hdet : U.val.det =
        ∑ σ : Equiv.Perm (Idx n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a, U.val (σ a) a := by
      rw [Matrix.det_apply]
      congr 1
      ext σ
      rw [Units.smul_def, zsmul_eq_mul]
    have hfactor : monomial i j U +
        ∑ σ : Equiv.Perm (Idx n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * (monomial i j U * ∏ a, U.val (σ a) a) =
        monomial i j U * (1 + U.val.det) := by
      rw [hdet, mul_add, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      ring
    rw [hfactor]
    by_cases hU : U ∈ positive n
    · rw [Set.indicator_of_mem hU]
      have hdet1 : U.val.det = 1 := hU
      rw [hdet1]
      ring
    · rw [Set.indicator_of_notMem hU]
      have hdetm1 : U.val.det = -1 := by
        rcases ortho_det_eq_one_or_neg_one U with h | h
        · exact absurd h hU
        · exact h
      rw [hdetm1]
      ring
  rw [hrhs, integral_indicator hmeas, integral_const_mul, hpos_real]
  ring
