import OMAStatements.S_mo_464305

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace OMA.S_mo_464305

private lemma measurable_empiricalMean {N : ℕ} :
    Measurable (empiricalMean (N := N)) := by
  unfold empiricalMean
  fun_prop

private lemma measurable_empiricalStd {N : ℕ} :
    Measurable (empiricalStd (N := N)) := by
  unfold empiricalStd
  have h1 : Measurable (fun x : Fin N → ℝ ↦ ∑ j : Fin N, (x j - empiricalMean x) ^ 2) :=
    Finset.measurable_sum _ fun j _ ↦
      ((measurable_pi_apply j).sub measurable_empiricalMean).pow_const 2
  exact (h1.div_const (N : ℝ)).sqrt

private lemma measurable_empiricalStandardize_coord {N : ℕ} (i : Fin N) :
    Measurable (fun x : Fin N → ℝ ↦ empiricalStandardize x i) := by
  unfold empiricalStandardize
  exact ((measurable_pi_apply i).sub measurable_empiricalMean).div measurable_empiricalStd

private lemma measurable_empiricalStandardize {N : ℕ} :
    Measurable (empiricalStandardize (N := N)) :=
  measurable_pi_lambda _ fun i ↦ measurable_empiricalStandardize_coord i

private lemma empiricalMean_affine {N : ℕ} (hN : 0 < N) (μ σ : ℝ) (x : Fin N → ℝ) :
    empiricalMean (fun j ↦ (x j - μ) / σ) = (empiricalMean x - μ) / σ := by
  unfold empiricalMean
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  simp_rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN']

private lemma empiricalStd_affine {N : ℕ} (hN : 0 < N) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (x : Fin N → ℝ) :
    empiricalStd (fun j ↦ (x j - μ) / σ) = empiricalStd x / σ := by
  unfold empiricalStd
  rw [empiricalMean_affine hN μ σ x]
  have hterm : ∀ j : Fin N, ((x j - μ) / σ - (empiricalMean x - μ) / σ) ^ 2 =
      (x j - empiricalMean x) ^ 2 / σ ^ 2 := by
    intro j
    rw [← sub_div, sub_sub_sub_cancel_right, div_pow]
  simp_rw [hterm, ← Finset.sum_div, div_right_comm _ (σ ^ 2) (N : ℝ)]
  rw [Real.sqrt_div (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)),
    Real.sqrt_sq hσ.le]

private lemma empiricalStandardize_affine {N : ℕ} (hN : 0 < N) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (x : Fin N → ℝ) (i : Fin N) :
    empiricalStandardize (fun j ↦ (x j - μ) / σ) i = empiricalStandardize x i := by
  unfold empiricalStandardize
  rw [empiricalMean_affine hN μ σ x, empiricalStd_affine hN μ hσ x]
  rw [← sub_div, sub_sub_sub_cancel_right, div_div_div_cancel_right₀ hσ.ne']

private lemma sum_empiricalStandardize {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    (∑ j : Fin N, empiricalStandardize x j) = 0 := by
  unfold empiricalStandardize
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, empiricalMean]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [mul_div_cancel₀ _ hN', sub_self, zero_div]

private lemma sum_sq_empiricalStandardize {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ}
    (hs : empiricalStd x ≠ 0) :
    (∑ j : Fin N, (empiricalStandardize x j) ^ 2) = (N : ℝ) := by
  unfold empiricalStandardize
  simp_rw [div_pow]
  rw [← Finset.sum_div]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hsq : (empiricalStd x) ^ 2 = (∑ j : Fin N, (x j - empiricalMean x) ^ 2) / (N : ℝ) :=
    Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N))
  rw [hsq]
  have hsum : (∑ j : Fin N, (x j - empiricalMean x) ^ 2) ≠ 0 := by
    intro h0
    apply hs
    unfold empiricalStd
    simp [h0]
  field_simp [hN', hsum]

private noncomputable def onesVec (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ))

private noncomputable def stdVec {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (empiricalStandardize y.ofLp)

private lemma measurable_stdVec {N : ℕ} : Measurable (stdVec (N := N)) := by
  unfold stdVec
  exact (WithLp.measurable_toLp 2 _).comp
    (measurable_empiricalStandardize.comp (WithLp.measurable_ofLp 2 _))

private lemma inner_onesVec {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) :
    ⟪onesVec N, y⟫_ℝ = ∑ j : Fin N, y.ofLp j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [onesVec, dotProduct, mul_comm]

private lemma norm_sq_sub_mean_smul {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) :
    ‖y - empiricalMean y.ofLp • onesVec N‖ ^ 2 =
      ∑ j : Fin N, (y.ofLp j - empiricalMean y.ofLp) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [onesVec, Real.norm_eq_abs, sq_abs]

private lemma stdVec_eq_smul {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) :
    stdVec y = (empiricalStd y.ofLp)⁻¹ • (y - empiricalMean y.ofLp • onesVec N) := by
  ext j
  simp [stdVec, empiricalStandardize, onesVec, div_eq_inv_mul]

private lemma stdVec_comm_isometry {N : ℕ}
    (R : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (hR : R (onesVec N) = onesVec N) (y : EuclideanSpace ℝ (Fin N)) :
    stdVec (R y) = R (stdVec y) := by
  have hmean : empiricalMean (R y).ofLp = empiricalMean y.ofLp := by
    unfold empiricalMean
    congr 1
    rw [← inner_onesVec, ← inner_onesVec]
    calc ⟪onesVec N, R y⟫_ℝ = ⟪R (onesVec N), R y⟫_ℝ := by rw [hR]
      _ = ⟪onesVec N, y⟫_ℝ := R.inner_map_map _ _
  have hsub : R y - empiricalMean (R y).ofLp • onesVec N =
      R (y - empiricalMean y.ofLp • onesVec N) := by
    rw [hmean, map_sub, map_smul, hR]
  have hstd : empiricalStd (R y).ofLp = empiricalStd y.ofLp := by
    unfold empiricalStd
    rw [← norm_sq_sub_mean_smul, hsub, R.norm_map, norm_sq_sub_mean_smul]
  rw [stdVec_eq_smul, stdVec_eq_smul, hsub, hstd, map_smul]

private lemma gaussianReal_std_of_affine {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ (X ω - μ) / σ) (gaussianReal 0 1) P := by
  have h1 := gaussianReal_sub_const hX μ
  have h2 := gaussianReal_div_const h1 σ
  have hmeas_eq : gaussianReal ((μ - μ) / σ) (⟨σ ^ 2, sq_nonneg σ⟩ / ⟨σ ^ 2, sq_nonneg σ⟩) =
      gaussianReal 0 1 := by
    congr 1
    · simp
    · apply NNReal.eq
      change σ ^ 2 / σ ^ 2 = 1
      exact div_self (sq_pos_of_pos hσ).ne'
  exact hmeas_eq ▸ h2

private lemma hasLaw_stdGaussian_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {μ σ : ℝ} (hσ : 0 < σ) {X : Fin N → Ω → ℝ}
    (h_indep : iIndepFun X P)
    (h_law : ∀ i : Fin N, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (fun j ↦ (X j ω - μ) / σ))
      (stdGaussian (EuclideanSpace ℝ (Fin N))) P := by
  let Y : Fin N → Ω → ℝ := fun j ω ↦ (X j ω - μ) / σ
  have hY_law : ∀ j, HasLaw (Y j) (gaussianReal 0 1) P :=
    fun j ↦ gaussianReal_std_of_affine hσ (h_law j)
  have hY_indep : iIndepFun Y P :=
    h_indep.comp (fun _ t ↦ (t - μ) / σ) (fun _ ↦ by fun_prop)
  have hY_pi : HasLaw (fun ω j ↦ Y j ω) (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) P :=
    hY_indep.hasLaw_pi hY_law
  exact {
    aemeasurable := (WithLp.measurable_toLp 2 _).comp_aemeasurable hY_pi.aemeasurable
    map_eq := by
      calc P.map (fun ω ↦ WithLp.toLp 2 (fun j ↦ (X j ω - μ) / σ))
          = (P.map (fun ω j ↦ Y j ω)).map (WithLp.toLp 2) :=
              (AEMeasurable.map_map_of_aemeasurable (WithLp.measurable_toLp 2 _).aemeasurable
                hY_pi.aemeasurable).symm
        _ = (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
              rw [hY_pi.map_eq]
        _ = stdGaussian (EuclideanSpace ℝ (Fin N)) := map_pi_eq_stdGaussian
  }

/-! ### Orthonormal basis aligned with `onesVec` and `e_i - (1/N) onesVec` -/

private lemma exists_aligned_orthonormalBasis {m : ℕ} (i : Fin (m + 2)) :
    ∃ b : OrthonormalBasis (Fin (m + 2)) ℝ (EuclideanSpace ℝ (Fin (m + 2))),
      b 0 = (Real.sqrt (m + 2 : ℝ))⁻¹ • onesVec (m + 2) ∧
      b 1 = Real.sqrt ((m + 2 : ℝ) / (m + 1 : ℝ)) •
        (EuclideanSpace.single i (1 : ℝ) - ((m + 2 : ℝ)⁻¹) • onesVec (m + 2)) := by
  have hN_pos : (0 : ℝ) < (m + 2 : ℝ) := by positivity
  have hN1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  let u₀ : EuclideanSpace ℝ (Fin (m + 2)) := (Real.sqrt (m + 2 : ℝ))⁻¹ • onesVec (m + 2)
  let pᵢ : EuclideanSpace ℝ (Fin (m + 2)) :=
    EuclideanSpace.single i (1 : ℝ) - ((m + 2 : ℝ)⁻¹) • onesVec (m + 2)
  let u₁ : EuclideanSpace ℝ (Fin (m + 2)) := Real.sqrt ((m + 2 : ℝ) / (m + 1 : ℝ)) • pᵢ
  have hnorm_e : ‖onesVec (m + 2)‖ ^ 2 = (m + 2 : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [onesVec]
  have hnorm_u₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hne : ‖onesVec (m + 2)‖ = Real.sqrt (m + 2 : ℝ) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hnorm_e]
    rw [hne, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hN_pos)]
  have hinner_e_p : ⟪onesVec (m + 2), pᵢ⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_onesVec, inner_onesVec]
    simp [onesVec]
    field_simp [hN_pos.ne']
    ring
  have hinner_u₀_u₁ : ⟪u₀, u₁⟫_ℝ = 0 := by
    simp only [u₀, u₁, inner_smul_left, inner_smul_right, conj_trivial, hinner_e_p, mul_zero]
  have hnorm_p_sq : ‖pᵢ‖ ^ 2 = (m + 1 : ℝ) / (m + 2 : ℝ) := by
    have h1 : ⟪EuclideanSpace.single i (1 : ℝ), onesVec (m + 2)⟫_ℝ = 1 := by
      rw [real_inner_comm, inner_onesVec]
      simp
    have h2 : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
      simp
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le), mul_pow,
      hnorm_e, inner_smul_right, h1, h2]
    field_simp [hN_pos.ne']
    ring
  have hnorm_u₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hp : ‖pᵢ‖ = Real.sqrt ((m + 1 : ℝ) / (m + 2 : ℝ)) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hnorm_p_sq]
    rw [hp, ← Real.sqrt_mul (div_nonneg hN_pos.le hN1_pos.le)]
    have hmul : ((m + 2 : ℝ) / (m + 1 : ℝ)) * ((m + 1 : ℝ) / (m + 2 : ℝ)) = 1 := by
      field_simp [hN_pos.ne', hN1_pos.ne']
    rw [hmul, Real.sqrt_one]
  let v : Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2)) := fun k ↦ if k = 0 then u₀ else u₁
  let s : Set (Fin (m + 2)) := {0, 1}
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨a, ha⟩ ⟨b, hb⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp [v, hnorm_u₀]
    · simp only [Set.domRestrict_apply, v, ite_true, h01.symm, if_false,
        hinner_u₀_u₁]
      rw [if_neg (fun h ↦ h01 (congrArg Subtype.val h))]
    · simp only [Set.domRestrict_apply, v, ite_true, h01.symm, if_false,
        real_inner_comm, hinner_u₀_u₁]
      rw [if_neg (fun h ↦ h01.symm (congrArg Subtype.val h))]
    · simp [v, h01.symm, hnorm_u₁]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = Fintype.card (Fin (m + 2)) := by
    simp
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  refine ⟨b, ?_, ?_⟩
  · simpa [v] using hb 0 (by simp [s])
  · simpa [v, h01.symm] using hb 1 (by simp [s])

private lemma empiricalStandardize_basis_expand {m : ℕ} (i : Fin (m + 2))
    (b : OrthonormalBasis (Fin (m + 2)) ℝ (EuclideanSpace ℝ (Fin (m + 2))))
    (hb0 : b 0 = (Real.sqrt (m + 2 : ℝ))⁻¹ • onesVec (m + 2))
    (hb1 : b 1 = Real.sqrt ((m + 2 : ℝ) / (m + 1 : ℝ)) •
      (EuclideanSpace.single i (1 : ℝ) - ((m + 2 : ℝ)⁻¹) • onesVec (m + 2)))
    (w : Fin (m + 2) → ℝ) :
    let x : EuclideanSpace ℝ (Fin (m + 2)) := ∑ k : Fin (m + 2), w k • b k
    empiricalStd x.ofLp =
      Real.sqrt ((∑ k : Fin (m + 1), (w k.succ) ^ 2) / (m + 2 : ℝ)) ∧
    empiricalStandardize x.ofLp i =
      Real.sqrt (m + 1 : ℝ) * w 1 /
        Real.sqrt ((w 1) ^ 2 + ∑ k : Fin m, (w k.succ.succ) ^ 2) := by
  intro x
  have hN_pos : (0 : ℝ) < (m + 2 : ℝ) := by positivity
  have hN1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hsqrtN_ne : Real.sqrt (m + 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hN_pos
  have hones : onesVec (m + 2) = Real.sqrt (m + 2 : ℝ) • b 0 := by
    rw [hb0, smul_smul, mul_inv_cancel₀ hsqrtN_ne, one_smul]
  have hinner_b : ∀ k : Fin (m + 2), ⟪b k, x⟫_ℝ = w k := by
    intro k
    simp only [x, inner_sum, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
    simp
  have hmean : empiricalMean x.ofLp = w 0 / Real.sqrt (m + 2 : ℝ) := by
    unfold empiricalMean
    rw [← inner_onesVec, hones, inner_smul_left, conj_trivial, hinner_b 0]
    have hsq : Real.sqrt (m + 2 : ℝ) * Real.sqrt (m + 2 : ℝ) = (m + 2 : ℝ) :=
      Real.mul_self_sqrt hN_pos.le
    push_cast
    calc Real.sqrt (m + 2 : ℝ) * w 0 / (m + 2 : ℝ)
        = Real.sqrt (m + 2 : ℝ) * w 0 / (Real.sqrt (m + 2 : ℝ) * Real.sqrt (m + 2 : ℝ)) := by
            rw [hsq]
      _ = w 0 / Real.sqrt (m + 2 : ℝ) := by field_simp [hsqrtN_ne]
  have hsub : x - empiricalMean x.ofLp • onesVec (m + 2) =
      ∑ k : Fin (m + 1), w k.succ • b k.succ := by
    rw [hmean, hones, smul_smul, div_mul_cancel₀ _ hsqrtN_ne]
    simp only [x, Fin.sum_univ_succ, add_sub_cancel_left]
  have hnorm_sub_sq : ∑ j : Fin (m + 2), (x.ofLp j - empiricalMean x.ofLp) ^ 2 =
      ∑ k : Fin (m + 1), (w k.succ) ^ 2 := by
    rw [← norm_sq_sub_mean_smul, hsub, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
    simp only [inner_smul_left, inner_smul_right, conj_trivial,
      orthonormal_iff_ite.mp b.orthonormal, Fin.succ_inj]
    simp [sq]
  have hstd : empiricalStd x.ofLp =
      Real.sqrt ((∑ k : Fin (m + 1), (w k.succ) ^ 2) / (m + 2 : ℝ)) := by
    unfold empiricalStd
    rw [hnorm_sub_sq]
    push_cast
    rfl
  refine ⟨hstd, ?_⟩
  unfold empiricalStandardize
  rw [hstd]
  have hnum : x.ofLp i - empiricalMean x.ofLp =
      Real.sqrt ((m + 1 : ℝ) / (m + 2 : ℝ)) * w 1 := by
    have hp : EuclideanSpace.single i (1 : ℝ) - ((m + 2 : ℝ)⁻¹) • onesVec (m + 2) =
        Real.sqrt ((m + 1 : ℝ) / (m + 2 : ℝ)) • b 1 := by
      rw [hb1, smul_smul, ← Real.sqrt_mul (div_nonneg hN1_pos.le hN_pos.le)]
      have hmul : ((m + 1 : ℝ) / (m + 2 : ℝ)) * ((m + 2 : ℝ) / (m + 1 : ℝ)) = 1 := by
        field_simp [hN_pos.ne', hN1_pos.ne']
      rw [hmul, Real.sqrt_one, one_smul]
    have hlhs : ⟪EuclideanSpace.single i (1 : ℝ) - ((m + 2 : ℝ)⁻¹) • onesVec (m + 2), x⟫_ℝ =
        x.ofLp i - empiricalMean x.ofLp := by
      rw [inner_sub_left, inner_smul_left, conj_trivial, inner_onesVec]
      have hsing : ⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ = x.ofLp i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Pi.single_apply]
      rw [hsing, empiricalMean]
      push_cast
      ring
    rw [← hlhs, hp, inner_smul_left, conj_trivial, hinner_b 1]
  rw [hnum, Fin.sum_univ_succ]
  have h1 : (0 : Fin (m + 1)).succ = 1 := rfl
  simp only [h1]
  have hsum_nn : 0 ≤ (w 1) ^ 2 + ∑ k : Fin m, (w k.succ.succ) ^ 2 :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Real.sqrt_div hsum_nn, Real.sqrt_div hN1_pos.le]
  field_simp [hsqrtN_ne]

/-! ### Measure-theoretic density of `Measure.pi` of standard Gaussians -/

private lemma pi_gaussianReal_eq_withDensity (m : ℕ) :
    Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1) =
      (volume : Measure (Fin m → ℝ)).withDensity (fun w ↦ ∏ k : Fin m, gaussianPDF 0 1 (w k)) := by
  induction m with
  | zero =>
    have h1 : (fun w : Fin 0 → ℝ ↦ ∏ k : Fin 0, gaussianPDF 0 1 (w k)) = 1 := by
      ext; simp
    rw [h1, withDensity_one]
    have : Unique (Fin 0 → ℝ) := inferInstance
    ext s hs
    have : Measure.pi (fun _ : Fin 0 ↦ gaussianReal 0 1) = Measure.dirac default := by
      refine Measure.ext fun t ht ↦ ?_
      by_cases h0 : (default : Fin 0 → ℝ) ∈ t
      · have ht_eq : t = univ := eq_univ_of_forall fun x ↦ by rwa [Subsingleton.elim x default]
        simp [ht_eq]
      · have ht_eq : t = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
          h0 (Subsingleton.elim x default ▸ hx)
        simp [ht_eq]
    have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac default := by
      change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) = Measure.dirac default
      refine Measure.ext fun t ht ↦ ?_
      by_cases h0 : (default : Fin 0 → ℝ) ∈ t
      · have ht_eq : t = univ := eq_univ_of_forall fun x ↦ by rwa [Subsingleton.elim x default]
        simp [ht_eq]
      · have ht_eq : t = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
          h0 (Subsingleton.elim x default ▸ hx)
        simp [ht_eq]
    rw [this, hvol]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hmp_g := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) 0
    have hmp_v := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) 0
    have hprod : (gaussianReal 0 1).prod (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) =
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))).withDensity
          (fun p ↦ gaussianPDF 0 1 p.1 * ∏ k : Fin m, gaussianPDF 0 1 (p.2 k)) := by
      rw [ih, gaussianReal_of_var_ne_zero 0 one_ne_zero]
      exact prod_withDensity (measurable_gaussianPDF 0 1)
        (Finset.measurable_prod _ fun k _ ↦ (measurable_gaussianPDF 0 1).comp (measurable_pi_apply k))
    have hmap_lhs : (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1) =
        ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)).map e.symm := by
      rw [← hmp_g.map_eq, Measure.map_map e.symm.measurable e.measurable]
      simp
    have hmap_vol : ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))).map e.symm =
        (volume : Measure (Fin (m + 1) → ℝ)) := by
      change ((volume : Measure ℝ).prod
          (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ))).map e.symm =
        Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)
      rw [← hmp_v.map_eq, Measure.map_map e.symm.measurable e.measurable]
      simp
    rw [hmap_lhs, hprod, ← hmap_vol]
    have hf : Measurable (fun w : Fin (m + 1) → ℝ ↦ ∏ k : Fin (m + 1), gaussianPDF 0 1 (w k)) :=
      Finset.measurable_prod _ fun k _ ↦ (measurable_gaussianPDF 0 1).comp (measurable_pi_apply k)
    ext s hs
    rw [Measure.map_apply e.symm.measurable hs,
      withDensity_apply _ (e.symm.measurable hs),
      withDensity_apply _ hs,
      setLIntegral_map hs hf e.symm.measurable]
    refine setLIntegral_congr_fun (e.symm.measurable hs) fun p _ ↦ ?_
    simp [e, Fin.prod_univ_succ]

/-! ### Exact marginal law for `N = 2` (`m = 0`) -/

private lemma law_N_eq_two :
    (gaussianReal 0 1).map (fun w : ℝ ↦ Real.sqrt (1 : ℝ) * w / Real.sqrt (w ^ 2 + 0)) =
      empiricalStdLaw 2 := by
  have hfun : (fun w : ℝ ↦ Real.sqrt (1 : ℝ) * w / Real.sqrt (w ^ 2 + 0)) =
      fun w ↦ w / |w| := by
    ext w
    simp [Real.sqrt_sq_eq_abs]
  rw [hfun, empiricalStdLaw, if_pos rfl]
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hmeas : Measurable (fun w : ℝ ↦ w / |w|) :=
    measurable_id.div measurable_id.abs
  have hpos : gaussianReal 0 1 (Ioi 0) = 1 / 2 := by
    have hneg : gaussianReal 0 1 (Iio 0) = gaussianReal 0 1 (Ioi 0) := by
      have hsym : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
        simpa using gaussianReal_map_neg (μ := 0) (v := 1)
      conv_lhs => rw [← hsym]
      rw [Measure.map_apply measurable_neg measurableSet_Iio]
      congr 1
      ext x
      simp
    have hzero : gaussianReal 0 1 {0} = 0 := by
      rw [gaussianReal_apply 0 one_ne_zero]
      exact setLIntegral_measure_zero _ _ (measure_singleton 0)
    have hunion : Iio (0 : ℝ) ∪ {0} ∪ Ioi 0 = univ := by
      ext x
      simp only [mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, mem_univ, iff_true]
      rcases lt_trichotomy x 0 with h | rfl | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr h
    have hdisj1 : Disjoint (Iio (0 : ℝ)) {0} := by
      rw [Set.disjoint_singleton_right]
      simp
    have hdisj2 : Disjoint (Iio (0 : ℝ) ∪ {0}) (Ioi 0) := by
      rw [Set.disjoint_union_left]
      exact ⟨Set.disjoint_left.mpr fun x hx1 hx2 ↦ lt_asymm (mem_Iio.mp hx1) (mem_Ioi.mp hx2),
        Set.disjoint_singleton_left.mpr (by simp)⟩
    have hsum : gaussianReal 0 1 (Iio 0) + gaussianReal 0 1 {0} + gaussianReal 0 1 (Ioi 0) = 1 := by
      rw [← measure_union hdisj1 (measurableSet_singleton 0),
        ← measure_union hdisj2 measurableSet_Ioi, hunion, measure_univ]
    rw [hneg, hzero, add_zero] at hsum
    have h2 : (2 : ℝ≥0∞) * gaussianReal 0 1 (Ioi 0) = 1 := by
      rw [two_mul]
      exact hsum
    have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2neTop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    calc gaussianReal 0 1 (Ioi 0)
        = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * gaussianReal 0 1 (Ioi 0)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel h2ne0 h2neTop, one_mul]
      _ = (2 : ℝ≥0∞)⁻¹ * 1 := by rw [h2]
      _ = 1 / 2 := by rw [mul_one, one_div]
  have hneg : gaussianReal 0 1 (Iio 0) = 1 / 2 := by
    have hsym : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    rw [← hsym, Measure.map_apply measurable_neg measurableSet_Iio]
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iio 0 = Ioi 0 := by ext x; simp
    rw [hpre, hpos]
  ext s hs
  rw [Measure.map_apply hmeas hs]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  have hdecomp : (fun w : ℝ ↦ w / |w|) ⁻¹' s =
      ((fun w : ℝ ↦ w / |w|) ⁻¹' s ∩ Iio 0) ∪
      ((fun w : ℝ ↦ w / |w|) ⁻¹' s ∩ {0}) ∪
      ((fun w : ℝ ↦ w / |w|) ⁻¹' s ∩ Ioi 0) := by
    ext w
    simp only [mem_union, mem_inter_iff, mem_preimage, mem_Iio, mem_singleton_iff, mem_Ioi]
    rcases lt_trichotomy w 0 with h | rfl | h <;> tauto
  rw [hdecomp]
  have hd1 : Disjoint ((fun w : ℝ ↦ w / |w|) ⁻¹' s ∩ Iio 0)
      ((fun w : ℝ ↦ w / |w|) ⁻¹' s ∩ {0}) :=
    Disjoint.mono inter_subset_right inter_subset_right (Set.disjoint_singleton_right.mpr (by simp))
  have hd2 : Disjoint (((fun w : ℝ ↦ w / |w|) ⁻¹' s ∩ Iio 0) ∪
      ((fun w : ℝ ↦ w / |w|) ⁻¹' s ∩ {0}))
      ((fun w : ℝ ↦ w / |w|) ⁻¹' s ∩ Ioi 0) := by
    rw [Set.disjoint_union_left]
    exact ⟨Disjoint.mono inter_subset_right inter_subset_right
        (Set.disjoint_left.mpr fun x hx1 hx2 ↦ lt_asymm (mem_Iio.mp hx1) (mem_Ioi.mp hx2)),
      Disjoint.mono inter_subset_right inter_subset_right
        (Set.disjoint_singleton_left.mpr (by simp))⟩
  rw [measure_union hd2 ((hmeas hs).inter measurableSet_Ioi),
    measure_union hd1 ((hmeas hs).inter (measurableSet_singleton 0))]
  have h0 : gaussianReal 0 1 ((fun w : ℝ ↦ w / |w|) ⁻¹' s ∩ {0}) = 0 :=
    measure_mono_null inter_subset_right
      (by rw [gaussianReal_apply 0 one_ne_zero]; exact setLIntegral_measure_zero _ _ (measure_singleton 0))
  rw [h0, add_zero]
  have hleft_mem : (-1 : ℝ) ∈ s → (fun w : ℝ ↦ w / |w|) ⁻¹' s ∩ Iio 0 = Iio 0 := by
    intro hmem
    ext w
    simp only [mem_inter_iff, mem_preimage, mem_Iio, and_iff_right_iff_imp]
    intro hw
    rwa [abs_of_neg hw, div_neg, div_self hw.ne]
  have hleft_not : (-1 : ℝ) ∉ s → (fun w : ℝ ↦ w / |w|) ⁻¹' s ∩ Iio 0 = ∅ := by
    intro hmem
    ext w
    simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_and]
    intro h hw
    rw [abs_of_neg hw, div_neg, div_self hw.ne] at h
    exact hmem h
  have hright_mem : (1 : ℝ) ∈ s → (fun w : ℝ ↦ w / |w|) ⁻¹' s ∩ Ioi 0 = Ioi 0 := by
    intro hmem
    ext w
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, and_iff_right_iff_imp]
    intro hw
    rwa [abs_of_pos hw, div_self hw.ne']
  have hright_not : (1 : ℝ) ∉ s → (fun w : ℝ ↦ w / |w|) ⁻¹' s ∩ Ioi 0 = ∅ := by
    intro hmem
    ext w
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
    intro h hw
    rw [abs_of_pos hw, div_self hw.ne'] at h
    exact hmem h
  by_cases hm1 : (-1 : ℝ) ∈ s <;> by_cases hp1 : (1 : ℝ) ∈ s
  · rw [hleft_mem hm1, hright_mem hp1, hneg, hpos, Set.indicator_of_mem hm1,
      Set.indicator_of_mem hp1]; simp
  · rw [hleft_mem hm1, hright_not hp1, hneg, Set.indicator_of_mem hm1,
      Set.indicator_of_notMem hp1]; simp
  · rw [hleft_not hm1, hright_mem hp1, hpos, Set.indicator_of_notMem hm1,
      Set.indicator_of_mem hp1]; simp
  · rw [hleft_not hm1, hright_not hp1, Set.indicator_of_notMem hm1,
      Set.indicator_of_notMem hp1]; simp

/-! ### Exact marginal law for `N ≥ 3` (`m = k + 1 ≥ 1`) -/

private lemma beta_half_integral (k : ℕ) :
    ∫⁻ z in Ioo (-Real.sqrt (k + 2 : ℝ)) (Real.sqrt (k + 2 : ℝ)),
      ENNReal.ofReal ((Real.sqrt (k + 2 : ℝ))⁻¹ *
        (1 - z ^ 2 / (k + 2 : ℝ)) ^ (((k + 1 : ℝ) - 2) / 2)) =
    ENNReal.ofReal (Real.sqrt Real.pi * Real.Gamma ((k + 1 : ℝ) / 2) /
      Real.Gamma ((k + 2 : ℝ) / 2)) := by
  set a : ℝ := Real.sqrt (k + 2 : ℝ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = (k + 2 : ℝ) := Real.sq_sqrt (by positivity)
  -- Step 1: substitute z = a * u on Ioo (-1) 1
  have hstep1 : ∫⁻ z in Ioo (-a) a,
      ENNReal.ofReal (a⁻¹ * (1 - z ^ 2 / (k + 2 : ℝ)) ^ (((k + 1 : ℝ) - 2) / 2)) =
      ∫⁻ u in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - u ^ 2) ^ (((k + 1 : ℝ) - 2) / 2)) := by
    have himg : (fun u : ℝ ↦ a * u) '' Ioo (-1 : ℝ) 1 = Ioo (-a) a := by
      ext z
      simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
        exact ⟨by nlinarith, by nlinarith⟩
      · rintro ⟨hz1, hz2⟩
        refine ⟨z / a, ⟨?_, ?_⟩, mul_div_cancel₀ z ha_pos.ne'⟩
        · rw [lt_div_iff₀ ha_pos]; linarith
        · rw [div_lt_iff₀ ha_pos]; linarith
    have hderiv : ∀ u ∈ Ioo (-1 : ℝ) 1,
        HasDerivWithinAt (fun u : ℝ ↦ a * u) (a * 1) (Ioo (-1 : ℝ) 1) u :=
      fun u _ ↦ ((hasDerivAt_id u).const_mul a).hasDerivWithinAt
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv
      (fun u1 _ u2 _ h ↦ mul_left_cancel₀ ha_pos.ne' h)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [mul_one, abs_of_pos ha_pos, ← ENNReal.ofReal_mul ha_pos.le]
    congr 1
    rw [← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul, mul_pow, ha_sq,
      mul_div_cancel_left₀ _ (by positivity)]
  rw [hstep1]
  -- Step 2: symmetry around 0 -> 2 * integral on Ioo 0 1
  have hstep2 : ∫⁻ u in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - u ^ 2) ^ (((k + 1 : ℝ) - 2) / 2)) =
      2 * ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - u ^ 2) ^ (((k + 1 : ℝ) - 2) / 2)) := by
    have hunion : Ioo (-1 : ℝ) 1 = Ioo (-1 : ℝ) 0 ∪ {0} ∪ Ioo (0 : ℝ) 1 := by
      ext u
      simp only [mem_Ioo, mem_union, mem_singleton_iff]
      constructor
      · intro ⟨h1, h2⟩
        rcases lt_trichotomy u 0 with h | rfl | h
        · left; left; exact ⟨h1, h⟩
        · left; right; rfl
        · right; exact ⟨h, h2⟩
      · rintro ((⟨h1, h2⟩ | rfl) | ⟨h1, h2⟩) <;> constructor <;> linarith
    have hd1 : Disjoint (Ioo (-1 : ℝ) 0) {0} :=
      Set.disjoint_singleton_right.mpr (by simp)
    have hd2 : Disjoint (Ioo (-1 : ℝ) 0 ∪ {0}) (Ioo (0 : ℝ) 1) := by
      rw [Set.disjoint_union_left]
      exact ⟨Set.disjoint_left.mpr fun x hx1 hx2 ↦ lt_asymm hx1.2 hx2.1,
        Set.disjoint_singleton_left.mpr (by simp)⟩
    rw [hunion, lintegral_union measurableSet_Ioo hd2,
      lintegral_union (measurableSet_singleton 0) hd1]
    simp only [Measure.restrict_singleton, measure_singleton, zero_smul, lintegral_zero_measure,
      add_zero]
    have hsym : ∫⁻ u in Ioo (-1 : ℝ) 0, ENNReal.ofReal ((1 - u ^ 2) ^ (((k + 1 : ℝ) - 2) / 2)) =
        ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - u ^ 2) ^ (((k + 1 : ℝ) - 2) / 2)) := by
      have himg : (fun u : ℝ ↦ -u) '' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 0 := by
        ext x
        simp only [mem_image, mem_Ioo]
        exact ⟨by rintro ⟨u, ⟨h1, h2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩,
          by rintro ⟨h1, h2⟩; exact ⟨-x, ⟨by linarith, by linarith⟩, neg_neg x⟩⟩
      rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
        (fun u _ ↦ (hasDerivAt_neg u).hasDerivWithinAt)
        (fun u1 _ u2 _ h ↦ neg_inj.mp h)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      simp
    rw [hsym, two_mul]
  rw [hstep2]
  -- Step 3: substitute x = u^2 on Ioo 0 1, i.e., u = √x
  have hstep3 : 2 * ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - u ^ 2) ^ (((k + 1 : ℝ) - 2) / 2)) =
      ∫⁻ x in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (x ^ ((1 / 2 : ℝ) - 1) * (1 - x) ^ (((k + 1 : ℝ) / 2) - 1)) := by
    have himg : (fun u : ℝ ↦ u ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
      ext x
      simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
        exact ⟨sq_pos_of_pos h1, by nlinarith⟩
      · rintro ⟨h1, h2⟩
        refine ⟨Real.sqrt x, ⟨Real.sqrt_pos.mpr h1, ?_⟩, Real.sq_sqrt h1.le⟩
        rw [Real.sqrt_lt' one_pos]; simpa using h2
    symm
    conv_lhs => rw [← himg]
    rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun u _ ↦ (hasDerivAt_pow 2 u).hasDerivWithinAt)
      (fun u1 hu1 u2 hu2 h ↦ by
        have := congrArg Real.sqrt h
        rwa [Real.sqrt_sq hu1.1.le, Real.sqrt_sq hu2.1.le] at this)]
    rw [← lintegral_const_mul' (2 : ℝ≥0∞) _ (by norm_num)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u ⟨hu0, hu1⟩ ↦ ?_
    have h2u : |(2 : ℝ) * u ^ (2 - 1)| = 2 * u := by
      simp [abs_of_pos hu0]
    simp only [Nat.cast_ofNat, h2u]
    have hexp : (u ^ 2) ^ ((1 / 2 : ℝ) - 1) = u⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (sq_nonneg u),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq hu0.le]
    have hexp2 : (((k + 1 : ℝ) - 2) / 2) = ((k + 1 : ℝ) / 2) - 1 := by ring
    rw [hexp, hexp2, ← ENNReal.ofReal_mul (by positivity)]
    have h2r : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2r, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    field_simp [hu0.ne']
  rw [hstep3]
  -- Step 4: use Mathlib's `lintegral_betaPDF_eq_one`
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) < (k + 1 : ℝ) / 2 := by positivity
  have hbeta_pos : 0 < beta (1 / 2) ((k + 1 : ℝ) / 2) := beta_pos hα hβ
  have h1 := lintegral_betaPDF_eq_one hα hβ
  rw [lintegral_betaPDF] at h1
  have hpull : ∫⁻ x in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 / beta (1 / 2) ((k + 1 : ℝ) / 2) *
        x ^ ((1 / 2 : ℝ) - 1) * (1 - x) ^ (((k + 1 : ℝ) / 2) - 1)) =
      ENNReal.ofReal (1 / beta (1 / 2) ((k + 1 : ℝ) / 2)) *
        ∫⁻ x in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (x ^ ((1 / 2 : ℝ) - 1) * (1 - x) ^ (((k + 1 : ℝ) / 2) - 1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr hbeta_pos.le), mul_assoc]
  rw [hpull] at h1
  have hbeta_eq : beta (1 / 2) ((k + 1 : ℝ) / 2) =
      Real.sqrt Real.pi * Real.Gamma ((k + 1 : ℝ) / 2) / Real.Gamma ((k + 2 : ℝ) / 2) := by
    rw [beta, Real.Gamma_one_half_eq]
    congr 2
    ring
  rw [← hbeta_eq]
  have hne0 : ENNReal.ofReal (beta (1 / 2) ((k + 1 : ℝ) / 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hbeta_pos).ne'
  have hneTop : ENNReal.ofReal (beta (1 / 2) ((k + 1 : ℝ) / 2)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul : ENNReal.ofReal (beta (1 / 2) ((k + 1 : ℝ) / 2)) *
      ENNReal.ofReal (1 / beta (1 / 2) ((k + 1 : ℝ) / 2)) = 1 := by
    rw [← ENNReal.ofReal_mul hbeta_pos.le, mul_one_div_cancel hbeta_pos.ne', ENNReal.ofReal_one]
  calc ∫⁻ x in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (x ^ ((1 / 2 : ℝ) - 1) * (1 - x) ^ (((k + 1 : ℝ) / 2) - 1))
      = 1 * ∫⁻ x in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (x ^ ((1 / 2 : ℝ) - 1) * (1 - x) ^ (((k + 1 : ℝ) / 2) - 1)) :=
          (one_mul _).symm
    _ = ENNReal.ofReal (beta (1 / 2) ((k + 1 : ℝ) / 2)) *
          (ENNReal.ofReal (1 / beta (1 / 2) ((k + 1 : ℝ) / 2)) *
            ∫⁻ x in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (x ^ ((1 / 2 : ℝ) - 1) * (1 - x) ^ (((k + 1 : ℝ) / 2) - 1))) := by
          rw [← mul_assoc, hmul]
    _ = ENNReal.ofReal (beta (1 / 2) ((k + 1 : ℝ) / 2)) := by rw [h1, mul_one]

private noncomputable def radialNorm {m : ℕ} (w : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin m, (w j) ^ 2)

private lemma measurable_radialNorm {m : ℕ} : Measurable (radialNorm (m := m)) :=
  (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).pow_const 2).sqrt

private lemma lintegral_radial_dilation (m : ℕ) (t : ℝ) :
    ∫⁻ w : Fin m → ℝ,
      ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ (m + 1) *
        (radialNorm w * Real.exp (-((t ^ 2 + 1) * (radialNorm w) ^ 2 / 2)))) =
    (ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ (m + 1)) *
      ∫⁻ v : Fin m → ℝ, ENNReal.ofReal (radialNorm v * Real.exp (-(radialNorm v) ^ 2 / 2))) *
      ENNReal.ofReal ((t ^ 2 + 1) ^ (-((m + 1 : ℝ) / 2))) := by
  set lam : ℝ := Real.sqrt (t ^ 2 + 1)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  have hlam_sq : lam ^ 2 = t ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hr_smul : ∀ w : Fin m → ℝ, radialNorm (lam • w) = lam * radialNorm w := by
    intro w
    dsimp only [radialNorm]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
      Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam_pos.le]
  have hmap_lam : (volume : Measure (Fin m → ℝ)).map (fun w : Fin m → ℝ ↦ lam • w) =
      ENNReal.ofReal (lam ^ m)⁻¹ • volume := by
    have hfr : Module.finrank ℝ (Fin m → ℝ) = m := by simp
    simpa [hfr, abs_of_pos (pow_pos hlam_pos m)] using
      (Measure.map_addHaar_smul (μ := (volume : Measure (Fin m → ℝ))) hlam_pos.ne')
  have hf_meas : Measurable (fun v : Fin m → ℝ ↦
      ENNReal.ofReal (radialNorm v * Real.exp (-(radialNorm v) ^ 2 / 2))) :=
    (measurable_radialNorm.mul (((measurable_radialNorm.pow_const 2).neg.div_const 2).exp)).ennreal_ofReal
  have hcomp_w := lintegral_map (μ := (volume : Measure (Fin m → ℝ)))
    hf_meas (measurable_const_smul lam)
  rw [hmap_lam, lintegral_smul_measure, smul_eq_mul] at hcomp_w
  have hrw_eq : ∀ w : Fin m → ℝ,
      ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ (m + 1) *
        (radialNorm w * Real.exp (-((t ^ 2 + 1) * (radialNorm w) ^ 2 / 2)))) =
      ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ (m + 1)) *
        (ENNReal.ofReal lam⁻¹ *
          ENNReal.ofReal (radialNorm (lam • w) * Real.exp (-(radialNorm (lam • w)) ^ 2 / 2))) := by
    intro w
    rw [hr_smul w, ← ENNReal.ofReal_mul (inv_nonneg.mpr hlam_pos.le),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow, hlam_sq]
    field_simp [hlam_pos.ne']
  rw [lintegral_congr hrw_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hcomp_w]
  have hpow_eq : ENNReal.ofReal lam⁻¹ * ENNReal.ofReal (lam ^ m)⁻¹ =
      ENNReal.ofReal ((t ^ 2 + 1) ^ (-((m + 1 : ℝ) / 2))) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hlam_pos.le)]
    congr 1
    rw [← mul_inv, ← pow_succ', Real.rpow_neg (by positivity), ← Real.rpow_natCast]
    dsimp only [lam]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 2
    push_cast
    ring
  calc ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ (m + 1)) *
        (ENNReal.ofReal lam⁻¹ * (ENNReal.ofReal (lam ^ m)⁻¹ *
          ∫⁻ v : Fin m → ℝ, ENNReal.ofReal (radialNorm v * Real.exp (-(radialNorm v) ^ 2 / 2))))
      = (ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ (m + 1)) *
          ∫⁻ v : Fin m → ℝ, ENNReal.ofReal (radialNorm v * Real.exp (-(radialNorm v) ^ 2 / 2))) *
        (ENNReal.ofReal lam⁻¹ * ENNReal.ofReal (lam ^ m)⁻¹) := by ring
    _ = _ := by rw [hpow_eq]

private lemma lintegral_phi_cov (k : ℕ) (s : Set ℝ) (hs : MeasurableSet s) :
    ∫⁻ t : ℝ,
      Set.indicator ((fun t : ℝ ↦ Real.sqrt (k + 2 : ℝ) * (t / Real.sqrt (t ^ 2 + 1))) ⁻¹' s)
        (fun t ↦ ENNReal.ofReal ((t ^ 2 + 1) ^ (-(((k + 1 : ℕ) + 1 : ℝ) / 2)))) t =
    ∫⁻ z in s,
      if |z| < Real.sqrt (k + 2 : ℝ) then
        ENNReal.ofReal ((Real.sqrt (k + 2 : ℝ))⁻¹ *
          (1 - z ^ 2 / (k + 2 : ℝ)) ^ (((k + 1 : ℝ) - 2) / 2))
      else 0 := by
  set a : ℝ := Real.sqrt (k + 2 : ℝ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = (k + 2 : ℝ) := Real.sq_sqrt (by positivity)
  let φ : ℝ → ℝ := fun t ↦ a * (t / Real.sqrt (t ^ 2 + 1))
  let g_base : ℝ → ℝ≥0∞ := fun z ↦
    if |z| < a then
      ENNReal.ofReal (a⁻¹ * (1 - z ^ 2 / (k + 2 : ℝ)) ^ (((k + 1 : ℝ) - 2) / 2))
    else 0
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (a * (t ^ 2 + 1) ^ (-(3 / 2 : ℝ))) t := by
    intro t
    have hpos : 0 < t ^ 2 + 1 := by positivity
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const (1 : ℝ)
    have h2 := h1.sqrt hpos.ne'
    have h3 := (hasDerivAt_id t).div h2 (Real.sqrt_ne_zero'.mpr hpos)
    have h4 : HasDerivAt φ
        (a * ((1 * Real.sqrt (t ^ 2 + 1) - t * (2 * t / (2 * Real.sqrt (t ^ 2 + 1)))) /
          Real.sqrt (t ^ 2 + 1) ^ 2)) t := h3.const_mul a
    refine h4.congr_deriv ?_
    have hsq : Real.sqrt (t ^ 2 + 1) ^ 2 = t ^ 2 + 1 := Real.sq_sqrt hpos.le
    have hpow : (t ^ 2 + 1) ^ (-(3 / 2 : ℝ)) =
        ((t ^ 2 + 1) * Real.sqrt (t ^ 2 + 1))⁻¹ := by
      rw [Real.rpow_neg hpos.le, Real.sqrt_eq_rpow,
        show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one]
    rw [hpow, hsq]
    have hsne : Real.sqrt (t ^ 2 + 1) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
    field_simp [hpos.ne', hsne]
    rw [hsq]
    ring
  have hφ_strictMono : StrictMono φ := by
    refine strictMono_of_deriv_pos fun t ↦ ?_
    rw [(hφ_deriv t).deriv]
    positivity
  have hφ_img : φ '' (univ : Set ℝ) = Ioo (-a) a := by
    ext z
    simp only [mem_image, mem_univ, true_and, mem_Ioo]
    constructor
    · rintro ⟨t, rfl⟩
      have hlt : |t| < Real.sqrt (t ^ 2 + 1) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
      have hdiv : |t / Real.sqrt (t ^ 2 + 1)| < 1 := by
        rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
          div_lt_one (Real.sqrt_pos.mpr (by positivity))]
        exact hlt
      have habs : |φ t| < a := by
        dsimp only [φ]
        rw [abs_mul, abs_of_pos ha_pos]
        nlinarith
      exact abs_lt.mp habs
    · intro ⟨hz1, hz2⟩
      have hz_sq : z ^ 2 < k + 2 := by
        rw [← ha_sq]
        nlinarith [abs_lt.mpr ⟨hz1, hz2⟩]
      have hden_pos : 0 < (k + 2 : ℝ) - z ^ 2 := by linarith
      refine ⟨z / Real.sqrt ((k + 2 : ℝ) - z ^ 2), ?_⟩
      dsimp only [φ]
      have h1 : (z / Real.sqrt ((k + 2 : ℝ) - z ^ 2)) ^ 2 + 1 =
          (k + 2 : ℝ) / ((k + 2 : ℝ) - z ^ 2) := by
        rw [div_pow, Real.sq_sqrt hden_pos.le]
        field_simp [hden_pos.ne']
        ring
      rw [h1, Real.sqrt_div (by positivity)]
      have hsne : Real.sqrt ((k + 2 : ℝ) - z ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hden_pos
      dsimp only [a]
      field_simp [hsne, ha_pos.ne']
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun t _ ↦ (hφ_deriv t).hasDerivWithinAt)
    hφ_strictMono.injective.injOn
    (Set.indicator s g_base)
  rw [hφ_img, Measure.restrict_univ] at hcov
  have hrhs_eq : ∫⁻ z in s, g_base z = ∫⁻ z in Ioo (-a) a, Set.indicator s g_base z := by
    rw [← lintegral_indicator hs, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun z ↦ ?_
    by_cases hzs : z ∈ s <;> by_cases hza : |z| < a
    · simp [hzs, abs_lt.mp hza]
    · have hnot : z ∉ Ioo (-a) a := fun h ↦ hza (abs_lt.mpr h)
      simp [hzs, hnot, g_base, hza]
    · simp [hzs, abs_lt.mp hza]
    · have hnot : z ∉ Ioo (-a) a := fun h ↦ hza (abs_lt.mpr h)
      simp [hzs, hnot]
  change ∫⁻ t : ℝ, Set.indicator (φ ⁻¹' s)
      (fun t ↦ ENNReal.ofReal ((t ^ 2 + 1) ^ (-(((k + 1 : ℕ) + 1 : ℝ) / 2)))) t =
    ∫⁻ z in s, g_base z
  rw [hrhs_eq, hcov]
  refine lintegral_congr fun t ↦ ?_
  have ht_mem : |φ t| < a := by
    have : φ t ∈ Ioo (-a) a := hφ_img ▸ ⟨t, mem_univ t, rfl⟩
    exact abs_lt.mpr this
  by_cases hts : φ t ∈ s
  · rw [Set.indicator_of_mem (show t ∈ φ ⁻¹' s from hts), Set.indicator_of_mem hts]
    simp only [g_base, if_pos ht_mem]
    have hpos : 0 < t ^ 2 + 1 := by positivity
    rw [abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1sub : 1 - (φ t) ^ 2 / (k + 2 : ℝ) = (t ^ 2 + 1)⁻¹ := by
      dsimp only [φ]
      rw [mul_pow, ha_sq, div_pow, Real.sq_sqrt hpos.le,
        mul_div_cancel_left₀ _ (by positivity)]
      field_simp [hpos.ne']
      ring
    rw [h1sub, Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]
    symm
    calc a * (t ^ 2 + 1) ^ (-(3 / 2 : ℝ)) *
          (a⁻¹ * (t ^ 2 + 1) ^ (-(((k + 1 : ℝ) - 2) / 2)))
        = (a * a⁻¹) * ((t ^ 2 + 1) ^ (-(3 / 2 : ℝ)) *
            (t ^ 2 + 1) ^ (-(((k + 1 : ℝ) - 2) / 2))) := by ring
      _ = (t ^ 2 + 1) ^ (-(3 / 2 : ℝ) + -(((k + 1 : ℝ) - 2) / 2)) := by
          rw [mul_inv_cancel₀ ha_pos.ne', one_mul, ← Real.rpow_add hpos]
      _ = (t ^ 2 + 1) ^ (-(((k + 1 : ℕ) + 1 : ℝ) / 2)) := by
          congr 1; push_cast; ring
  · rw [Set.indicator_of_notMem (show t ∉ φ ⁻¹' s from hts), Set.indicator_of_notMem hts,
      mul_zero]

private lemma law_N_ge_three (k : ℕ) :
    ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin (k + 1) ↦ gaussianReal 0 1)).map
      (fun p : ℝ × (Fin (k + 1) → ℝ) ↦
        Real.sqrt (k + 2 : ℝ) * p.1 /
          Real.sqrt (p.1 ^ 2 + ∑ j : Fin (k + 1), (p.2 j) ^ 2)) =
    empiricalStdLaw (k + 3) := by
  let m : ℕ := k + 1
  let F : ℝ × (Fin m → ℝ) → ℝ := fun p ↦
    Real.sqrt (k + 2 : ℝ) * p.1 / Real.sqrt (p.1 ^ 2 + ∑ j : Fin m, (p.2 j) ^ 2)
  have hF_meas : Measurable F := by
    have hsum : Measurable (fun p : ℝ × (Fin m → ℝ) ↦ ∑ j : Fin m, (p.2 j) ^ 2) :=
      Finset.measurable_sum _ fun j _ ↦ ((measurable_pi_apply j).comp measurable_snd).pow_const 2
    exact (measurable_const.mul measurable_fst).div ((measurable_fst.pow_const 2).add hsum).sqrt
  let μ : Measure (ℝ × (Fin m → ℝ)) :=
    (gaussianReal 0 1).prod (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
  have : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure _ _
  let φ : ℝ → ℝ := fun t ↦ Real.sqrt (k + 2 : ℝ) * (t / Real.sqrt (t ^ 2 + 1))
  let C : ℝ≥0∞ :=
    ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ (m + 1)) *
      ∫⁻ v : Fin m → ℝ, ENNReal.ofReal (radialNorm v * Real.exp (-(radialNorm v) ^ 2 / 2))
  let g_base : ℝ → ℝ≥0∞ := fun z ↦
    if |z| < Real.sqrt (k + 2 : ℝ) then
      ENNReal.ofReal ((Real.sqrt (k + 2 : ℝ))⁻¹ *
        (1 - z ^ 2 / (k + 2 : ℝ)) ^ (((k + 1 : ℝ) - 2) / 2))
    else 0
  -- Key proportionality lemma: for every measurable set s, μ (F ⁻¹' s) = C * ∫⁻ z in s, g_base z
  have hprop : ∀ s : Set ℝ, MeasurableSet s →
      μ (F ⁻¹' s) = C * ∫⁻ z in s, g_base z := by
    intro s hs
    have hμ_dens : μ = ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))).withDensity
        (fun p ↦ gaussianPDF 0 1 p.1 * ∏ j : Fin m, gaussianPDF 0 1 (p.2 j)) := by
      dsimp only [μ]
      rw [pi_gaussianReal_eq_withDensity m, gaussianReal_of_var_ne_zero 0 one_ne_zero]
      exact prod_withDensity (measurable_gaussianPDF 0 1)
        (Finset.measurable_prod _ fun j _ ↦ (measurable_gaussianPDF 0 1).comp (measurable_pi_apply j))
    have hdens_val : ∀ p : ℝ × (Fin m → ℝ),
        gaussianPDF 0 1 p.1 * ∏ j : Fin m, gaussianPDF 0 1 (p.2 j) =
          ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ (m + 1) *
            Real.exp (-((p.1 ^ 2 + (radialNorm p.2) ^ 2) / 2))) := by
      intro p
      have h1 : gaussianPDF 0 1 p.1 =
          ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(p.1 ^ 2) / 2)) := by
        simp [gaussianPDF, gaussianPDFReal, sub_zero, mul_one, neg_div]
      have h2 : ∏ j : Fin m, gaussianPDF 0 1 (p.2 j) =
          ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ m *
            Real.exp (-(∑ j : Fin m, (p.2 j) ^ 2) / 2)) := by
        have hfac : ∀ j : Fin m, gaussianPDF 0 1 (p.2 j) =
            ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((p.2 j) ^ 2) / 2)) := by
          intro j
          simp [gaussianPDF, gaussianPDFReal, sub_zero, mul_one, neg_div]
        simp_rw [hfac]
        rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by positivity)]
        congr 1
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum]
        congr 2
        rw [← Finset.sum_div, Finset.sum_neg_distrib]
      rw [h1, h2, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [radialNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hexp : Real.exp (-(p.1 ^ 2) / 2) * Real.exp (-(∑ j : Fin m, (p.2 j) ^ 2) / 2) =
          Real.exp (-((p.1 ^ 2 + ∑ j : Fin m, (p.2 j) ^ 2) / 2)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(p.1 ^ 2) / 2) *
            ((Real.sqrt (2 * Real.pi))⁻¹ ^ m * Real.exp (-(∑ j : Fin m, (p.2 j) ^ 2) / 2))
          = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ ^ m) *
            (Real.exp (-(p.1 ^ 2) / 2) * Real.exp (-(∑ j : Fin m, (p.2 j) ^ 2) / 2)) := by ring
        _ = (Real.sqrt (2 * Real.pi))⁻¹ ^ (m + 1) *
            Real.exp (-((p.1 ^ 2 + ∑ j : Fin m, (p.2 j) ^ 2) / 2)) := by
            rw [hexp]; dsimp only [m]; ring
    rw [hμ_dens, withDensity_apply _ (hF_meas hs), ← lintegral_indicator (hF_meas hs)]
    simp_rw [hdens_val]
    have hmeas_ind : Measurable (Set.indicator (F ⁻¹' s) fun p : ℝ × (Fin m → ℝ) ↦
        ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ (m + 1) *
          Real.exp (-((p.1 ^ 2 + (radialNorm p.2) ^ 2) / 2)))) := by
      refine Measurable.indicator ?_ (hF_meas hs)
      have hr2 : Measurable (fun p : ℝ × (Fin m → ℝ) ↦ radialNorm p.2) :=
        measurable_radialNorm.comp measurable_snd
      exact (measurable_const.mul ((((measurable_fst.pow_const 2).add (hr2.pow_const 2)).div_const 2).neg.exp)).ennreal_ofReal
    rw [lintegral_prod_symm _ hmeas_ind.aemeasurable]
    have hzero_null : (volume : Measure (Fin m → ℝ)) {0} = 0 := by
      have : Nonempty (Fin m) := ⟨⟨0, Nat.succ_pos k⟩⟩
      exact measure_singleton 0
    have hae_ne : ∀ᵐ w : Fin m → ℝ ∂volume, w ≠ 0 := by
      rw [ae_iff]
      simp [hzero_null]
    have hinner : ∀ᵐ w : Fin m → ℝ ∂volume,
        (∫⁻ w1 : ℝ, Set.indicator (F ⁻¹' s) (fun p : ℝ × (Fin m → ℝ) ↦
          ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ (m + 1) *
            Real.exp (-((p.1 ^ 2 + (radialNorm p.2) ^ 2) / 2)))) (w1, w)) =
        ∫⁻ t : ℝ, Set.indicator (φ ⁻¹' s) (fun t ↦
          ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ (m + 1) *
            (radialNorm w * Real.exp (-((t ^ 2 + 1) * (radialNorm w) ^ 2 / 2))))) t := by
      filter_upwards [hae_ne] with w hw
      have hr_pos : 0 < radialNorm w := by
        apply Real.sqrt_pos.mpr
        obtain ⟨j, hj⟩ : ∃ j : Fin m, w j ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hw (funext hall)
        exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (w i)) ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
      have hmap_r : (volume : Measure ℝ).map (fun t : ℝ ↦ radialNorm w * t) =
          ENNReal.ofReal (radialNorm w)⁻¹ • volume := by
        simpa [smul_eq_mul, abs_of_pos hr_pos] using
          (Measure.map_addHaar_smul (μ := (volume : Measure ℝ)) hr_pos.ne')
      have hcomp := lintegral_map (μ := (volume : Measure ℝ))
        (f := fun w1 ↦ Set.indicator (F ⁻¹' s) (fun p : ℝ × (Fin m → ℝ) ↦
          ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ (m + 1) *
            Real.exp (-((p.1 ^ 2 + (radialNorm p.2) ^ 2) / 2)))) (w1, w))
        (g := fun t : ℝ ↦ radialNorm w * t)
        (hmeas_ind.comp (measurable_id.prodMk measurable_const))
        (measurable_const.mul measurable_id)
      rw [hmap_r, lintegral_smul_measure, smul_eq_mul] at hcomp
      have hmul_inv : ENNReal.ofReal (radialNorm w) * ENNReal.ofReal (radialNorm w)⁻¹ = 1 := by
        rw [← ENNReal.ofReal_mul hr_pos.le, mul_inv_cancel₀ hr_pos.ne', ENNReal.ofReal_one]
      have hscale : (∫⁻ w1 : ℝ, Set.indicator (F ⁻¹' s) (fun p : ℝ × (Fin m → ℝ) ↦
          ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ (m + 1) *
            Real.exp (-((p.1 ^ 2 + (radialNorm p.2) ^ 2) / 2)))) (w1, w)) =
          ENNReal.ofReal (radialNorm w) * ∫⁻ t : ℝ, Set.indicator (F ⁻¹' s) (fun p : ℝ × (Fin m → ℝ) ↦
            ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ (m + 1) *
              Real.exp (-((p.1 ^ 2 + (radialNorm p.2) ^ 2) / 2)))) (radialNorm w * t, w) := by
        calc _ = 1 * _ := (one_mul _).symm
          _ = ENNReal.ofReal (radialNorm w) * (ENNReal.ofReal (radialNorm w)⁻¹ * _) := by
                rw [← mul_assoc, hmul_inv]
          _ = _ := by rw [hcomp]
      rw [hscale, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun t ↦ ?_
      have hF_eq : F (radialNorm w * t, w) = φ t := by
        dsimp only [F, φ]
        have hr_sq : ∑ j : Fin m, (w j) ^ 2 = (radialNorm w) ^ 2 :=
          (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
        rw [hr_sq, mul_pow,
          show (radialNorm w) ^ 2 * t ^ 2 + (radialNorm w) ^ 2 = (radialNorm w) ^ 2 * (t ^ 2 + 1) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr_pos.le]
        field_simp [hr_pos.ne']
      by_cases ht : φ t ∈ s
      · have hFt : (radialNorm w * t, w) ∈ F ⁻¹' s := by simpa [hF_eq] using ht
        rw [Set.indicator_of_mem hFt, Set.indicator_of_mem (show t ∈ φ ⁻¹' s from ht),
          ← ENNReal.ofReal_mul hr_pos.le]
        congr 1
        ring_nf
      · have hFt : (radialNorm w * t, w) ∉ F ⁻¹' s := by simpa [hF_eq] using ht
        rw [Set.indicator_of_notMem hFt, Set.indicator_of_notMem (show t ∉ φ ⁻¹' s from ht),
          mul_zero]
    rw [lintegral_congr_ae hinner]
    have hφ_meas : Measurable φ := by
      dsimp only [φ]; fun_prop
    have hjoint_meas : Measurable (fun p : (Fin m → ℝ) × ℝ ↦
        Set.indicator (φ ⁻¹' s) (fun t ↦
          ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ (m + 1) *
            (radialNorm p.1 * Real.exp (-((t ^ 2 + 1) * (radialNorm p.1) ^ 2 / 2))))) p.2) := by
      have hset : MeasurableSet {p : (Fin m → ℝ) × ℝ | p.2 ∈ φ ⁻¹' s} :=
        measurable_snd (hφ_meas hs)
      have hr1 : Measurable (fun p : (Fin m → ℝ) × ℝ ↦ radialNorm p.1) :=
        measurable_radialNorm.comp measurable_fst
      have hfn : Measurable (fun p : (Fin m → ℝ) × ℝ ↦
          ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ (m + 1) *
            (radialNorm p.1 * Real.exp (-((p.2 ^ 2 + 1) * (radialNorm p.1) ^ 2 / 2))))) :=
        (measurable_const.mul (hr1.mul
          (((((measurable_snd.pow_const 2).add measurable_const).mul
            (hr1.pow_const 2)).div_const 2).neg.exp))).ennreal_ofReal
      have heq : (fun p : (Fin m → ℝ) × ℝ ↦
          Set.indicator (φ ⁻¹' s) (fun t ↦
            ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ (m + 1) *
              (radialNorm p.1 * Real.exp (-((t ^ 2 + 1) * (radialNorm p.1) ^ 2 / 2))))) p.2) =
          Set.indicator {p : (Fin m → ℝ) × ℝ | p.2 ∈ φ ⁻¹' s}
            (fun p ↦ ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ (m + 1) *
              (radialNorm p.1 * Real.exp (-((p.2 ^ 2 + 1) * (radialNorm p.1) ^ 2 / 2))))) := by
        ext ⟨w, t⟩
        by_cases ht : t ∈ φ ⁻¹' s
        · rw [Set.indicator_of_mem ht,
            Set.indicator_of_mem (show (w, t) ∈ {p : (Fin m → ℝ) × ℝ | p.2 ∈ φ ⁻¹' s} from ht)]
        · rw [Set.indicator_of_notMem ht,
            Set.indicator_of_notMem (show (w, t) ∉ {p : (Fin m → ℝ) × ℝ | p.2 ∈ φ ⁻¹' s} from ht)]
      rw [heq]
      exact hfn.indicator hset
    rw [lintegral_lintegral_swap hjoint_meas.aemeasurable]
    have hinner_w : ∀ t : ℝ,
        (∫⁻ w : Fin m → ℝ, Set.indicator (φ ⁻¹' s) (fun t ↦
          ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ (m + 1) *
            (radialNorm w * Real.exp (-((t ^ 2 + 1) * (radialNorm w) ^ 2 / 2))))) t) =
        C * Set.indicator (φ ⁻¹' s) (fun t ↦ ENNReal.ofReal ((t ^ 2 + 1) ^ (-((m + 1 : ℝ) / 2)))) t := by
      intro t
      by_cases ht : t ∈ φ ⁻¹' s
      · simp only [ht, Set.indicator_of_mem]
        exact lintegral_radial_dilation m t
      · simp [ht]
    rw [lintegral_congr hinner_w]
    have hf_meas : Measurable (Set.indicator (φ ⁻¹' s)
        (fun t : ℝ ↦ ENNReal.ofReal ((t ^ 2 + 1) ^ (-((m + 1 : ℝ) / 2))))) :=
      ((((measurable_id.pow_const 2).add measurable_const).pow_const _).ennreal_ofReal).indicator
        (hφ_meas hs)
    rw [lintegral_const_mul C hf_meas]
    congr 1
    exact lintegral_phi_cov k s hs
  -- Evaluate C by plugging s = univ into hprop!
  have hI : ∫⁻ z in (univ : Set ℝ), g_base z =
      ENNReal.ofReal (Real.sqrt Real.pi * Real.Gamma ((k + 1 : ℝ) / 2) /
        Real.Gamma ((k + 2 : ℝ) / 2)) := by
    rw [Measure.restrict_univ, ← beta_half_integral k, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun z ↦ ?_
    by_cases hza : |z| < Real.sqrt (k + 2 : ℝ)
    · simp [g_base, hza, abs_lt.mp hza]
    · have hnot : z ∉ Ioo (-Real.sqrt (k + 2 : ℝ)) (Real.sqrt (k + 2 : ℝ)) :=
        fun h ↦ hza (abs_lt.mpr h)
      simp [g_base, hza, hnot]
  have h1 := hprop univ MeasurableSet.univ
  simp only [preimage_univ, measure_univ, hI] at h1
  set B : ℝ := Real.sqrt Real.pi * Real.Gamma ((k + 1 : ℝ) / 2) / Real.Gamma ((k + 2 : ℝ) / 2)
  have hB_pos : 0 < B :=
    div_pos (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos (by positivity)))
      (Real.Gamma_pos_of_pos (by positivity))
  have hC_eq : C = ENNReal.ofReal B⁻¹ := by
    have hmul : ENNReal.ofReal B * ENNReal.ofReal B⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul hB_pos.le, mul_inv_cancel₀ hB_pos.ne', ENNReal.ofReal_one]
    calc C = C * 1 := (mul_one C).symm
      _ = C * (ENNReal.ofReal B * ENNReal.ofReal B⁻¹) := by rw [hmul]
      _ = (C * ENNReal.ofReal B) * ENNReal.ofReal B⁻¹ := by ring
      _ = 1 * ENNReal.ofReal B⁻¹ := by rw [← h1]
      _ = ENNReal.ofReal B⁻¹ := one_mul _
  -- Conclude equality of measures
  rw [empiricalStdLaw, if_neg (by omega)]
  ext s hs
  rw [Measure.map_apply hF_meas hs, withDensity_apply _ hs, hprop s hs, hC_eq,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hs fun z _ ↦ ?_
  have hcast1 : ((k + 3 : ℕ) : ℝ) - 1 = (k + 2 : ℝ) := by push_cast; ring
  have hcast2 : ((k + 3 : ℕ) : ℝ) - 2 = (k + 1 : ℝ) := by push_cast; ring
  have hcast4 : ((k + 3 : ℕ) : ℝ) - 4 = (k + 1 : ℝ) - 2 := by push_cast; ring
  dsimp only [g_base, empiricalStdPDF]
  rw [hcast1, hcast2, hcast4]
  by_cases hza : |z| < Real.sqrt (k + 2 : ℝ)
  · simp only [if_pos hza]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hB_pos.le)]
    congr 1
    dsimp only [B]
    rw [Real.sqrt_mul Real.pi_pos.le]
    have hG1 : Real.Gamma ((k + 1 : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hG2 : Real.Gamma ((k + 2 : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have ha : Real.sqrt (k + 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hG1, hG2, hpi, ha]
  · simp [hza]

end OMA.S_mo_464305

theorem OMA.solution : type_of% @OMA.S_mo_464305.main := by
  intro Ω _ P _ N hN μ σ hσ X hX_indep hX_law
  open OMA.S_mo_464305 in
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have hN_pos : 0 < m + 2 := Nat.succ_pos _
  let Y : Ω → EuclideanSpace ℝ (Fin (m + 2)) :=
    fun ω ↦ WithLp.toLp 2 (fun j ↦ (X j ω - μ) / σ)
  have hY_law : HasLaw Y (stdGaussian (EuclideanSpace ℝ (Fin (m + 2)))) P :=
    hasLaw_stdGaussian_of_iid hσ hX_indep hX_law
  have hZ_eq : (fun ω i ↦ empiricalStandardize (fun j ↦ X j ω) i) =
      fun ω i ↦ empiricalStandardize (Y ω).ofLp i := by
    ext ω i
    exact (empiricalStandardize_affine hN_pos μ hσ (fun j ↦ X j ω) i).symm
  have hZ_vec : (fun ω ↦ WithLp.toLp 2 (fun i ↦ empiricalStandardize (fun j ↦ X j ω) i)) =
      fun ω ↦ stdVec (Y ω) := by
    ext ω i
    exact (empiricalStandardize_affine hN_pos μ hσ (fun j ↦ X j ω) i).symm
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: almost surely ∑ Z_j = 0 and ∑ Z_j² = N
    obtain ⟨b, hb0, hb1⟩ := exists_aligned_orthonormalBasis (m := m) 0
    have hmeas_ne : MeasurableSet {y : EuclideanSpace ℝ (Fin (m + 2)) | empiricalStd y.ofLp ≠ 0} :=
      (measurableSet_eq_fun (measurable_empiricalStd.comp (WithLp.measurable_ofLp 2 _))
        measurable_const).compl
    have hstd_ne : ∀ᵐ y ∂(stdGaussian (EuclideanSpace ℝ (Fin (m + 2)))),
        empiricalStd y.ofLp ≠ 0 := by
      rw [stdGaussian_eq_map_pi_orthonormalBasis b]
      have hlin_meas : Measurable (fun w : Fin (m + 2) → ℝ ↦ ∑ k, w k • b k) :=
        Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).smul_const (b k)
      rw [ae_map_iff hlin_meas.aemeasurable hmeas_ne]
      have h1_ne : ∀ᵐ w : Fin (m + 2) → ℝ ∂(Measure.pi fun _ : Fin (m + 2) ↦ gaussianReal 0 1),
          w 1 ≠ 0 := by
        have hproj : (Measure.pi fun _ : Fin (m + 2) ↦ gaussianReal 0 1).map
            (fun w : Fin (m + 2) → ℝ ↦ w 1) = gaussianReal 0 1 := by
          exact (measurePreserving_eval (fun _ : Fin (m + 2) ↦ gaussianReal 0 1) 1).map_eq
        have hnull : (Measure.pi fun _ : Fin (m + 2) ↦ gaussianReal 0 1) {w | w 1 = 0} = 0 := by
          have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
          have hset : {w : Fin (m + 2) → ℝ | w 1 = 0} = (fun w ↦ w 1) ⁻¹' {0} := rfl
          rw [hset, ← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton 0),
            hproj]
          simp
        rw [ae_iff]
        simpa using hnull
      filter_upwards [h1_ne] with w hw1
      rw [(empiricalStandardize_basis_expand 0 b hb0 hb1 w).1]
      apply Real.sqrt_ne_zero'.mpr
      apply div_pos _ (by positivity)
      exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
        ⟨0, Finset.mem_univ 0, sq_pos_of_ne_zero hw1⟩
    have hstd_ae : ∀ᵐ ω ∂P, empiricalStd (Y ω).ofLp ≠ 0 := by
      rw [← hY_law.map_eq, ae_map_iff hY_law.aemeasurable hmeas_ne] at hstd_ne
      exact hstd_ne
    filter_upwards [hstd_ae] with ω hω
    have hpt : ∀ j, empiricalStandardize (fun k ↦ X k ω) j = empiricalStandardize (Y ω).ofLp j :=
      fun j ↦ (empiricalStandardize_affine hN_pos μ hσ _ j).symm
    change (∑ j : Fin (m + 2), empiricalStandardize (fun k ↦ X k ω) j) = 0 ∧
      (∑ j : Fin (m + 2), (empiricalStandardize (fun k ↦ X k ω) j) ^ 2) = ((m + 2 : ℕ) : ℝ)
    simp_rw [hpt]
    exact ⟨sum_empiricalStandardize hN_pos _, sum_sq_empiricalStandardize hN_pos hω⟩
  · -- Part 2: orthogonal invariance under R fixing onesVec
    intro R hR
    have hZ_vec_pt : ∀ ω, WithLp.toLp 2 (fun i ↦ empiricalStandardize (fun j ↦ X j ω) i) =
        stdVec (Y ω) := fun ω ↦ congrFun hZ_vec ω
    change P.map (fun ω ↦ R (WithLp.toLp 2 (fun i ↦ empiricalStandardize (fun j ↦ X j ω) i))) =
      P.map (fun ω ↦ WithLp.toLp 2 (fun i ↦ empiricalStandardize (fun j ↦ X j ω) i))
    simp_rw [hZ_vec_pt]
    have hR_meas : Measurable (R : EuclideanSpace ℝ (Fin (m + 2)) → _) := R.continuous.measurable
    calc P.map (fun ω ↦ R (stdVec (Y ω)))
        = (P.map Y).map (fun y ↦ R (stdVec y)) :=
            (AEMeasurable.map_map_of_aemeasurable (hR_meas.comp measurable_stdVec).aemeasurable
              hY_law.aemeasurable).symm
      _ = (stdGaussian (EuclideanSpace ℝ (Fin (m + 2)))).map (fun y ↦ R (stdVec y)) := by
            rw [hY_law.map_eq]
      _ = (stdGaussian (EuclideanSpace ℝ (Fin (m + 2)))).map (fun y ↦ stdVec (R y)) := by
            congr 1; funext y; exact (stdVec_comm_isometry R hR y).symm
      _ = ((stdGaussian (EuclideanSpace ℝ (Fin (m + 2)))).map R).map stdVec := by
            rw [Measure.map_map measurable_stdVec hR_meas]
            rfl
      _ = (stdGaussian (EuclideanSpace ℝ (Fin (m + 2)))).map stdVec := by
            rw [stdGaussian_map R]
      _ = (P.map Y).map stdVec := by rw [hY_law.map_eq]
      _ = P.map (fun ω ↦ stdVec (Y ω)) := by
            rw [AEMeasurable.map_map_of_aemeasurable measurable_stdVec.aemeasurable hY_law.aemeasurable]
            rfl
  · -- Part 3: exact marginal distribution of Z_i
    intro i
    have hcoord_meas : Measurable (fun y : EuclideanSpace ℝ (Fin (m + 2)) ↦
        empiricalStandardize y.ofLp i) :=
      (measurable_empiricalStandardize_coord i).comp (WithLp.measurable_ofLp 2 _)
    refine ⟨?_, ?_⟩
    · rw [show (fun ω ↦ empiricalStandardize (fun j ↦ X j ω) i) =
          (fun y : EuclideanSpace ℝ (Fin (m + 2)) ↦ empiricalStandardize y.ofLp i) ∘ Y by
        ext ω; exact (empiricalStandardize_affine hN_pos μ hσ _ i).symm]
      exact hcoord_meas.comp_aemeasurable hY_law.aemeasurable
    · obtain ⟨b, hb0, hb1⟩ := exists_aligned_orthonormalBasis i
      have hlin_meas : Measurable (fun w : Fin (m + 2) → ℝ ↦ ∑ k, w k • b k) :=
        Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).smul_const (b k)
      have hmap1 : P.map (fun ω ↦ empiricalStandardize (fun j ↦ X j ω) i) =
          (Measure.pi fun _ : Fin (m + 2) ↦ gaussianReal 0 1).map
            (fun w ↦ Real.sqrt (m + 1 : ℝ) * w 1 /
              Real.sqrt ((w 1) ^ 2 + ∑ k : Fin m, (w k.succ.succ) ^ 2)) := by
        have hcomp_eq : (fun ω ↦ empiricalStandardize (fun j ↦ X j ω) i) =
            (fun y : EuclideanSpace ℝ (Fin (m + 2)) ↦ empiricalStandardize y.ofLp i) ∘ Y := by
          ext ω; exact (empiricalStandardize_affine hN_pos μ hσ _ i).symm
        rw [hcomp_eq, ← AEMeasurable.map_map_of_aemeasurable hcoord_meas.aemeasurable
            hY_law.aemeasurable, hY_law.map_eq,
          stdGaussian_eq_map_pi_orthonormalBasis b,
          Measure.map_map hcoord_meas hlin_meas]
        congr 1
        ext w
        exact (empiricalStandardize_basis_expand i b hb0 hb1 w).2
      rw [hmap1]
      -- Drop w 0 via piFinSuccAbove 0
      let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) 0
      have hmp0 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ gaussianReal 0 1) 0
      have hdrop0 : (Measure.pi fun _ : Fin (m + 2) ↦ gaussianReal 0 1).map
          (fun w ↦ Real.sqrt (m + 1 : ℝ) * w 1 /
            Real.sqrt ((w 1) ^ 2 + ∑ k : Fin m, (w k.succ.succ) ^ 2)) =
          (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1).map
            (fun u ↦ Real.sqrt (m + 1 : ℝ) * u 0 /
              Real.sqrt ((u 0) ^ 2 + ∑ k : Fin m, (u k.succ) ^ 2)) := by
        have hfac : (fun w : Fin (m + 2) → ℝ ↦ Real.sqrt (m + 1 : ℝ) * w 1 /
            Real.sqrt ((w 1) ^ 2 + ∑ k : Fin m, (w k.succ.succ) ^ 2)) =
            (fun u : Fin (m + 1) → ℝ ↦ Real.sqrt (m + 1 : ℝ) * u 0 /
              Real.sqrt ((u 0) ^ 2 + ∑ k : Fin m, (u k.succ) ^ 2)) ∘ Prod.snd ∘ e0 := by
          ext w; rfl
        have hmeas_u : Measurable (fun u : Fin (m + 1) → ℝ ↦ Real.sqrt (m + 1 : ℝ) * u 0 /
            Real.sqrt ((u 0) ^ 2 + ∑ k : Fin m, (u k.succ) ^ 2)) := by
          have hsum : Measurable (fun u : Fin (m + 1) → ℝ ↦ ∑ k : Fin m, (u k.succ) ^ 2) :=
            Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k.succ).pow_const 2
          exact (measurable_const.mul (measurable_pi_apply 0)).div
            (((measurable_pi_apply 0).pow_const 2).add hsum).sqrt
        rw [hfac, ← Measure.map_map hmeas_u (measurable_snd.comp e0.measurable),
          ← Measure.map_map measurable_snd e0.measurable, hmp0.map_eq,
          Measure.map_snd_prod, measure_univ, one_smul]
      rw [hdrop0]
      -- Split u 0 and u ∘ Fin.succ via piFinSuccAbove 0
      let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
      have hmp1 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) 0
      have hsplit : (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1).map
          (fun u ↦ Real.sqrt (m + 1 : ℝ) * u 0 /
            Real.sqrt ((u 0) ^ 2 + ∑ k : Fin m, (u k.succ) ^ 2)) =
          ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)).map
            (fun p : ℝ × (Fin m → ℝ) ↦ Real.sqrt (m + 1 : ℝ) * p.1 /
              Real.sqrt (p.1 ^ 2 + ∑ k : Fin m, (p.2 k) ^ 2)) := by
        have hfac : (fun u : Fin (m + 1) → ℝ ↦ Real.sqrt (m + 1 : ℝ) * u 0 /
            Real.sqrt ((u 0) ^ 2 + ∑ k : Fin m, (u k.succ) ^ 2)) =
            (fun p : ℝ × (Fin m → ℝ) ↦ Real.sqrt (m + 1 : ℝ) * p.1 /
              Real.sqrt (p.1 ^ 2 + ∑ k : Fin m, (p.2 k) ^ 2)) ∘ e1 := by
          ext u; rfl
        have hmeas_p : Measurable (fun p : ℝ × (Fin m → ℝ) ↦ Real.sqrt (m + 1 : ℝ) * p.1 /
            Real.sqrt (p.1 ^ 2 + ∑ k : Fin m, (p.2 k) ^ 2)) := by
          have hsum : Measurable (fun p : ℝ × (Fin m → ℝ) ↦ ∑ k : Fin m, (p.2 k) ^ 2) :=
            Finset.measurable_sum _ fun k _ ↦
              ((measurable_pi_apply k).comp measurable_snd).pow_const 2
          exact (measurable_const.mul measurable_fst).div
            ((measurable_fst.pow_const 2).add hsum).sqrt
        rw [hfac, ← Measure.map_map hmeas_p e1.measurable, hmp1.map_eq]
      rw [hsplit]
      cases m with
      | zero =>
        simp only [Nat.cast_zero, zero_add, Finset.univ_eq_empty, Finset.sum_empty]
        have hfac : (fun p : ℝ × (Fin 0 → ℝ) ↦ Real.sqrt (1 : ℝ) * p.1 / Real.sqrt (p.1 ^ 2 + 0)) =
            (fun w : ℝ ↦ Real.sqrt (1 : ℝ) * w / Real.sqrt (w ^ 2 + 0)) ∘ Prod.fst := rfl
        have hmeas_w : Measurable (fun w : ℝ ↦ Real.sqrt (1 : ℝ) * w / Real.sqrt (w ^ 2 + 0)) := by
          fun_prop
        rw [hfac, ← Measure.map_map hmeas_w measurable_fst, Measure.map_fst_prod,
          measure_univ, one_smul]
        exact law_N_eq_two
      | succ k =>
        simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using law_N_ge_three k
