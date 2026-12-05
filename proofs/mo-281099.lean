import OMAStatements.S_mo_281099

namespace OMA.P_mo_281099

open OMA.S_mo_281099 MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder

private noncomputable def quadForm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => inner ℝ v (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M v)
      map_add' := fun M N => by simp [inner_add_right]
      map_smul' := fun r M => by simp [real_inner_smul_right] }

private lemma quadForm_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) :
    quadForm v M = inner ℝ v (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M v) :=
  rfl

private lemma quadForm_nonneg_of_posSemidef {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) :
    0 ≤ quadForm v M := by
  rw [quadForm_apply, Matrix.inner_toEuclideanCLM]
  simpa using hM.dotProduct_mulVec_nonneg v.ofLp

private lemma abs_quadForm_le_norm {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    |quadForm v M| ≤ ‖M‖ := by
  rw [quadForm_apply]
  calc |inner ℝ v (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M v)|
      ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M‖ * ‖v‖) := by
        gcongr
        exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M).le_opNorm v
    _ = ‖M‖ := by rw [hv, Matrix.l2_opNorm_toEuclideanCLM]; ring

private lemma toEuclideanCLM_inner_symm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H y) =
      inner ℝ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H x) y := by
  rw [Matrix.inner_toEuclideanCLM, real_inner_comm, Matrix.inner_toEuclideanCLM]
  have hT : Hᵀ = H := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]

private lemma toEuclideanCLM_eigenvectorBasis {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (i : Fin n) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H (hH.eigenvectorBasis i) =
      hH.eigenvalues i • hH.eigenvectorBasis i := by
  apply WithLp.ofLp_injective
  simpa using hH.mulVec_eigenvectorBasis i

private lemma norm_isHermitian_eq_eigenvalues {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) :
    ‖H‖ = ‖hH.eigenvalues‖ := by
  conv_lhs => rw [hH.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  rfl

private lemma norm_isHermitian_le_of_quadForm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → |quadForm v H| ≤ K) :
    ‖H‖ ≤ K := by
  rw [norm_isHermitian_eq_eigenvalues hH, pi_norm_le_iff_of_nonneg hK]
  intro i
  set v := hH.eigenvectorBasis i
  have hv : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have hqv : quadForm v H = hH.eigenvalues i := by
    rw [quadForm_apply, toEuclideanCLM_eigenvectorBasis, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
  simpa [Real.norm_eq_abs, hqv] using hbound v hv

private lemma norm_sqrt_sub_sqrt_le {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    ‖CFC.sqrt X - CFC.sqrt Y‖ ≤ Real.sqrt ‖X - Y‖ := by
  set P := CFC.sqrt X
  set Q := CFC.sqrt Y
  have hP : P.PosSemidef := (CFC.sqrt_nonneg X).posSemidef
  have hQ : Q.PosSemidef := (CFC.sqrt_nonneg Y).posSemidef
  have hH : (P - Q).IsHermitian := hP.isHermitian.sub hQ.isHermitian
  have h_id : (2 : ℝ) • (X - Y) = (P - Q) * (P + Q) + (P + Q) * (P - Q) := by
    have hPP : P * P = X := CFC.sqrt_mul_sqrt_self X hX.nonneg
    have hQQ : Q * Q = Y := CFC.sqrt_mul_sqrt_self Y hY.nonneg
    rw [← hPP, ← hQQ, two_smul]
    simp only [sub_mul, mul_add, add_mul, mul_sub]
    abel
  rw [norm_isHermitian_eq_eigenvalues hH, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  set v := hH.eigenvectorBasis i
  set t := hH.eigenvalues i
  have hv : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have htv : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (P - Q) v = t • v :=
    toEuclideanCLM_eigenvectorBasis hH i
  set p := quadForm v P
  set q := quadForm v Q
  have hp : 0 ≤ p := quadForm_nonneg_of_posSemidef v hP
  have hq : 0 ≤ q := quadForm_nonneg_of_posSemidef v hQ
  have hpq : p - q = t := by
    calc p - q = quadForm v (P - Q) := (map_sub (quadForm v) P Q).symm
      _ = inner ℝ v (t • v) := by rw [quadForm_apply, htv]
      _ = t := by rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
  have hquad_eq : quadForm v (X - Y) = t * (p + q) := by
    have h1 : quadForm v ((2 : ℝ) • (X - Y)) =
        quadForm v ((P - Q) * (P + Q) + (P + Q) * (P - Q)) := congrArg (quadForm v) h_id
    rw [map_smul, smul_eq_mul, map_add] at h1
    have hterm1 : quadForm v ((P - Q) * (P + Q)) = t * (p + q) := by
      rw [quadForm_apply, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        toEuclideanCLM_inner_symm hH, htv, real_inner_smul_left, ← quadForm_apply, map_add]
    have hterm2 : quadForm v ((P + Q) * (P - Q)) = t * (p + q) := by
      rw [quadForm_apply, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        htv, map_smul, real_inner_smul_right, ← quadForm_apply, map_add]
    linarith
  have ht_sq : t ^ 2 ≤ ‖X - Y‖ := by
    have htabs : |t| ≤ p + q := by
      rw [← hpq]
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    calc t ^ 2 = |t| * |t| := by rw [← sq, sq_abs]
      _ ≤ |t| * (p + q) := by gcongr
      _ = |t * (p + q)| := by rw [abs_mul, abs_of_nonneg (add_nonneg hp hq)]
      _ = |quadForm v (X - Y)| := by rw [hquad_eq]
      _ ≤ ‖X - Y‖ := abs_quadForm_le_norm hv (X - Y)
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ht_sq

private lemma quadForm_sqrt_le_sqrt_quadForm {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    quadForm v (CFC.sqrt X) ≤ Real.sqrt (quadForm v X) := by
  set P := CFC.sqrt X
  have hP : P.PosSemidef := (CFC.sqrt_nonneg X).posSemidef
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) P v‖ ^ 2 = quadForm v X := by
    rw [← real_inner_self_eq_norm_sq, ← toEuclideanCLM_inner_symm hP.isHermitian,
      ← ContinuousLinearMap.comp_apply (f := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) P),
      ← ContinuousLinearMap.mul_def, ← map_mul, CFC.sqrt_mul_sqrt_self X hX.nonneg,
      quadForm_apply]
  calc quadForm v P = inner ℝ v (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) P v) := rfl
    _ ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) P v‖ := real_inner_le_norm _ _
    _ = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) P v‖ := by rw [hv, one_mul]
    _ = Real.sqrt (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) P v‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (quadForm v X) := by rw [hsq]

private lemma norm_one_le {n : ℕ} : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
  exact ContinuousLinearMap.norm_id_le

private lemma norm_add_smul_one_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ‖M + lam • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ ‖M‖ + lam := by
  calc ‖M + lam • (1 : Matrix (Fin n) (Fin n) ℝ)‖
      ≤ ‖M‖ + ‖lam • (1 : Matrix (Fin n) (Fin n) ℝ)‖ := norm_add_le _ _
    _ = ‖M‖ + lam * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hlam]
    _ ≤ ‖M‖ + lam * 1 := by gcongr; exact norm_one_le
    _ = ‖M‖ + lam := by ring

private noncomputable def transposeCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := fun r M => by simp }

private lemma integral_isHermitian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {F : Ω → Matrix (Fin n) (Fin n) ℝ} (hF : Integrable F μ)
    (hH : ∀ ω, (F ω).IsHermitian) :
    (∫ ω, F ω ∂μ).IsHermitian := by
  have h1 : (∫ ω, F ω ∂μ)ᵀ = ∫ ω, (F ω)ᵀ ∂μ :=
    ((transposeCLM n).integral_comp_comm hF).symm
  have h2 : ∀ ω, (F ω)ᵀ = F ω := fun ω => by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH ω
  have h3 : (∫ ω, F ω ∂μ)ᵀ = ∫ ω, F ω ∂μ := by simpa [h2] using h1
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h3

private lemma integral_posSemidef {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {F : Ω → Matrix (Fin n) (Fin n) ℝ} (hF : Integrable F μ)
    (hP : ∀ ω, (F ω).PosSemidef) :
    (∫ ω, F ω ∂μ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨integral_isHermitian hF fun ω => (hP ω).isHermitian, fun x => ?_⟩
  set v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hv : star x ⬝ᵥ (∫ ω, F ω ∂μ) *ᵥ x = quadForm v (∫ ω, F ω ∂μ) := by
    rw [quadForm_apply, Matrix.inner_toEuclideanCLM, star_trivial]
  rw [hv, ← (quadForm v).integral_comp_comm hF]
  exact integral_nonneg fun ω => quadForm_nonneg_of_posSemidef v (hP ω)

private lemma integrable_sqrt_add_smul_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {B : Ω → Matrix (Fin n) (Fin n) ℝ} (hB : Integrable B μ) (hB_psd : ∀ ω, (B ω).PosSemidef) :
    Integrable (fun ω => CFC.sqrt (B ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ))) μ := by
  set X : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω => B ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hX_int : Integrable X μ := hB.add (integrable_const _)
  have hX_psd : ∀ ω, (X ω).PosSemidef := fun ω => (hB_psd ω).add (PosSemidef.one.smul hlam)
  have hmeas : AEStronglyMeasurable (fun ω => CFC.sqrt (X ω)) μ := by
    have hcont : Continuous (fun a : Matrix (Fin n) (Fin n) ℝ => CFC.sqrt (CFC.abs a)) :=
      CFC.continuousOn_sqrt.comp_continuous CFC.continuous_abs fun a => CFC.abs_nonneg a
    have heq : (fun ω => CFC.sqrt (CFC.abs (X ω))) = fun ω => CFC.sqrt (X ω) := by
      funext ω
      rw [CFC.abs_of_nonneg (X ω) (hX_psd ω).nonneg]
    rw [← heq]
    exact hcont.comp_aestronglyMeasurable hX_int.aestronglyMeasurable
  refine ((integrable_const (1 : ℝ)).add hX_int.norm).mono' hmeas (Filter.Eventually.of_forall ?_)
  intro ω
  dsimp only [Pi.add_apply]
  rw [CFC.norm_sqrt (X ω) (hX_psd ω).nonneg]
  have hnn : 0 ≤ ‖X ω‖ := norm_nonneg _
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

private lemma setIntegral_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} (hf : Integrable f μ) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hg : Integrable g μ) (hfg : ∀ ω, g ω ≤ Real.sqrt (f ω)) (s : Set Ω) :
    ∫ ω in s, g ω ∂μ ≤ Real.sqrt (μ.real s) * Real.sqrt (∫ ω, f ω ∂μ) := by
  set a := μ.real s
  set b := ∫ ω, f ω ∂μ
  have ha_nn : 0 ≤ a := measureReal_nonneg
  have hb_nn : 0 ≤ b := integral_nonneg hf_nn
  by_cases ha : a = 0
  · have hμs : μ s = 0 := by
      have hne : μ s ≠ ⊤ := measure_ne_top μ s
      exact (ENNReal.toReal_eq_zero_iff (μ s)).mp ha |>.resolve_right hne
    rw [ha, Real.sqrt_zero, zero_mul, Measure.restrict_eq_zero.mpr hμs, integral_zero_measure]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha)
    by_cases hb : b = 0
    · have hf0 : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hf_nn hf).mp hb
      have hg0 : ∀ᵐ ω ∂(μ.restrict s), g ω ≤ 0 := by
        filter_upwards [ae_restrict_of_ae hf0] with ω hω
        have h1 := hfg ω
        simpa [hω] using h1
      calc ∫ ω in s, g ω ∂μ
          ≤ ∫ _ in s, (0 : ℝ) ∂μ := integral_mono_ae hg.integrableOn (integrable_const 0) hg0
        _ = 0 := integral_zero _ _
        _ = Real.sqrt a * Real.sqrt b := by rw [hb, Real.sqrt_zero, mul_zero]
    · have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb)
      set t := Real.sqrt (b / a)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hb_pos ha_pos)
      have h_amgm : ∀ ω, g ω ≤ (t + f ω / t) / 2 := by
        intro ω
        have h1 : g ω ≤ Real.sqrt (f ω) := hfg ω
        have h2 : 2 * t * Real.sqrt (f ω) ≤ t ^ 2 + f ω := by
          have hsq : Real.sqrt (f ω) ^ 2 = f ω := Real.sq_sqrt (hf_nn ω)
          nlinarith [sq_nonneg (t - Real.sqrt (f ω))]
        have h3 : Real.sqrt (f ω) ≤ (t + f ω / t) / 2 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
          have h4 : Real.sqrt (f ω) * 2 * t ≤ (t + f ω / t) * t := by
            have : (t + f ω / t) * t = t ^ 2 + f ω := by field_simp
            linarith
          exact le_of_mul_le_mul_right h4 ht_pos
        exact h1.trans h3
      have h_t_int : IntegrableOn (fun _ => t) s μ := (integrable_const t).integrableOn
      have h_ft_int : IntegrableOn (fun ω => f ω / t) s μ := hf.integrableOn.div_const t
      have h_rhs_int : IntegrableOn (fun ω => (t + f ω / t) / 2) s μ :=
        (h_t_int.add h_ft_int).div_const 2
      have h_set_le : ∫ ω in s, f ω ∂μ ≤ b :=
        setIntegral_le_integral hf (Filter.Eventually.of_forall hf_nn)
      calc ∫ ω in s, g ω ∂μ
          ≤ ∫ ω in s, (t + f ω / t) / 2 ∂μ :=
            integral_mono hg.integrableOn h_rhs_int h_amgm
        _ = (∫ ω in s, (t + f ω / t) ∂μ) / 2 := integral_div 2 _
        _ = ((∫ _ in s, t ∂μ) + (∫ ω in s, f ω ∂μ) / t) / 2 := by
            rw [integral_add h_t_int h_ft_int, integral_div]
        _ = (a * t + (∫ ω in s, f ω ∂μ) / t) / 2 := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ (a * t + b / t) / 2 := by gcongr
        _ = Real.sqrt a * Real.sqrt b := by
            have ht2 : t ^ 2 = b / a := Real.sq_sqrt (div_nonneg hb_nn ha_nn)
            have h1 : a * t = Real.sqrt a * Real.sqrt b := by
              rw [← Real.sqrt_mul ha_nn]
              have hsq : (a * t) ^ 2 = a * b := by
                calc (a * t) ^ 2 = a ^ 2 * t ^ 2 := by ring
                  _ = a ^ 2 * (b / a) := by rw [ht2]
                  _ = a * b := by field_simp
              rw [← Real.sqrt_sq (mul_nonneg ha_nn ht_pos.le), hsq]
            have h2 : b / t = Real.sqrt a * Real.sqrt b := by
              rw [← Real.sqrt_mul ha_nn]
              have hsq : (b / t) ^ 2 = a * b := by
                calc (b / t) ^ 2 = b ^ 2 / t ^ 2 := by ring
                  _ = b ^ 2 / (b / a) := by rw [ht2]
                  _ = a * b := by field_simp
              rw [← Real.sqrt_sq (div_nonneg hb_nn ht_pos.le), hsq]
            linarith

private lemma setIntegral_quadForm_sqrt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {B : Ω → Matrix (Fin n) (Fin n) ℝ} (hB : Integrable B μ) (hB_psd : ∀ ω, (B ω).PosSemidef)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) (s : Set Ω) :
    ∫ ω in s, quadForm v (CFC.sqrt (B ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ))) ∂μ ≤
      Real.sqrt (μ.real s) * Real.sqrt (‖∫ ω, B ω ∂μ‖ + lam) := by
  set X : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω => B ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ)
  set P : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω => CFC.sqrt (X ω)
  have hX_int : Integrable X μ := hB.add (integrable_const _)
  have hX_psd : ∀ ω, (X ω).PosSemidef := fun ω => (hB_psd ω).add (PosSemidef.one.smul hlam)
  have hP_int : Integrable P μ := integrable_sqrt_add_smul_one hlam hB hB_psd
  have hEX : ∫ ω, X ω ∂μ = (∫ ω, B ω ∂μ) + lam • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [integral_add hB (integrable_const _), integral_const, probReal_univ, one_smul]
  have hf_int : Integrable (fun ω => quadForm v (X ω)) μ := (quadForm v).integrable_comp hX_int
  have hg_int : Integrable (fun ω => quadForm v (P ω)) μ := (quadForm v).integrable_comp hP_int
  have h_cs := setIntegral_le_sqrt_mul_sqrt hf_int
    (fun ω => quadForm_nonneg_of_posSemidef v (hX_psd ω)) hg_int
    (fun ω => quadForm_sqrt_le_sqrt_quadForm (hX_psd ω) hv) s
  have hint_le : ∫ ω, quadForm v (X ω) ∂μ ≤ ‖∫ ω, B ω ∂μ‖ + lam := by
    rw [(quadForm v).integral_comp_comm hX_int, hEX]
    calc quadForm v ((∫ ω, B ω ∂μ) + lam • (1 : Matrix (Fin n) (Fin n) ℝ))
        ≤ |quadForm v ((∫ ω, B ω ∂μ) + lam • (1 : Matrix (Fin n) (Fin n) ℝ))| := le_abs_self _
      _ ≤ ‖(∫ ω, B ω ∂μ) + lam • (1 : Matrix (Fin n) (Fin n) ℝ)‖ :=
          abs_quadForm_le_norm hv _
      _ ≤ ‖∫ ω, B ω ∂μ‖ + lam := norm_add_smul_one_le _ hlam
  exact h_cs.trans (by gcongr)

private lemma norm_integral_sqrt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {B : Ω → Matrix (Fin n) (Fin n) ℝ} (hB : Integrable B μ) (hB_psd : ∀ ω, (B ω).PosSemidef) :
    ‖∫ ω, CFC.sqrt (B ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) ∂μ‖ ≤
      Real.sqrt (‖∫ ω, B ω ∂μ‖ + lam) := by
  set P : Ω → Matrix (Fin n) (Fin n) ℝ :=
    fun ω => CFC.sqrt (B ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hP_int : Integrable P μ := integrable_sqrt_add_smul_one hlam hB hB_psd
  have hP_psd : ∀ ω, (P ω).PosSemidef := fun ω => (CFC.sqrt_nonneg _).posSemidef
  have hEP_psd : (∫ ω, P ω ∂μ).PosSemidef := integral_posSemidef hP_int hP_psd
  refine norm_isHermitian_le_of_quadForm hEP_psd.isHermitian (Real.sqrt_nonneg _) fun v hv => ?_
  rw [abs_of_nonneg (quadForm_nonneg_of_posSemidef v hEP_psd),
    ← (quadForm v).integral_comp_comm hP_int, ← setIntegral_univ]
  have h := setIntegral_quadForm_sqrt_le hlam hB hB_psd hv Set.univ
  simpa [probReal_univ] using h

private lemma norm_integral_sqrt_sub_sqrt_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {B : Ω → Matrix (Fin n) (Fin n) ℝ} (hB : Integrable B μ) (hB_psd : ∀ ω, (B ω).PosSemidef)
    {ε p : ℝ} (hp : 0 ≤ p)
    (hB_conc : 1 - p ≤ μ.real {ω | ‖B ω - ∫ ω', B ω' ∂μ‖ ≤ ε}) :
    ‖(∫ ω, CFC.sqrt (B ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) ∂μ) -
        CFC.sqrt ((∫ ω, B ω ∂μ) + lam • (1 : Matrix (Fin n) (Fin n) ℝ))‖ ≤
      Real.sqrt ε + (Real.sqrt p + p) * Real.sqrt (‖∫ ω, B ω ∂μ‖ + lam) := by
  set EB := ∫ ω, B ω ∂μ
  set X : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω => B ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ)
  set X₀ : Matrix (Fin n) (Fin n) ℝ := EB + lam • (1 : Matrix (Fin n) (Fin n) ℝ)
  set P : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω => CFC.sqrt (X ω)
  set P₀ : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt X₀
  set EP : Matrix (Fin n) (Fin n) ℝ := ∫ ω, P ω ∂μ
  have hX_psd : ∀ ω, (X ω).PosSemidef := fun ω => (hB_psd ω).add (PosSemidef.one.smul hlam)
  have hX₀_psd : X₀.PosSemidef := (integral_posSemidef hB hB_psd).add (PosSemidef.one.smul hlam)
  have hP_int : Integrable P μ := integrable_sqrt_add_smul_one hlam hB hB_psd
  have hP_psd : ∀ ω, (P ω).PosSemidef := fun ω => (CFC.sqrt_nonneg _).posSemidef
  have hP₀_psd : P₀.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hEP_psd : EP.PosSemidef := integral_posSemidef hP_int hP_psd
  have hH : (EP - P₀).IsHermitian := hEP_psd.isHermitian.sub hP₀_psd.isHermitian
  set B' := hB.aestronglyMeasurable.mk B
  have hBB' : B =ᵐ[μ] B' := hB.aestronglyMeasurable.ae_eq_mk
  set G' : Set Ω := {ω | ‖B' ω - EB‖ ≤ ε}
  have hG'_meas : MeasurableSet G' :=
    ((hB.aestronglyMeasurable.stronglyMeasurable_mk.sub stronglyMeasurable_const).norm.measurable)
      measurableSet_Iic
  have hG'_eq : (G' : Set Ω) =ᵐ[μ] {ω | ‖B ω - EB‖ ≤ ε} := by
    filter_upwards [hBB'] with ω hω
    exact propext (by change ‖B' ω - EB‖ ≤ ε ↔ ‖B ω - EB‖ ≤ ε; rw [hω])
  have hμG' : 1 - p ≤ μ.real G' := by
    have : μ G' = μ {ω | ‖B ω - EB‖ ≤ ε} := measure_congr hG'_eq
    simpa [Measure.real, this] using hB_conc
  have hμG'c : μ.real G'ᶜ ≤ p := by
    have hsum : μ.real G' + μ.real G'ᶜ = 1 := by
      simpa [probReal_univ] using measureReal_add_measureReal_compl (μ := μ) hG'_meas
    linarith
  have hK_nn : 0 ≤ Real.sqrt ε + (Real.sqrt p + p) * Real.sqrt (‖EB‖ + lam) := by positivity
  refine norm_isHermitian_le_of_quadForm hH hK_nn fun v hv => ?_
  have hqv_eq : quadForm v (EP - P₀) = ∫ ω, (quadForm v (P ω) - quadForm v P₀) ∂μ := by
    rw [map_sub, ← (quadForm v).integral_comp_comm hP_int,
      integral_sub ((quadForm v).integrable_comp hP_int) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  have hint_diff : Integrable (fun ω => quadForm v (P ω) - quadForm v P₀) μ :=
    ((quadForm v).integrable_comp hP_int).sub (integrable_const _)
  rw [hqv_eq, ← integral_add_compl hG'_meas hint_diff]
  have hpart1 : |∫ ω in G', (quadForm v (P ω) - quadForm v P₀) ∂μ| ≤ Real.sqrt ε := by
    have hae : ∀ᵐ ω ∂(μ.restrict G'),
        ‖quadForm v (P ω) - quadForm v P₀‖ ≤ Real.sqrt ε := by
      filter_upwards [ae_restrict_of_ae hBB', ae_restrict_mem hG'_meas] with ω hω hmem
      rw [Real.norm_eq_abs, ← map_sub (quadForm v)]
      calc |quadForm v (P ω - P₀)|
          ≤ ‖P ω - P₀‖ := abs_quadForm_le_norm hv _
        _ ≤ Real.sqrt ‖X ω - X₀‖ := norm_sqrt_sub_sqrt_le (hX_psd ω) hX₀_psd
        _ = Real.sqrt ‖B ω - EB‖ := by
            have : X ω - X₀ = B ω - EB := add_sub_add_right_eq_sub _ _ _
            rw [this]
        _ ≤ Real.sqrt ε := Real.sqrt_le_sqrt (by simpa [G', hω] using hmem)
    calc |∫ ω in G', (quadForm v (P ω) - quadForm v P₀) ∂μ|
        = ‖∫ ω in G', (quadForm v (P ω) - quadForm v P₀) ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω in G', ‖quadForm v (P ω) - quadForm v P₀‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in G', Real.sqrt ε ∂μ :=
          integral_mono_ae hint_diff.norm.integrableOn
            (integrable_const (Real.sqrt ε)).integrableOn hae
      _ = μ.real G' * Real.sqrt ε := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * Real.sqrt ε := by
          gcongr
          have hle1 := measureReal_mono (μ := μ) (Set.subset_univ G')
          rwa [probReal_univ] at hle1
      _ = Real.sqrt ε := one_mul _
  have hpart2 : |∫ ω in G'ᶜ, (quadForm v (P ω) - quadForm v P₀) ∂μ| ≤
      (Real.sqrt p + p) * Real.sqrt (‖EB‖ + lam) := by
    rw [integral_sub ((quadForm v).integrable_comp hP_int).integrableOn
      (integrable_const _).integrableOn, setIntegral_const, smul_eq_mul]
    have hI1_nn : 0 ≤ ∫ ω in G'ᶜ, quadForm v (P ω) ∂μ :=
      integral_nonneg fun ω => quadForm_nonneg_of_posSemidef v (hP_psd ω)
    have hI2_nn : 0 ≤ μ.real G'ᶜ * quadForm v P₀ :=
      mul_nonneg measureReal_nonneg (quadForm_nonneg_of_posSemidef v hP₀_psd)
    have hI1_le : ∫ ω in G'ᶜ, quadForm v (P ω) ∂μ ≤
        Real.sqrt p * Real.sqrt (‖EB‖ + lam) :=
      (setIntegral_quadForm_sqrt_le hlam hB hB_psd hv G'ᶜ).trans (by gcongr)
    have hP₀_le : quadForm v P₀ ≤ Real.sqrt (‖EB‖ + lam) := by
      calc quadForm v P₀ ≤ |quadForm v P₀| := le_abs_self _
        _ ≤ ‖P₀‖ := abs_quadForm_le_norm hv P₀
        _ = Real.sqrt ‖X₀‖ := CFC.norm_sqrt X₀ hX₀_psd.nonneg
        _ ≤ Real.sqrt (‖EB‖ + lam) := Real.sqrt_le_sqrt (norm_add_smul_one_le EB hlam)
    have hI2_le : μ.real G'ᶜ * quadForm v P₀ ≤ p * Real.sqrt (‖EB‖ + lam) :=
      mul_le_mul hμG'c hP₀_le (quadForm_nonneg_of_posSemidef v hP₀_psd) hp
    calc |(∫ ω in G'ᶜ, quadForm v (P ω) ∂μ) - μ.real G'ᶜ * quadForm v P₀|
        ≤ |∫ ω in G'ᶜ, quadForm v (P ω) ∂μ| + |μ.real G'ᶜ * quadForm v P₀| := abs_sub _ _
      _ = (∫ ω in G'ᶜ, quadForm v (P ω) ∂μ) + μ.real G'ᶜ * quadForm v P₀ := by
          rw [abs_of_nonneg hI1_nn, abs_of_nonneg hI2_nn]
      _ ≤ Real.sqrt p * Real.sqrt (‖EB‖ + lam) + p * Real.sqrt (‖EB‖ + lam) :=
          add_le_add hI1_le hI2_le
      _ = (Real.sqrt p + p) * Real.sqrt (‖EB‖ + lam) := by ring
  exact (abs_add_le _ _).trans (add_le_add hpart1 hpart2)

private lemma norm_triple_sub_le {n m : ℕ}
    (P EP : Matrix (Fin n) (Fin n) ℝ)
    (A EA : Matrix (Fin n) (Fin m) ℝ)
    (R ER : Matrix (Fin m) (Fin m) ℝ)
    {ηB ηC ε₁ mB rBound : ℝ}
    (hηB_nn : 0 ≤ ηB) (hε₁_nn : 0 ≤ ε₁) (hmB_nn : 0 ≤ mB)
    (hP_diff : ‖P - EP‖ ≤ ηB) (hA_diff : ‖A - EA‖ ≤ ε₁) (hR_diff : ‖R - ER‖ ≤ ηC)
    (hEP_le : ‖EP‖ ≤ mB) (hR_le : ‖R‖ ≤ rBound) :
    ‖P * A * R - EP * EA * ER‖ ≤
      ηB * (‖EA‖ + ε₁) * rBound + mB * ε₁ * rBound + mB * ‖EA‖ * ηC := by
  have hA_le : ‖A‖ ≤ ‖EA‖ + ε₁ := by
    linarith [norm_sub_norm_le A EA]
  have htelescope : P * A * R - EP * EA * ER =
      (P - EP) * A * R + EP * (A - EA) * R + EP * EA * (R - ER) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]
  have h1 : ‖(P - EP) * A * R‖ ≤ ηB * (‖EA‖ + ε₁) * rBound := by
    calc ‖(P - EP) * A * R‖
        ≤ ‖(P - EP) * A‖ * ‖R‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖P - EP‖ * ‖A‖) * ‖R‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (ηB * (‖EA‖ + ε₁)) * rBound := by gcongr
  have h2 : ‖EP * (A - EA) * R‖ ≤ mB * ε₁ * rBound := by
    calc ‖EP * (A - EA) * R‖
        ≤ ‖EP * (A - EA)‖ * ‖R‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖EP‖ * ‖A - EA‖) * ‖R‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (mB * ε₁) * rBound := by gcongr
  have h3 : ‖EP * EA * (R - ER)‖ ≤ mB * ‖EA‖ * ηC := by
    calc ‖EP * EA * (R - ER)‖
        ≤ ‖EP * EA‖ * ‖R - ER‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖EP‖ * ‖EA‖) * ‖R - ER‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (mB * ‖EA‖) * ηC := by gcongr
  rw [htelescope]
  calc ‖(P - EP) * A * R + EP * (A - EA) * R + EP * EA * (R - ER)‖
      ≤ ‖(P - EP) * A * R + EP * (A - EA) * R‖ + ‖EP * EA * (R - ER)‖ := norm_add_le _ _
    _ ≤ ‖(P - EP) * A * R‖ + ‖EP * (A - EA) * R‖ + ‖EP * EA * (R - ER)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ηB * (‖EA‖ + ε₁) * rBound + mB * ε₁ * rBound + mB * ‖EA‖ * ηC :=
        add_le_add (add_le_add h1 h2) h3

private lemma exists_measurable_conc_subset {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Type*} [NormedAddCommGroup E]
    {F : Ω → E} (hF : Integrable F μ) (c : E) {ε p : ℝ}
    (hconc : 1 - p ≤ μ.real {ω | ‖F ω - c‖ ≤ ε}) :
    ∃ G : Set Ω, MeasurableSet G ∧ μ.real Gᶜ ≤ p ∧
      ∀ᵐ ω ∂μ, ω ∈ G → ‖F ω - c‖ ≤ ε := by
  set F' := hF.aestronglyMeasurable.mk F
  have hFF' : F =ᵐ[μ] F' := hF.aestronglyMeasurable.ae_eq_mk
  set G : Set Ω := {ω | ‖F' ω - c‖ ≤ ε}
  have hG_meas : MeasurableSet G :=
    ((hF.aestronglyMeasurable.stronglyMeasurable_mk.sub stronglyMeasurable_const).norm.measurable)
      measurableSet_Iic
  have hG_eq : (G : Set Ω) =ᵐ[μ] {ω | ‖F ω - c‖ ≤ ε} := by
    filter_upwards [hFF'] with ω hω
    exact propext (by change ‖F' ω - c‖ ≤ ε ↔ ‖F ω - c‖ ≤ ε; rw [hω])
  have hG_c : μ.real Gᶜ ≤ p := by
    have heq : μ G = μ {ω | ‖F ω - c‖ ≤ ε} := measure_congr hG_eq
    have hsum : μ.real G + μ.real Gᶜ = 1 := by
      simpa [probReal_univ] using measureReal_add_measureReal_compl (μ := μ) hG_meas
    have h1 : 1 - p ≤ μ.real G := by simpa [Measure.real, heq] using hconc
    linarith
  refine ⟨G, hG_meas, hG_c, ?_⟩
  filter_upwards [hFF'] with ω hω hmem
  change ‖F' ω - c‖ ≤ ε at hmem
  rwa [hω]

theorem main_aux : type_of% @OMA.S_mo_281099.main := by
  intro Ω _ μ _ n m lam hlam A B C hA hB hC hB_psd hC_psd
    ε₁ ε₂ ε₃ p₁ p₂ p₃ hε₁ _hε₂ _hε₃ _hp₁ hp₂ hp₃ hA_conc hB_conc hC_conc
  have hP_int : Integrable (fun ω => CFC.sqrt (B ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ))) μ :=
    integrable_sqrt_add_smul_one hlam hB hB_psd
  have hR_int : Integrable (fun ω => CFC.sqrt (C ω + lam • (1 : Matrix (Fin m) (Fin m) ℝ))) μ :=
    integrable_sqrt_add_smul_one hlam hC hC_psd
  refine ⟨hP_int, hR_int, ?_⟩
  set EA := ∫ ω', A ω' ∂μ
  set EB := ∫ ω', B ω' ∂μ
  set EC := ∫ ω', C ω' ∂μ
  set P : Ω → Matrix (Fin n) (Fin n) ℝ :=
    fun ω => CFC.sqrt (B ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ))
  set R : Ω → Matrix (Fin m) (Fin m) ℝ :=
    fun ω => CFC.sqrt (C ω + lam • (1 : Matrix (Fin m) (Fin m) ℝ))
  set P₀ : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt (EB + lam • (1 : Matrix (Fin n) (Fin n) ℝ))
  set R₀ : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt (EC + lam • (1 : Matrix (Fin m) (Fin m) ℝ))
  set EP := ∫ ω', P ω' ∂μ
  set ER := ∫ ω', R ω' ∂μ
  set mB := Real.sqrt (‖EB‖ + lam)
  set mC := Real.sqrt (‖EC‖ + lam)
  set ηB := 2 * Real.sqrt ε₂ + (Real.sqrt p₂ + p₂) * mB
  set ηC := 2 * Real.sqrt ε₃ + (Real.sqrt p₃ + p₃) * mC
  have hEB_psd : (EB + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    (integral_posSemidef hB hB_psd).add (PosSemidef.one.smul hlam)
  have hEC_psd : (EC + lam • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef :=
    (integral_posSemidef hC hC_psd).add (PosSemidef.one.smul hlam)
  have hEP_le : ‖EP‖ ≤ mB := norm_integral_sqrt_le hlam hB hB_psd
  have hR₀_le : ‖R₀‖ ≤ mC := by
    rw [CFC.norm_sqrt _ hEC_psd.nonneg]
    exact Real.sqrt_le_sqrt (norm_add_smul_one_le EC hlam)
  have hEP_diff : ‖EP - P₀‖ ≤ Real.sqrt ε₂ + (Real.sqrt p₂ + p₂) * mB :=
    norm_integral_sqrt_sub_sqrt_integral_le hlam hB hB_psd hp₂ hB_conc
  have hER_diff : ‖ER - R₀‖ ≤ Real.sqrt ε₃ + (Real.sqrt p₃ + p₃) * mC :=
    norm_integral_sqrt_sub_sqrt_integral_le hlam hC hC_psd hp₃ hC_conc
  have hpoint : ∀ ω, ‖A ω - EA‖ ≤ ε₁ → ‖B ω - EB‖ ≤ ε₂ → ‖C ω - EC‖ ≤ ε₃ →
      ‖P ω * A ω * R ω - EP * EA * ER‖ ≤
        concentrationRadius ‖EA‖ ‖EB‖ ‖EC‖ lam ε₁ ε₂ ε₃ p₂ p₃ := by
    intro ω h1 h2 h3
    have hPω_P₀ : ‖P ω - P₀‖ ≤ Real.sqrt ε₂ := by
      have hX_psd : (B ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
        (hB_psd ω).add (PosSemidef.one.smul hlam)
      calc ‖P ω - P₀‖ ≤ Real.sqrt ‖(B ω + lam • 1) - (EB + lam • 1)‖ :=
            norm_sqrt_sub_sqrt_le hX_psd hEB_psd
        _ = Real.sqrt ‖B ω - EB‖ := by rw [add_sub_add_right_eq_sub]
        _ ≤ Real.sqrt ε₂ := Real.sqrt_le_sqrt h2
    have hRω_R₀ : ‖R ω - R₀‖ ≤ Real.sqrt ε₃ := by
      have hY_psd : (C ω + lam • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef :=
        (hC_psd ω).add (PosSemidef.one.smul hlam)
      calc ‖R ω - R₀‖ ≤ Real.sqrt ‖(C ω + lam • 1) - (EC + lam • 1)‖ :=
            norm_sqrt_sub_sqrt_le hY_psd hEC_psd
        _ = Real.sqrt ‖C ω - EC‖ := by rw [add_sub_add_right_eq_sub]
        _ ≤ Real.sqrt ε₃ := Real.sqrt_le_sqrt h3
    have hP_diff : ‖P ω - EP‖ ≤ ηB := by
      calc ‖P ω - EP‖ ≤ ‖P ω - P₀‖ + ‖P₀ - EP‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖P ω - P₀‖ + ‖EP - P₀‖ := by rw [norm_sub_rev P₀ EP]
        _ ≤ Real.sqrt ε₂ + (Real.sqrt ε₂ + (Real.sqrt p₂ + p₂) * mB) :=
            add_le_add hPω_P₀ hEP_diff
        _ = ηB := by ring
    have hR_diff : ‖R ω - ER‖ ≤ ηC := by
      calc ‖R ω - ER‖ ≤ ‖R ω - R₀‖ + ‖R₀ - ER‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖R ω - R₀‖ + ‖ER - R₀‖ := by rw [norm_sub_rev R₀ ER]
        _ ≤ Real.sqrt ε₃ + (Real.sqrt ε₃ + (Real.sqrt p₃ + p₃) * mC) :=
            add_le_add hRω_R₀ hER_diff
        _ = ηC := by ring
    have hR_le : ‖R ω‖ ≤ mC + Real.sqrt ε₃ := by
      linarith [norm_sub_norm_le (R ω) R₀]
    exact norm_triple_sub_le (P ω) EP (A ω) EA (R ω) ER
      (by positivity) hε₁ (by positivity)
      hP_diff h1 hR_diff hEP_le hR_le
  obtain ⟨G₁, hG₁_meas, hG₁_c, hG₁_ae⟩ := exists_measurable_conc_subset hA EA hA_conc
  obtain ⟨G₂, hG₂_meas, hG₂_c, hG₂_ae⟩ := exists_measurable_conc_subset hB EB hB_conc
  obtain ⟨G₃, hG₃_meas, hG₃_c, hG₃_ae⟩ := exists_measurable_conc_subset hC EC hC_conc
  set G : Set Ω := G₁ ∩ G₂ ∩ G₃
  have hG_meas : MeasurableSet G := (hG₁_meas.inter hG₂_meas).inter hG₃_meas
  have hG_c : μ.real Gᶜ ≤ p₁ + p₂ + p₃ := by
    have hcompl : Gᶜ = G₁ᶜ ∪ G₂ᶜ ∪ G₃ᶜ := by
      simp [G, Set.compl_inter]
    rw [hcompl]
    calc μ.real (G₁ᶜ ∪ G₂ᶜ ∪ G₃ᶜ)
        ≤ μ.real (G₁ᶜ ∪ G₂ᶜ) + μ.real G₃ᶜ := measureReal_union_le _ _
      _ ≤ μ.real G₁ᶜ + μ.real G₂ᶜ + μ.real G₃ᶜ :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ p₁ + p₂ + p₃ := add_le_add (add_le_add hG₁_c hG₂_c) hG₃_c
  have hG_ge : 1 - (p₁ + p₂ + p₃) ≤ μ.real G := by
    have hsum : μ.real G + μ.real Gᶜ = 1 := by
      simpa [probReal_univ] using measureReal_add_measureReal_compl (μ := μ) hG_meas
    linarith
  have hae_sub : (G : Set Ω) ≤ᵐ[μ]
      {ω | ‖P ω * A ω * R ω - EP * EA * ER‖ ≤
        concentrationRadius ‖EA‖ ‖EB‖ ‖EC‖ lam ε₁ ε₂ ε₃ p₂ p₃} := by
    filter_upwards [hG₁_ae, hG₂_ae, hG₃_ae] with ω h1 h2 h3 hmem
    exact hpoint ω (h1 hmem.1.1) (h2 hmem.1.2) (h3 hmem.2)
  have hle : μ.real G ≤
      μ.real {ω | ‖P ω * A ω * R ω - EP * EA * ER‖ ≤
        concentrationRadius ‖EA‖ ‖EB‖ ‖EC‖ lam ε₁ ε₂ ε₃ p₂ p₃} :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hae_sub)
  exact hG_ge.trans hle

end OMA.P_mo_281099

theorem OMA.solution : type_of% @OMA.S_mo_281099.main :=
  OMA.P_mo_281099.main_aux
