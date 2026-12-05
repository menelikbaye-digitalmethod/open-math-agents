import OMAStatements.S_mo_344527
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.SesquilinearForm.Star

open MeasureTheory ProbabilityTheory Matrix Set Complex
open scoped RealInnerProductSpace FourierTransform SchwartzMap ENNReal

namespace OMA.S_mo_344527

private lemma expRemainder (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * I) - (1 + (x : ℂ) * I - (x : ℂ)^2 / 2)‖ ≤
      4 * |x| ^ 3 := by
  by_cases hx : |x| ≤ 1
  · have h := Complex.norm_exp_sub_sum_le_norm_mul_exp ((x : ℂ) * I) 3
    have hsum : (∑ m ∈ Finset.range 3, (((x : ℂ) * I) ^ m / m.factorial)) =
        1 + (x : ℂ) * I - (x : ℂ)^2 / 2 := by
      simp [Finset.sum_range_succ, mul_pow, Complex.I_sq]
      ring
    rw [hsum, norm_mul] at h
    simp only [norm_I, mul_one, norm_real, Real.norm_eq_abs] at h
    refine h.trans ?_
    have he : Real.exp |x| ≤ 4 :=
      (Real.exp_le_exp.mpr hx).trans (by linarith [Real.exp_one_lt_d9])
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left he (pow_nonneg (abs_nonneg x) 3)
  · have hx' : 1 ≤ |x| := le_of_lt (lt_of_not_ge hx)
    have h1 : 1 ≤ |x| ^ 3 := one_le_pow₀ hx'
    have h2 : |x| ≤ |x| ^ 3 := by
      simpa using (pow_le_pow_right₀ hx' (show 1 ≤ 3 by decide))
    have h3 : |x| ^ 2 ≤ |x| ^ 3 := pow_le_pow_right₀ hx' (by decide)
    calc
      _ ≤ ‖Complex.exp ((x : ℂ) * I)‖ +
          ((‖(1 : ℂ)‖ + ‖(x : ℂ) * I‖) + ‖(x : ℂ)^2 / 2‖) :=
        (norm_sub_le _ _).trans (add_le_add le_rfl
          ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)))
      _ ≤ _ := by
        simp only [norm_exp_ofReal_mul_I, norm_one, norm_mul, norm_real, Real.norm_eq_abs,
          norm_I, mul_one, norm_div, norm_pow, RCLike.norm_ofNat]
        linarith

section CharacteristicFunctions

variable {d : ℕ} {μ : Measure (Entries d)} [IsProbabilityMeasure μ]

private lemma integrable_proj_sq (h : MemLp id 3 μ) (t : Entries d) :
    Integrable (fun x ↦ ⟪x, t⟫ ^ 2) μ := by
  have h₂ : MemLp id 2 μ := h.mono_exponent (by norm_num)
  have hpow : Integrable (fun x : Entries d ↦ ‖x‖ ^ 2) μ := by
    simpa using h₂.integrable_norm_pow' (p := 2)
  refine (hpow.const_mul (‖t‖ ^ 2)).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow, mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x t) _

private lemma charFunRemainder (h : MemLp id 3 μ) (hmean : ∫ x, x ∂μ = 0)
    (t : Entries d) :
    ‖charFun μ t - (1 - (↑(∫ x, ⟪x, t⟫ ^ 2 ∂μ : ℝ) : ℂ) / 2)‖ ≤
      4 * ‖t‖ ^ 3 * thirdMoment μ := by
  let q : Entries d → ℝ := (innerSL ℝ t)
  have hq (x : Entries d) : q x = ⟪x, t⟫ := by
    change ⟪t, x⟫ = ⟪x, t⟫
    exact real_inner_comm x t
  have h₁ : Integrable q μ := (innerSL ℝ t).integrable_comp (h.integrable (by norm_num))
  have h₁' : ∫ x, q x ∂μ = 0 := by
    calc
      _ = (innerSL ℝ t) (∫ x, x ∂μ) :=
        (innerSL ℝ t).integral_comp_comm (h.integrable (by norm_num))
      _ = 0 := by rw [hmean, map_zero]
  have h₂ : Integrable (fun x ↦ q x ^ 2) μ := by
    simpa only [hq] using integrable_proj_sq h t
  have h₃ : Integrable (fun x : Entries d ↦ ‖x‖ ^ 3) μ := by
    simpa using h.integrable_norm_pow' (p := 3)
  let f (x : Entries d) := Complex.exp ((q x : ℂ) * I)
  let g (x : Entries d) := 1 + (q x : ℂ) * I - ((q x ^ 2 : ℝ) : ℂ) / 2
  have hf : Integrable f μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
    simp [f, norm_exp_ofReal_mul_I]
  have h₂c : Integrable (fun x ↦ ((q x ^ 2 : ℝ) : ℂ) / 2) μ :=
    (Complex.ofRealCLM.integrable_comp h₂).div_const _
  have h₁c : Integrable (fun x ↦ (q x : ℂ) * I) μ :=
    (Complex.ofRealCLM.integrable_comp h₁).mul_const _
  have hg : Integrable g μ := ((integrable_const _).add h₁c).sub h₂c
  have heq : ∫ x, g x ∂μ = 1 - (↑(∫ x, ⟪x, t⟫ ^ 2 ∂μ : ℝ) : ℂ) / 2 := by
    have hsub := integral_sub ((integrable_const (1 : ℂ)).add h₁c) h₂c
    simp only [Pi.add_apply] at hsub
    unfold g
    rw [hsub, integral_add (integrable_const (1 : ℂ)) h₁c]
    rw [integral_mul_const, integral_div,
      integral_complex_ofReal (μ := μ) (f := q),
      integral_complex_ofReal (μ := μ) (f := fun x ↦ q x ^ 2), h₁', integral_const]
    simp only [probReal_univ, one_smul, ofReal_zero, zero_mul, add_zero, hq]
  rw [← heq, charFun_apply, ← show (∫ x, f x ∂μ) = (∫ x, Complex.exp ((⟪x, t⟫ : ℂ) * I) ∂μ) by simp [f, hq], ← integral_sub hf hg]
  refine (norm_integral_le_of_norm_le ((h₃.const_mul (4 * ‖t‖ ^ 3))) (.of_forall fun x ↦ ?_)).trans_eq ?_
  · have hqt : |q x| ≤ ‖t‖ * ‖x‖ := by rw [hq, mul_comm]; exact abs_real_inner_le_norm _ _
    calc
      ‖f x - g x‖ ≤ 4 * |q x| ^ 3 := by simpa [f, g] using expRemainder (q x)
      _ ≤ _ := by rw [mul_assoc, ← mul_pow]; gcongr
  · rw [integral_const_mul, thirdMoment]

/- The basis conversion below follows the covariance construction in Asher Yan's
ProbabilityApproximation/Bentkus/GaussianCompanions.lean (Apache 2.0). -/
private lemma covarianceMatrix_posSemidef (μ : Measure (Entries d)) :
    (covarianceMatrix μ).PosSemidef :=
  (LinearMap.isPosSemidef_iff_posSemidef_toMatrix
    (EuclideanSpace.basisFun (Fin d × Fin d) ℝ).toBasis).mp
      (LinearMap.BilinForm.isPosSemidef_iff.mp isPosSemidef_covarianceBilin)

private lemma covarianceMatrix_apply (μ : Measure (Entries d)) (x y : Entries d) :
    x ⬝ᵥ covarianceMatrix μ *ᵥ y = covarianceBilin μ x y := by
  let b := (EuclideanSpace.basisFun (Fin d × Fin d) ℝ).toBasis
  have h := apply_eq_star_dotProduct_toMatrix₂_mulVec
    (B := (covarianceBilin μ).toBilinForm) b x y
  have hx : ⇑(b.repr x) = x := by funext i; simp [b]
  have hy : ⇑(b.repr y) = y := by funext i; simp [b]
  rw [hx, hy] at h
  change x ⬝ᵥ (LinearMap.toMatrix₂ b b (covarianceBilin μ).toBilinForm) *ᵥ y =
    (covarianceBilin μ).toBilinForm x y
  simpa only [map_mul, starRingEnd_apply, star_id_of_comm] using h.symm

private lemma directionMoment (h : MemLp id 3 μ) (hmean : ∫ x, x ∂μ = 0)
    (t : Entries d) :
    (∫ x, ⟪x, t⟫ ^ 2 ∂μ) = covarianceBilin μ t t := by
  rw [covarianceBilin_apply_eq_cov (h.mono_exponent (by norm_num)), covariance]
  have hc : (∫ x, ⟪t, x⟫ ∂μ) = 0 := by
    simpa [hmean] using (innerSL ℝ t).integral_comp_comm (h.integrable (by norm_num))
  simp [hc, pow_two, real_inner_comm t]

private lemma companionCharFun (h : MemLp id 3 μ) (hmean : ∫ x, x ∂μ = 0)
    (t : Entries d) :
    let γ := multivariateGaussian 0 (covarianceMatrix μ)
    ‖charFun μ t - charFun γ t‖ ≤ 4 * ‖t‖ ^ 3 * (thirdMoment μ + thirdMoment γ) := by
  dsimp
  let γ := multivariateGaussian 0 (covarianceMatrix μ)
  have hγ : MemLp id 3 γ := IsGaussian.memLp_id _ _ (by norm_num)
  have hγmean : ∫ x, x ∂γ = 0 := integral_id_multivariateGaussian
  have hab : (∫ x, ⟪x, t⟫ ^ 2 ∂γ) = ∫ x, ⟪x, t⟫ ^ 2 ∂μ := by
    rw [directionMoment hγ hγmean, directionMoment h hmean]
    exact (covarianceBilin_multivariateGaussian (covarianceMatrix_posSemidef μ) t t).trans
      (covarianceMatrix_apply μ t t)
  have h1 := charFunRemainder h hmean t
  have h2 := charFunRemainder hγ hγmean t
  rw [hab] at h2
  let p : ℂ := 1 - (↑(∫ x, ⟪x, t⟫ ^ 2 ∂μ : ℝ) : ℂ) / 2
  calc
    ‖charFun μ t - charFun γ t‖ ≤ ‖charFun μ t - p‖ + ‖charFun γ t - p‖ := by
      rw [norm_sub_rev (charFun γ t) p]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by rw [mul_add]; exact add_le_add h1 h2

end CharacteristicFunctions

private lemma productDifference {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ‖(∏ i ∈ s, a i) - (∏ i ∈ s, b i)‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have h : (∏ j ∈ s, ‖b j‖) ≤ 1 :=
      Finset.prod_le_one (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hb j)
    rw [← norm_prod] at h
    calc
      ‖a i * (∏ j ∈ s, a j) - b i * (∏ j ∈ s, b j)‖ =
          ‖(a i - b i) * (∏ j ∈ s, b j) + a i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j)‖ := by
            congr 1
            ring
      _ ≤ _ := (norm_add_le _ _).trans (by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) h)
          ((mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans ih))

private lemma sumCharFun {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Fin n → Ω → Entries d)
    (hind : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 3 P)
    (hmean : ∀ i, ∫ x, X i x ∂P = 0) (t : Entries d) :
    ‖charFun (P.map (fun ω ↦ ∑ i, X i ω)) t - charFun (comparison P X) t‖ ≤
      4 * ‖t‖ ^ 3 * momentSum P X := by
  let μ i := P.map (X i)
  let S i := covarianceMatrix (μ i)
  let γ i := multivariateGaussian 0 (S i)
  have hmeas i : AEMeasurable (X i) P := (hmem i).aestronglyMeasurable.aemeasurable
  have hprob (i : Fin n) : IsProbabilityMeasure (μ i) := Measure.isProbabilityMeasure_map (hmeas i)
  have hpsd i : (S i).PosSemidef := covarianceMatrix_posSemidef _
  have hsum : (∑ i, S i).PosSemidef := Matrix.posSemidef_sum _ (fun i _ ↦ hpsd i)
  have hG : charFun (comparison P X) t = ∏ i, charFun (γ i) t := by
    rw [comparison, charFun_multivariateGaussian hsum]
    simp only [γ, charFun_multivariateGaussian (hpsd _), inner_zero_right, ofReal_zero,
      zero_mul, zero_sub]
    rw [← Complex.exp_sum]
    congr 1
    simp [Matrix.sum_mulVec, dotProduct_sum, Complex.ofReal_sum,
      Finset.sum_neg_distrib, Finset.sum_div]
  rw [hind.charFun_map_fun_sum_eq_prod hmeas, Finset.prod_apply, hG]
  refine (productDifference Finset.univ (fun i ↦ charFun (μ i) t) (fun i ↦ charFun (γ i) t)
    (fun i ↦ by
      have : IsProbabilityMeasure (μ i) := hprob i
      exact norm_charFun_le_one t)
    (fun i ↦ norm_charFun_le_one t)).trans ?_
  rw [momentSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hmi : MemLp id 3 (μ i) := (memLp_map_measure_iff aestronglyMeasurable_id (hmeas i)).2 (hmem i)
  have hzi : ∫ x, x ∂(μ i) = 0 :=
    (integral_map (hmeas i) aestronglyMeasurable_id).trans (hmean i)
  have : IsProbabilityMeasure (μ i) := hprob i
  exact companionCharFun hmi hzi t

section FourierSmoothing

variable {d : ℕ} (φ : 𝓢(Entries d, ℂ))

private lemma bumpIntegralFourier (μ : Measure (Entries d)) [IsProbabilityMeasure μ]
    (y : Entries d) :
    (∫ x, φ (x - y) ∂μ) =
      ∫ u, (𝓕 φ) u * Complex.exp ((↑(-2 * Real.pi * ⟪u, y⟫) : ℂ) * I) *
        charFun μ ((2 * Real.pi) • u) := by
  let g (u : Entries d) := (𝓕 φ) u * Complex.exp ((↑(-2 * Real.pi * ⟪u, y⟫) : ℂ) * I)
  have hg : Integrable g := (𝓕 φ).integrable.norm.mono' (by fun_prop)
    (.of_forall fun u ↦ by
      simp only [g, norm_mul, norm_exp_ofReal_mul_I, mul_one]
      exact le_rfl)
  have heq (x : Entries d) :
      VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ (Entries d)) g x = φ (x-y) := by
    change 𝓕⁻ g x = _
    have hinv : (𝓕⁻ (𝓕 φ) : 𝓢(Entries d, ℂ)) (x-y) = φ (x-y) :=
      congrArg (fun (f : 𝓢(Entries d, ℂ)) ↦ f (x-y))
        (FourierTransform.fourierInv_fourier_eq φ)
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hinv
    rw [← hinv, Real.fourierInv_eq']
    apply integral_congr_ae
    filter_upwards with u
    let a : ℂ := (↑(2 * Real.pi * ⟪u, x⟫) : ℂ) * I
    let b : ℂ := (↑(-2 * Real.pi * ⟪u, y⟫) : ℂ) * I
    let c : ℂ := (↑(2 * Real.pi * ⟪u, x-y⟫) : ℂ) * I
    change Complex.exp a * ((𝓕 φ) u * Complex.exp b) = Complex.exp c * (𝓕 φ) u
    have h : a+b = c := by
      dsimp [a, b, c]
      rw [inner_sub_right]
      push_cast
      ring
    calc
      _ = (Complex.exp a * Complex.exp b) * (𝓕 φ) u := by ring
      _ = _ := by rw [← Complex.exp_add, h]
  have hc (u : Entries d) :
      VectorFourier.fourierIntegral Real.fourierChar μ (-innerₗ (Entries d))
        (fun _ ↦ (1 : ℂ)) u =
        charFun μ ((2 * Real.pi) • u) := by
    simp only [charFun_apply, VectorFourier.fourierIntegral, LinearMap.neg_apply,
      innerₗ_apply_apply, neg_neg, Real.fourierChar_apply, Circle.smul_def,
      smul_eq_mul, mul_one, inner_smul_right]
  have hL : Continuous (fun p : Entries d × Entries d ↦ (-innerₗ (Entries d)) p.1 p.2) := by
    change Continuous (fun p : Entries d × Entries d ↦ (-⟪p.1, p.2⟫ : ℝ))
    exact (continuous_inner (𝕜 := ℝ) (E := Entries d)).neg
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (μ := μ) (ν := volume) (L := -innerₗ (Entries d))
    (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar hL
    (integrable_const (1 : ℂ)) hg
  have hflip : (-innerₗ (Entries d)).flip = -innerₗ (Entries d) := by
    ext u x
    simp [real_inner_comm]
  have hmul (a b : ℂ) : (ContinuousLinearMap.mul ℂ ℂ) a b = a * b := rfl
  simpa only [hflip, hc, heq, hmul, one_mul, mul_comm (charFun μ _), g] using h.symm

private lemma smoothDensityDifference (μ ν : Measure (Entries d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {β : ℝ}
    (hc : ∀ t, ‖charFun μ t - charFun ν t‖ ≤ 4 * ‖t‖ ^ 3 * β) (y : Entries d) :
    |(∫ x, (φ (x - y)).re ∂μ) - ∫ x, (φ (x - y)).re ∂ν| ≤ smoothingFactor φ * β := by
  let g (u : Entries d) := (𝓕 φ) u * Complex.exp ((↑(-2 * Real.pi * ⟪u, y⟫) : ℂ) * I)
  have hg (u : Entries d) : ‖g u‖ = ‖(𝓕 φ) u‖ := by simp only [g, norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have hφm (η : Measure (Entries d)) [IsProbabilityMeasure η] :
      Integrable (fun x ↦ φ (x - y)) η := by
    refine (integrable_const ((SchwartzMap.seminorm ℝ 0 0) φ)).mono' (by fun_prop)
      (.of_forall fun x ↦ φ.norm_le_seminorm ℝ _)
  have hi (η : Measure (Entries d)) [IsProbabilityMeasure η] :
      Integrable (fun u ↦ g u * charFun η ((2 * Real.pi) • u)) := by
    refine (𝓕 φ).integrable.norm.mono' ?_ (.of_forall fun u ↦ ?_)
    · refine (show Continuous g by fun_prop).aestronglyMeasurable.mul ?_
      exact ((measurable_charFun (μ := η)).comp (by fun_prop)).aestronglyMeasurable
    · rw [norm_mul, hg]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one _)
  have hre (η : Measure (Entries d)) [IsProbabilityMeasure η] :
      (∫ x, (φ (x-y)).re ∂η) = (∫ x, φ (x-y) ∂η).re := integral_re (hφm η)
  rw [hre μ, hre ν]
  rw [← Complex.sub_re, bumpIntegralFourier, bumpIntegralFourier]
  change |((∫ u, g u * charFun μ ((2 * Real.pi) • u)) -
    (∫ u, g u * charFun ν ((2 * Real.pi) • u))).re| ≤ _
  rw [← integral_sub (hi μ) (hi ν)]
  apply (Complex.abs_re_le_norm _).trans
  have hintegrable : Integrable (fun u : Entries d ↦ ‖u‖ ^ 3 * ‖(𝓕 φ) u‖) :=
    (𝓕 φ).integrable_pow_mul volume 3
  let c := 4 * (2 * Real.pi) ^ 3 * β
  refine (norm_integral_le_of_norm_le (hintegrable.const_mul c) (.of_forall fun u ↦ ?_)).trans_eq ?_
  · rw [← mul_sub, norm_mul, hg]
    have h := mul_le_mul_of_nonneg_left (hc ((2 * Real.pi) • u)) (norm_nonneg ((𝓕 φ) u))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)] at h
    refine h.trans_eq ?_
    dsimp [c]
    ring
  · rw [integral_const_mul, smoothingFactor]
    dsimp [c]
    ring

end FourierSmoothing

private noncomputable def entriesEquiv (d : ℕ) :
    Entries d ≃L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  let curry : ((Fin d × Fin d) → ℝ) ≃ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun x ↦ Matrix.of fun i j ↦ x (i, j)
      invFun := fun x ij ↦ x ij.1 ij.2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  (((WithLp.linearEquiv 2 ℝ ((Fin d × Fin d) → ℝ)).trans curry).trans
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv).toContinuousLinearEquiv

private lemma isCompact_normBall {d : ℕ} (t : ℝ) : IsCompact (normBall (d := d) t) := by
  change IsCompact ((entriesEquiv d) ⁻¹' {x | ‖x‖ ≤ t})
  exact (entriesEquiv d).toHomeomorph.isCompact_preimage.2 (by
    simpa only [Metric.closedBall, dist_zero_right] using
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) t))

private lemma normBall_mono {d : ℕ} {t r : ℝ} (h : t ≤ r) :
    normBall (d := d) t ⊆ normBall r := fun _ hx ↦ hx.trans h

private lemma op_triangle {d : ℕ} (x y : Entries d) :
    operatorNorm (x + y) ≤ operatorNorm x + operatorNorm y := by
  change ‖entriesEquiv d (x + y)‖ ≤ ‖entriesEquiv d x‖ + ‖entriesEquiv d y‖
  rw [map_add]
  exact norm_add_le _ _

private lemma op_neg {d : ℕ} (x : Entries d) : operatorNorm (-x) = operatorNorm x := by
  change ‖entriesEquiv d (-x)‖ = ‖entriesEquiv d x‖
  rw [map_neg, norm_neg]

section NormSmoothing

variable {d : ℕ} (φ : 𝓢(Entries d, ℂ)) {ε : ℝ}

private noncomputable def smoothProb (μ : Measure (Entries d)) (r : ℝ) : ℝ :=
  ∫ y in normBall r, ∫ x, (φ (x-y)).re ∂μ

private lemma smoothIntegrable (μ : Measure (Entries d)) [IsProbabilityMeasure μ] (r : ℝ) :
    Integrable (fun p : Entries d × Entries d ↦ (φ (p.1-p.2)).re)
      (μ.prod (volume.restrict (normBall r))) := by
  have : IsFiniteMeasure ((volume : Measure (Entries d)).restrict (normBall r)) :=
    isFiniteMeasure_restrict.2 (isCompact_normBall r).measure_lt_top.ne
  refine (integrable_const ((SchwartzMap.seminorm ℝ 0 0) φ)).mono' (by fun_prop)
    (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (φ.norm_le_seminorm ℝ _)

private lemma smoothSandwich (μ : Measure (Entries d)) [IsProbabilityMeasure μ]
    (hpos : ∀ x, 0 ≤ (φ x).re) (hmass : (∫ x, (φ x).re) = 1)
    (hsupp : ∀ x, ε < operatorNorm x → (φ x).re = 0) (r : ℝ) :
    μ.real (normBall (r-ε)) ≤ smoothProb φ μ r ∧
      smoothProb φ μ r ≤ μ.real (normBall (r+ε)) := by
  have hmeas t : MeasurableSet (normBall (d := d) t) := (isCompact_normBall t).measurableSet
  have hchange (x : Entries d) : (∫ y, (φ (x-y)).re) = 1 := by
    rw [← hmass]
    exact integral_sub_left_eq_self (fun z ↦ (φ z).re) volume x
  have hint (x : Entries d) : Integrable (fun y ↦ (φ (x-y)).re) := by
    have h := Complex.reCLM.integrable_comp
      (φ.integrable (μ := (volume : Measure (Entries d))))
    exact h.comp_sub_left x
  have hpart (x : Entries d) : (∫ y in normBall r, (φ (x-y)).re) ≤ 1 := by
    rw [← hchange x]
    exact setIntegral_le_integral (hint x) (.of_forall fun y ↦ hpos _)
  have hpart₁ (x : Entries d) (hx : x ∈ normBall (r-ε)) :
      (∫ y in normBall r, (φ (x-y)).re) = 1 := by
    rw [← hchange x, ← integral_indicator (hmeas r)]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ normBall r
    · simp [hy]
    · rw [indicator_of_notMem hy, hsupp]
      have h := op_triangle x (-(x-y))
      rw [op_neg, show x + -(x-y) = y by abel] at h
      change operatorNorm x ≤ r-ε at hx
      change ¬ operatorNorm y ≤ r at hy
      linarith
  have hpart₂ (x : Entries d) (hx : x ∉ normBall (r+ε)) :
      (∫ y in normBall r, (φ (x-y)).re) = 0 := by
    rw [← integral_zero (α := Entries d) (G := ℝ) (μ := volume.restrict (normBall r))]
    apply setIntegral_congr_fun (hmeas r) fun y hy ↦ ?_
    apply hsupp
    have h := op_triangle y (x-y)
    rw [show y + (x-y) = x by abel] at h
    change ¬ operatorNorm x ≤ r+ε at hx
    change operatorNorm y ≤ r at hy
    linarith
  have hswap : smoothProb φ μ r = ∫ x, (∫ y in normBall r, (φ (x-y)).re) ∂μ := by
    unfold smoothProb
    exact (integral_integral_swap (μ := μ) (ν := volume.restrict (normBall r))
      (f := fun x y ↦ (φ (x-y)).re) (smoothIntegrable φ μ r)).symm
  rw [hswap, ← integral_indicator_one (hmeas (r-ε)), ← integral_indicator_one (hmeas (r+ε))]
  simp only [Pi.one_def]
  have hi : Integrable (fun x ↦ ∫ y in normBall r, (φ (x-y)).re) μ :=
    (smoothIntegrable φ μ r).integral_prod_left
  constructor
  · refine integral_mono ((integrable_const (1 : ℝ)).indicator (hmeas (r-ε))) hi fun x ↦ ?_
    by_cases hx : x ∈ normBall (r-ε)
    · simp [hx, hpart₁ x hx]
    · simpa [hx] using integral_nonneg (μ := volume.restrict (normBall r)) (fun y ↦ hpos (x-y))
  · refine integral_mono hi ((integrable_const (1 : ℝ)).indicator (hmeas (r+ε))) fun x ↦ ?_
    by_cases hx : x ∈ normBall (r+ε)
    · simpa [hx] using hpart x
    · simp [hx, hpart₂ x hx]

private lemma smoothProbDifference (μ ν : Measure (Entries d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {β : ℝ}
    (hc : ∀ t, ‖charFun μ t - charFun ν t‖ ≤ 4 * ‖t‖ ^ 3 * β) (r : ℝ) :
    |smoothProb φ μ r - smoothProb φ ν r| ≤
      (volume : Measure (Entries d)).real (normBall r) * smoothingFactor φ * β := by
  have : IsFiniteMeasure ((volume : Measure (Entries d)).restrict (normBall r)) :=
    isFiniteMeasure_restrict.2 (isCompact_normBall r).measure_lt_top.ne
  unfold smoothProb
  rw [← integral_sub (smoothIntegrable φ μ r).integral_prod_right
    (smoothIntegrable φ ν r).integral_prod_right]
  have h := norm_integral_le_of_norm_le_const
    (μ := volume.restrict (normBall r)) (C := smoothingFactor φ * β)
    (f := fun y ↦ (∫ x, (φ (x-y)).re ∂μ) - ∫ x, (φ (x-y)).re ∂ν)
    (.of_forall fun y ↦ by
      simpa only [Real.norm_eq_abs] using smoothDensityDifference φ μ ν hc y)
  simpa only [Real.norm_eq_abs, measureReal_restrict_apply_univ,
    mul_comm (smoothingFactor φ * β), ← mul_assoc] using h

private lemma normBallDifference (μ ν : Measure (Entries d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hε : 0 < ε) (hpos : ∀ x, 0 ≤ (φ x).re) (hmass : (∫ x, (φ x).re) = 1)
    (hsupp : ∀ x, ε < operatorNorm x → (φ x).re = 0)
    {β : ℝ} (hβ : 0 ≤ β)
    (hc : ∀ t, ‖charFun μ t - charFun ν t‖ ≤ 4 * ‖t‖ ^ 3 * β) (t : ℝ) :
    |μ.real (normBall t) - ν.real (normBall t)| ≤
      ν.real (normBall (t+2*ε) \ normBall (t-2*ε)) +
        (volume : Measure (Entries d)).real (normBall (t+ε)) * smoothingFactor φ * β := by
  have hκ : 0 ≤ smoothingFactor φ := by
    unfold smoothingFactor
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hvol : (volume : Measure (Entries d)).real (normBall (t-ε)) ≤
      volume.real (normBall (t+ε)) :=
    measureReal_mono (normBall_mono (by linarith)) (isCompact_normBall _).measure_lt_top.ne
  have hV := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hvol hκ) hβ
  have hplus := (abs_le.mp (smoothProbDifference φ μ ν hc (t+ε))).2
  have hminus := neg_le.mp (abs_le.mp (smoothProbDifference φ μ ν hc (t-ε))).1
  have hμ₁ := (smoothSandwich φ μ hpos hmass hsupp (t+ε)).1
  have hμ₂ := (smoothSandwich φ μ hpos hmass hsupp (t-ε)).2
  have hν₁ := (smoothSandwich φ ν hpos hmass hsupp (t-ε)).1
  have hν₂ := (smoothSandwich φ ν hpos hmass hsupp (t+ε)).2
  rw [add_sub_cancel_right] at hμ₁
  rw [sub_add_cancel] at hμ₂
  rw [show t-ε-ε = t-2*ε by ring] at hν₁
  rw [show t+ε+ε = t+2*ε by ring] at hν₂
  rw [measureReal_sdiff (normBall_mono (by linarith)) (isCompact_normBall _).measurableSet]
  have h₁ : ν.real (normBall (t-2*ε)) ≤ ν.real (normBall t) :=
    measureReal_mono (normBall_mono (by linarith))
  have h₂ : ν.real (normBall t) ≤ ν.real (normBall (t+2*ε)) :=
    measureReal_mono (normBall_mono (by linarith))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end NormSmoothing

private lemma matrixBound : type_of% @main := by
  classical
  intro d n _ Ω mΩ P hP A hInd hInt hMean s _ t ε hε φ hpos hmass hsupp
  dsimp only
  let X := normalizedSummand A s
  let S : Ω → Entries d := fun ω ↦ ∑ i, X i ω
  let G := comparison P X
  have : IsProbabilityMeasure G := by
    change IsProbabilityMeasure (comparison P X)
    unfold comparison
    infer_instance
  change |P.real (S ⁻¹' normBall t) - G.real (normBall t)| ≤ _
  by_cases hLp : ∀ i, MemLp (X i) 3 P
  · rw [if_pos hLp]
    have hA i : AEMeasurable (A i) P := (hInt i).aestronglyMeasurable.aemeasurable
    have hx i : AEMeasurable (X i) P := (hLp i).aestronglyMeasurable.aemeasurable
    have hS : AEMeasurable S P := by fun_prop
    have : IsProbabilityMeasure (P.map S) := Measure.isProbabilityMeasure_map hS
    have hIndX : iIndepFun X P :=
      hInd.comp (fun _ x ↦ s • (x - identityEntries d)) (fun _ ↦ by fun_prop)
    have hMeanX i : ∫ ω, X i ω ∂P = 0 := by
      simp only [X, normalizedSummand, integral_smul,
        integral_sub (hInt i) (integrable_const _), integral_const, probReal_univ,
        one_smul, hMean i, sub_self, smul_zero]
    have hβ : 0 ≤ momentSum P X := Finset.sum_nonneg fun _ _ ↦
      add_nonneg (integral_nonneg fun _ ↦ by positivity) (integral_nonneg fun _ ↦ by positivity)
    rw [← map_measureReal_apply_of_aemeasurable hS (isCompact_normBall t).measurableSet]
    exact normBallDifference φ (P.map S) G hε hpos hmass hsupp hβ
      (sumCharFun P X hIndX hLp hMeanX) t
  · rw [if_neg hLp]
    have hP₀ : 0 ≤ P.real (S ⁻¹' normBall t) := measureReal_nonneg
    have hP₁ : P.real (S ⁻¹' normBall t) ≤ 1 := measureReal_le_one
    have hG₀ : 0 ≤ G.real (normBall t) := measureReal_nonneg
    have hG₁ : G.real (normBall t) ≤ 1 := measureReal_le_one
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end OMA.S_mo_344527

theorem OMA.solution : type_of% @OMA.S_mo_344527.main := OMA.S_mo_344527.matrixBound
