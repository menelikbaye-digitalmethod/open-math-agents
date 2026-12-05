import OMAStatements.S_mo_328366
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Beta

open MeasureTheory ProbabilityTheory Finset Matrix Set OMA.S_mo_328366

/-! ### Section 1: Standard Gaussian product measure density and orthogonal invariance -/

private lemma stdGaussianPi_isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (stdGaussianPi n) := by
  unfold stdGaussianPi
  infer_instance

private lemma stdGaussianPi_eq_withDensity (n : ℕ) :
    stdGaussianPi n = volume.withDensity (fun g : Fin n → ℝ => ∏ i : Fin n, gaussianPDF 0 1 (g i)) := by
  unfold stdGaussianPi
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hprod : ∀ g : Fin n → ℝ,
      ∏ i : Fin n, gaussianPDF 0 1 (g i) = ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal 0 1 (g i)) := by
    intro g
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (g i)]
    rfl
  simp_rw [hprod]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : ∀ g : Fin n → ℝ,
      (Set.univ.pi s).indicator (fun g => ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal 0 1 (g i))) g =
        ENNReal.ofReal (∏ i : Fin n, (s i).indicator (gaussianPDFReal 0 1) (g i)) := by
    intro g
    by_cases hg : g ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hg]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hg i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hg]
      simp only [Set.mem_univ_pi, not_forall] at hg
      obtain ⟨i₀, hi₀⟩ := hg
      have h0 : ∏ i : Fin n, (s i).indicator (gaussianPDFReal 0 1) (g i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
      rw [h0, ENNReal.ofReal_zero]
  simp_rw [hind]
  have hint_i : ∀ i : Fin n, Integrable ((s i).indicator (gaussianPDFReal 0 1)) volume := fun i =>
    (integrable_gaussianPDFReal 0 1).indicator (hs i)
  have hint : Integrable (fun g : Fin n → ℝ => ∏ i : Fin n, (s i).indicator (gaussianPDFReal 0 1) (g i)) volume :=
    Integrable.fintype_prod hint_i
  have hnn : 0 ≤ᵐ[volume] fun g : Fin n → ℝ => ∏ i : Fin n, (s i).indicator (gaussianPDFReal 0 1) (g i) :=
    ae_of_all _ fun g => Finset.prod_nonneg fun i _ =>
      Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 1 _) _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  rw [integral_fintype_prod_volume_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ =>
    integral_nonneg fun x => Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 1 _) _]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_indicator (hs i), ← gaussianReal_apply_eq_integral 0 one_ne_zero (s i)]

private lemma norm2_sq_eq_sum_sq {n : ℕ} (x : Fin n → ℝ) :
    norm2 x ^ 2 = ∑ i : Fin n, (x i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma norm2_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ norm2 x :=
  Real.sqrt_nonneg _

private lemma norm2_mulVec_of_orthogonal {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : Rᵀ * R = 1) (g : Fin n → ℝ) :
    norm2 (R *ᵥ g) = norm2 g := by
  unfold norm2
  congr 1
  have h1 : ∑ i : Fin n, (R *ᵥ g) i ^ 2 = (R *ᵥ g) ⬝ᵥ (R *ᵥ g) := by
    simp [dotProduct, sq]
  have h2 : ∑ i : Fin n, (g i) ^ 2 = g ⬝ᵥ g := by
    simp [dotProduct, sq]
  rw [h1, h2, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hR, one_mulVec]

private lemma gaussianPDF_prod_eq_of_norm2_eq {n : ℕ} {x y : Fin n → ℝ}
    (h : norm2 x = norm2 y) :
    (∏ i : Fin n, gaussianPDF 0 1 (x i)) = ∏ i : Fin n, gaussianPDF 0 1 (y i) := by
  have hsum : ∑ i : Fin n, (x i) ^ 2 = ∑ i : Fin n, (y i) ^ 2 := by
    rw [← norm2_sq_eq_sum_sq, ← norm2_sq_eq_sum_sq, h]
  have hreal : ∀ z : Fin n → ℝ,
      ∏ i : Fin n, gaussianPDFReal 0 1 (z i) =
        ((Real.sqrt (2 * Real.pi))⁻¹) ^ n * Real.exp (-(∑ i : Fin n, (z i) ^ 2) / 2) := by
    intro z
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
    congr 2
    rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  simp_rw [gaussianPDF, ← ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 _,
    hreal, hsum]

private lemma measurePreserving_mulVec_stdGaussianPi {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : Rᵀ * R = 1) :
    MeasurePreserving (fun g : Fin n → ℝ => R *ᵥ g) (stdGaussianPi n) (stdGaussianPi n) := by
  have hdet_sq : R.det ^ 2 = 1 := by
    calc R.det ^ 2 = Rᵀ.det * R.det := by rw [Matrix.det_transpose, sq]
      _ = (Rᵀ * R).det := (Matrix.det_mul Rᵀ R).symm
      _ = 1 := by rw [hR, Matrix.det_one]
  have hdet_abs : |R.det| = 1 := by
    have : |R.det| ^ 2 = 1 := by rw [sq_abs, hdet_sq]
    nlinarith [abs_nonneg R.det]
  have hdet_ne : R.det ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hdet_abs
    norm_num at hdet_abs
  have hlin_det : LinearMap.det (Matrix.toLin' R) ≠ 0 := by
    rw [LinearMap.det_toLin']
    exact hdet_ne
  have hvol : Measure.map (fun g : Fin n → ℝ => R *ᵥ g) volume = volume := by
    have h := Real.map_linearMap_volume_pi_eq_smul_volume_pi hlin_det
    rw [LinearMap.det_toLin', abs_inv, hdet_abs, inv_one, ENNReal.ofReal_one, one_smul] at h
    exact h
  have hcont : Continuous (fun g : Fin n → ℝ => R *ᵥ g) :=
    LinearMap.continuous_on_pi (Matrix.toLin' R)
  have hmeas : Measurable (fun g : Fin n → ℝ => R *ᵥ g) := hcont.measurable
  have hinv : R * Rᵀ = 1 := mul_eq_one_comm.mp hR
  have hbij : Function.Bijective (fun g : Fin n → ℝ => R *ᵥ g) := by
    refine ⟨fun x y hxy => ?_, fun y => ⟨Rᵀ *ᵥ y, ?_⟩⟩
    · have := congrArg (fun z => Rᵀ *ᵥ z) hxy
      simpa [mulVec_mulVec, hR] using this
    · change R *ᵥ (Rᵀ *ᵥ y) = y
      rw [mulVec_mulVec, hinv, one_mulVec]
  have hcont_inv : Continuous (fun g : Fin n → ℝ => Rᵀ *ᵥ g) :=
    LinearMap.continuous_on_pi (Matrix.toLin' Rᵀ)
  have hemb : MeasurableEmbedding (fun g : Fin n → ℝ => R *ᵥ g) :=
    (Homeomorph.mk (Equiv.ofBijective _ hbij) hcont (by
      have heq : ⇑(Equiv.ofBijective (fun g : Fin n → ℝ => R *ᵥ g) hbij).symm =
          fun g => Rᵀ *ᵥ g := by
        ext y i
        apply congrFun ((Equiv.ofBijective _ hbij).symm_apply_eq.mpr ?_) i
        change y = R *ᵥ (Rᵀ *ᵥ y)
        rw [mulVec_mulVec, hinv, one_mulVec]
      simpa [heq] using hcont_inv)).measurableEmbedding
  have hmp_vol : MeasurePreserving (fun g : Fin n → ℝ => R *ᵥ g) volume volume :=
    ⟨hmeas, hvol⟩
  refine ⟨hmeas, ?_⟩
  rw [stdGaussianPi_eq_withDensity]
  ext s hs
  rw [Measure.map_apply hmeas hs, withDensity_apply _ (hmeas hs), withDensity_apply _ hs]
  have hdens : ∀ g : Fin n → ℝ,
      ∏ i : Fin n, gaussianPDF 0 1 (g i) = ∏ i : Fin n, gaussianPDF 0 1 ((R *ᵥ g) i) := fun g =>
    (gaussianPDF_prod_eq_of_norm2_eq (norm2_mulVec_of_orthogonal hR g)).symm
  rw [setLIntegral_congr_fun (hmeas hs) fun g _ => hdens g]
  exact hmp_vol.setLIntegral_comp_preimage_emb hemb (fun g => ∏ i : Fin n, gaussianPDF 0 1 (g i)) s

private lemma exists_orthogonal_first_row {n : ℕ} (hn : 1 ≤ n) (ν : Fin n → ℝ)
    (hν : norm2 ν = 1) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ,
      Rᵀ * R = 1 ∧ ∀ g : Fin n → ℝ, (R *ᵥ g) ⟨0, hn⟩ = ∑ i : Fin n, ν i * g i := by
  let i₀ : Fin n := ⟨0, hn⟩
  let v₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ν
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simpa [v₀, norm2, Real.norm_eq_abs, sq_abs] using hν
  have horth : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict (fun _ : Fin n => v₀)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    have hij : (⟨i, hi⟩ : ({i₀} : Set (Fin n))) = ⟨j, hj⟩ := Subtype.ext (hi.trans hj.symm)
    simp [hij, hv₀_norm]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) :=
    finrank_euclideanSpace
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  let R : Matrix (Fin n) (Fin n) ℝ := fun i j => b i j
  have hR_mul : R * Rᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply]
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
    simpa [dotProduct, R] using h
  refine ⟨R, mul_eq_one_comm.mp hR_mul, fun g => ?_⟩
  simp only [Matrix.mulVec, dotProduct, R]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hb0 := hb i₀ (Set.mem_singleton i₀)
  rw [hb0]

private lemma integral_abs_dot_unitDir_eq_coord0 {n : ℕ} (hn : 1 ≤ n) (ν : Fin n → ℝ)
    (hν : norm2 ν = 1) :
    ∫ g, |∑ i : Fin n, ν i * unitDir g i| ∂stdGaussianPi n =
      ∫ g, |g ⟨0, hn⟩| / norm2 g ∂stdGaussianPi n := by
  obtain ⟨R, hR, hrow⟩ := exists_orthogonal_first_row hn ν hν
  have hmp := measurePreserving_mulVec_stdGaussianPi hR
  have hcomp : ∀ g : Fin n → ℝ,
      |∑ i : Fin n, ν i * unitDir g i| = |(R *ᵥ g) ⟨0, hn⟩| / norm2 (R *ᵥ g) := by
    intro g
    rw [norm2_mulVec_of_orthogonal hR g, hrow g]
    simp only [unitDir, ← mul_div_assoc, ← Finset.sum_div, abs_div,
      abs_of_nonneg (norm2_nonneg g)]
  simp_rw [hcomp]
  have hf_meas : AEStronglyMeasurable (fun y : Fin n → ℝ => |y ⟨0, hn⟩| / norm2 y) (stdGaussianPi n) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold norm2
    fun_prop
  have hmap : Measure.map (fun g : Fin n → ℝ => R *ᵥ g) (stdGaussianPi n) = stdGaussianPi n :=
    hmp.map_eq
  exact (integral_map hmp.measurable.aemeasurable (hmap.symm ▸ hf_meas)).symm.trans (by rw [hmap])

/-! ### Section 2: 1D Gaussian, Schwinger, and Beta lintegrals -/

private lemma lintegral_schwinger {A : ℝ} (hA : 0 < A) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) * Real.exp (-A * t)) =
      ENNReal.ofReal (Real.sqrt (Real.pi / A)) := by
  have himg : (fun x : ℝ => x ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact sq_pos_of_pos hx
    · intro hy
      exact ⟨Real.sqrt y, Real.sqrt_pos.mpr hy, Real.sq_sqrt (le_of_lt hy)⟩
  have hinj : Set.InjOn (fun x : ℝ => x ^ 2) (Set.Ioi (0 : ℝ)) := fun x hx y hy hxy => by
    simp only [Set.mem_Ioi] at hx hy
    nlinarith
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ => x ^ 2) (2 * x) (Set.Ioi (0 : ℝ)) x := fun x _ => by
    simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
  have hcongr : Set.EqOn
      (fun x : ℝ => ENNReal.ofReal |2 * x| * ENNReal.ofReal ((x ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-A * x ^ 2)))
      (fun x : ℝ => ENNReal.ofReal (2 * Real.exp (-A * x ^ 2)))
      (Set.Ioi (0 : ℝ)) := by
    intro x hx
    dsimp only
    simp only [Set.mem_Ioi] at hx
    rw [abs_of_pos (by linarith), ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    have hpow : (x ^ 2) ^ (-(1 / 2 : ℝ)) = x⁻¹ := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul (le_of_lt hx)]
      norm_num
      rw [Real.rpow_neg_one]
    rw [hpow]
    field_simp
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
  have hint : IntegrableOn (fun x : ℝ => 2 * Real.exp (-A * x ^ 2)) (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr hA).const_mul 2
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun x : ℝ => 2 * Real.exp (-A * x ^ 2) :=
    ae_of_all _ fun _ => by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul, integral_gaussian_Ioi A]
  congr 1
  ring

private lemma lintegral_exp_neg_mul_sq_gaussianReal {t : ℝ} (ht : 0 < t) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-t * x ^ 2 / 2)) ∂gaussianReal 0 1 =
      ENNReal.ofReal ((1 + t) ^ (-(1 / 2 : ℝ))) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  have hcongr : ∀ x : ℝ,
      gaussianPDF 0 1 x * ENNReal.ofReal (Real.exp (-t * x ^ 2 / 2)) =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 + t) / 2) * x ^ 2)) := by
    intro x
    rw [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
    congr 1
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp only [Pi.mul_apply]
  rw [lintegral_congr hcongr]
  have hb : 0 < (1 + t) / 2 := by linarith
  have hint : Integrable (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 + t) / 2) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  have hnn : 0 ≤ᵐ[volume] fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 + t) / 2) * x ^ 2) :=
    ae_of_all _ fun _ => by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul, integral_gaussian]
  congr 1
  have h1t : 0 < 1 + t := by linarith
  rw [Real.rpow_neg (le_of_lt h1t), ← Real.sqrt_eq_rpow]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiv : Real.pi / ((1 + t) / 2) = (2 * Real.pi) / (1 + t) := by field_simp
  rw [hdiv, Real.sqrt_div (by positivity)]
  have hsq1 : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hsq2 : Real.sqrt (1 + t) ≠ 0 := Real.sqrt_ne_zero'.mpr h1t
  field_simp

private lemma lintegral_abs_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫⁻ x : ℝ, ENNReal.ofReal (|x| * Real.exp (-a * x ^ 2)) = ENNReal.ofReal (1 / a) := by
  have hpos_half : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (x * Real.exp (-a * x ^ 2)) =
      ENNReal.ofReal (1 / (2 * a)) := by
    have himg : (fun x : ℝ => a * x ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext y
      simp only [Set.mem_image, Set.mem_Ioi]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact mul_pos ha (sq_pos_of_pos hx)
      · intro hy
        refine ⟨Real.sqrt (y / a), Real.sqrt_pos.mpr (div_pos hy ha), ?_⟩
        rw [Real.sq_sqrt (le_of_lt (div_pos hy ha)), mul_div_cancel₀ _ (ne_of_gt ha)]
    have hinj : Set.InjOn (fun x : ℝ => a * x ^ 2) (Set.Ioi (0 : ℝ)) := fun x hx y hy hxy => by
      simp only [Set.mem_Ioi] at hx hy
      have hsq : x ^ 2 = y ^ 2 := mul_left_cancel₀ (ne_of_gt ha) hxy
      nlinarith
    have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun x : ℝ => a * x ^ 2) (2 * a * x) (Set.Ioi (0 : ℝ)) x := fun x _ => by
      have h : HasDerivAt (fun x : ℝ => a * x ^ 2) (a * ((2 : ℕ) * x ^ (2 - 1))) x :=
        (hasDerivAt_pow 2 x).const_mul a
      exact (h.congr_deriv (by norm_num; ring)).hasDerivWithinAt
    have hexp1 : ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-y)) = 1 := by
      have hint : IntegrableOn (fun y : ℝ => Real.exp (-y)) (Set.Ioi (0 : ℝ)) volume :=
        (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun
          (fun _ _ => by simp) measurableSet_Ioi
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun y : ℝ => Real.exp (-y) :=
        ae_of_all _ fun _ => le_of_lt (Real.exp_pos _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj] at hexp1
    have hcongr : Set.EqOn
        (fun x : ℝ => ENNReal.ofReal |2 * a * x| * ENNReal.ofReal (Real.exp (-(a * x ^ 2))))
        (fun x : ℝ => ENNReal.ofReal (2 * a) * ENNReal.ofReal (x * Real.exp (-a * x ^ 2)))
        (Set.Ioi (0 : ℝ)) := by
      intro x hx
      dsimp only
      simp only [Set.mem_Ioi] at hx
      rw [abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring_nf
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_const_mul _ (by fun_prop)] at hexp1
    have h2a_ne : ENNReal.ofReal (2 * a) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]
      linarith
    have h2a_top : ENNReal.ofReal (2 * a) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (x * Real.exp (-a * x ^ 2))
        = (ENNReal.ofReal (2 * a))⁻¹ *
            (ENNReal.ofReal (2 * a) * ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (x * Real.exp (-a * x ^ 2))) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h2a_ne h2a_top, one_mul]
      _ = (ENNReal.ofReal (2 * a))⁻¹ * 1 := by rw [hexp1]
      _ = ENNReal.ofReal (1 / (2 * a)) := by
          rw [mul_one, one_div, ENNReal.ofReal_inv_of_pos (by linarith)]
  have hIoi : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (|x| * Real.exp (-a * x ^ 2)) =
      ENNReal.ofReal (1 / (2 * a)) := by
    rw [← hpos_half]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [abs_of_pos hx]
  have hIio : ∫⁻ x in Set.Iio (0 : ℝ), ENNReal.ofReal (|x| * Real.exp (-a * x ^ 2)) =
      ENNReal.ofReal (1 / (2 * a)) := by
    have himg : (fun x : ℝ => -x) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext y
      simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
      exact ⟨fun ⟨x, hx, hxy⟩ => by linarith, fun hy => ⟨-y, by linarith, by ring⟩⟩
    have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun x : ℝ => -x) (-1) (Set.Ioi (0 : ℝ)) x := fun x _ =>
      (hasDerivAt_neg x).hasDerivWithinAt
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv
      (neg_injective.injOn)]
    simp only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul, neg_sq]
    exact hIoi
  have hsplit : ∫⁻ x : ℝ, ENNReal.ofReal (|x| * Real.exp (-a * x ^ 2)) =
      (∫⁻ x in Set.Iio (0 : ℝ), ENNReal.ofReal (|x| * Real.exp (-a * x ^ 2))) +
        ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (|x| * Real.exp (-a * x ^ 2)) := by
    rw [← lintegral_add_compl _ measurableSet_Iio, compl_Iio]
    congr 1
    exact setLIntegral_congr Ioi_ae_eq_Ici.symm
  rw [hsplit, hIio, hIoi, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

private lemma lintegral_abs_mul_exp_neg_mul_sq_gaussianReal {t : ℝ} (ht : 0 < t) :
    ∫⁻ x : ℝ, ENNReal.ofReal (|x| * Real.exp (-t * x ^ 2 / 2)) ∂gaussianReal 0 1 =
      ENNReal.ofReal (Real.sqrt (2 / Real.pi) * (1 + t) ^ (-1 : ℝ)) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  have hcongr : ∀ x : ℝ,
      gaussianPDF 0 1 x * ENNReal.ofReal (|x| * Real.exp (-t * x ^ 2 / 2)) =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) *
          ENNReal.ofReal (|x| * Real.exp (-((1 + t) / 2) * x ^ 2)) := by
    intro x
    rw [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, mul_left_comm (Real.exp _) |x|, ← Real.exp_add]
    congr 3
    ring
  simp only [Pi.mul_apply]
  rw [lintegral_congr hcongr]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_abs_mul_exp_neg_mul_sq (by linarith),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.rpow_neg_one, Real.sqrt_div (by norm_num)]
  have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) _
  have h1t : 1 + t ≠ 0 := by linarith
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsqpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  rw [h2pi]
  field_simp
  linarith [hsq2]

private lemma lintegral_beta_Ioi {n : ℕ} (hn : 2 ≤ n) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-((n : ℝ) + 1) / 2)) =
      ENNReal.ofReal (Real.sqrt Real.pi * Real.Gamma ((n : ℝ) / 2) / Real.Gamma (((n : ℝ) + 1) / 2)) := by
  let φ : ℝ → ℝ := fun u => u / (1 - u)
  have himg : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi, φ]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact div_pos hu0 (by linarith)
    · intro ht
      refine ⟨t / (1 + t), ⟨div_pos ht (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      field_simp
      ring
  have hinj : Set.InjOn φ (Set.Ioo (0 : ℝ) 1) := fun u hu v hv huv => by
    simp only [Set.mem_Ioo] at hu hv
    simp only [φ] at huv
    have h1 : 1 - u ≠ 0 := by linarith
    have h2 : 1 - v ≠ 0 := by linarith
    have hmul : u * (1 - v) = v * (1 - u) := (div_eq_div_iff h1 h2).mp huv
    linarith
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt φ (1 / (1 - u) ^ 2) (Set.Ioo (0 : ℝ) 1) u := by
    intro u hu
    simp only [Set.mem_Ioo] at hu
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have h : HasDerivAt φ ((1 * (1 - u) - u * -1) / (1 - u) ^ 2) u :=
      (hasDerivAt_id u).div h1 (by linarith)
    exact (h.congr_deriv (by ring)).hasDerivWithinAt
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
  have hcongr : Set.EqOn
      (fun u : ℝ =>
        ENNReal.ofReal |1 / (1 - u) ^ 2| *
          ENNReal.ofReal ((φ u) ^ (-(1 / 2 : ℝ)) * (1 + φ u) ^ (-((n : ℝ) + 1) / 2)))
      (fun u : ℝ =>
        ENNReal.ofReal (u ^ ((1 / 2 : ℝ) - 1) * (1 - u) ^ ((n : ℝ) / 2 - 1)))
      (Set.Ioo (0 : ℝ) 1) := by
    intro u hu
    dsimp only
    simp only [Set.mem_Ioo] at hu
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u := by linarith
    rw [abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1φ : 1 + φ u = (1 - u)⁻¹ := by
      simp only [φ]
      field_simp
      ring
    have hφ_pow : (φ u) ^ (-(1 / 2 : ℝ)) = u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ (1 / 2 : ℝ) := by
      simp only [φ]
      rw [Real.div_rpow (le_of_lt hu0) (le_of_lt h1u), div_eq_mul_inv, ← Real.rpow_neg (le_of_lt h1u)]
      norm_num
    have h1φ_pow : (1 + φ u) ^ (-((n : ℝ) + 1) / 2) = (1 - u) ^ (((n : ℝ) + 1) / 2) := by
      rw [h1φ, Real.inv_rpow (le_of_lt h1u), ← Real.rpow_neg (le_of_lt h1u)]
      congr 1
      ring
    have hsq_inv : 1 / (1 - u) ^ 2 = (1 - u) ^ (-2 : ℝ) := by
      rw [one_div, ← Real.rpow_natCast (1 - u) 2, ← Real.rpow_neg (le_of_lt h1u)]
      norm_num
    rw [hsq_inv, hφ_pow, h1φ_pow]
    have hpow_comb : (1 - u) ^ (-2 : ℝ) * ((1 - u) ^ (1 / 2 : ℝ) * (1 - u) ^ (((n : ℝ) + 1) / 2)) =
        (1 - u) ^ ((n : ℝ) / 2 - 1) := by
      rw [← Real.rpow_add h1u, ← Real.rpow_add h1u]
      congr 1
      ring
    have hu_exp : -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 := by ring
    rw [hu_exp]
    calc (1 - u) ^ (-2 : ℝ) * (u ^ ((1 / 2 : ℝ) - 1) * (1 - u) ^ (1 / 2 : ℝ) * (1 - u) ^ (((n : ℝ) + 1) / 2))
        = u ^ ((1 / 2 : ℝ) - 1) * ((1 - u) ^ (-2 : ℝ) * ((1 - u) ^ (1 / 2 : ℝ) * (1 - u) ^ (((n : ℝ) + 1) / 2))) := by
          ring
      _ = u ^ ((1 / 2 : ℝ) - 1) * (1 - u) ^ ((n : ℝ) / 2 - 1) := by rw [hpow_comb]
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr]
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) < (n : ℝ) / 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hbeta1 := ProbabilityTheory.lintegral_betaPDF_eq_one hα hβ
  rw [ProbabilityTheory.lintegral_betaPDF] at hbeta1
  have hbpos : 0 < ProbabilityTheory.beta (1 / 2) ((n : ℝ) / 2) :=
    ProbabilityTheory.beta_pos hα hβ
  have hpull : ∫⁻ u in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 / ProbabilityTheory.beta (1 / 2) ((n : ℝ) / 2) *
        u ^ ((1 / 2 : ℝ) - 1) * (1 - u) ^ ((n : ℝ) / 2 - 1)) =
      ENNReal.ofReal (1 / ProbabilityTheory.beta (1 / 2) ((n : ℝ) / 2)) *
        ∫⁻ u in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (u ^ ((1 / 2 : ℝ) - 1) * (1 - u) ^ ((n : ℝ) / 2 - 1)) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
    rw [mul_assoc, ENNReal.ofReal_mul (by positivity)]
  rw [hpull] at hbeta1
  have hinv_ne : ENNReal.ofReal (1 / ProbabilityTheory.beta (1 / 2) ((n : ℝ) / 2)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le.mpr (div_pos one_pos hbpos)
  have hmul : ∫⁻ u in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (u ^ ((1 / 2 : ℝ) - 1) * (1 - u) ^ ((n : ℝ) / 2 - 1)) =
      ENNReal.ofReal (ProbabilityTheory.beta (1 / 2) ((n : ℝ) / 2)) := by
    calc ∫⁻ u in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (u ^ ((1 / 2 : ℝ) - 1) * (1 - u) ^ ((n : ℝ) / 2 - 1))
        = ENNReal.ofReal (ProbabilityTheory.beta (1 / 2) ((n : ℝ) / 2)) *
            (ENNReal.ofReal (1 / ProbabilityTheory.beta (1 / 2) ((n : ℝ) / 2)) *
              ∫⁻ u in Set.Ioo (0 : ℝ) 1,
                ENNReal.ofReal (u ^ ((1 / 2 : ℝ) - 1) * (1 - u) ^ ((n : ℝ) / 2 - 1))) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hbpos),
            mul_one_div_cancel (ne_of_gt hbpos), ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal (ProbabilityTheory.beta (1 / 2) ((n : ℝ) / 2)) * 1 := by rw [hbeta1]
      _ = ENNReal.ofReal (ProbabilityTheory.beta (1 / 2) ((n : ℝ) / 2)) := mul_one _
  rw [hmul, ProbabilityTheory.beta, Real.Gamma_one_half_eq]
  congr 1
  have hadd : (1 / 2 : ℝ) + (n : ℝ) / 2 = ((n : ℝ) + 1) / 2 := by ring
  rw [hadd]

/-! ### Section 3: Product lintegral and fundamental direction-average identity -/

private lemma lintegral_fin_nat_prod_eq_prod {n : ℕ}
    {μ : (i : Fin n) → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    (f : (i : Fin n) → ℝ → ENNReal) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
    have hemb := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm.measurableEmbedding
    have h1 : ∫⁻ x : Fin (n + 1) → ℝ, ∏ i, f i (x i) ∂Measure.pi μ =
        ∫⁻ p : ℝ × (Fin n → ℝ), f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)
          ∂(μ 0).prod (Measure.pi fun j => μ j.succ) := by
      rw [← hmp.lintegral_comp_emb hemb]
      refine lintegral_congr fun p => ?_
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ]
    have h2 : ∫⁻ p : ℝ × (Fin n → ℝ), f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)
          ∂(μ 0).prod (Measure.pi fun j => μ j.succ) =
        (∫⁻ x : ℝ, f 0 x ∂μ 0) *
          ∫⁻ y : Fin n → ℝ, ∏ j : Fin n, f j.succ (y j) ∂Measure.pi (fun j => μ j.succ) :=
      lintegral_prod_mul (f := f 0) (g := fun y : Fin n → ℝ => ∏ j : Fin n, f j.succ (y j))
        (hf 0).aemeasurable
        (Finset.measurable_prod _ fun j _ => (hf j.succ).comp (measurable_pi_apply j)).aemeasurable
    rw [h1, h2, ih (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]

private lemma ae_norm2_pos_stdGaussianPi {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ g ∂stdGaussianPi n, 0 < norm2 g := by
  have hnull : stdGaussianPi n {g : Fin n → ℝ | g ⟨0, hn⟩ = 0} = 0 := by
    have hset : {g : Fin n → ℝ | g ⟨0, hn⟩ = 0} =
        Set.univ.pi (fun i : Fin n => if i = ⟨0, hn⟩ then ({0} : Set ℝ) else Set.univ) := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · intro h i
        split_ifs with hi
        · subst hi; exact h
        · trivial
      · intro h
        simpa using h ⟨0, hn⟩
    rw [hset, stdGaussianPi, Measure.pi_pi]
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) (by simp)
  filter_upwards [compl_mem_ae_iff.mpr hnull] with g hg
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hg
  apply Real.sqrt_pos.mpr
  refine lt_of_lt_of_le (sq_pos_of_ne_zero hg) ?_
  exact Finset.single_le_sum (f := fun i : Fin n => (g i) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨0, hn⟩ : Fin n))

private lemma integral_abs_coord0_div_norm2 {n : ℕ} (hn : 2 ≤ n) :
    ∫ g, |g ⟨0, by omega⟩| / norm2 g ∂stdGaussianPi n =
      Real.Gamma ((n : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2)) := by
  have hn1 : 1 ≤ n := by omega
  let i₀ : Fin n := ⟨0, hn1⟩
  have : IsProbabilityMeasure (stdGaussianPi n) := stdGaussianPi_isProbabilityMeasure n
  have hlint : ∫⁻ g, ENNReal.ofReal (|g i₀| / norm2 g) ∂stdGaussianPi n =
      ENNReal.ofReal (Real.Gamma ((n : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2))) := by
    have hrew : (fun g : Fin n → ℝ => ENNReal.ofReal (|g i₀| / norm2 g)) =ᵐ[stdGaussianPi n]
        fun g => ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) *
          ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) *
              ∏ i : Fin n, ENNReal.ofReal
                ((if i = i₀ then |g i| else 1) * Real.exp (-t * (g i) ^ 2 / 2)) := by
      filter_upwards [ae_norm2_pos_stdGaussianPi hn1] with g hg
      have hA : 0 < (∑ i : Fin n, (g i) ^ 2) / 2 := by
        have hsq : 0 < ∑ i : Fin n, (g i) ^ 2 := by
          rw [← norm2_sq_eq_sum_sq]
          exact sq_pos_of_pos hg
        linarith
      have hsch := lintegral_schwinger hA
      have hprod_g : ∀ t : ℝ, 0 < t →
          ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) *
            ∏ i : Fin n, ENNReal.ofReal
              ((if i = i₀ then |g i| else 1) * Real.exp (-t * (g i) ^ 2 / 2)) =
            ENNReal.ofReal |g i₀| *
              ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) * Real.exp (-((∑ i : Fin n, (g i) ^ 2) / 2) * t)) := by
        intro t ht
        rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => by split_ifs <;> positivity,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (abs_nonneg _)]
        congr 1
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ i₀),
          ← Real.exp_sum]
        have hexp : ∑ i : Fin n, -t * (g i) ^ 2 / 2 = -((∑ i : Fin n, (g i) ^ 2) / 2) * t := by
          rw [← Finset.sum_div]
          have : ∑ i : Fin n, -t * (g i) ^ 2 = (-t) * ∑ i : Fin n, (g i) ^ 2 := by
            rw [Finset.mul_sum]
          rw [this]
          ring
        rw [hexp]
        ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hprod_g, lintegral_const_mul _ (by fun_prop), hsch,
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hnorm_sq : Real.sqrt (Real.pi / ((∑ i : Fin n, (g i) ^ 2) / 2)) =
          Real.sqrt (2 * Real.pi) / norm2 g := by
        have hsum_pos : 0 < ∑ i : Fin n, (g i) ^ 2 := by
          rw [← norm2_sq_eq_sum_sq]; exact sq_pos_of_pos hg
        have : Real.pi / ((∑ i : Fin n, (g i) ^ 2) / 2) = (2 * Real.pi) / (∑ i : Fin n, (g i) ^ 2) := by
          ring
        rw [this, Real.sqrt_div (by positivity), norm2]
      rw [hnorm_sq]
      have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
      field_simp
    rw [lintegral_congr_ae hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hmeas_pair : AEMeasurable
        (Function.uncurry fun (g : Fin n → ℝ) (t : ℝ) =>
          ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) *
            ∏ i : Fin n, ENNReal.ofReal
              ((if i = i₀ then |g i| else 1) * Real.exp (-t * (g i) ^ 2 / 2)))
        ((stdGaussianPi n).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      refine Measurable.aemeasurable ?_
      change Measurable fun p : (Fin n → ℝ) × ℝ =>
        ENNReal.ofReal (p.2 ^ (-(1 / 2 : ℝ))) *
          ∏ i : Fin n, ENNReal.ofReal
            ((if i = i₀ then |p.1 i| else 1) * Real.exp (-p.2 * (p.1 i) ^ 2 / 2))
      refine Measurable.mul (by fun_prop) ?_
      refine Finset.measurable_prod _ fun i _ => ?_
      by_cases hi : i = i₀
      · simp only [hi, ↓reduceIte]
        have h1 : Measurable (fun p : (Fin n → ℝ) × ℝ => p.1 i₀) :=
          (measurable_pi_apply i₀).comp measurable_fst
        fun_prop
      · simp only [hi, ↓reduceIte, one_mul]
        have h1 : Measurable (fun p : (Fin n → ℝ) × ℝ => p.1 i) :=
          (measurable_pi_apply i).comp measurable_fst
        fun_prop
    rw [lintegral_lintegral_swap hmeas_pair]
    have hinner : Set.EqOn
        (fun t : ℝ => ∫⁻ g, ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) *
          ∏ i : Fin n, ENNReal.ofReal
            ((if i = i₀ then |g i| else 1) * Real.exp (-t * (g i) ^ 2 / 2)) ∂stdGaussianPi n)
        (fun t : ℝ => ENNReal.ofReal (Real.sqrt (2 / Real.pi)) *
          ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-((n : ℝ) + 1) / 2)))
        (Set.Ioi (0 : ℝ)) := by
      intro t ht
      dsimp only
      simp only [Set.mem_Ioi] at ht
      have hmeas_f : ∀ i : Fin n,
          Measurable (fun x : ℝ => ENNReal.ofReal ((if i = i₀ then |x| else 1) * Real.exp (-t * x ^ 2 / 2))) := by
        intro i
        by_cases hi : i = i₀ <;> simp only [hi, ↓reduceIte, one_mul] <;> fun_prop
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        stdGaussianPi, lintegral_fin_nat_prod_eq_prod _ hmeas_f]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      have hf0 : ∫⁻ x : ℝ, ENNReal.ofReal ((if i₀ = i₀ then |x| else 1) * Real.exp (-t * x ^ 2 / 2)) ∂gaussianReal 0 1 =
          ENNReal.ofReal (Real.sqrt (2 / Real.pi) * (1 + t) ^ (-1 : ℝ)) := by
        simp only [↓reduceIte]
        exact lintegral_abs_mul_exp_neg_mul_sq_gaussianReal ht
      have hfi : ∀ i ∈ Finset.univ.erase i₀,
          ∫⁻ x : ℝ, ENNReal.ofReal ((if i = i₀ then |x| else 1) * Real.exp (-t * x ^ 2 / 2)) ∂gaussianReal 0 1 =
            ENNReal.ofReal ((1 + t) ^ (-(1 / 2 : ℝ))) := by
        intro i hi
        simp only [Finset.ne_of_mem_erase hi, ↓reduceIte, one_mul]
        exact lintegral_exp_neg_mul_sq_gaussianReal ht
      rw [hf0, Finset.prod_congr rfl hfi, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h1t : 0 < 1 + t := by linarith
      have hpow_comb : (1 + t) ^ (-1 : ℝ) * ((1 + t) ^ (-(1 / 2 : ℝ))) ^ (n - 1) =
          (1 + t) ^ (-((n : ℝ) + 1) / 2) := by
        rw [← Real.rpow_natCast ((1 + t) ^ (-(1 / 2 : ℝ))) (n - 1),
          ← Real.rpow_mul (le_of_lt h1t), ← Real.rpow_add h1t,
          Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        congr 1
        ring
      calc t ^ (-(1 / 2 : ℝ)) * (Real.sqrt (2 / Real.pi) * (1 + t) ^ (-1 : ℝ) * ((1 + t) ^ (-(1 / 2 : ℝ))) ^ (n - 1))
          = Real.sqrt (2 / Real.pi) * (t ^ (-(1 / 2 : ℝ)) * ((1 + t) ^ (-1 : ℝ) * ((1 + t) ^ (-(1 / 2 : ℝ))) ^ (n - 1))) := by
            ring
        _ = Real.sqrt (2 / Real.pi) * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-((n : ℝ) + 1) / 2)) := by
            rw [hpow_comb]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner, lintegral_const_mul _ (by fun_prop),
      lintegral_beta_Ioi hn, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul (by norm_num) _
    have hdiv2pi : Real.sqrt (2 / Real.pi) = Real.sqrt 2 / Real.sqrt Real.pi :=
      Real.sqrt_div (by norm_num) _
    have hsq2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hsqpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    rw [h2pi, hdiv2pi]
    field_simp
  have hnn : 0 ≤ᵐ[stdGaussianPi n] fun g : Fin n → ℝ => |g i₀| / norm2 g :=
    ae_of_all _ fun g => div_nonneg (abs_nonneg _) (norm2_nonneg g)
  have hmeas : AEStronglyMeasurable (fun g : Fin n → ℝ => |g i₀| / norm2 g) (stdGaussianPi n) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold norm2
    fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, hlint]
  exact ENNReal.toReal_ofReal (div_nonneg
    (le_of_lt (Real.Gamma_pos_of_pos (by positivity)))
    (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt (Real.Gamma_pos_of_pos (by positivity)))))

private lemma direction_avg_general {n : ℕ} (hn : 2 ≤ n) (ν : Fin n → ℝ) (hν : norm2 ν = 1) :
    ∫ g, |∑ i : Fin n, ν i * unitDir g i| ∂stdGaussianPi n =
      Real.Gamma ((n : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2)) := by
  rw [integral_abs_dot_unitDir_eq_coord0 (by omega) ν hν]
  exact integral_abs_coord0_div_norm2 hn

private lemma gamma_factor_two :
    Real.Gamma ((2 : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((2 : ℝ) + 1) / 2)) = 2 / Real.pi := by
  have h1 : (2 : ℝ) / 2 = 1 := by norm_num
  have h32 : ((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 := by norm_num
  rw [h1, h32, Real.Gamma_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt (le_of_lt Real.pi_pos)
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hsq_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp
  linarith [hsq]

private lemma gamma_factor_three :
    Real.Gamma ((3 : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((3 : ℝ) + 1) / 2)) = 1 / 2 := by
  have h32 : (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 := by norm_num
  have h2 : ((3 : ℝ) + 1) / 2 = (1 : ℝ) + 1 := by norm_num
  rw [h32, h2, Real.Gamma_add_one (by norm_num), Real.Gamma_add_one one_ne_zero,
    Real.Gamma_one, Real.Gamma_one_half_eq]
  have hsq_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp

/-! ### Section 4: General `n`-dimensional Cauchy surface area formula -/

private lemma abs_dot_le_norm2_mul {n : ℕ} (ν u : Fin n → ℝ) :
    |∑ i : Fin n, ν i * u i| ≤ norm2 ν * norm2 u := by
  have hcs := abs_real_inner_le_norm (WithLp.toLp 2 ν) (WithLp.toLp 2 u)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hcs
  simp only [dotProduct, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] at hcs
  exact hcs

private lemma norm2_unitDir_le_one {n : ℕ} (g : Fin n → ℝ) : norm2 (unitDir g) ≤ 1 := by
  by_cases hg : norm2 g = 0
  · have h0 : unitDir g = 0 := by ext i; simp [unitDir, hg]
    rw [h0]
    simp [norm2]
  · have hpos : 0 < norm2 g := lt_of_le_of_ne (norm2_nonneg g) (Ne.symm hg)
    have hsq : norm2 (unitDir g) = 1 := by
      unfold norm2 unitDir
      simp_rw [div_pow, ← Finset.sum_div]
      rw [← norm2_sq_eq_sum_sq, div_self (pow_ne_zero 2 hg), Real.sqrt_one]
    exact le_of_eq hsq

private lemma cauchy_surface_area_general {n : ℕ} (hn : 2 ≤ n)
    (σ : Measure (Fin n → ℝ)) [IsFiniteMeasure σ] (hσ : σ {ν | norm2 ν ≠ 1} = 0) :
    ∫ g, shadowVol σ (unitDir g) ∂stdGaussianPi n =
      (Real.Gamma ((n : ℝ) / 2) / (2 * Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2))) *
        (σ Set.univ).toReal := by
  have : IsProbabilityMeasure (stdGaussianPi n) := stdGaussianPi_isProbabilityMeasure n
  simp only [shadowVol, integral_const_mul]
  have hint : Integrable (Function.uncurry fun (g ν : Fin n → ℝ) => |∑ i : Fin n, ν i * unitDir g i|)
      ((stdGaussianPi n).prod σ) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      change Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        |∑ i : Fin n, p.2 i * (p.1 i / Real.sqrt (∑ j : Fin n, (p.1 j) ^ 2))|
      have h1 : ∀ i : Fin n, Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 i) := fun i =>
        (measurable_pi_apply i).comp measurable_fst
      have h2 : ∀ i : Fin n, Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.2 i) := fun i =>
        (measurable_pi_apply i).comp measurable_snd
      fun_prop
    · have hae_σ : ∀ᵐ ν ∂σ, norm2 ν = 1 := by
        filter_upwards [compl_mem_ae_iff.mpr hσ] with ν hν
        simpa using hν
      have hae_prod : ∀ᵐ p : (Fin n → ℝ) × (Fin n → ℝ) ∂(stdGaussianPi n).prod σ, norm2 p.2 = 1 :=
        Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hae_σ
      filter_upwards [hae_prod] with p hp
      simp only [Function.uncurry, Real.norm_eq_abs, abs_abs]
      calc |∑ i : Fin n, p.2 i * unitDir p.1 i|
          ≤ norm2 p.2 * norm2 (unitDir p.1) := abs_dot_le_norm2_mul p.2 (unitDir p.1)
        _ = norm2 (unitDir p.1) := by rw [hp, one_mul]
        _ ≤ 1 := norm2_unitDir_le_one p.1
  rw [integral_integral_swap hint]
  have hae_eval : (fun ν : Fin n → ℝ => ∫ g, |∑ i : Fin n, ν i * unitDir g i| ∂stdGaussianPi n) =ᵐ[σ]
      fun _ => Real.Gamma ((n : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2)) := by
    filter_upwards [compl_mem_ae_iff.mpr hσ] with ν hν
    exact direction_avg_general hn ν (by simpa using hν)
  rw [integral_congr_ae hae_eval, integral_const, smul_eq_mul, Measure.real_def]
  ring

/-! ### Section 5: Polytope identity, direct spherical verification, and unit cube -/

private lemma polytope_shadow_eq_half_sum_abs {n m : ℕ} (A : Fin m → ℝ) (ν : Fin m → Fin n → ℝ)
    (_hA : ∀ k, 0 ≤ A k) (hclose : ∀ i, ∑ k, A k * ν k i = 0) (u : Fin n → ℝ) :
    polytopeShadow A ν u = (1 / 2) * ∑ k, A k * |∑ i, ν k i * u i| := by
  classical
  have hsum_zero : ∑ k : Fin m, A k * ∑ i : Fin n, ν k i * u i = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ∑ k : Fin m, A k * (ν k i * u i) = (∑ k : Fin m, A k * ν k i) * u i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [this, hclose i, zero_mul]
  have hterm : ∀ k : Fin m,
      (if 0 < ∑ i : Fin n, ν k i * u i then A k * ∑ i : Fin n, ν k i * u i else 0) =
        (1 / 2) * (A k * |∑ i : Fin n, ν k i * u i| + A k * ∑ i : Fin n, ν k i * u i) := by
    intro k
    split_ifs with hpos
    · rw [abs_of_pos hpos]; ring
    · rw [abs_of_nonpos (not_lt.mp hpos)]; ring
  unfold polytopeShadow
  convert_to (∑ k : Fin m,
      (1 / 2) * (A k * |∑ i : Fin n, ν k i * u i| + A k * ∑ i : Fin n, ν k i * u i)) =
    (1 / 2) * ∑ k : Fin m, A k * |∑ i : Fin n, ν k i * u i| using 1
  · refine Finset.sum_congr rfl fun k _ => hterm k
  · rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_zero, add_zero]

private lemma polytope_avg_shadow {n m : ℕ} (hn : 2 ≤ n) (A : Fin m → ℝ) (ν : Fin m → Fin n → ℝ)
    (hA : ∀ k, 0 ≤ A k) (hν : ∀ k, norm2 (ν k) = 1) (hclose : ∀ i, ∑ k, A k * ν k i = 0) :
    ∫ g, polytopeShadow A ν (unitDir g) ∂stdGaussianPi n =
      (Real.Gamma ((n : ℝ) / 2) / (2 * Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2))) *
        polytopeSurfaceArea A := by
  have : IsProbabilityMeasure (stdGaussianPi n) := stdGaussianPi_isProbabilityMeasure n
  simp_rw [polytope_shadow_eq_half_sum_abs A ν hA hclose]
  rw [integral_const_mul]
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun g : Fin n → ℝ => A k * |∑ i : Fin n, ν k i * unitDir g i|) (stdGaussianPi n) := by
    intro k _
    refine (Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_).const_mul (A k)
    · refine Measurable.aestronglyMeasurable ?_
      unfold unitDir norm2
      fun_prop
    · refine ae_of_all _ fun g => ?_
      simp only [Real.norm_eq_abs, abs_abs]
      calc |∑ i : Fin n, ν k i * unitDir g i|
          ≤ norm2 (ν k) * norm2 (unitDir g) := abs_dot_le_norm2_mul (ν k) (unitDir g)
        _ = norm2 (unitDir g) := by rw [hν k, one_mul]
        _ ≤ 1 := norm2_unitDir_le_one g
  rw [integral_finsetSum _ hint]
  simp_rw [integral_const_mul, fun k => direction_avg_general hn (ν k) (hν k)]
  rw [← Finset.sum_mul, polytopeSurfaceArea]
  ring

private lemma spherical_integral_eq_half :
    (1 / (4 * Real.pi)) *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ in (0 : ℝ)..Real.pi,
          |∑ i : Fin 3, (![0, 0, 1] : Fin 3 → ℝ) i * uSph θ φ i| * Real.sin θ = 1 / 2 := by
  have hdot : ∀ θ φ : ℝ,
      ∑ i : Fin 3, (![0, 0, 1] : Fin 3 → ℝ) i * uSph θ φ i = Real.cos θ := by
    intro θ φ
    simp [Fin.sum_univ_three, uSph]
  simp_rw [hdot]
  have hcont_abs : Continuous (fun θ : ℝ => |Real.cos θ| * Real.sin θ) := by fun_prop
  have hsplit : ∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ| * Real.sin θ =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| * Real.sin θ) +
        ∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ| * Real.sin θ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_abs.intervalIntegrable _ _) (hcont_abs.intervalIntegrable _ _)).symm
  have hfirst : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| * Real.sin θ = 1 / 2 := by
    have hcongr : Set.EqOn (fun θ => |Real.cos θ| * Real.sin θ) (fun θ => Real.cos θ * Real.sin θ)
        (Set.uIcc 0 (Real.pi / 2)) := by
      intro θ hθ
      dsimp only
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
      rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)]
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun x => -(Real.cos x) ^ 2 / 2) (Real.cos θ * Real.sin θ) θ := fun θ _ => by
      have h : HasDerivAt (fun x => -(Real.cos x) ^ 2 / 2)
          (-((2 : ℕ) * Real.cos θ ^ (2 - 1) * -Real.sin θ) / 2) θ :=
        ((Real.hasDerivAt_cos θ).pow 2).neg.div_const 2
      exact h.congr_deriv (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable _ _)]
    simp [Real.cos_pi_div_two, Real.cos_zero]
    norm_num
  have hsecond : ∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ| * Real.sin θ = 1 / 2 := by
    have hcongr : Set.EqOn (fun θ => |Real.cos θ| * Real.sin θ) (fun θ => -(Real.cos θ * Real.sin θ))
        (Set.uIcc (Real.pi / 2) Real.pi) := by
      intro θ hθ
      dsimp only
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hcos : Real.cos θ ≤ 0 := by
        have h := Real.cos_nonneg_of_mem_Icc (x := Real.pi - θ)
          ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1]⟩
        rw [Real.cos_pi_sub] at h
        linarith
      rw [abs_of_nonpos hcos]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ θ ∈ Set.uIcc (Real.pi / 2) Real.pi,
        HasDerivAt (fun x => (Real.cos x) ^ 2 / 2) (-(Real.cos θ * Real.sin θ)) θ := fun θ _ => by
      have h : HasDerivAt (fun x => (Real.cos x) ^ 2 / 2)
          (((2 : ℕ) * Real.cos θ ^ (2 - 1) * -Real.sin θ) / 2) θ :=
        ((Real.hasDerivAt_cos θ).pow 2).div_const 2
      exact h.congr_deriv (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.mul Real.continuous_sin).neg.intervalIntegrable _ _)]
    simp [Real.cos_pi_div_two, Real.cos_pi]
  have hθ : ∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ| * Real.sin θ = 1 := by
    rw [hsplit, hfirst, hsecond]
    norm_num
  simp_rw [hθ]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp
  ring

private lemma unit_cube_example :
    polytopeSurfaceArea unitCubeAreas = 6 ∧
    ∫ g, polytopeShadow unitCubeAreas unitCubeNormals (unitDir g) ∂stdGaussianPi 3 = 3 / 2 := by
  have harea : polytopeSurfaceArea unitCubeAreas = 6 := by
    simp [polytopeSurfaceArea, unitCubeAreas]
  have hA : ∀ k : Fin 6, 0 ≤ unitCubeAreas k := fun _ => by simp [unitCubeAreas]
  have hν : ∀ k : Fin 6, norm2 (unitCubeNormals k) = 1 := by
    intro k
    fin_cases k <;> simp [unitCubeNormals, norm2, Fin.sum_univ_three]
  have hclose : ∀ i : Fin 3, ∑ k : Fin 6, unitCubeAreas k * unitCubeNormals k i = 0 := by
    intro i
    fin_cases i <;> simp [unitCubeAreas, unitCubeNormals, Fin.sum_univ_six]
  have havg := polytope_avg_shadow (by omega : 2 ≤ 3) unitCubeAreas unitCubeNormals hA hν hclose
  have h3 : Real.Gamma ((3 : ℝ) / 2) / (2 * Real.sqrt Real.pi * Real.Gamma (((3 : ℝ) + 1) / 2)) = 1 / 4 := by
    have h := gamma_factor_three
    calc Real.Gamma ((3 : ℝ) / 2) / (2 * Real.sqrt Real.pi * Real.Gamma (((3 : ℝ) + 1) / 2))
        = (1 / 2) * (Real.Gamma ((3 : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((3 : ℝ) + 1) / 2))) := by
          ring
      _ = (1 / 2) * (1 / 2) := by rw [h]
      _ = 1 / 4 := by norm_num
  refine ⟨harea, ?_⟩
  rw [havg, Nat.cast_ofNat, h3, harea]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_328366.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn ν hν
    exact direction_avg_general hn ν hν
  · intro ν hν
    rw [direction_avg_general (by omega) ν hν, Nat.cast_ofNat, gamma_factor_two]
  · intro ν hν
    rw [direction_avg_general (by omega) ν hν, Nat.cast_ofNat, gamma_factor_three]
  · intro n hn σ _ hσ
    exact cauchy_surface_area_general hn σ hσ
  · intro σ _ hσ
    rw [cauchy_surface_area_general (by omega) σ hσ, Nat.cast_ofNat]
    have h3 : Real.Gamma ((3 : ℝ) / 2) / (2 * Real.sqrt Real.pi * Real.Gamma (((3 : ℝ) + 1) / 2)) = 1 / 4 := by
      calc Real.Gamma ((3 : ℝ) / 2) / (2 * Real.sqrt Real.pi * Real.Gamma (((3 : ℝ) + 1) / 2))
          = (1 / 2) * (Real.Gamma ((3 : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((3 : ℝ) + 1) / 2))) := by ring
        _ = (1 / 2) * (1 / 2) := by rw [gamma_factor_three]
        _ = 1 / 4 := by norm_num
    rw [h3]
  · intro σ _ hσ
    rw [cauchy_surface_area_general (by omega) σ hσ, Nat.cast_ofNat]
    have h2 : Real.Gamma ((2 : ℝ) / 2) / (2 * Real.sqrt Real.pi * Real.Gamma (((2 : ℝ) + 1) / 2)) = 1 / Real.pi := by
      calc Real.Gamma ((2 : ℝ) / 2) / (2 * Real.sqrt Real.pi * Real.Gamma (((2 : ℝ) + 1) / 2))
          = (1 / 2) * (Real.Gamma ((2 : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((2 : ℝ) + 1) / 2))) := by ring
        _ = (1 / 2) * (2 / Real.pi) := by rw [gamma_factor_two]
        _ = 1 / Real.pi := by ring
    rw [h2]
  · intro n m hn A ν hA hν hclose
    exact ⟨polytope_shadow_eq_half_sum_abs A ν hA hclose,
      polytope_avg_shadow hn A ν hA hν hclose⟩
  · intro m A ν hA hν hclose
    rw [polytope_avg_shadow (by omega) A ν hA hν hclose, Nat.cast_ofNat]
    have h3 : Real.Gamma ((3 : ℝ) / 2) / (2 * Real.sqrt Real.pi * Real.Gamma (((3 : ℝ) + 1) / 2)) = 1 / 4 := by
      calc Real.Gamma ((3 : ℝ) / 2) / (2 * Real.sqrt Real.pi * Real.Gamma (((3 : ℝ) + 1) / 2))
          = (1 / 2) * (Real.Gamma ((3 : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((3 : ℝ) + 1) / 2))) := by ring
        _ = (1 / 2) * (1 / 2) := by rw [gamma_factor_three]
        _ = 1 / 4 := by norm_num
    rw [h3]
  · exact spherical_integral_eq_half
  · exact unit_cube_example
