import OMAStatements.S_mo_229725

open Matrix MeasureTheory OMA.S_mo_229725
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder ENNReal

private theorem hessian_pos {n : ℕ} (ω : ℂ) (σ : Fin n → ℝ) (ε : ℝ)
    (J : Matrix (Fin n) (Fin n) ℝ) (hε : 0 < ε) : (hessian ω σ ε J).PosDef := by
  unfold hessian
  let X := ω • (1 : Matrix (Fin n) (Fin n) ℂ) - J.map Complex.ofReal * colScale σ
  change (Xᴴ * X + (ε : ℂ) • 1).PosDef
  have hd : ((ε : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosDef := by
    change (ε • (1 : Matrix (Fin n) (Fin n) ℂ)).PosDef
    exact Matrix.PosDef.smul Matrix.PosDef.one hε
  exact Matrix.PosDef.posSemidef_add (Matrix.posSemidef_conjTranspose_mul_self X) hd

private theorem det_euclidean {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    T.toEuclideanLin.det = T.det := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

private theorem measure_transform {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.det ≠ 0) :
    (volume : Measure (EuclideanSpace ℂ (Fin n))).map T.toEuclideanLin =
      ENNReal.ofReal (Complex.normSq T.det)⁻¹ • volume := by
  let F := T.toEuclideanLin.restrictScalars ℝ
  have hF : F.det = Complex.normSq T.det := by
    change (T.toEuclideanLin.restrictScalars ℝ).det = _
    rw [LinearMap.det_restrictScalars, det_euclidean, Algebra.norm_complex_eq]
    rfl
  have hpos : 0 < Complex.normSq T.det := Complex.normSq_pos.mpr hT
  have hn : F.det ≠ 0 := by rw [hF]; exact hpos.ne'
  have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (EuclideanSpace ℂ (Fin n))) hn
  rw [hF, abs_of_pos (inv_pos.mpr hpos)] at hm
  exact hm

private theorem integral_transform {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.det ≠ 0)
    (f : EuclideanSpace ℂ (Fin n) → ℝ) (hf : AEStronglyMeasurable f volume) :
    (∫ z : EuclideanSpace ℂ (Fin n), f (T.toEuclideanLin z)) =
      (Complex.normSq T.det)⁻¹ * ∫ y, f y := by
  have hm := measure_transform T hT
  have hmeas : Measurable T.toEuclideanLin := T.toEuclideanLin.continuous_of_finiteDimensional.measurable
  rw [← integral_map hmeas.aemeasurable (by rw [hm]; exact hf.smul_measure _),
    hm, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (Complex.normSq_nonneg _))]
  rfl

private theorem gram_form {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    (star z ⬝ᵥ ((Tᴴ * T) *ᵥ z)).re =
      ∑ i, Complex.normSq ((T *ᵥ z) i) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have h : star z ᵥ* Tᴴ = star (T *ᵥ z) := by
    simpa using (Matrix.star_mulVec T z).symm
  rw [h, dotProduct]
  change Complex.reAddGroupHom (∑ i, star (T *ᵥ z) i * (T *ᵥ z) i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (conj ((T *ᵥ z) i) * (T *ᵥ z) i).re = _
  rw [← Complex.normSq_eq_conj_mul_self]
  rfl

private theorem determinant_integral {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.PosDef) :
    complexIntegral K = (K.det.re)⁻¹ := by
  obtain ⟨T, hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hK.posSemidef.nonneg
  change K = Tᴴ * T at hT
  have hKdet : K.det ≠ 0 := hK.det_pos.ne'
  have hTd : T.det ≠ 0 := by
    rw [hT, Matrix.det_mul] at hKdet
    exact right_ne_zero_of_mul hKdet
  have hdet : K.det.re = Complex.normSq T.det := by
    rw [hT, Matrix.det_mul, Matrix.det_conjTranspose]
    change (conj T.det * T.det).re = _
    rw [← Complex.normSq_eq_conj_mul_self]
    rfl
  rw [complexIntegral, hdet]
  have hfun (z : EuclideanSpace ℂ (Fin n)) :
      Real.exp (-(star (WithLp.ofLp z) ⬝ᵥ (K *ᵥ WithLp.ofLp z)).re) =
        Real.exp (-‖T.toEuclideanLin z‖ ^ 2) := by
    rw [hT, gram_form, EuclideanSpace.norm_sq_eq]
    simp only [← Complex.normSq_eq_norm_sq]
    rfl
  simp_rw [hfun]
  rw [integral_transform T hTd (fun z => Real.exp (-‖z‖ ^ 2)) (by fun_prop)]
  have hg := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℂ (Fin n))
    (b := 1) zero_lt_one
  have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
      Complex.finrank_real_complex, finrank_euclideanSpace, Fintype.card_fin]
  rw [hfin, show ((2 * n : ℕ) : ℝ) / 2 = (n : ℝ) by push_cast; ring] at hg
  simp only [neg_mul, one_mul, div_one, Real.rpow_natCast] at hg
  rw [hg]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ Real.pi_ne_zero)

private theorem col_scale_det {n : ℕ} (σ : Fin n → ℝ) (hσ : ∀ i, σ i ≠ 0) :
    (colScale σ).det ≠ 0 ∧ (Complex.normSq (colScale σ).det)⁻¹ = ∏ i, (σ i ^ 2)⁻¹ := by
  have hD : (colScale σ).det = ∏ i, (σ i : ℂ) := Matrix.det_diagonal
  rw [hD]
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast hσ i), ?_⟩
  rw [map_prod, Finset.prod_inv_distrib]
  simp only [Complex.normSq_ofReal, pow_two]

private theorem col_scale_integral {n : ℕ} (σ : Fin n → ℝ)
    (f : EuclideanSpace ℂ (Fin n) → ℝ) (hσ : ∀ i, σ i ≠ 0) (hf : AEStronglyMeasurable f volume) :
    (∫ z, f ((colScale σ).toEuclideanLin z)) = (∏ i, (σ i ^ 2)⁻¹) * ∫ y, f y := by
  rcases col_scale_det σ hσ with ⟨hn, hd⟩
  rw [integral_transform _ hn f hf, hd]

private theorem log_jensen {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf₀ : ∀ᵐ x ∂μ, 0 < f x)
    (hf : Integrable f μ) (hl : Integrable (fun x => Real.log (f x)) μ) :
    (∫ x, Real.log (f x) ∂μ) ≤ Real.log (∫ x, f x ∂μ) ∧
    ((∫ x, Real.log (f x) ∂μ) = Real.log (∫ x, f x ∂μ) ↔
      f =ᵐ[μ] fun _ => ∫ x, f x ∂μ) := by
  let m := ∫ x, f x ∂μ
  have hfNonneg : 0 ≤ᵐ[μ] f := hf₀.mono fun _ hx => hx.le
  have hm : 0 < m := by
    by_contra! h
    have hz : (∫ x, f x ∂μ) = 0 := le_antisymm h (integral_nonneg_of_ae hfNonneg)
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hfNonneg hf).1 hz
    have hfalse : ∀ᵐ _ ∂μ, False := (hf₀.and hzero).mono fun x hx =>
      hx.1.ne' hx.2
    exact (NeZero.ne μ) (by simpa using hfalse)
  have hTan : ∀ᵐ x ∂μ, Real.log (f x) ≤ Real.log m + (f x / m - 1) := by
    filter_upwards [hf₀] with x hx
    have h := Real.log_le_sub_one_of_pos (div_pos hx hm)
    rw [Real.log_div hx.ne' hm.ne'] at h
    linarith
  let g : Ω → ℝ := fun x => Real.log m + (f x / m - 1)
  have hi : Integrable (fun x => f x / m - 1) μ :=
    (hf.div_const m).sub (integrable_const _)
  have hg : Integrable g μ := (integrable_const _).add hi
  have hInt : (∫ x, g x ∂μ) = Real.log m := by
    calc
      _ = (∫ _ : Ω, Real.log m ∂μ) + ∫ x, (f x / m - 1) ∂μ :=
        integral_add (integrable_const _) hi
      _ = Real.log m := by
        have hd : (∫ x, (f x / m - 1) ∂μ) =
            (∫ x, f x / m ∂μ) - ∫ _ : Ω, (1 : ℝ) ∂μ :=
          integral_sub (hf.div_const m) (integrable_const _)
        rw [hd, integral_div, integral_const, integral_const]
        simp [m, div_self hm.ne']
  change (∫ x, Real.log (f x) ∂μ) ≤ Real.log m ∧
    ((∫ x, Real.log (f x) ∂μ) = Real.log m ↔ f =ᵐ[μ] fun _ => m)
  rw [← hInt]
  refine ⟨integral_mono_ae hl hg hTan, ?_⟩
  rw [integral_eq_iff_of_ae_le hl hg hTan]
  constructor
  · intro h
    filter_upwards [h, hf₀] with x hx hpos
    by_contra hn
    have h := Real.log_lt_sub_one_of_pos (div_pos hpos hm)
      (fun he => hn ((div_eq_one_iff_eq hm.ne').mp he))
    rw [Real.log_div hpos.ne' hm.ne'] at h
    change Real.log (f x) = Real.log m + (f x / m - 1) at hx
    linarith
  · intro h
    filter_upwards [h] with x hx
    change f x = m at hx
    simp [g, hx, div_self hm.ne']

private def pairRe (u v : ℂ) : ℝ := (conj u * v).re

private theorem pair_swap (u v : ℂ) : pairRe u v = pairRe v u := by
  simp only [pairRe, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem pair_smul_left (r : ℝ) (u v : ℂ) :
    pairRe ((r : ℂ) * u) v = r * pairRe u v := by
  simp only [pairRe, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem pair_smul_right (r : ℝ) (u v : ℂ) :
    pairRe u ((r : ℂ) * v) = r * pairRe u v := by
  rw [pair_swap, pair_smul_left, pair_swap v u]

private theorem pair_sum_right {n : ℕ} (u : ℂ) (v : Fin n → ℂ) :
    pairRe u (∑ j, v j) = ∑ j, pairRe u (v j) := by
  rw [pairRe, Finset.mul_sum]
  exact map_sum Complex.reAddGroupHom _ _

private theorem pair_sum_left {n : ℕ} (u : Fin n → ℂ) (v : ℂ) :
    pairRe (∑ i, u i) v = ∑ i, pairRe (u i) v := by
  rw [pair_swap, pair_sum_right]
  exact Finset.sum_congr rfl fun i _ => pair_swap v (u i)

private theorem pair_self (u : ℂ) : pairRe u u = Complex.normSq u := by
  rw [pairRe, ← Complex.normSq_eq_conj_mul_self]
  rfl

private theorem row_norm {n : ℕ} (v : ℂ) (r : Fin n → ℝ) (y : Fin n → ℂ) :
    Complex.normSq (v - ∑ j, (r j : ℂ) * y j) =
      Complex.normSq v + (∑ i, ∑ j, r i * pairRe (y i) (y j) * r j) -
        2 * ∑ j, r j * pairRe v (y j) := by
  rw [Complex.normSq_sub, ← pair_self (∑ j, (r j : ℂ) * y j), pair_sum_left]
  have hcross : (v * conj (∑ j, (r j : ℂ) * y j)).re = pairRe v (∑ j, (r j : ℂ) * y j) := by
    rw [mul_comm]
    exact pair_swap _ _
  rw [hcross, pair_sum_right v]
  have hgram :
      (∑ i, pairRe ((r i : ℂ) * y i) (∑ j, (r j : ℂ) * y j)) =
        ∑ i, ∑ j, r i * pairRe (y i) (y j) * r j := by
    simp_rw [pair_sum_right, pair_smul_left, pair_smul_right]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hgram]
  simp only [pair_smul_right]

private theorem regularized_form {n : ℕ} (ω : ℂ) (σ : Fin n → ℝ) (ε : ℝ)
    (J : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℂ) :
    (star z ⬝ᵥ (hessian ω σ ε J *ᵥ z)).re =
      ∑ i, (Complex.normSq (ω * z i - ∑ j, (J i j : ℂ) * ((σ j : ℂ) * z j)) +
        ε * Complex.normSq (z i)) := by
  let X := ω • (1 : Matrix (Fin n) (Fin n) ℂ) - J.map Complex.ofReal * colScale σ
  have hx (i : Fin n) : (X *ᵥ z) i =
      ω * z i - ∑ j, (J i j : ℂ) * ((σ j : ℂ) * z j) := by
    simp only [X, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, colScale]
    congr 1
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Matrix.mul_diagonal, Matrix.map_apply, mul_assoc]
  have hεz : (star z ⬝ᵥ ((ε : ℂ) • z)).re = ∑ i, ε * Complex.normSq (z i) := by
    rw [dotProduct]
    change Complex.reAddGroupHom (∑ i, star z i * ((ε : ℂ) • z) i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      change pairRe (z i) ((ε : ℂ) * z i) = _
      rw [pair_smul_right, pair_self]
  change (star z ⬝ᵥ ((Xᴴ * X + (ε : ℂ) • 1) *ᵥ z)).re = _
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    Complex.add_re, gram_form, hεz, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [hx]

private theorem diagonal_row {n : ℕ} (r : Fin n → ℝ) :
    (∑ i, ∑ j, r i * (if i = j then 1 else 0) * r j) = ∑ i, r i ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp [pow_two]

private theorem row_quadratic {n : ℕ} (y : Fin n → ℂ) (r : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) :
    (n : ℝ) / 2 * (∑ i, ∑ j, r i * A y i j * r j) =
      (n : ℝ) / 2 * (∑ i, r i ^ 2) + ∑ i, ∑ j, r i * pairRe (y i) (y j) * r j := by
  have hterm (i j : Fin n) : (n : ℝ) / 2 * (r i * A y i j * r j) =
      (n : ℝ) / 2 * (r i * (if i = j then 1 else 0) * r j) +
        r i * pairRe (y i) (y j) * r j := by
    unfold A pairRe
    field_simp [hn]
  simp_rw [Finset.mul_sum, hterm, Finset.sum_add_distrib]

  have heq : (∑ i, ∑ j, (n : ℝ) / 2 * (r i * (if i = j then 1 else 0) * r j)) =
      (n : ℝ) / 2 * (∑ i, ∑ j, r i * (if i = j then 1 else 0) * r j) := by
    simp_rw [Finset.mul_sum]
  rw [heq, diagonal_row, Finset.mul_sum]

private theorem scaled_base (ω z : ℂ) (σ ε : ℝ) (hσ : σ ≠ 0) :
    (Complex.normSq ω / σ ^ 2 + ε / σ ^ 2) * Complex.normSq ((σ : ℂ) * z) =
      Complex.normSq (ω * z) + ε * Complex.normSq z := by
  rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_mul]
  field_simp [hσ]

private theorem scaled_linear {n : ℕ} (ω : ℂ) (σ : Fin n → ℝ) (z : Fin n → ℂ)
    (k j : Fin n) (hn : (n : ℝ) ≠ 0) (hσ : σ k ≠ 0) :
    (n : ℝ) * B ω σ (fun i => (σ i : ℂ) * z i) k j =
      2 * pairRe (ω * z k) ((σ j : ℂ) * z j) := by
  change (n : ℝ) * (2 * pairRe (ω * ((σ k : ℂ) * z k)) ((σ j : ℂ) * z j) /
    (σ k * (n : ℝ))) = _
  rw [← mul_assoc, mul_comm ω (σ k : ℂ), mul_assoc, pair_smul_left]
  field_simp [hn, hσ]

private theorem expansion {n : ℕ} (ω : ℂ) (σ : Fin n → ℝ) (ε : ℝ)
    (J : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℂ) (hn : n ≠ 0) (hσ : ∀ i, σ i ≠ 0) :
    let y : Fin n → ℂ := fun i => (σ i : ℂ) * z i
    (n : ℝ) * Q ω σ ε J y =
      (star z ⬝ᵥ (hessian ω σ ε J *ᵥ z)).re + (n : ℝ) / 2 * ∑ i, ∑ j, (J i j) ^ 2 := by
  let y : Fin n → ℂ := fun i => (σ i : ℂ) * z i
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  change (n : ℝ) * Q ω σ ε J y = _
  have hq : (n : ℝ) * ((∑ k, ∑ i, ∑ j, J k i * A y i j * J k j) / 2) =
      (∑ k, (n : ℝ) / 2 * (∑ j, (J k j) ^ 2)) +
        ∑ k, ∑ i, ∑ j, J k i * pairRe (y i) (y j) * J k j := by
    calc
      _ = (n : ℝ) / 2 * (∑ k, ∑ i, ∑ j, J k i * A y i j * J k j) := by ring
      _ = _ := by
        rw [Finset.mul_sum]
        simp_rw [row_quadratic y (J _) hnr, Finset.sum_add_distrib]
  have hl : (n : ℝ) * (∑ k, ∑ j, B ω σ y k j * J k j) =
      ∑ k, 2 * ∑ j, J k j * pairRe (ω * z k) (y j) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, scaled_linear ω σ z k j hnr (hσ k)]
    change 2 * pairRe (ω * z k) (y j) * J k j = _
    ring
  have hb (i : Fin n) : (Complex.normSq ω / σ i ^ 2 + ε / σ i ^ 2) * Complex.normSq (y i) =
      Complex.normSq (ω * z i) + ε * Complex.normSq (z i) :=
    scaled_base ω (z i) (σ i) ε (hσ i)
  rw [Q, mul_sub, mul_add, mul_div_cancel₀ _ hnr, hq, hl, regularized_form]
  simp_rw [hb, row_norm]
  dsimp only [y]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  ring

private theorem averaging_formula {n : ℕ} (ω : ℂ) (σ : Fin n → ℝ) (ε : ℝ)
    (hn : n ≠ 0) (hσ : ∀ i, σ i ≠ 0) :
    (∫⁻ J : Fin n → Fin n → ℝ, matrixWeight J *
      ∫⁻ z : EuclideanSpace ℂ (Fin n), ENNReal.ofReal (Real.exp
        (-(star (WithLp.ofLp z) ⬝ᵥ (hessian ω σ ε J *ᵥ WithLp.ofLp z)).re))) =
      ENNReal.ofReal (∏ i, (σ i ^ 2)⁻¹) * ∫⁻ y, hatWeight ω σ ε y := by
  let c := (Real.sqrt ((n : ℝ) / (2 * Real.pi))) ^ (n * n)
  let D := (colScale σ).toEuclideanLin
  let H : (Fin n → Fin n → ℝ) × EuclideanSpace ℂ (Fin n) → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (c * Real.exp (-(n : ℝ) * Q ω σ ε p.1 (WithLp.ofLp p.2)))
  have hDmeas : Measurable D := D.continuous_of_finiteDimensional.measurable
  have hH : Measurable H := by
    unfold H Q A B
    apply ENNReal.measurable_ofReal.comp
    exact Continuous.measurable (by fun_prop)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hD (z : EuclideanSpace ℂ (Fin n)) :
      WithLp.ofLp (D z) = fun i => (σ i : ℂ) * WithLp.ofLp z i := by
    ext i
    change ((colScale σ) *ᵥ WithLp.ofLp z) i = _
    rw [colScale, Matrix.mulVec_diagonal]
  have hpoint (J : Fin n → Fin n → ℝ) (z : EuclideanSpace ℂ (Fin n)) :
      matrixWeight J * ENNReal.ofReal (Real.exp
        (-(star (WithLp.ofLp z) ⬝ᵥ (hessian ω σ ε J *ᵥ WithLp.ofLp z)).re)) = H (J, D z) := by
    unfold matrixWeight H
    change ENNReal.ofReal (c * Real.exp (-(n : ℝ) / 2 * ∑ i, ∑ j, (J i j) ^ 2)) * _ = _
    rw [← ENNReal.ofReal_mul (mul_nonneg hc (Real.exp_pos _).le), mul_assoc, ← Real.exp_add, hD]
    congr 2
    apply congrArg Real.exp
    dsimp only
    have hex := expansion ω σ ε J (WithLp.ofLp z) hn hσ
    dsimp only at hex
    linarith
  rcases col_scale_det σ hσ with ⟨hd0, hd⟩
  have hmap : (volume : Measure (EuclideanSpace ℂ (Fin n))).map D =
      ENNReal.ofReal (∏ i, (σ i ^ 2)⁻¹) • volume := by
    exact (measure_transform (colScale σ) hd0).trans (by rw [hd])
  have hSection (J : Fin n → Fin n → ℝ) : Measurable fun y => H (J,y) :=
    hH.comp (measurable_const.prodMk measurable_id)
  calc
    _ = ∫⁻ J, ∫⁻ z, H (J, D z) := by
      apply lintegral_congr
      intro J
      rw [← lintegral_const_mul' _ _ (by simp [matrixWeight])]
      exact lintegral_congr (hpoint J)
    _ = ∫⁻ J, (ENNReal.ofReal (∏ i, (σ i ^ 2)⁻¹)) * ∫⁻ y, H (J,y) := by
      apply lintegral_congr
      intro J
      rw [← lintegral_map (hSection J) hDmeas, hmap, lintegral_smul_measure]
      rfl
    _ = _ := by
      rw [lintegral_const_mul _ hH.lintegral_prod_right]
      rw [lintegral_lintegral_swap (f := fun J y => H (J,y)) hH.aemeasurable]
      rfl

theorem OMA.solution : type_of% @OMA.S_mo_229725.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ h
    exact hessian_pos _ _ _ _ h
  · intro _ _ h
    exact determinant_integral _ h
  · intro _ _ _ _ _ _ hn hσ
    exact expansion _ _ _ _ _ hn hσ
  · intro _ _ _ hσ hf
    exact col_scale_integral _ _ hσ hf
  · intro _ _ _ _ hn hσ
    exact averaging_formula _ _ _ hn hσ
  · intro _ _ _ _ _ h₀ hf hl
    exact log_jensen _ _ h₀ hf hl
