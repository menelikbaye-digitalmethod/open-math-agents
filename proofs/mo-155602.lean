import OMAStatements.S_mo_155602

namespace OMA.P_mo_155602

open Matrix

theorem pow_mulVec_eig {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) (l : ℂ) (w : Fin n → ℂ)
    (h : Z *ᵥ w = l • w) (k : ℕ) : (Z ^ k) *ᵥ w = l ^ k • w := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem exp_eig {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) (l : ℂ) (w : Fin n → ℂ)
    (h : Z *ᵥ w = l • w) : NormedSpace.exp Z *ᵥ w = Complex.exp l • w := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  have h1 : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • Z ^ k) (NormedSpace.exp Z) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) Z
  have h2 := h1.map (Matrix.mulVec.addMonoidHomLeft w)
    (by
      show Continuous fun A : Matrix (Fin n) (Fin n) ℂ => A *ᵥ w
      exact continuous_id.matrix_mulVec continuous_const)
  have h3 : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • l ^ k) (NormedSpace.exp l) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) l
  have h4 := h3.smul_const w
  rw [← Complex.exp_eq_exp_ℂ] at h4
  refine h2.unique ?_
  convert h4 using 2 with k
  simp [Matrix.mulVec.addMonoidHomLeft, smul_mulVec, pow_mulVec_eig Z l w h, smul_smul]

theorem eq_of_halves {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ k : ℕ, NormedSpace.exp ((((2 : ℂ) ^ k)⁻¹) • X) = NormedSpace.exp ((((2 : ℂ) ^ k)⁻¹) • Y)) :
    X = Y := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  have hs : HasStrictFDerivAt (NormedSpace.exp : Matrix (Fin n) (Fin n) ℂ → _)
      ((ContinuousLinearEquiv.refl ℂ (Matrix (Fin n) (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ)) 0 :=
    hasStrictFDerivAt_exp_zero
  have hl := hs.eventually_left_inverse
  have hc : Filter.Tendsto (fun k : ℕ => ((2 : ℂ) ^ k)⁻¹) Filter.atTop (nhds 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (2 : ℂ)⁻¹) (by norm_num)
    simpa [inv_pow] using this
  have hX : Filter.Tendsto (fun k : ℕ => (((2 : ℂ) ^ k)⁻¹) • X) Filter.atTop (nhds 0) := by
    simpa using hc.smul_const X
  have hY : Filter.Tendsto (fun k : ℕ => (((2 : ℂ) ^ k)⁻¹) • Y) Filter.atTop (nhds 0) := by
    simpa using hc.smul_const Y
  obtain ⟨k, hk1, hk2⟩ := ((hX.eventually hl).and (hY.eventually hl)).exists
  have e : (((2 : ℂ) ^ k)⁻¹) • X = (((2 : ℂ) ^ k)⁻¹) • Y := by
    rw [← hk1, ← hk2, h k]
  exact smul_right_injective _ (inv_ne_zero (pow_ne_zero _ two_ne_zero)) e

theorem eig_of_exp {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (v : Fin n → ℂ) (hv : v ≠ 0)
    (h : NormedSpace.exp Z *ᵥ v = μ • v) :
    ∃ l : ℂ, ∃ w : Fin n → ℂ, w ≠ 0 ∧ Z *ᵥ w = l • w ∧ Complex.exp l = μ := by
  let E : Submodule ℂ (Fin n → ℂ) := Module.End.eigenspace (Matrix.toLin' (NormedSpace.exp Z)) μ
  have hmem : ∀ w : Fin n → ℂ, w ∈ E ↔ NormedSpace.exp Z *ᵥ w = μ • w := by
    intro w
    simp [E]
  have hcomm : Z * NormedSpace.exp Z = NormedSpace.exp Z * Z := (Commute.refl Z).exp_right
  have hinv : ∀ w ∈ E, Matrix.toLin' Z w ∈ E := by
    intro w hw
    rw [hmem] at hw ⊢
    rw [Matrix.toLin'_apply, mulVec_mulVec, ← hcomm, ← mulVec_mulVec, hw, mulVec_smul]
  have hnt : Nontrivial E := ⟨⟨⟨v, (hmem v).2 h⟩, 0, fun e => hv (congrArg Subtype.val e)⟩⟩
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue ((Matrix.toLin' Z).restrict hinv)
  obtain ⟨w, hw⟩ := hl.exists_hasEigenvector
  have hw1 : Z *ᵥ (w : Fin n → ℂ) = l • (w : Fin n → ℂ) := by
    have := congrArg Subtype.val hw.apply_eq_smul
    simpa using this
  have hw0 : (w : Fin n → ℂ) ≠ 0 := fun e => hw.2 (Subtype.ext e)
  refine ⟨l, w, hw0, hw1, ?_⟩
  have h1 := exp_eig Z l w hw1
  have h2 := (hmem w).1 w.2
  rw [h2] at h1
  by_contra hne
  have h3 : (μ - Complex.exp l) • (w : Fin n → ℂ) = 0 := by rw [sub_smul, h1, sub_self]
  rcases smul_eq_zero.1 h3 with h4 | h4
  · exact hne (sub_eq_zero.1 h4).symm
  · exact hw0 h4

theorem semiconj_aeval {n : ℕ} (B C D : Matrix (Fin n) (Fin n) ℂ) (h : B * D = D * C)
    (p : Polynomial ℂ) : Polynomial.aeval B p * D = D * Polynomial.aeval C p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_mul, mul_add, hp, hq]
  | monomial k a =>
    have hk : B ^ k * D = D * C ^ k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, ← pow_succ]
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, mul_assoc, hk, ← mul_assoc,
      ← mul_assoc, Algebra.commutes]

theorem eig_of_det {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (r : ℂ)
    (h : (Matrix.scalar (Fin n) r - B).det = 0) : ∃ v : Fin n → ℂ, v ≠ 0 ∧ B *ᵥ v = r • v := by
  obtain ⟨v, hv, hv2⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine ⟨v, hv, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at hv2
  rw [← hv2]
  ext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

theorem eig_of_spec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (r : ℂ) (h : r ∈ spectrum ℂ B) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ B *ᵥ v = r • v := by
  apply eig_of_det
  by_contra hne
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det] at h
  exact h (Ne.isUnit hne)

theorem sqrt_unique {n : ℕ} (B C : Matrix (Fin n) (Fin n) ℂ)
    (hB : ∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 → B *ᵥ v = μ • v → 0 < μ.re)
    (hC : ∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 → C *ᵥ v = μ • v → 0 < μ.re)
    (h : B * B = C * C) : B = C := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · ext i
    exact isEmptyElim i
  have hD : B * (B - C) = (B - C) * (-C) := by
    rw [mul_sub, sub_mul, mul_neg, mul_neg, h]
    abel
  have hp := semiconj_aeval B (-C) (B - C) hD (-C).charpoly
  rw [Matrix.aeval_self_charpoly, mul_zero] at hp
  have hu : IsUnit (Polynomial.aeval B (-C).charpoly) := by
    by_contra hnu
    have h0 := spectrum.zero_mem_iff (R := ℂ).2 hnu
    rw [spectrum.map_polynomial_aeval_of_degree_pos B _ (by
      rw [Matrix.charpoly_degree_eq_dim]
      exact_mod_cast Fintype.card_pos)] at h0
    obtain ⟨r, hr, hr0⟩ := h0
    obtain ⟨v, hv, hv2⟩ := eig_of_spec B r hr
    have hr1 := hB r v hv hv2
    have hr2 : (Matrix.scalar (Fin n) (-r) - C).det = 0 := by
      have e : Matrix.scalar (Fin n) (-r) - C = -(Matrix.scalar (Fin n) r - (-C)) := by
        rw [map_neg]
        abel
      have hr3 : (Matrix.scalar (Fin n) r - (-C)).det = 0 := by
        rw [← Matrix.eval_charpoly]
        exact hr0
      rw [e, Matrix.det_neg, hr3, mul_zero]
    obtain ⟨w, hw, hw2⟩ := eig_of_det C (-r) hr2
    have hr4 := hC (-r) w hw hw2
    rw [Complex.neg_re] at hr4
    linarith
  exact sub_eq_zero.1 (hu.mul_right_eq_zero.1 hp)

theorem re_pos_of_small {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : ∀ (l : ℂ) (v : Fin n → ℂ), v ≠ 0 → X *ᵥ v = l • v → |l.im| ≤ 1) (k : ℕ)
    (μ : ℂ) (v : Fin n → ℂ) (hv : v ≠ 0)
    (h : NormedSpace.exp ((((2 : ℂ) ^ (k + 1))⁻¹) • X) *ᵥ v = μ • v) : 0 < μ.re := by
  obtain ⟨l, w, hw, hw2, rfl⟩ := eig_of_exp _ μ v hv h
  have h2 : X *ᵥ w = ((2 : ℂ) ^ (k + 1) * l) • w := by
    rw [smul_mulVec] at hw2
    rw [mul_smul, ← hw2, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]
  have h3 := hX _ w hw h2
  have e : ((2 : ℂ) ^ (k + 1) * l).im = (2 : ℝ) ^ (k + 1) * l.im := by
    have : ((2 : ℂ) ^ (k + 1)) = (((2 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.im_ofReal_mul]
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k + 1))] at h3
  have h4 : (2 : ℝ) ≤ 2 ^ (k + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h5 : |l.im| ≤ 1 / 2 := by nlinarith [abs_nonneg l.im]
  rw [Complex.exp_re]
  have hpi := Real.pi_gt_three
  have h6 := abs_le.1 h5
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

theorem halves {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ)
    (hX : ∀ (l : ℂ) (v : Fin n → ℂ), v ≠ 0 → X *ᵥ v = l • v → |l.im| ≤ 1)
    (hY : ∀ (l : ℂ) (v : Fin n → ℂ), v ≠ 0 → Y *ᵥ v = l • v → |l.im| ≤ 1)
    (h : NormedSpace.exp X = NormedSpace.exp Y) (k : ℕ) :
    NormedSpace.exp ((((2 : ℂ) ^ k)⁻¹) • X) = NormedSpace.exp ((((2 : ℂ) ^ k)⁻¹) • Y) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have key : ∀ Z : Matrix (Fin n) (Fin n) ℂ,
        NormedSpace.exp ((((2 : ℂ) ^ (k + 1))⁻¹) • Z) * NormedSpace.exp ((((2 : ℂ) ^ (k + 1))⁻¹) • Z)
          = NormedSpace.exp ((((2 : ℂ) ^ k)⁻¹) • Z) := by
      intro Z
      rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
      congr 2
      field_simp
      ring
    apply sqrt_unique _ _ (re_pos_of_small X hX k) (re_pos_of_small Y hY k)
    rw [key, key, ih]

theorem im_bound {n : ℕ} (K P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P) (c : ℝ)
    (hc : ∀ i j, |K i j| ≤ c) (l : ℂ) (v : Fin n → ℂ) (hv : v ≠ 0)
    (h : (Complex.ofRealHom.mapMatrix (K + P)) *ᵥ v = l • v) : |l.im| ≤ c * n := by
  have hre : ∀ i, ∑ j, (K i j + P i j) * (v j).re = l.re * (v i).re - l.im * (v i).im := by
    intro i
    have := congrArg Complex.re (congrFun h i)
    simpa [Matrix.mulVec, dotProduct, Complex.mul_re] using this
  have him : ∀ i, ∑ j, (K i j + P i j) * (v j).im = l.re * (v i).im + l.im * (v i).re := by
    intro i
    have := congrArg Complex.im (congrFun h i)
    simpa [Matrix.mulVec, dotProduct, Complex.mul_im] using this
  have hP0 : ∑ i, ∑ j, P i j * ((v i).re * (v j).im - (v i).im * (v j).re) = 0 := by
    have e : ∑ i, ∑ j, P i j * ((v i).re * (v j).im - (v i).im * (v j).re)
        = -∑ i, ∑ j, P i j * ((v i).re * (v j).im - (v i).im * (v j).re) := by
      calc ∑ i, ∑ j, P i j * ((v i).re * (v j).im - (v i).im * (v j).re)
          = ∑ j, ∑ i, P i j * ((v i).re * (v j).im - (v i).im * (v j).re) := Finset.sum_comm
        _ = -∑ i, ∑ j, P i j * ((v i).re * (v j).im - (v i).im * (v j).re) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have := congrFun (congrFun hP i) j
          rw [Matrix.transpose_apply] at this
          rw [this]
          ring
    linarith
  have hid : l.im * ∑ i, ((v i).re ^ 2 + (v i).im ^ 2)
      = ∑ i, ∑ j, K i j * ((v i).re * (v j).im - (v i).im * (v j).re) := by
    have e1 : l.im * ∑ i, ((v i).re ^ 2 + (v i).im ^ 2)
        = ∑ i, ∑ j, (K i j + P i j) * ((v i).re * (v j).im - (v i).im * (v j).re) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e2 : ∑ j, (K i j + P i j) * ((v i).re * (v j).im - (v i).im * (v j).re)
          = (v i).re * ∑ j, (K i j + P i j) * (v j).im
            - (v i).im * ∑ j, (K i j + P i j) * (v j).re := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [e2, hre, him]
      ring
    rw [e1, ← add_zero (∑ i, ∑ j, K i j * ((v i).re * (v j).im - (v i).im * (v j).re)), ← hP0,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hbd : |∑ i, ∑ j, K i j * ((v i).re * (v j).im - (v i).im * (v j).re)|
      ≤ c * n * ∑ i, ((v i).re ^ 2 + (v i).im ^ 2) := by
    have hterm : ∀ i j, |K i j * ((v i).re * (v j).im - (v i).im * (v j).re)|
        ≤ c / 2 * ((v i).re ^ 2 + (v i).im ^ 2) + c / 2 * ((v j).re ^ 2 + (v j).im ^ 2) := by
      intro i j
      have h1 : |(v i).re * (v j).im - (v i).im * (v j).re|
          ≤ ((v i).re ^ 2 + (v i).im ^ 2 + ((v j).re ^ 2 + (v j).im ^ 2)) / 2 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg ((v i).re - (v j).im), sq_nonneg ((v i).re + (v j).im),
          sq_nonneg ((v i).im - (v j).re), sq_nonneg ((v i).im + (v j).re)]
      rw [abs_mul]
      calc |K i j| * |(v i).re * (v j).im - (v i).im * (v j).re|
          ≤ c * (((v i).re ^ 2 + (v i).im ^ 2 + ((v j).re ^ 2 + (v j).im ^ 2)) / 2) :=
            mul_le_mul (hc i j) h1 (abs_nonneg _) ((abs_nonneg _).trans (hc i j))
        _ = _ := by ring
    calc |∑ i, ∑ j, K i j * ((v i).re * (v j).im - (v i).im * (v j).re)|
        ≤ ∑ i, |∑ j, K i j * ((v i).re * (v j).im - (v i).im * (v j).re)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |K i j * ((v i).re * (v j).im - (v i).im * (v j).re)| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, (c / 2 * ((v i).re ^ 2 + (v i).im ^ 2)
            + c / 2 * ((v j).re ^ 2 + (v j).im ^ 2)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = c * n * ∑ i, ((v i).re ^ 2 + (v i).im ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            ← Finset.mul_sum, nsmul_eq_mul]
          ring
  have hN : 0 < ∑ i, ((v i).re ^ 2 + (v i).im ^ 2) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    have hi' : 0 < (v i).re ^ 2 + (v i).im ^ 2 := by
      have := Complex.normSq_pos.2 hi
      rw [Complex.normSq_apply] at this
      nlinarith
    exact lt_of_lt_of_le hi' (Finset.single_le_sum (f := fun i => (v i).re ^ 2 + (v i).im ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i))
  rw [← hid, abs_mul, abs_of_pos hN] at hbd
  exact le_of_mul_le_mul_right hbd hN

end OMA.P_mo_155602

theorem OMA.solution : type_of% @OMA.S_mo_155602.main := by
  intro n g _ _
  refine ⟨{K | ∀ i j, |K i j| < 1 / ((n : ℝ) + 1)} ∩ OMA.S_mo_155602.kPart g,
    Set.inter_subset_right, ⟨_, ?_, rfl⟩, ⟨?_, g.zero_mem, by simp⟩, ?_⟩
  · have : {K : Matrix (Fin n) (Fin n) ℝ | ∀ i j, |K i j| < 1 / ((n : ℝ) + 1)}
        = ⋂ i, ⋂ j, {K | |K i j| < 1 / ((n : ℝ) + 1)} := by
      ext K
      simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_abs.comp (continuous_id.matrix_elem i j)) continuous_const
  · intro i j
    simp
    positivity
  · intro X₁ hX₁ Y₁ hY₁ X₂ hX₂ Y₂ hY₂ h
    have hs : ∀ (X Y : Matrix (Fin n) (Fin n) ℝ),
        X ∈ {K : Matrix (Fin n) (Fin n) ℝ | ∀ i j, |K i j| < 1 / ((n : ℝ) + 1)} →
        Y ∈ OMA.S_mo_155602.pPart g → ∀ (l : ℂ) (v : Fin n → ℂ), v ≠ 0 →
        Matrix.mulVec (Complex.ofRealHom.mapMatrix (X + Y)) v = l • v → |l.im| ≤ 1 := by
      intro X Y hX hY l v hv hl
      have h1 := OMA.P_mo_155602.im_bound X Y hY.2 (1 / ((n : ℝ) + 1))
        (fun i j => (hX i j).le) l v hv hl
      have h2 : 1 / ((n : ℝ) + 1) * n ≤ 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
        linarith
      linarith
    have hcont : Continuous (Complex.ofRealHom.mapMatrix :
        Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ) :=
      Continuous.matrix_map continuous_id Complex.continuous_ofReal
    have he : NormedSpace.exp (Complex.ofRealHom.mapMatrix (X₁ + Y₁))
        = NormedSpace.exp (Complex.ofRealHom.mapMatrix (X₂ + Y₂)) := by
      let _ : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
      let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
      let _ : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
      let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
      have hcs : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := FiniteDimensional.complete ℝ _
      have hm : ∀ Z : Matrix (Fin n) (Fin n) ℝ, Complex.ofRealHom.mapMatrix (NormedSpace.exp Z)
          = NormedSpace.exp (Complex.ofRealHom.mapMatrix Z) :=
        fun Z => NormedSpace.map_exp (Complex.ofRealHom.mapMatrix :
          Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ) hcont Z
      rw [← hm, ← hm, h]
    have hc := OMA.P_mo_155602.eq_of_halves _ _
      (OMA.P_mo_155602.halves _ _ (hs X₁ Y₁ hX₁.1 hY₁) (hs X₂ Y₂ hX₂.1 hY₂) he)
    have e : X₁ + Y₁ = X₂ + Y₂ := by
      ext i j
      have := congrFun (congrFun hc i) j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
        Complex.ofRealHom_eq_coe] at this
      exact_mod_cast this
    have e2 := congrArg Matrix.transpose e
    rw [Matrix.transpose_add, Matrix.transpose_add, hX₁.2.2, hX₂.2.2, hY₁.2, hY₂.2] at e2
    have e3 : X₁ = X₂ := by
      ext i j
      have a1 := congrFun (congrFun e i) j
      have a2 := congrFun (congrFun e2 i) j
      simp only [Matrix.add_apply, Matrix.neg_apply] at a1 a2
      linarith
    refine ⟨e3, ?_⟩
    rw [e3] at e
    exact add_left_cancel e
