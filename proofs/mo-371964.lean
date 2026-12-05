import OMAStatements.S_mo_371964

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Topology ENNReal NNReal MatrixOrder

private lemma map_symm_withDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    (e : α ≃ᵐ β) (he : μ.map e = ν)
    {w : β → ℝ≥0∞} (hw : Measurable w) :
    (ν.withDensity w).map e.symm = μ.withDensity (w ∘ e) := by
  ext s hs
  rw [Measure.map_apply e.symm.measurable hs, withDensity_apply' _ (e.symm ⁻¹' s),
    withDensity_apply' _ s, ← he, setLIntegral_map _ hw e.measurable]
  · simp [Set.preimage_preimage]
  · exact e.symm.measurable hs

private lemma gaussian2D_eq_withDensity :
    Measure.pi (fun _ : Fin 2 => gaussianReal 0 1) =
      (volume : Measure (Fin 2 → ℝ)).withDensity
        (fun y => ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(y 0 ^ 2 + y 1 ^ 2) / 2))) := by
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  have hpi : (Measure.pi fun _ : Fin 2 => gaussianReal 0 1).map e =
      (gaussianReal 0 1).prod (gaussianReal 0 1) :=
    (measurePreserving_piFinTwo (fun _ : Fin 2 => gaussianReal 0 1)).map_eq
  have hvol : (volume : Measure (Fin 2 → ℝ)).map e = volume.prod volume :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).map_eq
  have hprod : (gaussianReal 0 1).prod (gaussianReal 0 1) =
      (volume.prod volume).withDensity
        (fun p : ℝ × ℝ => gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1)]
  have hmap : Measure.pi (fun _ : Fin 2 => gaussianReal 0 1) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map e.symm := by
    rw [← hpi, Measure.map_map e.symm.measurable e.measurable]
    simp
  rw [hmap, hprod, map_symm_withDensity e hvol (by fun_prop)]
  congr 1
  ext y
  simp only [Function.comp_apply, e, MeasurableEquiv.piFinTwo_apply, gaussianPDF, gaussianPDFReal,
    NNReal.coe_one, mul_one, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hsq : √(2 * Real.pi) * √(2 * Real.pi) = 2 * Real.pi := Real.mul_self_sqrt (by positivity)
  calc
    (√(2 * Real.pi))⁻¹ * Real.exp (-y 0 ^ 2 / 2) *
        ((√(2 * Real.pi))⁻¹ * Real.exp (-y 1 ^ 2 / 2))
        = (√(2 * Real.pi) * √(2 * Real.pi))⁻¹ *
            (Real.exp (-y 0 ^ 2 / 2) * Real.exp (-y 1 ^ 2 / 2)) := by ring
    _ = (2 * Real.pi)⁻¹ * Real.exp (-(y 0 ^ 2 + y 1 ^ 2) / 2) := by
          rw [hsq, ← Real.exp_add]
          ring_nf

private lemma integral_gaussian_precision
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hFm : Measurable F)
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef)
    (hInt : Integrable F (multivariateGaussian 0 P⁻¹))
    (hEq : ∫ x, F x ∂(multivariateGaussian 0 P⁻¹) = P⁻¹.det) :
    Integrable (fun x : Fin 2 → ℝ => Real.exp (-(x ⬝ᵥ P *ᵥ x) / 2) * F (WithLp.toLp 2 x)) volume ∧
      ∫ x : Fin 2 → ℝ, Real.exp (-(x ⬝ᵥ P *ᵥ x) / 2) * F (WithLp.toLp 2 x) ∂volume =
        2 * Real.pi / (P.det * √P.det) := by
  let C := P⁻¹
  have hC : C.PosDef := hP.inv
  let B := CFC.sqrt C
  have hBdet_eq : B.det = √C.det := by
    rw [show B.det = RCLike.sqrt C.det from hC.posSemidef.det_sqrt,
      RCLike.sqrt_of_nonneg hC.posSemidef.det_nonneg]
    rfl
  have hCdet_pos : 0 < C.det := hC.det_pos
  have hPdet_pos : 0 < P.det := hP.det_pos
  have hBdet_pos : 0 < B.det := hBdet_eq ▸ Real.sqrt_pos.mpr hCdet_pos
  have hBdet_ne : B.det ≠ 0 := hBdet_pos.ne'
  have hBinv : B⁻¹ = CFC.sqrt P := by
    rw [show B⁻¹ = CFC.sqrt C⁻¹ from hC.posSemidef.inv_sqrt]
    congr 1
    exact Matrix.nonsing_inv_nonsing_inv P hPdet_pos.ne'.isUnit
  have hBinv_symm : (B⁻¹)ᵀ = B⁻¹ := by
    have hs : star (CFC.sqrt P) = CFC.sqrt P := (CFC.sqrt_nonneg P).isSelfAdjoint
    simpa [hBinv, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hs
  have hBinv_sq : B⁻¹ * B⁻¹ = P := by
    rw [hBinv, ← sq]
    exact CFC.sq_sqrt P
  have hB_inv_mulVec : ∀ y : Fin 2 → ℝ, B⁻¹ *ᵥ (B *ᵥ y) = y := by
    intro y
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hBdet_ne.isUnit, Matrix.one_mulVec]
  let g : (Fin 2 → ℝ) → ℝ := fun y => F (WithLp.toLp 2 y)
  have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
    WithLp.measurable_toLp 2 (Fin 2 → ℝ)
  have hg_meas : Measurable g := hFm.comp htoLp_meas
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' B
  have hT_meas : Measurable T := T.continuous_of_finiteDimensional.measurable
  let μ₀ := Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)
  have hmg : multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) C =
      (μ₀.map T).map (WithLp.toLp 2) := by
    rw [multivariateGaussian, ← map_pi_eq_stdGaussian,
      Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map htoLp_meas hT_meas]
    congr 1
    ext y
    simp [T, toEuclideanCLM_toLp, B]
  let w : (Fin 2 → ℝ) → ℝ := fun y => (2 * Real.pi)⁻¹ * Real.exp (-(y 0 ^ 2 + y 1 ^ 2) / 2)
  have hw_nonneg : ∀ y, 0 ≤ w y := fun y => by positivity
  have hw_meas : Measurable w := by fun_prop
  have hμ₀ : μ₀ = (volume : Measure (Fin 2 → ℝ)).withDensity (fun y => ENNReal.ofReal (w y)) :=
    gaussian2D_eq_withDensity
  have hInt1 : Integrable (fun y => g (T y)) μ₀ := by
    have h1 : Integrable F ((μ₀.map T).map (WithLp.toLp 2)) := hmg ▸ hInt
    have h2 : Integrable g (μ₀.map T) :=
      (integrable_map_measure h1.aestronglyMeasurable htoLp_meas.aemeasurable).mp h1
    exact (integrable_map_measure h2.aestronglyMeasurable hT_meas.aemeasurable).mp h2
  have hInt2 : Integrable (fun y => w y * g (T y)) volume := by
    rw [hμ₀] at hInt1
    have := (integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (ae_of_all _ fun y => ENNReal.ofReal_lt_top)).mp hInt1
    simpa [ENNReal.toReal_ofReal (hw_nonneg _), smul_eq_mul] using this
  have hmap_vol : Measure.map T (volume : Measure (Fin 2 → ℝ)) =
      ENNReal.ofReal |(B.det)⁻¹| • volume :=
    Real.map_matrix_volume_pi_eq_smul_volume_pi hBdet_ne
  let hfn : (Fin 2 → ℝ) → ℝ := fun x => w (B⁻¹ *ᵥ x) * g x
  have hfn_meas : Measurable hfn :=
    (hw_meas.comp (Matrix.toLin' B⁻¹).continuous_of_finiteDimensional.measurable).mul hg_meas
  have hfn_comp : (fun y => hfn (T y)) = fun y => w y * g (T y) := by
    ext y
    simp only [hfn, T, Matrix.toLin'_apply, hB_inv_mulVec]
  have hInt_map : Integrable hfn (Measure.map T volume) := by
    rw [integrable_map_measure hfn_meas.aestronglyMeasurable hT_meas.aemeasurable]
    change Integrable (fun y => hfn (T y)) volume
    rw [hfn_comp]
    exact hInt2
  have hInt_vol : Integrable hfn volume := by
    rw [hmap_vol] at hInt_map
    exact (integrable_smul_measure (by simp [hBdet_ne]) ENNReal.ofReal_ne_top).mp hInt_map
  have hfn_eq : hfn = fun x => (2 * Real.pi)⁻¹ * (Real.exp (-(x ⬝ᵥ P *ᵥ x) / 2) * g x) := by
    ext x
    simp only [hfn, w]
    have hquad : (B⁻¹ *ᵥ x) 0 ^ 2 + (B⁻¹ *ᵥ x) 1 ^ 2 = x ⬝ᵥ P *ᵥ x := by
      have hdot : (B⁻¹ *ᵥ x) 0 ^ 2 + (B⁻¹ *ᵥ x) 1 ^ 2 = (B⁻¹ *ᵥ x) ⬝ᵥ (B⁻¹ *ᵥ x) := by
        simp [dotProduct, Fin.sum_univ_two, sq]
      calc (B⁻¹ *ᵥ x) 0 ^ 2 + (B⁻¹ *ᵥ x) 1 ^ 2
          = (B⁻¹ *ᵥ x) ⬝ᵥ (B⁻¹ *ᵥ x) := hdot
        _ = (x ᵥ* (B⁻¹)ᵀ) ⬝ᵥ (B⁻¹ *ᵥ x) := by rw [Matrix.vecMul_transpose]
        _ = (x ᵥ* B⁻¹) ⬝ᵥ (B⁻¹ *ᵥ x) := by rw [hBinv_symm]
        _ = x ⬝ᵥ (B⁻¹ *ᵥ (B⁻¹ *ᵥ x)) := (Matrix.dotProduct_mulVec x B⁻¹ (B⁻¹ *ᵥ x)).symm
        _ = x ⬝ᵥ ((B⁻¹ * B⁻¹) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
        _ = x ⬝ᵥ P *ᵥ x := by rw [hBinv_sq]
    rw [hquad]
    ring
  have hInt_final :
      Integrable (fun x : Fin 2 → ℝ => Real.exp (-(x ⬝ᵥ P *ᵥ x) / 2) * g x) volume := by
    rw [hfn_eq] at hInt_vol
    simpa [inv_inv, mul_assoc] using hInt_vol.const_mul (2 * Real.pi)
  refine ⟨hInt_final, ?_⟩
  have hint_chain : ∫ x, F x ∂(multivariateGaussian 0 C) = |(B.det)⁻¹| * ∫ x, hfn x ∂volume := by
    rw [hmg, integral_map htoLp_meas.aemeasurable hFm.aestronglyMeasurable,
      integral_map hT_meas.aemeasurable hg_meas.aestronglyMeasurable]
    change ∫ y, g (T y) ∂μ₀ = _
    rw [hμ₀, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hw_nonneg _), smul_eq_mul, ← hfn_comp]
    rw [← integral_map hT_meas.aemeasurable hfn_meas.aestronglyMeasurable, hmap_vol,
      integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  have hBinv_det : |(B.det)⁻¹| = √P.det := by
    rw [abs_of_pos (inv_pos.mpr hBdet_pos), hBdet_eq]
    simp [C, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [hEq, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hBinv_det, hfn_eq] at hint_chain
  simp_rw [integral_const_mul] at hint_chain
  have hsqrt_ne : √P.det ≠ 0 := (Real.sqrt_pos.mpr hPdet_pos).ne'
  field_simp [hsqrt_ne, hPdet_pos.ne', Real.pi_ne_zero] at hint_chain ⊢
  linarith

private lemma exp_symm_diff_nonneg (y : ℝ) : 0 ≤ Real.exp y + Real.exp (-y) - 2 := by
  have h : 0 ≤ (Real.exp (y / 2) - Real.exp (-y / 2)) ^ 2 := sq_nonneg _
  have he : (Real.exp (y / 2) - Real.exp (-y / 2)) ^ 2 = Real.exp y + Real.exp (-y) - 2 := by
    rw [sub_sq, sq, sq, ← Real.exp_add, ← Real.exp_add]
    have hp : y / 2 + y / 2 = y := by ring
    have hn : -y / 2 + -y / 2 = -y := by ring
    have he2 : -y / 2 = -(y / 2) := by ring
    rw [hp, hn, he2, Real.exp_neg, mul_assoc 2, mul_inv_cancel₀ (Real.exp_ne_zero _)]
    ring
  linarith

private lemma exp_symm_diff_le (y : ℝ) :
    Real.exp y + Real.exp (-y) - 2 ≤ 2 * y ^ 2 * Real.exp |y| := by
  suffices h : ∀ z : ℝ, 0 ≤ z → Real.exp z + Real.exp (-z) - 2 ≤ 2 * z ^ 2 * Real.exp z by
    rcases le_total 0 y with hy | hy
    · simpa [abs_of_nonneg hy] using h y hy
    · have := h (-y) (neg_nonneg.mpr hy)
      simpa [abs_of_nonpos hy, add_comm] using this
  intro z hz
  have h1 : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
  have h2 : (1 + z) * (1 - z) ≤ (1 + z) * Real.exp (-z) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : (1 - z ^ 2) * Real.exp z ≤ 1 + z := by
    have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos z).le
    rw [Real.exp_neg, mul_assoc (1 + z) (Real.exp z)⁻¹ (Real.exp z),
      inv_mul_cancel₀ (Real.exp_ne_zero z), mul_one] at this
    linarith
  have h4 : Real.exp z - 1 - z ≤ z ^ 2 * Real.exp z := by linarith
  have h5 : Real.exp (-z) ≤ (1 + z)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp z])
  have h6 : Real.exp (-z) - 1 + z ≤ z ^ 2 := by
    have hinv : (1 + z)⁻¹ - 1 + z = z ^ 2 * (1 + z)⁻¹ := by
      field_simp [show 1 + z ≠ 0 by linarith]; ring
    have hle : z ^ 2 * (1 + z)⁻¹ ≤ z ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (by linarith)) (sq_nonneg z)
    linarith
  have h7 : z ^ 2 ≤ z ^ 2 * Real.exp z :=
    le_mul_of_one_le_right (sq_nonneg z) (Real.one_le_exp hz)
  linarith

private lemma exp_symm_diff_tendsto (a : ℝ) :
    Tendsto (fun t : ℝ => (Real.exp (t * a) + Real.exp (-(t * a)) - 2) / t ^ 2)
      (𝓝[>] 0) (𝓝 (a ^ 2)) := by
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |(Real.exp (t * a) + Real.exp (-(t * a)) - 2) / t ^ 2 - a ^ 2| ≤ 4 / 9 * |a| ^ 3 * |t| := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), |t * a| ≤ 1 := by
      refine Metric.eventually_nhds_iff.mpr ⟨(|a| + 1)⁻¹, by positivity, fun t ht => ?_⟩
      rw [Real.dist_eq, sub_zero] at ht
      rw [abs_mul]
      nlinarith [abs_nonneg t, abs_nonneg a, mul_inv_cancel₀ (show |a| + 1 ≠ 0 by positivity)]
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with t ht ht_pos
    have hpos := Real.exp_bound (x := t * a) ht (n := 3) (by decide)
    have hneg := Real.exp_bound (x := -(t * a)) (by simpa [abs_neg] using ht) (n := 3) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat,
      Nat.succ_eq_add_one] at hpos hneg
    norm_num at hpos hneg
    have ht_ne : t ≠ 0 := (Set.mem_Ioi.mp ht_pos).ne'
    have hcomb : |Real.exp (t * a) + Real.exp (-(t * a)) - 2 - (t * a) ^ 2| ≤
        4 / 9 * |t * a| ^ 3 := by
      have htri : |Real.exp (t * a) + Real.exp (-(t * a)) - 2 - (t * a) ^ 2| ≤
          |Real.exp (t * a) - (1 + t * a + (t * a) ^ 2 / 2)| +
            |Real.exp (-(t * a)) - (1 + -(t * a) + (t * a) ^ 2 / 2)| := by
        calc |Real.exp (t * a) + Real.exp (-(t * a)) - 2 - (t * a) ^ 2|
            = |(Real.exp (t * a) - (1 + t * a + (t * a) ^ 2 / 2)) +
                (Real.exp (-(t * a)) - (1 + -(t * a) + (t * a) ^ 2 / 2))| := by
              congr 1; ring
          _ ≤ _ := abs_add_le _ _
      rw [abs_mul]
      linarith [htri, hpos, hneg]
    have hdiv : (Real.exp (t * a) + Real.exp (-(t * a)) - 2) / t ^ 2 - a ^ 2 =
        (Real.exp (t * a) + Real.exp (-(t * a)) - 2 - (t * a) ^ 2) / t ^ 2 := by
      field_simp [ht_ne]
    rw [hdiv, abs_div, abs_sq, div_le_iff₀ (sq_pos_of_ne_zero ht_ne)]
    calc |Real.exp (t * a) + Real.exp (-(t * a)) - 2 - (t * a) ^ 2|
        ≤ 4 / 9 * |t * a| ^ 3 := hcomb
      _ = 4 / 9 * |a| ^ 3 * |t| * t ^ 2 := by rw [abs_mul, mul_pow, ← sq_abs t]; ring
  have hlim : Tendsto (fun t : ℝ => 4 / 9 * |a| ^ 3 * |t|) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => 4 / 9 * |a| ^ 3 * |t|) := by fun_prop
    convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simp
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hlim)

private lemma posDef_two_by_two {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro x hx
    have hsum : (x.sum fun i xi => x.sum fun j xj => star xi * !![a, b; b, c] i j * xj) =
        a * (x 0) ^ 2 + 2 * b * x 0 * x 1 + c * (x 1) ^ 2 := by
      simp [Finsupp.sum_fintype, Fin.sum_univ_two]
      ring
    rw [hsum]
    have hsq : a * (a * (x 0) ^ 2 + 2 * b * x 0 * x 1 + c * (x 1) ^ 2) =
        (a * x 0 + b * x 1) ^ 2 + (a * c - b ^ 2) * (x 1) ^ 2 := by ring
    have hpos : 0 < (a * x 0 + b * x 1) ^ 2 + (a * c - b ^ 2) * (x 1) ^ 2 := by
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := fun h0 => hx (by ext i; fin_cases i <;> simp [h0, hx1])
        simp [hx1]
        positivity
      · positivity
    nlinarith [sq_nonneg (a * x 0 + b * x 1)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371964.main) := by
  rintro ⟨F, hFm, hF⟩
  let g : (Fin 2 → ℝ) → ℝ := fun x => F (WithLp.toLp 2 x)
  have hg_meas : Measurable g := hFm.comp (WithLp.measurable_toLp 2 (Fin 2 → ℝ))
  have hP_int_eq : ∀ {P : Matrix (Fin 2) (Fin 2) ℝ}, P.PosDef →
      Integrable (fun x : Fin 2 → ℝ => Real.exp (-(x ⬝ᵥ P *ᵥ x) / 2) * g x) volume ∧
        ∫ x : Fin 2 → ℝ, Real.exp (-(x ⬝ᵥ P *ᵥ x) / 2) * g x ∂volume =
          2 * Real.pi / (P.det * √P.det) := by
    intro P hP
    obtain ⟨h1, h2⟩ := hF P⁻¹ hP.inv
    exact integral_gaussian_precision hFm hP h1 h2
  let P0 : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 0, 1 / 2]
  have hP0 : P0.PosDef := posDef_two_by_two (by norm_num) (by norm_num)
  have hdom_int : Integrable (fun x : Fin 2 → ℝ =>
      192 * (Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / 4) * |g x|)) volume := by
    have h0 := (hP_int_eq hP0).1
    have h0eq : (fun x : Fin 2 → ℝ => |Real.exp (-(x ⬝ᵥ P0 *ᵥ x) / 2) * g x|) =
        fun x : Fin 2 → ℝ => Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / 4) * |g x| := by
      ext x
      have hq : x ⬝ᵥ P0 *ᵥ x = (x 0 ^ 2 + x 1 ^ 2) / 2 := by
        simp [P0, dotProduct, mulVec, Fin.sum_univ_two]; ring
      rw [hq, abs_mul, abs_of_pos (Real.exp_pos _)]
      congr 1; ring
    exact (h0eq ▸ h0.norm).const_mul 192
  let Q1 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 + t, 0; 0, 1 + t]
  let Q2 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 + t, 0; 0, 1 - t]
  let Q3 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, t; t, 1]
  have hQ1 : ∀ t : ℝ, |t| ≤ 1 / 4 → (Q1 t).PosDef := fun t ht => by
    obtain ⟨ht1, ht2⟩ := abs_le.mp ht
    exact posDef_two_by_two (by linarith) (by nlinarith)
  have hQ2 : ∀ t : ℝ, |t| ≤ 1 / 4 → (Q2 t).PosDef := fun t ht => by
    obtain ⟨ht1, ht2⟩ := abs_le.mp ht
    exact posDef_two_by_two (by linarith) (by nlinarith)
  have hQ3 : ∀ t : ℝ, |t| ≤ 1 / 4 → (Q3 t).PosDef := fun t ht => by
    obtain ⟨ht1, ht2⟩ := abs_le.mp ht
    exact posDef_two_by_two (by norm_num) (by nlinarith)
  have hI : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  let u (x : Fin 2 → ℝ) : ℝ := (x 0 ^ 2 + x 1 ^ 2) / 2
  let v (x : Fin 2 → ℝ) : ℝ := (x 0 ^ 2 - x 1 ^ 2) / 2
  let w (x : Fin 2 → ℝ) : ℝ := x 0 * x 1
  let H (t : ℝ) (x : Fin 2 → ℝ) : ℝ :=
    g x * Real.exp (-u x) *
      ((Real.exp (t * u x) + Real.exp (-(t * u x)) - 2) -
       (Real.exp (t * v x) + Real.exp (-(t * v x)) - 2) -
       (Real.exp (t * w x) + Real.exp (-(t * w x)) - 2)) / t ^ 2
  let LHS (t : ℝ) : ℝ :=
    2 * Real.pi * (((1 + t) ^ 3)⁻¹ + ((1 - t) ^ 3)⁻¹ - 2 -
      4 * (((1 - t ^ 2) * √(1 - t ^ 2))⁻¹ - 1)) / t ^ 2
  have h_eq_on : ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) (1 / 4) →
      ∫ x, H t x ∂volume = LHS t := by
    intro t ⟨ht0, ht4⟩
    have hta : |t| ≤ 1 / 4 := by rw [abs_of_pos ht0]; exact ht4
    have htna : |-t| ≤ 1 / 4 := by rwa [abs_neg]
    have i1p := hP_int_eq (hQ1 t hta)
    have i1m := hP_int_eq (hQ1 (-t) htna)
    have i2p := hP_int_eq (hQ2 t hta)
    have i2m := hP_int_eq (hQ2 (-t) htna)
    have i3p := hP_int_eq (hQ3 t hta)
    have i3m := hP_int_eq (hQ3 (-t) htna)
    have i0 := hP_int_eq hI
    have hH_eq : H t = fun x => (t ^ 2)⁻¹ *
        ((Real.exp (-(x ⬝ᵥ Q1 t *ᵥ x) / 2) * g x +
          Real.exp (-(x ⬝ᵥ Q1 (-t) *ᵥ x) / 2) * g x) -
         (Real.exp (-(x ⬝ᵥ Q2 t *ᵥ x) / 2) * g x +
          Real.exp (-(x ⬝ᵥ Q2 (-t) *ᵥ x) / 2) * g x) -
         (Real.exp (-(x ⬝ᵥ Q3 t *ᵥ x) / 2) * g x +
          Real.exp (-(x ⬝ᵥ Q3 (-t) *ᵥ x) / 2) * g x) +
          2 * (Real.exp (-(x ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) / 2) * g x)) := by
      ext x
      have hq1 : ∀ s : ℝ, -(x ⬝ᵥ Q1 s *ᵥ x) / 2 = -u x + -(s * u x) := fun s => by
        simp [Q1, u, dotProduct, mulVec, Fin.sum_univ_two]; ring
      have hq2 : ∀ s : ℝ, -(x ⬝ᵥ Q2 s *ᵥ x) / 2 = -u x + -(s * v x) := fun s => by
        simp [Q2, u, v, dotProduct, mulVec, Fin.sum_univ_two]; ring
      have hq3 : ∀ s : ℝ, -(x ⬝ᵥ Q3 s *ᵥ x) / 2 = -u x + -(s * w x) := fun s => by
        simp [Q3, u, w, dotProduct, mulVec, Fin.sum_univ_two]; ring
      have hq0 : -(x ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) / 2 = -u x := by
        simp [u, dotProduct, mulVec, Fin.sum_univ_two]; ring
      simp_rw [hq1, hq2, hq3, hq0, Real.exp_add]
      simp only [neg_mul, neg_neg, H]
      ring
    rw [hH_eq, integral_const_mul]
    rw [integral_add]
    · rw [integral_sub]
      · rw [integral_sub]
        · rw [integral_add, integral_add, integral_add,
            integral_const_mul, i1p.2, i1m.2, i2p.2, i2m.2, i3p.2, i3m.2, i0.2]
          · have hd1p : (Q1 t).det = (1 + t) ^ 2 := by simp [Q1, Matrix.det_fin_two]; ring
            have hd1m : (Q1 (-t)).det = (1 - t) ^ 2 := by simp [Q1, Matrix.det_fin_two]; ring
            have hd2p : (Q2 t).det = 1 - t ^ 2 := by simp [Q2, Matrix.det_fin_two]; ring
            have hd2m : (Q2 (-t)).det = 1 - t ^ 2 := by simp [Q2, Matrix.det_fin_two]; ring
            have hd3p : (Q3 t).det = 1 - t ^ 2 := by simp [Q3, Matrix.det_fin_two]; ring
            have hd3m : (Q3 (-t)).det = 1 - t ^ 2 := by simp [Q3, Matrix.det_fin_two]; ring
            have hd0 : (1 : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := Matrix.det_one
            rw [hd1p, hd1m, hd2p, hd2m, hd3p, hd3m, hd0,
              Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith), Real.sqrt_one]
            simp only [LHS]
            ring_nf
          · exact i3p.1
          · exact i3m.1
          · exact i2p.1
          · exact i2m.1
          · exact i1p.1
          · exact i1m.1
        · exact i1p.1.add i1m.1
        · exact i2p.1.add i2m.1
      · exact (i1p.1.add i1m.1).sub (i2p.1.add i2m.1)
      · exact i3p.1.add i3m.1
    · exact ((i1p.1.add i1m.1).sub (i2p.1.add i2m.1)).sub (i3p.1.add i3m.1)
    · exact i0.1.const_mul 2
  have h_nhds : Set.Ioc (0 : ℝ) (1 / 4) ∈ 𝓝[>] (0 : ℝ) :=
    Ioc_mem_nhdsGT (by norm_num)
  have hLHS_lim : Tendsto LHS (𝓝[>] 0) (𝓝 (12 * Real.pi)) := by
    let g1 (t : ℝ) : ℝ := (12 - 6 * t ^ 2 + 2 * t ^ 4) / ((1 + t) ^ 3 * (1 - t) ^ 3)
    let g2 (t : ℝ) : ℝ :=
      4 * ((1 + √(1 - t ^ 2) + (√(1 - t ^ 2)) ^ 2) /
        ((√(1 - t ^ 2)) ^ 3 * (1 + √(1 - t ^ 2))))
    have hg1 : Tendsto g1 (𝓝[>] 0) (𝓝 12) := by
      have hc : ContinuousAt g1 0 := ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
      convert hc.tendsto.mono_left nhdsWithin_le_nhds using 1
      norm_num [g1]
    have hg2 : Tendsto g2 (𝓝[>] 0) (𝓝 6) := by
      have hden : (√(1 - (0 : ℝ) ^ 2)) ^ 3 * (1 + √(1 - (0 : ℝ) ^ 2)) ≠ 0 := by norm_num
      have hc : ContinuousAt g2 0 :=
        ContinuousAt.mul continuousAt_const (ContinuousAt.div (by fun_prop) (by fun_prop) hden)
      convert hc.tendsto.mono_left nhdsWithin_le_nhds using 1
      norm_num [g2]
    have hRHS_lim : Tendsto (fun t : ℝ => 2 * Real.pi * (g1 t - g2 t)) (𝓝[>] 0)
        (𝓝 (12 * Real.pi)) := by
      have := (tendsto_const_nhds (x := 2 * Real.pi)).mul (hg1.sub hg2)
      convert this using 2; ring
    refine hRHS_lim.congr' ?_
    filter_upwards [h_nhds] with t ⟨ht0, ht4⟩
    have h1p : 1 + t ≠ 0 := by linarith
    have h1m : 1 - t ≠ 0 := by linarith
    have htne : t ≠ 0 := ht0.ne'
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
    let s := √(1 - t ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr h1t2
    have hs_sq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t2.le
    have hs_lt : s < 1 := by nlinarith [hs_sq, sq_pos_of_ne_zero htne]
    have h1ms : 1 - s ≠ 0 := by linarith
    have h1ps : 1 + s ≠ 0 := by linarith
    have ha : (((1 + t) ^ 3)⁻¹ + ((1 - t) ^ 3)⁻¹ - 2) / t ^ 2 = g1 t := by
      simp only [g1]
      field_simp [htne, h1p, h1m]
      ring
    have hb : 4 * (((1 - t ^ 2) * s)⁻¹ - 1) / t ^ 2 = g2 t := by
      simp only [g2]
      have ht2_eq : t ^ 2 = (1 - s) * (1 + s) := by linarith [hs_sq]
      rw [show √(1 - t ^ 2) = s from rfl, ← hs_sq, ht2_eq]
      field_simp [h1ms, h1ps, hs_pos.ne']
      ring
    simp only [LHS]
    calc 2 * Real.pi * (g1 t - g2 t)
        = 2 * Real.pi * ((((1 + t) ^ 3)⁻¹ + ((1 - t) ^ 3)⁻¹ - 2) / t ^ 2 -
            4 * (((1 - t ^ 2) * s)⁻¹ - 1) / t ^ 2) := by rw [ha, hb]
      _ = 2 * Real.pi * (((1 + t) ^ 3)⁻¹ + ((1 - t) ^ 3)⁻¹ - 2 -
            4 * (((1 - t ^ 2) * s)⁻¹ - 1)) / t ^ 2 := by ring
  have hDCT : Tendsto (fun t => ∫ x, H t x ∂volume) (𝓝[>] 0) (𝓝 0) := by
    suffices h : Tendsto (fun t => ∫ x, H t x ∂volume) (𝓝[>] 0)
        (𝓝 (∫ _ : Fin 2 → ℝ, (0 : ℝ) ∂volume)) by
      simpa only [integral_zero] using h
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun x : Fin 2 → ℝ => 192 * (Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / 4) * |g x|))
      ?_ ?_ hdom_int ?_
    · exact Eventually.of_forall fun t =>
        (((hg_meas.mul (by fun_prop)).mul (by fun_prop)).div_const _).aestronglyMeasurable
    · filter_upwards [h_nhds] with t ⟨ht0, ht4⟩
      refine ae_of_all _ fun x => ?_
      have hu_nonneg : 0 ≤ u x := by positivity
      have hv_abs : |v x| ≤ u x := by
        rw [abs_le]
        exact ⟨by simp only [u, v]; linarith [sq_nonneg (x 0), sq_nonneg (x 1)],
               by simp only [u, v]; linarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩
      have hw_abs : |w x| ≤ u x := by
        rw [abs_le]
        exact ⟨by simp only [u, w]; linarith [sq_nonneg (x 0 + x 1)],
               by simp only [u, w]; linarith [sq_nonneg (x 0 - x 1)]⟩
      have hterm : ∀ a : ℝ, |a| ≤ u x →
          |Real.exp (t * a) + Real.exp (-(t * a)) - 2| ≤
            2 * t ^ 2 * (u x) ^ 2 * Real.exp (u x / 4) := by
        intro a ha
        rw [abs_of_nonneg (exp_symm_diff_nonneg (t * a))]
        refine (exp_symm_diff_le (t * a)).trans ?_
        have hta_le : |t * a| ≤ u x / 4 := by
          rw [abs_mul, abs_of_pos ht0]
          nlinarith
        have ha2_le : a ^ 2 ≤ (u x) ^ 2 := by
          nlinarith [abs_le.mp ha, abs_nonneg a]
        calc 2 * (t * a) ^ 2 * Real.exp |t * a|
            = 2 * t ^ 2 * a ^ 2 * Real.exp |t * a| := by ring
          _ ≤ 2 * t ^ 2 * (u x) ^ 2 * Real.exp (u x / 4) := by gcongr
      have hcomb : |(Real.exp (t * u x) + Real.exp (-(t * u x)) - 2) -
          (Real.exp (t * v x) + Real.exp (-(t * v x)) - 2) -
          (Real.exp (t * w x) + Real.exp (-(t * w x)) - 2)| ≤
          6 * t ^ 2 * (u x) ^ 2 * Real.exp (u x / 4) := by
        have h1 := hterm (u x) (abs_of_nonneg hu_nonneg).le
        have h2 := hterm (v x) hv_abs
        have h3 := hterm (w x) hw_abs
        have htri : |(Real.exp (t * u x) + Real.exp (-(t * u x)) - 2) -
              (Real.exp (t * v x) + Real.exp (-(t * v x)) - 2) -
              (Real.exp (t * w x) + Real.exp (-(t * w x)) - 2)| ≤
            |Real.exp (t * u x) + Real.exp (-(t * u x)) - 2| +
              |Real.exp (t * v x) + Real.exp (-(t * v x)) - 2| +
              |Real.exp (t * w x) + Real.exp (-(t * w x)) - 2| :=
          (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        linarith
      have hu_exp : (u x) ^ 2 ≤ 32 * Real.exp (u x / 4) := by
        have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ u x / 4 by positivity) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at hsum
        linarith
      have hexp_merge : Real.exp (-u x) * Real.exp (u x / 4) * Real.exp (u x / 4) =
          Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / 4) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; simp only [u]; ring
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (sq_pos_of_ne_zero ht0.ne'), div_le_iff₀ (sq_pos_of_ne_zero ht0.ne')]
      calc |g x| * Real.exp (-u x) *
            |(Real.exp (t * u x) + Real.exp (-(t * u x)) - 2) -
             (Real.exp (t * v x) + Real.exp (-(t * v x)) - 2) -
             (Real.exp (t * w x) + Real.exp (-(t * w x)) - 2)|
          ≤ |g x| * Real.exp (-u x) * (6 * t ^ 2 * (u x) ^ 2 * Real.exp (u x / 4)) := by gcongr
        _ ≤ |g x| * Real.exp (-u x) *
              (6 * t ^ 2 * (32 * Real.exp (u x / 4)) * Real.exp (u x / 4)) := by gcongr
        _ = 192 * (Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / 4) * |g x|) * t ^ 2 := by
            rw [← hexp_merge]; ring
    · refine ae_of_all _ fun x => ?_
      have h1 := exp_symm_diff_tendsto (u x)
      have h2 := exp_symm_diff_tendsto (v x)
      have h3 := exp_symm_diff_tendsto (w x)
      have hlim := ((tendsto_const_nhds (x := g x * Real.exp (-u x))).mul ((h1.sub h2).sub h3))
      have hzero : g x * Real.exp (-u x) * ((u x) ^ 2 - (v x) ^ 2 - (w x) ^ 2) = 0 := by
        have hpy : (u x) ^ 2 - (v x) ^ 2 - (w x) ^ 2 = 0 := by simp only [u, v, w]; ring
        rw [hpy, mul_zero]
      rw [hzero] at hlim
      refine hlim.congr fun t => ?_
      simp only [H]
      ring
  have hLHS_zero : Tendsto LHS (𝓝[>] 0) (𝓝 0) :=
    hDCT.congr' (by filter_upwards [h_nhds] with t ht; exact h_eq_on t ht)
  have hcontra : (12 * Real.pi : ℝ) = 0 := tendsto_nhds_unique hLHS_lim hLHS_zero
  linarith [Real.pi_pos]
