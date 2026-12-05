import OMAStatements.S_mo_218535

open scoped BigOperators ENNReal NNReal MatrixOrder RealInnerProductSpace
open MeasureTheory ProbabilityTheory Matrix

open OMA.S_mo_218535

variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem synthesis_norm (φ : Fin n → H) (c : Vec n) :
    ‖synthesis φ c‖^2 = c ⬝ᵥ (gramMatrix φ *ᵥ c) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [synthesis,gramMatrix,Matrix.mulVec,dotProduct,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm (φ j) (φ i)]
  ring

private theorem gram_psd (φ : Fin n → H) : (gramMatrix φ).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp [gramMatrix, conjTranspose_apply, real_inner_comm]
  · intro c
    rw [star_trivial, ← synthesis_norm]
    positivity

private theorem diag_const (v : ℝ) : diagonal (fun _ : Fin n ↦ v) = v • (1 : Mat n) := by
  ext i j
  by_cases h : i = j <;> simp [h]

private theorem shifted (φ : Fin n → H) (U : Mat n) (d : Vec n) (v : ℝ)
    (hU : U * Uᵀ = 1) (hD : gramMatrix φ = U*diagonal d*Uᵀ) :
    regularized φ v = U*diagonal (fun i ↦ d i+v)*Uᵀ := by
  rw [regularized, hD]
  rw [← diagonal_add d (fun _ ↦ v),diag_const, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, mul_one, hU]

private theorem rotate (U : Mat n) (hU : Uᵀ*U = 1) (d x : Vec n) :
    (U*diagonal d*Uᵀ) *ᵥ (U *ᵥ x) = U *ᵥ (fun i ↦ d i*x i) := by
  have H : Uᵀ *ᵥ (U*ᵥx) = x := by rw [Matrix.mulVec_mulVec,hU,Matrix.one_mulVec]
  have E : diagonal d *ᵥ x = (fun i ↦ d i*x i) := funext (Matrix.mulVec_diagonal d x)
  simp only [← Matrix.mulVec_mulVec,H,E]

private theorem rotate_dot (U : Mat n) (hU : Uᵀ*U=1) (x y : Vec n) :
    (U*ᵥx) ⬝ᵥ (U*ᵥy) = x ⬝ᵥ y := by
  rw [← Matrix.vecMul_transpose U x, dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]

private theorem solve (φ : Fin n → H) (U : Mat n) (d : Vec n) (v : ℝ)
    (hl : Uᵀ*U=1) (hr : U*Uᵀ=1) (hD : gramMatrix φ = U*diagonal d*Uᵀ)
    (hd : ∀ i, 0 ≤ d i) (y : Euc n) (hv : 0<v) :
    regularized φ v *ᵥ coeff U d v y = fun i ↦ y i := by
  rw [shifted φ U d v hr hD, coeff, rotate U hl]
  have H : (fun i ↦ (d i+v) * ((Uᵀ *ᵥ (fun j ↦ y j)) i / (d i+v))) =
      Uᵀ*ᵥ (fun i ↦ y i) := by
    funext i
    field_simp [ne_of_gt (add_pos_of_nonneg_of_pos (hd i) hv)]
  rw [H,Matrix.mulVec_mulVec,hr,Matrix.one_mulVec]

private noncomputable def draw (U : Mat n) (d : Vec n) (v : ℝ) (z : Vec n) : Euc n :=
  WithLp.toLp 2 (U *ᵥ fun i ↦ Real.sqrt (d i+v)*z i)

private theorem draw_of_diag (φ : Fin n → H) (hK : (gramMatrix φ).PosSemidef) (v : ℝ) (hv : 0≤v)
    (U : Mat n) (d : Vec n) (hU : U = hK.1.eigenvectorUnitary)
    (hl : Uᵀ*U=1) (hr : U*Uᵀ=1) (hD : gramMatrix φ = U*diagonal d*Uᵀ) (hd : ∀ i, 0≤d i) :
    observations φ v = (standard n).map (draw U d v) := by
  let R := U*diagonal (fun i ↦ Real.sqrt (d i+v))*Uᵀ
  have hR : CFC.sqrt (regularized φ v) = R := by
    apply CFC.sqrt_unique
    · let D := diagonal (fun i ↦ Real.sqrt (d i+v))
      calc
        R*R = U*D*(Uᵀ*U)*D*Uᵀ := by dsimp [R,D]; noncomm_ring
        _ = _ := by
          rw [hl,Matrix.mul_one,Matrix.mul_assoc U D D]
          unfold D
          rw [diagonal_mul_diagonal, shifted φ U d v hr hD]
          have E : (fun i ↦ Real.sqrt (d i+v)*Real.sqrt (d i+v)) = (fun i ↦ d i+v) :=
            funext (fun i ↦ Real.mul_self_sqrt (add_nonneg (hd i) hv))
          rw [E]
    · apply Matrix.PosSemidef.nonneg
      have Hd : (diagonal (fun i ↦ Real.sqrt (d i+v))).PosSemidef :=
        Matrix.posSemidef_diagonal_iff.mpr (fun i ↦ Real.sqrt_nonneg _)
      have := Hd.mul_mul_conjTranspose_same U
      simpa [R, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  let B := hK.1.eigenvectorBasis
  let T (z : Vec n) : Euc n := ∑ i, z i • B i
  have hT : Measurable T := by dsimp [T]; fun_prop
  have hMap : stdGaussian (Euc n) = (standard n).map T :=
    stdGaussian_eq_map_pi_orthonormalBasis B
  have hRep (z : Vec n) : (fun i ↦ T z i) = U*ᵥz := by
    funext j
    simp [T, B, hU, Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.mulVec,
      dotProduct, mul_comm]
  rw [observations,multivariateGaussian,hR,hMap, Measure.map_map (by fun_prop) hT]
  congr 1
  funext z
  simp only [Function.comp_apply, zero_add]
  change WithLp.toLp 2 (R *ᵥ (fun i ↦ T z i)) = WithLp.toLp 2 (U *ᵥ fun i ↦ Real.sqrt (d i+v)*z i)
  rw [hRep,rotate U hl]

private theorem norm_draw (φ : Fin n → H) (U : Mat n) (d : Vec n) (v : ℝ)
    (hl : Uᵀ*U=1) (hD : gramMatrix φ = U*diagonal d*Uᵀ) (hd : ∀ i, 0≤d i) (hv : 0≤v) (z : Vec n) :
    normSq φ U d v (draw U d v z) = weightedSquares (weights d v) z := by
  let x (i : Fin n) := Real.sqrt (d i+v)*z i
  let a (i : Fin n) := x i/(d i+v)
  have he : coeff U d v (draw U d v z) = U*ᵥa := by
    unfold coeff
    change U*ᵥ (fun i ↦ (Uᵀ *ᵥ (U*ᵥx)) i/(d i+v)) = _
    rw [Matrix.mulVec_mulVec,hl,Matrix.one_mulVec]
  rw [normSq,synthesis_norm,he,hD,rotate U hl,rotate_dot U hl]
  unfold dotProduct weightedSquares weights
  apply Finset.sum_congr rfl
  intro i _
  have hn : 0 ≤ d i+v := add_nonneg (hd i) hv
  change a i * (d i * a i) = d i/(d i+v)*(z i)^2
  by_cases hzero : d i+v = 0
  · simp [a,hzero]
  · dsimp [a,x]
    field_simp
    calc
      _ = d i * (z i)^2 * (Real.sqrt (d i+v))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hn]; ring

private theorem scalar_square_exp (u : ℝ) (hu : u < 1/2) :
    Integrable (fun x : ℝ ↦ Real.exp (u*x^2)) (gaussianReal 0 1) ∧
    (∫ x : ℝ, Real.exp (u*x^2) ∂(gaussianReal 0 1)) = (Real.sqrt (1-2*u))⁻¹ := by
  let b := 1/2-u
  let c := (Real.sqrt (2*Real.pi))⁻¹
  have hb : 0 < b := sub_pos.mpr hu
  have hc : 0 < c := by dsimp [c]; positivity
  have hForm (x : ℝ) : gaussianPDFReal 0 1 x * Real.exp (u*x^2) = c*Real.exp (-b*x^2) := by
    simp only [gaussianPDFReal,NNReal.coe_one,sub_zero,mul_one,c]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    dsimp [b]
    ring
  constructor
  · rw [gaussianReal_of_var_ne_zero _ (by norm_num : (1:ℝ≥0) ≠ 0)]
    apply (integrable_withDensity_iff (measurable_gaussianPDF _ _) (ae_of_all _ (fun x ↦ gaussianPDF_lt_top))).2
    simp only [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),mul_comm (Real.exp _)]
    simp_rw [hForm]
    exact (integrable_exp_neg_mul_sq hb).const_mul c
  · rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0)]
    simp only [smul_eq_mul,hForm,integral_const_mul,integral_gaussian]
    have hpos : 0 < 1-2*u := by linarith
    have H : (c*Real.sqrt (Real.pi/b))^2 = ((Real.sqrt (1-2*u))⁻¹)^2 := by
      simp only [c,mul_pow,inv_pow,Real.sq_sqrt (show 0 ≤ Real.pi/b by positivity),
        Real.sq_sqrt hpos.le,Real.sq_sqrt (show 0 ≤ 2*Real.pi by positivity)]
      field_simp [Real.pi_ne_zero,hb.ne',hpos.ne']
      dsimp [b]
      ring
    exact (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : (2:ℕ) ≠ 0)).mp H

private theorem std_mgf (w : Vec n) (t : ℝ) (ht : ∀ i, t*w i < 1/2) :
    Integrable (fun z ↦ Real.exp (t*weightedSquares w z)) (standard n) ∧
    mgf (weightedSquares w) (standard n) t = ∏ i, (Real.sqrt (1-2*t*w i))⁻¹ := by
  have he (z : Vec n) : Real.exp (t*weightedSquares w z) =
      ∏ i, Real.exp ((t*w i)*(z i)^2) := by
    simp only [weightedSquares, Finset.mul_sum, mul_assoc]
    rw [Real.exp_sum]
  constructor
  · simp_rw [he]
    exact Integrable.fintype_prod (fun i ↦ (scalar_square_exp (t*w i) (ht i)).1)
  · unfold mgf
    simp_rw [he]
    rw [standard, integral_fintype_prod_eq_prod (fun i (z : ℝ) ↦ Real.exp ((t*w i)*z^2))]
    apply Finset.prod_congr rfl
    intro i _
    rw [(scalar_square_exp (t*w i) (ht i)).2,mul_assoc]

private theorem square_meas (w : Vec n) : Measurable (weightedSquares w) := by
  unfold weightedSquares
  fun_prop

private theorem norm_meas (φ : Fin n → H) (U : Mat n) (d : Vec n) (v : ℝ) :
    Measurable (normSq φ U d v) := by
  unfold normSq synthesis coeff
  simp only [Matrix.mulVec,dotProduct]
  exact Continuous.measurable (by fun_prop)

private theorem law_and_tail (φ : Fin n → H) (hK : (gramMatrix φ).PosSemidef) (v : ℝ) (hv : 0≤v)
    (U : Mat n) (d : Vec n) (hU : U = hK.1.eigenvectorUnitary)
    (hl : Uᵀ*U=1) (hr : U*Uᵀ=1) (hD : gramMatrix φ = U*diagonal d*Uᵀ) (hd : ∀ i, 0≤d i) :
    (observations φ v).map (normSq φ U d v) = (standard n).map (weightedSquares (weights d v)) ∧
    (∀ t : ℝ, 0 ≤ t → (∀ i, t * weights d v i < 1/2) →
      Integrable (fun y ↦ Real.exp (t * normSq φ U d v y)) (observations φ v) ∧
      mgf (normSq φ U d v) (observations φ v) t =
        ∏ i, (Real.sqrt (1-2*t*weights d v i))⁻¹ ∧
      ∀ q : ℝ, (observations φ v).real {y | q ≤ normSq φ U d v y} ≤
        Real.exp (-t*q) * ∏ i, (Real.sqrt (1-2*t*weights d v i))⁻¹) := by
  let w := weights d v
  let N := normSq φ U d v
  let S := weightedSquares w
  have hn : Measurable N := norm_meas φ U d v
  have hs : Measurable S := square_meas w
  have hdw : Measurable (draw U d v) := by
    unfold draw
    simp only [Matrix.mulVec,dotProduct]
    exact Continuous.measurable (by fun_prop)
  have hLaw : (observations φ v).map N = (standard n).map S := by
    rw [draw_of_diag φ hK v hv U d hU hl hr hD hd, Measure.map_map hn hdw]
    exact congrArg (fun f ↦ (standard n).map f) (funext (norm_draw φ U d v hl hD hd hv))
  refine ⟨hLaw,?_⟩
  intro t ht hb
  obtain ⟨hI,hE⟩ := std_mgf w t hb
  let f (z : ℝ) := Real.exp (t*z)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hIf : Integrable f ((observations φ v).map N) := by
    rw [hLaw]
    exact (integrable_map_measure hf.aestronglyMeasurable hs.aemeasurable).2 hI
  have hIN : Integrable (fun y ↦ Real.exp (t*N y)) (observations φ v) :=
    (integrable_map_measure hf.aestronglyMeasurable hn.aemeasurable).1 hIf
  have hM : mgf N (observations φ v) t = ∏ i, (Real.sqrt (1-2*t*w i))⁻¹ := by
    change (∫ y, f (N y) ∂(observations φ v)) = _
    rw [← integral_map hn.aemeasurable hf.aestronglyMeasurable, hLaw,
      integral_map hs.aemeasurable hf.aestronglyMeasurable]
    exact hE
  refine ⟨hIN,hM,?_⟩
  letI : IsProbabilityMeasure (observations φ v) := by unfold observations; infer_instance
  intro q
  exact (measure_ge_le_exp_mul_mgf (X := N) q ht hIN).trans_eq (congrArg (Real.exp (-t*q)*·) hM)

private theorem universal_bound {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (N : Y → ℝ)
    (w : Vec n) (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    (hTail : ∀ t : ℝ, 0 ≤ t → (∀ i, t*w i < 1/2) → ∀ q : ℝ,
      μ.real {y | q ≤ N y} ≤ Real.exp (-t*q) * ∏ i, (Real.sqrt (1-2*t*w i))⁻¹)
    (δ : ℝ) (hδ : 0<δ) (_hδ' : δ<1) :
    μ.real {y | 2*n*Real.log 2 + 4*Real.log (1/δ) ≤ N y} ≤ δ := by
  let q := 2*(n:ℝ)*Real.log 2 + 4*Real.log (1/δ)
  have hQuarter (i : Fin n) : (1/4:ℝ)*w i < 1/2 := by linarith [(hw i).2]
  have hF (i : Fin n) : (Real.sqrt (1-2*(1/4)*w i))⁻¹ ≤ Real.exp (Real.log 2/2) := by
    have H : (Real.sqrt (1/2:ℝ))⁻¹ = Real.exp (Real.log 2/2) := by
      rw [one_div,Real.sqrt_inv,inv_inv,Real.sqrt_eq_rpow,Real.rpow_def_of_pos (by norm_num)]
      congr 1
      ring
    rw [← H]
    exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by linarith [(hw i).2]))
  have hFP : (∏ i : Fin n, (Real.sqrt (1-2*(1/4)*w i))⁻¹) ≤
      Real.exp (Real.log 2/2)^n := by
    calc
      _ ≤ ∏ _i : Fin n, Real.exp (Real.log 2/2) := by
        exact Finset.prod_le_prod (fun _ _ ↦ by positivity) (fun i _ ↦ hF i)
      _ = _ := by simp
  change μ.real {y | q ≤ N y} ≤ δ
  calc
    _ ≤ Real.exp (-(1/4)*q) * ∏ i : Fin n, (Real.sqrt (1-2*(1/4)*w i))⁻¹ :=
      hTail _ (by norm_num) hQuarter q
    _ ≤ Real.exp (-(1/4)*q) * Real.exp (Real.log 2/2)^n :=
      mul_le_mul_of_nonneg_left hFP (Real.exp_nonneg _)
    _ = δ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, show -(1/4:ℝ)*q+(n:ℝ)*(Real.log 2/2) =
        -(Real.log (1/δ)) by dsimp [q]; ring,Real.exp_neg,Real.exp_log (by positivity),one_div,inv_inv]

theorem OMA.solution : type_of% @OMA.S_mo_218535.main := by
  intro H _ _ n φ v hv
  have hK := gram_psd φ
  let U : Mat n := hK.1.eigenvectorUnitary
  let d : Vec n := hK.1.eigenvalues
  have hl : Uᵀ*U=1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self hK.1.eigenvectorUnitary
  have hr : U*Uᵀ=1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_mul_star_self hK.1.eigenvectorUnitary
  have hD : gramMatrix φ = U*diagonal d*Uᵀ := by
    simpa [U,d,Unitary.conjStarAlgAut_apply,Function.comp_def,Matrix.mul_assoc,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hK.1.spectral_theorem
  have hd (i : Fin n) : 0≤d i := hK.eigenvalues_nonneg i
  have hw (i : Fin n) : weights d v i ∈ Set.Icc (0:ℝ) 1 := by
    have hs := add_nonneg (hd i) hv
    unfold weights
    by_cases hz : d i+v = 0
    · simp [hz]
    · exact ⟨div_nonneg (hd i) hs, (div_le_one (lt_of_le_of_ne hs (Ne.symm hz))).mpr (by linarith)⟩
  obtain ⟨hLaw,hTail⟩ := law_and_tail φ hK v hv U d rfl hl hr hD hd
  refine ⟨synthesis_norm φ,U,d,hl,hr,hD,fun i ↦ ⟨hd i,hw i⟩,solve φ U d v hl hr hD hd,hLaw,hTail,?_⟩
  exact universal_bound _ _ _ hw (fun t ht hi ↦ (hTail t ht hi).2.2)
