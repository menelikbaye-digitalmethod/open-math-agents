import OMAStatements.S_mo_247155

open Matrix MeasureTheory Filter Set OMA.S_mo_247155
open scoped BigOperators ComplexConjugate Topology

private def firstSplit (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl ()) Sum.inr
  left_inv := by
    rintro (⟨⟩ | i)
    · rfl
    · simp
  right_inv := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp

private theorem first_schur {K : Type*} [Field K] {n : ℕ}
    (T : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (h : T 0 0 ≠ 0) :
    T.det = T 0 0 * (Matrix.of (fun i j : Fin n =>
      T i.succ j.succ - T i.succ 0 * (T 0 0)⁻¹ * T 0 j.succ)).det := by
  let A : Matrix Unit Unit K := Matrix.of (fun _ _ => T 0 0)
  let Ainv : Matrix Unit Unit K := Matrix.of (fun _ _ => (T 0 0)⁻¹)
  let B : Matrix Unit (Fin n) K := Matrix.of (fun _ j => T 0 j.succ)
  let C : Matrix (Fin n) Unit K := Matrix.of (fun i _ => T i.succ 0)
  let D : Matrix (Fin n) (Fin n) K := Matrix.of (fun i j => T i.succ j.succ)
  letI : Invertible A :=
    ⟨Ainv, by ext i j; cases i; cases j; simp [A, Ainv, Matrix.mul_apply, h],
      by ext i j; cases i; cases j; simp [A, Ainv, Matrix.mul_apply, h]⟩
  have hblock : T.submatrix (firstSplit n) (firstSplit n) = Matrix.fromBlocks A B C D := by
    ext i j
    rcases i with (_ | _) <;> rcases j with (_ | _) <;> rfl
  have hsmall : D - C * ⅟A * B = Matrix.of (fun i j : Fin n =>
      T i.succ j.succ - T i.succ 0 * (T 0 0)⁻¹ * T 0 j.succ) := by
    ext i j
    change (D - C * Ainv * B) i j = _
    simp [C, D, B, Ainv, Matrix.mul_apply]
  rw [← Matrix.det_submatrix_equiv_self (firstSplit n) T, hblock,
    Matrix.det_fromBlocks₁₁, Matrix.det_unique, hsmall]
  rfl

private theorem pair_prod_succ {K : Type*} [CommMonoid K] {n : ℕ}
    (p : Fin (n + 1) → Fin (n + 1) → K) :
    pairProduct p = (∏ j : Fin n, p 0 j.succ) * pairProduct (fun i j => p i.succ j.succ) := by
  unfold pairProduct
  rw [Fin.prod_univ_succ]
  have h (i : Fin n) : (0 : Fin (n + 1)) < i.succ := Nat.zero_lt_succ _
  simp only [Fin.prod_univ_succ, lt_irrefl, if_false, h, if_true,
    Fin.not_lt_zero, Fin.succ_lt_succ_iff, one_mul]

private theorem grid_prod_succ {K : Type*} [CommMonoid K] {n : ℕ}
    (p : Fin (n + 1) → Fin (n + 1) → K) :
    (∏ i, ∏ j, p i j) =
      p 0 0 * (∏ j : Fin n, p 0 j.succ) * (∏ i : Fin n, p i.succ 0) *
        ∏ i : Fin n, ∏ j : Fin n, p i.succ j.succ := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.prod_univ_succ, Finset.prod_mul_distrib]
  ac_rfl

private theorem cauchy_eliminate {K : Type*} [Field K] (a b x y : K)
    (hxy : x + y ≠ 0) (hxb : x + b ≠ 0) (hay : a + y ≠ 0) :
    (x + y)⁻¹ - (x + b)⁻¹ * ((a + b)⁻¹)⁻¹ * (a + y)⁻¹ =
      ((x - a) / (x + b)) * (x + y)⁻¹ * ((y - b) / (a + y)) := by
  rw [inv_inv]
  field_simp [hxy, hxb, hay]
  ring

private theorem cauchy_formula {K : Type*} [Field K] (n : ℕ) (x y : Fin n → K)
    (h : ∀ i j, x i + y j ≠ 0) :
    (cauchyMatrix x y).det =
      pairProduct (fun i j => x j - x i) * pairProduct (fun i j => y j - y i) /
        (∏ i, ∏ j, (x i + y j)) := by
  induction n with
  | zero => simp [pairProduct, cauchyMatrix]
  | succ n ih =>
    let u : Fin n → K := fun i => x i.succ
    let v : Fin n → K := fun j => y j.succ
    let L : Fin n → K := fun i => (u i - x 0) / (u i + y 0)
    let R : Fin n → K := fun j => (v j - y 0) / (x 0 + v j)
    have hsmall :
        (Matrix.of (fun i j : Fin n =>
          (cauchyMatrix x y) i.succ j.succ -
            (cauchyMatrix x y) i.succ 0 * ((cauchyMatrix x y) 0 0)⁻¹ *
              (cauchyMatrix x y) 0 j.succ)) =
          Matrix.diagonal L * cauchyMatrix u v * Matrix.diagonal R := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      exact cauchy_eliminate (x 0) (y 0) (u i) (v j) (h _ _) (h _ _) (h _ _)
    have he := first_schur (cauchyMatrix x y) (inv_ne_zero (h 0 0))
    rw [he, hsmall, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, ih u v (fun i j => h i.succ j.succ)]
    rw [pair_prod_succ (fun i j => x j - x i), pair_prod_succ (fun i j => y j - y i),
      grid_prod_succ (fun i j => x i + y j)]
    simp only [L, R, u, v, cauchyMatrix, Matrix.of_apply, Finset.prod_div_distrib]
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    ac_rfl

private theorem hyperbolic_shift (μ ν : ℂ) :
    Complex.sinh ((μ - (ν + (Real.pi : ℂ) * Complex.I)) / 2) =
      -Complex.I * Complex.cosh ((μ - ν) / 2) := by
  rw [show (μ - (ν + (Real.pi : ℂ) * Complex.I)) / 2 =
    (μ - ν) / 2 - ((Real.pi : ℂ) / 2) * Complex.I by ring,
    Complex.sinh_sub, Complex.cosh_mul_I, Complex.sinh_mul_I]
  simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two, mul_comm]

private theorem damped_conj (ε k x : ℝ) :
    dampedOne ε (-k) x = conj (dampedOne ε k x) := by
  simp only [dampedOne, map_div₀, ← Complex.exp_conj, map_mul, map_neg, map_sub, map_pow,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat, neg_div, Complex.ofReal_neg]
  ring

private theorem damping_pair (ε k : ℝ) (hε : 0 < ε) :
    ((∫ x, dampedOne ε k x) * ∫ x, dampedOne ε (-k) x) =
      (((4 * Real.pi * Real.sqrt (ε ^ 2 + (k / (4 * Real.pi)) ^ 2))⁻¹ : ℝ) : ℂ) := by
  let c := k / (4 * Real.pi)
  let a : ℂ := (ε : ℂ) - (c : ℂ) * Complex.I
  let I₀ := ∫ x : ℝ, Complex.exp (-a * (x : ℂ) ^ 2)
  have ha : 0 < a.re := by simpa [a, Complex.mul_re] using hε
  have haNorm : ‖a‖ = Real.sqrt (ε ^ 2 + c ^ 2) := by
    rw [Complex.norm_def]
    simp [a, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]
  have hpos : 0 < Real.sqrt (ε ^ 2 + c ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hI : I₀ ^ 2 = (Real.pi : ℂ) / a :=
    integral_gaussian_sq_complex ha
  have hNorm : ‖I₀‖ ^ 2 = Real.pi / Real.sqrt (ε ^ 2 + c ^ 2) := by
    have h := congrArg norm hI
    simpa [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, haNorm] using h
  have hInt : (∫ x, dampedOne ε k x) = I₀ / (2 * (Real.pi : ℂ)) :=
    integral_div _ _
  have hTwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  simp_rw [damped_conj ε k]
  rw [integral_conj, hInt, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    norm_div, div_pow, norm_mul, hTwo, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    hNorm]
  congr 1
  change (Real.pi / Real.sqrt (ε ^ 2 + c ^ 2)) / (2 * Real.pi) ^ 2 =
    (4 * Real.pi * Real.sqrt (ε ^ 2 + c ^ 2))⁻¹
  field_simp [Real.pi_ne_zero, hpos.ne']
  norm_num

private theorem damping_formula (n : ℕ) (ε k : ℝ) (hε : 0 < ε) :
    dampedGaussian n ε k =
      ((((4 * Real.pi * Real.sqrt (ε ^ 2 + (k / (4 * Real.pi)) ^ 2))⁻¹) ^ n : ℝ) : ℂ) := by
  have hprod := integral_prod_mul
    (μ := (volume : Measure (Fin n → ℝ))) (ν := (volume : Measure (Fin n → ℝ)))
    (fun x : Fin n → ℝ => ∏ i, dampedOne ε k (x i))
    (fun y : Fin n → ℝ => ∏ j, dampedOne ε (-k) (y j))
  calc
    dampedGaussian n ε k =
        (∫ x : Fin n → ℝ, ∏ i, dampedOne ε k (x i)) *
          ∫ y : Fin n → ℝ, ∏ j, dampedOne ε (-k) (y j) := hprod
    _ = _ := by
      simp only [integral_fintype_prod_volume_eq_pow, Fintype.card_fin]
      rw [← mul_pow, damping_pair ε k hε, Complex.ofReal_pow]

private theorem damping_limit (n : ℕ) (k : ℝ) (hk : k ≠ 0) :
    Tendsto (fun ε => dampedGaussian n ε k) (𝓝[Set.Ioi 0] 0) (𝓝 (((|k|⁻¹) ^ n : ℝ) : ℂ)) := by
  let B (ε : ℝ) := 4 * Real.pi * Real.sqrt (ε ^ 2 + (k / (4 * Real.pi)) ^ 2)
  let F (ε : ℝ) : ℂ := ((B ε)⁻¹ ^ n : ℝ)
  have hB : B 0 = |k| := by
    unfold B
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < 4 * Real.pi)]
    field_simp [Real.pi_ne_zero]
  have hB₀ : B 0 ≠ 0 := by rw [hB, abs_ne_zero]; exact hk
  have hC : Continuous B := by unfold B; fun_prop
  have hF : ContinuousAt F 0 :=
    Complex.continuous_ofReal.continuousAt.comp ((hC.continuousAt.inv₀ hB₀).pow n)
  have ht : Tendsto F (𝓝[Set.Ioi 0] 0) (𝓝 (F 0)) := hF.tendsto.mono_left nhdsWithin_le_nhds
  have he : F =ᶠ[𝓝[Set.Ioi 0] 0] fun ε => dampedGaussian n ε k := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (damping_formula n ε k hε).symm
  have h := ht.congr' he
  change Tendsto _ _ (𝓝 (((B 0)⁻¹ ^ n : ℝ) : ℂ)) at h
  rwa [hB] at h

private noncomputable def halfExp (x : ℝ) : ℝ := Real.exp (x / 2)

private theorem halfExp_pos (x : ℝ) : 0 < halfExp x := Real.exp_pos _

private theorem exp_shift_forward (x y : ℝ) :
    Real.exp ((y - x) / 2) * (halfExp x * halfExp y) = Real.exp y := by
  rw [halfExp, halfExp, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private theorem exp_shift_backward (x y : ℝ) :
    Real.exp (-((y - x) / 2)) * (halfExp x * halfExp y) = Real.exp x := by
  rw [halfExp, halfExp, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private theorem sinh_factors (x y : ℝ) :
    2 * Real.sinh ((y - x) / 2) =
      (Real.exp y - Real.exp x) / (halfExp x * halfExp y) := by
  apply (eq_div_iff (mul_ne_zero (halfExp_pos x).ne' (halfExp_pos y).ne')).2
  rw [Real.sinh_eq]
  calc
    _ = (Real.exp ((y - x) / 2) - Real.exp (-((y - x) / 2))) *
        (halfExp x * halfExp y) := by ring
    _ = _ := by rw [sub_mul, exp_shift_forward, exp_shift_backward]

private theorem cosh_factors (x y : ℝ) :
    2 * Real.cosh ((x - y) / 2) =
      (Real.exp x + Real.exp y) / (halfExp x * halfExp y) := by
  apply (eq_div_iff (mul_ne_zero (halfExp_pos x).ne' (halfExp_pos y).ne')).2
  rw [Real.cosh_eq]
  calc
    _ = (Real.exp ((x - y) / 2) + Real.exp (-((x - y) / 2))) *
        (halfExp x * halfExp y) := by ring
    _ = _ := by
      rw [mul_comm (halfExp x), add_mul, exp_shift_forward, exp_shift_backward]

private theorem pair_division {n : ℕ} (a b : Fin n → Fin n → ℝ) :
    pairProduct (fun i j => a i j / b i j) = pairProduct a / pairProduct b := by
  unfold pairProduct
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij : i < j <;> simp [hij]

private theorem pair_scales (n : ℕ) (u : Fin (n + 1) → ℝ) :
    pairProduct (fun i j => u i * u j) = (∏ i, u i) ^ n := by
  induction n with
  | zero =>
    rw [pair_prod_succ]
    simp [pairProduct]
  | succ n ih =>
    rw [pair_prod_succ, ih (fun i => u i.succ), Fin.prod_univ_succ u,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mul_pow, pow_succ (∏ i : Fin (n + 1), u i.succ)]
    ring

private theorem grid_scales {n : ℕ} (u v : Fin n → ℝ) :
    (∏ i, ∏ j, u i * v j) = (∏ i, u i) ^ n * (∏ j, v j) ^ n := by
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_pow]

private theorem hyperbolic_matrix {n : ℕ} (μ ν : Fin n → ℝ) :
    Matrix.of (fun i j => hyperbolicKernel (μ i) (ν j)) =
      Matrix.diagonal (fun i => halfExp (μ i)) *
        cauchyMatrix (fun i => Real.exp (μ i)) (fun j => Real.exp (ν j)) *
        Matrix.diagonal (fun j => halfExp (ν j)) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  change hyperbolicKernel (μ i) (ν j) =
    halfExp (μ i) * (Real.exp (μ i) + Real.exp (ν j))⁻¹ * halfExp (ν j)
  rw [hyperbolicKernel, cosh_factors, inv_div, div_eq_mul_inv]
  ac_rfl

private theorem hyperbolic_formula (n : ℕ) (μ ν : Fin n → ℝ) :
    hyperbolicRatio μ ν = ((Matrix.of (fun i j => hyperbolicKernel (μ i) (ν j))).det) ^ 2 := by
  cases n with
  | zero => simp [hyperbolicRatio, pairProduct]
  | succ n =>
    let μe : Fin (n + 1) → ℝ := fun i => Real.exp (μ i)
    let νe : Fin (n + 1) → ℝ := fun j => Real.exp (ν j)
    let A : ℝ := ∏ i, halfExp (μ i)
    let B : ℝ := ∏ j, halfExp (ν j)
    let C : ℝ := ∏ i, ∏ j, (μe i + νe j)
    let D : ℝ := pairProduct (fun i j => μe j - μe i)
    let E : ℝ := pairProduct (fun i j => νe j - νe i)
    have hpos (i j) : 0 < μe i + νe j := add_pos (Real.exp_pos _) (Real.exp_pos _)
    have hA : A ≠ 0 := (Finset.prod_pos fun i _ => halfExp_pos (μ i)).ne'
    have hB : B ≠ 0 := (Finset.prod_pos fun j _ => halfExp_pos (ν j)).ne'
    have hC : C ≠ 0 := (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => hpos i j).ne'
    have hp (f : Fin (n + 1) → ℝ) :
        pairProduct (fun i j => 2 * Real.sinh ((f j - f i) / 2)) =
          pairProduct (fun i j => Real.exp (f j) - Real.exp (f i)) /
            (∏ i, halfExp (f i)) ^ n := by
      simp only [sinh_factors]
      rw [pair_division, pair_scales]
    have hgrid : (∏ i, ∏ j, 2 * Real.cosh ((μ i - ν j) / 2)) =
        C / (A ^ (n + 1) * B ^ (n + 1)) := by
      simp only [cosh_factors]
      simp_rw [Finset.prod_div_distrib]
      rw [grid_scales]
    rw [hyperbolicRatio, hp μ, hp ν, hgrid, hyperbolic_matrix, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_diagonal, Matrix.det_diagonal]
    change (D / A ^ n * (E / B ^ n) / (C / (A ^ (n + 1) * B ^ (n + 1)))) ^ 2 =
      (A * (cauchyMatrix μe νe).det * B) ^ 2
    rw [cauchy_formula _ _ _ (fun i j => (hpos i j).ne')]
    change (D / A ^ n * (E / B ^ n) / (C / (A ^ (n + 1) * B ^ (n + 1)))) ^ 2 =
      (A * (D * E / C) * B) ^ 2
    congr 1
    rw [pow_succ A, pow_succ B]
    field_simp [hA, hB, hC]

theorem OMA.solution : type_of% @OMA.S_mo_247155.main := by
  exact ⟨fun _ _ n x y h => cauchy_formula n x y h, hyperbolic_formula, hyperbolic_shift,
    damping_formula, damping_limit⟩
