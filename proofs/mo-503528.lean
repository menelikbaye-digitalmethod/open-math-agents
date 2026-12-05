import OMAStatements.S_mo_503528
import Mathlib

namespace OMA.P_mo_503528

open Matrix Polynomial OMA.S_mo_503528
open scoped Matrix

noncomputable section

private def weight (m k : ℕ) : ℝ := Real.sqrt (m.choose k : ℝ)

private theorem weight_pos (m k : ℕ) (h : k ≤ m) : 0 < weight m k := by
  apply Real.sqrt_pos.2
  exact_mod_cast Nat.choose_pos h

private theorem weight_sq (m k : ℕ) : weight m k ^ 2 = (m.choose k : ℝ) :=
  Real.sq_sqrt (by positivity)

private theorem off_sq (m k : ℕ) (h : k ≤ m + 1) :
    offDiagonal m k ^ 2 = (k : ℝ) * ((m : ℝ) - k + 1) := by
  unfold offDiagonal
  apply Real.sq_sqrt
  have hc : (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast h
  exact mul_nonneg (by positivity) (by linarith)

private theorem choose_step (m k : ℕ) (h : k ≤ m) :
    (m.choose (k + 1) : ℝ) * (k + 1) = (m.choose k : ℝ) * ((m : ℝ) - k) := by
  have hc := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq m k)
  simpa only [Nat.cast_mul, Nat.cast_succ, Nat.cast_sub h] using hc

private theorem weight_up (m k : ℕ) (h : k < m) :
    weight m (k + 1) * offDiagonal m (k + 1) = ((m : ℝ) - k) * weight m k := by
  have hc : (k : ℝ) ≤ m := by exact_mod_cast h.le
  apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hc) (Real.sqrt_nonneg _))).mp
  change (weight m (k + 1) * offDiagonal m (k + 1)) ^ 2 = (((m : ℝ) - k) * weight m k) ^ 2
  simp only [mul_pow, weight_sq, off_sq m (k + 1) (by omega), Nat.cast_succ]
  have hc' := choose_step m k h.le
  linear_combination ((m : ℝ) - k) * hc'

private theorem weight_down (m k : ℕ) (h : k < m) :
    weight m k * offDiagonal m (k + 1) = (k + 1 : ℝ) * weight m (k + 1) := by
  apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (by positivity) (Real.sqrt_nonneg _))).mp
  change (weight m k * offDiagonal m (k + 1)) ^ 2 = ((k + 1 : ℝ) * weight m (k + 1)) ^ 2
  simp only [mul_pow, weight_sq, off_sq m (k + 1) (by omega), Nat.cast_succ]
  have hc := choose_step m k h.le
  linear_combination -(k + 1 : ℝ) * hc

-- The square-root weights turn the adjacent matrix entries into polynomial coefficients.
private def encode (m l : ℕ) : (Fin (l + 1) → ℝ) →ₗ[ℝ] ℝ[X] :=
  ∑ i : Fin (l + 1), (LinearMap.proj i).smulRight (C (weight m i.val) * X ^ i.val)

private def extend {l : ℕ} (v : Fin (l + 1) → ℝ) (k : ℕ) : ℝ :=
  if h : k < l + 1 then v ⟨k, h⟩ else 0

private theorem encode_apply (m l : ℕ) (v : Fin (l + 1) → ℝ) :
    encode m l v = ∑ i : Fin (l + 1), C (weight m i.val * v i) * X ^ i.val := by
  simp only [encode, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    Polynomial.smul_eq_C_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, ← C_mul, mul_comm (v i)]

private theorem encode_coeff (m l : ℕ) (v : Fin (l + 1) → ℝ) (k : ℕ) :
    (encode m l v).coeff k = weight m k * extend v k := by
  simp only [encode_apply, finsetSum_coeff, coeff_C_mul_X_pow]
  unfold extend
  split_ifs with hk
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin (l + 1))]
    · simp
    · intro i _ hi
      exact if_neg (fun h => hi (Fin.ext h.symm))
    · simp
  · rw [mul_zero]
    exact Finset.sum_eq_zero fun i _ => if_neg (show k ≠ i.val from fun h => hk (by omega))

private theorem encode_injective (m l : ℕ) (h : l ≤ m) : Function.Injective (encode m l) := by
  intro v w heq
  funext i
  have hi := congrArg (fun p : ℝ[X] => p.coeff i.val) heq
  simp only [encode_coeff, extend, dif_pos i.isLt] at hi
  exact mul_left_cancel₀ (weight_pos m i.val (by omega)).ne' hi

private theorem row_mul (m l : ℕ) (v : Fin (l + 1) → ℝ) (i : Fin (l + 1)) :
    (base m l *ᵥ v) i =
      offDiagonal m (i.val + 1) * extend v (i.val + 1) +
        if i.val = 0 then 0 else offDiagonal m i.val * extend v (i.val - 1) := by
  simp only [mulVec, dotProduct, base, of_apply, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib]
  congr 1
  · unfold extend
    split_ifs with hi
    · rw [Finset.sum_eq_single (⟨i.val + 1, hi⟩ : Fin (l + 1))]
      · simp
      · intro j _ hj
        exact if_neg (fun h => hj (Fin.ext h.symm))
      · simp
    · rw [mul_zero]
      exact Finset.sum_eq_zero fun j _ => if_neg (show i.val + 1 ≠ j.val from fun h => hi (by omega))
  · by_cases hi : i.val = 0
    · rw [if_pos hi]
      exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
    · have hj : i.val - 1 < l + 1 := by omega
      rw [if_neg hi, Finset.sum_eq_single (⟨i.val - 1, hj⟩ : Fin (l + 1))]
      · simp [extend, hj, show i.val - 1 + 1 = i.val by omega]
      · intro j _ hj'
        exact if_neg (fun h => hj' (Fin.ext (by dsimp; omega)))
      · simp

private def polynomialOp (m : ℕ) (p : ℝ[X]) : ℝ[X] :=
  C (m : ℝ) * X * p + (1 - X ^ 2) * p.derivative

private theorem polynomialOp_coeff (m k : ℕ) (p : ℝ[X]) :
    (polynomialOp m p).coeff k =
      (k + 1 : ℝ) * p.coeff (k + 1) +
        if k = 0 then 0 else ((m : ℝ) - (k - 1 : ℕ)) * p.coeff (k - 1) := by
  obtain _ | _ | k := k
  · simp [polynomialOp, sub_mul, pow_two, mul_assoc, coeff_derivative]
  · simp [polynomialOp, sub_mul, pow_two, mul_assoc, coeff_derivative]
    ring
  · simp only [polynomialOp, sub_mul, pow_two, mul_assoc, coeff_add, coeff_sub, one_mul,
      coeff_C_mul, coeff_X_mul, coeff_derivative, Nat.succ_ne_zero, if_false,
      Nat.succ_sub_one, Nat.cast_succ]
    ring

private theorem polynomialOp_degree (m : ℕ) (p : ℝ[X]) {d : ℕ} (hd : p.natDegree ≤ d) :
    (polynomialOp m p).natDegree ≤ d + 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [polynomialOp_coeff, if_neg (by omega),
    coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k + 1),
    coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k - 1)]
  ring

private theorem encode_base_at (m l : ℕ) (hm : l ≤ m) (v : Fin (l + 1) → ℝ)
    (i : Fin (l + 1)) :
    (encode m l (base m l *ᵥ v)).coeff i.val = (polynomialOp m (encode m l v)).coeff i.val := by
  rw [encode_coeff, polynomialOp_coeff]
  simp only [extend, dif_pos i.isLt] -- unfold the extension at the row index
  rw [row_mul, mul_add, encode_coeff]
  congr 1
  · by_cases hu : i.val < l
    · rw [← mul_assoc, weight_down m i.val (by omega), mul_assoc]
    · have hu' : ¬ i.val + 1 < l + 1 := by omega
      simp [extend, hu']
  · by_cases hi : i.val = 0
    · simp [hi]
    · rw [if_neg hi, if_neg hi, encode_coeff, ← mul_assoc, ← mul_assoc]
      obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel, weight_up m k (by omega)]

-- Below the last row, the differential operator stays within the matrix truncation.
private theorem encode_base (m l : ℕ) (hm : l ≤ m) (v : Fin (l + 1) → ℝ)
    (hv : (encode m l v).natDegree < l) :
    encode m l (base m l *ᵥ v) = polynomialOp m (encode m l v) := by
  ext k
  by_cases hk : k < l + 1
  · exact encode_base_at m l hm v ⟨k, hk⟩
  · have hd := polynomialOp_degree m (encode m l v) (d := l - 1) (by omega)
    rw [encode_coeff, extend, dif_neg hk, mul_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

private theorem coeff_affine_pow (a b : ℝ) (i j : ℕ) :
    ((C a * X + C b) ^ j).coeff i = (j.choose i : ℝ) * a ^ i * b ^ (j - i) := by
  have h : (C a * X + C b) ^ j = ((X + C b) ^ j).comp (C a * X) := by simp
  rw [h, comp_C_mul_X_coeff, coeff_X_add_C_pow]
  ring

private theorem correction_weight (m i j : ℕ) (hij : i ≤ j) (hjm : j ≤ m) :
    weight m i * Real.sqrt ((m.choose i : ℝ) / (m.choose j : ℝ)) *
      ((m - i).choose (j - i) : ℝ) = weight m j * (j.choose i : ℝ) := by
  have hp := weight_pos m j hjm
  have hc : (m.choose j : ℝ) * (j.choose i : ℝ) =
      (m.choose i : ℝ) * ((m - i).choose (j - i) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := m) hij
  rw [Real.sqrt_div (by positivity)]
  change weight m i * (weight m i / weight m j) * _ = _
  field_simp [hp.ne']
  rw [← weight_sq m i, ← weight_sq m j] at hc
  linear_combination -hc

private theorem encode_correction (m l : ℕ) (hm : l ≤ m) (s : ℝ)
    (v : Fin (l + 1) → ℝ) :
    encode m l (correction m l s *ᵥ v) =
      (encode m l v).comp (C (parameterA s) * X + C (parameterB s)) := by
  ext k
  rw [encode_coeff, encode_apply m l v]
  simp only [sum_comp, mul_comp, C_comp, pow_comp, X_comp, finsetSum_coeff,
    coeff_C_mul, coeff_affine_pow]
  by_cases hk : k < l + 1
  · let i : Fin (l + 1) := ⟨k, hk⟩
    rw [extend, dif_pos hk, mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change weight m k * (correction m l s i j * v j) = _
    by_cases hij : i ≤ j
    · have h := correction_weight m k j.val hij (by omega)
      simp only [correction, of_apply, if_pos hij]
      change weight m k * (_ * _ * parameterA s ^ k * parameterB s ^ (j.val - k) * v j) = _
      linear_combination (parameterA s ^ k * parameterB s ^ (j.val - k) * v j) * h
    · have hz : j.val.choose k = 0 := Nat.choose_eq_zero_of_lt (show j.val < k from lt_of_not_ge hij)
      simp [correction, hij, hz]
  · rw [extend, dif_neg hk, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hz := Nat.choose_eq_zero_of_lt (n := j.val) (k := k) (by omega)
    simp [hz]

private def affineMatrix (m l : ℕ) (a b : ℝ) : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ :=
  a • base m l + Matrix.diagonal fun i => b * ((m : ℝ) - 2 * i.val)

private def affineOp (m : ℕ) (a b : ℝ) (p : ℝ[X]) : ℝ[X] :=
  C a * polynomialOp m p + C (b * m) * p - C (2 * b) * X * p.derivative

private theorem affineOp_coeff (m k : ℕ) (a b : ℝ) (p : ℝ[X]) :
    (affineOp m a b p).coeff k =
      a * (polynomialOp m p).coeff k + (b * ((m : ℝ) - 2 * k)) * p.coeff k := by
  cases k with
  | zero => simp [affineOp, mul_assoc]
  | succ k =>
    simp [affineOp, mul_assoc, coeff_C_mul, coeff_derivative, Nat.cast_succ]
    ring

private theorem encode_affineMatrix (m l : ℕ) (hm : l ≤ m) (a b : ℝ)
    (v : Fin (l + 1) → ℝ) (hv : (encode m l v).natDegree < l) :
    encode m l (affineMatrix m l a b *ᵥ v) = affineOp m a b (encode m l v) := by
  simp only [affineMatrix, add_mulVec, smul_mulVec, map_add, map_smul]
  rw [encode_base m l hm v hv]
  ext k
  simp only [coeff_add, coeff_smul, smul_eq_mul, affineOp_coeff]
  congr 1
  rw [encode_coeff, encode_coeff]
  unfold extend
  split_ifs with hk
  · rw [mulVec_diagonal]
    simp
    ring
  · simp

-- The polynomial chain rule gives the effect of the correction on the two operators.
private theorem affine_intertwining (m : ℕ) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (p : ℝ[X]) :
    (polynomialOp m p).comp (C a * X + C b) =
      affineOp m a b (p.comp (C a * X + C b)) := by
  simp only [polynomialOp, affineOp, add_comp, mul_comp, C_comp, X_comp, sub_comp,
    one_comp, pow_comp, derivative_comp, derivative_add, derivative_C_mul_X,
    derivative_C, add_zero]
  have hc : (C a : ℝ[X]) ^ 2 + C b ^ 2 = 1 := by rw [← C_pow, ← C_pow, ← C_add, hab, C_1]
  simp only [C_mul, C_ofNat] 
  linear_combination - (p.derivative.comp (C a * X + C b)) * hc

private theorem affine_degree (a b : ℝ) (p : ℝ[X]) :
    (p.comp (C a * X + C b)).natDegree ≤ p.natDegree := by
  calc
    _ ≤ p.natDegree * (C a * X + C b).natDegree := natDegree_comp_le
    _ ≤ p.natDegree * 1 := by
      gcongr
      apply natDegree_add_le_of_degree_le
      · simpa using natDegree_C_mul_le a (X : ℝ[X])
      · simp
    _ = _ := Nat.mul_one _

private theorem encode_start (m l : ℕ) :
    encode m l (Pi.single 0 1) = 1 := by
  rw [encode_apply, Finset.sum_eq_single (0 : Fin (l + 1))]
  · simp [weight]
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

private theorem start_correction (m l : ℕ) (hm : l ≤ m) (s : ℝ) :
    correction m l s *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  apply encode_injective m l hm
  rw [encode_correction m l hm, encode_start]
  simp

-- Only powers through degree l enter the filter. Each next step raises degree by one.
private theorem power_properties (m l : ℕ) (hm : l ≤ m) (s : ℝ)
    (hab : parameterA s ^ 2 + parameterB s ^ 2 = 1) (j : ℕ) (hj : j ≤ l) :
    let x := (base m l ^ j) *ᵥ Pi.single 0 1
    (encode m l x).natDegree ≤ j ∧
    0 < (encode m l x).coeff j ∧
    correction m l s *ᵥ x =
      (affineMatrix m l (parameterA s) (parameterB s) ^ j) *ᵥ Pi.single 0 1 := by
  induction j with
  | zero =>
    simp only [pow_zero, one_mulVec]
    rw [encode_start, start_correction m l hm]
    simp
  | succ j ih =>
    obtain ⟨hd, hp, hc⟩ := ih (by omega)
    change (encode m l ((base m l ^ j) *ᵥ Pi.single 0 1)).natDegree ≤ j at hd
    have hd' : (encode m l ((base m l ^ j) *ᵥ Pi.single 0 1)).natDegree < l :=
      lt_of_le_of_lt hd (by omega)
    simp only [pow_succ', ← mulVec_mulVec]
    constructor
    · rw [encode_base m l hm _ hd']
      exact polynomialOp_degree _ _ hd
    constructor
    · rw [encode_base m l hm _ hd', polynomialOp_coeff, if_neg (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, zero_add, Nat.add_sub_cancel]
      apply mul_pos _ hp
      have hjm : (j : ℝ) < m := by exact_mod_cast (show j < m by omega)
      exact sub_pos.mpr hjm
    · apply encode_injective m l hm
      rw [encode_correction m l hm, encode_base m l hm _ hd', affine_intertwining m _ _ hab,
        ← hc, encode_affineMatrix m l hm]
      · rw [encode_correction m l hm]
      · rw [encode_correction m l hm]
        exact (affine_degree _ _ _).trans_lt hd'

private theorem evaluate_vector {l : ℕ} (A : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ)
    (p : ℝ[X]) {d : ℕ} (hd : p.natDegree < d) (v : Fin (l + 1) → ℝ) :
    (aeval A p) *ᵥ v = ∑ j ∈ Finset.range d, p.coeff j • ((A ^ j) *ᵥ v) := by
  change (Matrix.mulVecBilin ℝ ℝ).flip v (aeval A p) = _
  rw [aeval_eq_sum_range' hd A, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  rfl

private theorem eigen_eval {l : ℕ} (A : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ)
    (p : ℝ[X]) (v : Fin (l + 1) → ℝ) (μ : ℝ) (h : A *ᵥ v = μ • v) :
    (aeval A p) *ᵥ v = p.eval μ • v := by
  have hpow (j : ℕ) : (A ^ j) *ᵥ v = μ ^ j • v := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul, pow_succ]
  rw [evaluate_vector A p (lt_add_one _) v]
  simp_rw [hpow, smul_smul, ← Finset.sum_smul]
  congr 1
  change (∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * μ ^ j) =
    p.eval₂ (RingHom.id ℝ) μ
  exact (Polynomial.eval₂_eq_sum_range (p := p) (RingHom.id ℝ) μ).symm

private theorem correction_last (m l : ℕ) (hm : l ≤ m) (s : ℝ) (v : Fin (l + 1) → ℝ) :
    (correction m l s *ᵥ v) (Fin.last l) = parameterA s ^ l * v (Fin.last l) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (Fin.last l)]
  · have hp : (m.choose l : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
    simp [correction, hp]
  · intro j _ hj
    have hj' : ¬ Fin.last l ≤ j := fun h => hj (le_antisymm (Fin.le_last j) h)
    simp [correction, hj']
  · simp

private theorem main_aux (m l : ℕ) (s : ℝ) (hm : l ≤ m) (hs : 0 < s) (ht : s ≤ 1 / 2)
    (eigenvalues : Fin (l + 1) → ℝ)
    (vectors : Module.Basis (Fin (l + 1)) ℝ (Fin (l + 1) → ℝ))
    (_he : StrictMono eigenvalues)
    (hv : ∀ i, shifted m l s *ᵥ vectors i = eigenvalues i • vectors i) :
    ∃ c : ℝ, c ≠ 0 ∧
      correction m l s *ᵥ ((aeval (base m l) (filterPolynomial m l s eigenvalues)) *ᵥ
        Pi.single 0 1) = c • vectors (Fin.last l) := by
  let a := parameterA s
  let b := parameterB s
  let T := affineMatrix m l a b
  let P := filterPolynomial m l s eigenvalues
  let e : Fin (l + 1) → ℝ := Pi.single 0 1
  let μ : Fin (l + 1) → ℝ := fun i => eigenvalues i * a + (m : ℝ) * b
  have harg : 0 < s * (1 - s) := mul_pos hs (by linarith)
  have ha : 0 < a := mul_pos (by norm_num) (Real.sqrt_pos.2 harg)
  have hab : a ^ 2 + b ^ 2 = 1 := by
    change (2 * Real.sqrt (s * (1 - s))) ^ 2 + (2 * s - 1) ^ 2 = 1
    rw [mul_pow, Real.sq_sqrt harg.le]
    ring
  have hT : T = a • shifted m l s + ((m : ℝ) * b) • 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [T, affineMatrix, shifted, Matrix.smul_apply, smul_eq_mul]
      change a * base m l i i + b * ((m : ℝ) - 2 * i.val) =
        a * base m l i i + a * ((i.val : ℝ) * (-(2 * b) / a)) + (m : ℝ) * b
      field_simp [ha.ne']
      ring
    · simp [T, affineMatrix, shifted, Matrix.smul_apply, smul_eq_mul, hij]
  have heT (i : Fin (l + 1)) : T *ᵥ vectors i = μ i • vectors i := by
    rw [hT, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hv, smul_smul, ← add_smul]
    simp [μ, mul_comm a]
  have hdeg : P.natDegree = l := by
    unfold P filterPolynomial
    rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
  have hmonic : P.Monic := by
    exact monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hfilter : correction m l s *ᵥ ((aeval (base m l) P) *ᵥ e) = (aeval T P) *ᵥ e := by
    rw [evaluate_vector _ P (d := l + 1) (by omega), evaluate_vector T P (d := l + 1) (by omega)]
    change (correction m l s).mulVecLin _ = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_smul]
    congr 1
    exact (power_properties m l hm s hab j (by simpa using hj)).2.2
  have hnonzero : correction m l s *ᵥ ((aeval (base m l) P) *ᵥ e) ≠ 0 := by
    intro hz
    have hlast := congrFun hz (Fin.last l)
    rw [correction_last m l hm s] at hlast
    have hlast' : ((aeval (base m l) P) *ᵥ e) (Fin.last l) = 0 :=
      (mul_eq_zero.mp hlast).resolve_left (pow_ne_zero _ ha.ne')
    have hzero : (encode m l ((aeval (base m l) P) *ᵥ e)).coeff l = 0 := by
      rw [encode_coeff, extend, dif_pos (Nat.lt_succ_self l)]
      simp [show (⟨l, Nat.lt_succ_self l⟩ : Fin (l + 1)) = Fin.last l from rfl, hlast']
    rw [evaluate_vector _ P (d := l + 1) (by omega), map_sum, finsetSum_coeff,
      Finset.sum_range_succ] at hzero
    have hsm : ∑ j ∈ Finset.range l, (encode m l
        (P.coeff j • ((base m l ^ j) *ᵥ e))).coeff l = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hd := (power_properties m l hm s hab j hj'.le).1
      rw [map_smul, coeff_smul, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd hj'), smul_zero]
    have hlead : P.coeff l = 1 := by simpa only [hdeg] using hmonic.coeff_natDegree
    rw [hsm, zero_add, map_smul, coeff_smul, hlead, one_smul] at hzero
    exact (ne_of_gt (power_properties m l hm s hab l le_rfl).2.1) hzero
  have hroot (i : Fin (l + 1)) (hi : i ≠ Fin.last l) : P.eval (μ i) = 0 := by
    have hil : i.val < l := by
      exact lt_of_le_of_ne (Fin.le_last i) (fun h => hi (Fin.ext h))
    let j : Fin l := ⟨i.val, hil⟩
    have hj : j.castSucc = i := rfl
    unfold P filterPolynomial
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [μ, a, b, hj]
  have hdiag : (aeval T P) *ᵥ e = (P.eval (μ (Fin.last l)) *
      vectors.repr e (Fin.last l)) • vectors (Fin.last l) := by
    conv_lhs => rw [← vectors.sum_repr e]
    change (aeval T P).mulVecLin _ = _
    rw [map_sum, Finset.sum_eq_single (Fin.last l)]
    · rw [map_smul, Matrix.mulVecLin_apply, eigen_eval _ _ _ _ (heT _), smul_smul, mul_comm]
    · intro i _ hi
      rw [map_smul, Matrix.mulVecLin_apply, eigen_eval _ _ _ _ (heT _), hroot i hi, zero_smul,
        smul_zero]
    · simp
  refine ⟨_, ?_, hfilter.trans hdiag⟩
  intro hc
  exact hnonzero (by simpa [hc] using hfilter.trans hdiag)

end

end OMA.P_mo_503528

open OMA.P_mo_503528 in
theorem OMA.solution : type_of% @OMA.S_mo_503528.main := by
  exact main_aux
