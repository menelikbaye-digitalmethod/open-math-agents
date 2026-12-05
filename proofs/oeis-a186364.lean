import OMAStatements.S_oeis_a186364

namespace OMA.S_oeis_a186364

open PowerSeries

private abbrev Series := PowerSeries ℚ

private noncomputable abbrev D := derivative ℚ

@[simp] private theorem sin_constant : constantCoeff (sin ℚ) = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply, sin]

@[simp] private theorem cos_constant : constantCoeff (cos ℚ) = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply, cos]

private theorem d_sin : D (sin ℚ) = cos ℚ := by
  ext n
  rw [coeff_derivative]
  simp only [sin, cos, coeff_mk, Algebra.algebraMap_self, RingHom.id_apply,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  by_cases h : Even n
  · have hn : ¬ Even (n + 1) := by simp only [Nat.even_iff] at h ⊢; omega
    have he : (n + 1) / 2 = n / 2 := by
      have hm := Nat.even_iff.mp h
      omega
    rw [if_neg hn, if_pos h, he]
    have hn' : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp
  · have hn : Even (n + 1) := by simp only [Nat.even_iff] at h ⊢; omega
    rw [if_pos hn, if_neg h, zero_mul]

private theorem d_cos : D (cos ℚ) = -sin ℚ := by
  ext n
  rw [coeff_derivative]
  simp only [sin, cos, map_neg, coeff_mk, Algebra.algebraMap_self, RingHom.id_apply,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  by_cases h : Even n
  · have hn : ¬ Even (n + 1) := by simp only [Nat.even_iff] at h ⊢; omega
    rw [if_neg hn, if_pos h, zero_mul, neg_zero]
  · have hn : Even (n + 1) := by simp only [Nat.even_iff] at h ⊢; omega
    have he : (n + 1) / 2 = n / 2 + 1 := by
      have hm : n % 2 ≠ 0 := by simpa only [Nat.even_iff] using h
      omega
    rw [if_pos hn, if_neg h, he, pow_succ]
    have hn' : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp

private theorem sin_sq_add_cos_sq : (sin ℚ)^2 + (cos ℚ)^2 = 1 := by
  apply derivative.ext
  · rw [map_add, derivative_pow, derivative_pow, d_cos, d_sin, derivative_one]
    norm_num
    ring
  · simp

private noncomputable def sineDenom : Series := 1 - sin ℚ

@[simp] private theorem sineDenom_constant : constantCoeff sineDenom = 1 := by
  simp [sineDenom]

private theorem sineDenom_inverse : sineDenom * sineDenom⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

private theorem d_neg_exp : D (rescale (-1) (exp ℚ)) = -rescale (-1) (exp ℚ) := by
  ext n
  simp only [coeff_derivative, map_neg, coeff_rescale, coeff_exp, Algebra.algebraMap_self,
    RingHom.id_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp

private noncomputable def y : Series := cos ℚ * sineDenom⁻¹ - 1

@[simp] private theorem y_constant : constantCoeff y = 0 := by simp [y]

@[simp] private theorem egf_constant : constantCoeff egf = 1 := by
  have he : constantCoeff (rescale (-1) (exp ℚ)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_exp]
  change constantCoeff (rescale (-1) (exp ℚ) * sineDenom⁻¹) = 1
  simp [he]

private theorem d_egf : D egf = egf * y := by
  change D (rescale (-1) (exp ℚ) * sineDenom⁻¹) =
    rescale (-1) (exp ℚ) * sineDenom⁻¹ * y
  simp only [Derivation.leibniz, smul_eq_mul, d_neg_exp, derivative_inv',
    sineDenom, map_sub, derivative_one, d_sin, zero_sub, y]
  ring

private theorem d_y : D y = 1 + y + C (1 / 2 : ℚ) * y ^ 2 := by
  have hhalf : (2 : Series) * C (1 / 2 : ℚ) = 1 := by
    calc
      (2 : Series) * C (1 / 2 : ℚ) = C (2 * (1 / 2) : ℚ) := by
        rw [map_mul, map_ofNat]
      _ = 1 := by norm_num
  have hcos : (cos ℚ)^2 = sineDenom * (1 + sin ℚ) := by
    unfold sineDenom
    linear_combination sin_sq_add_cos_sq
  have hsq : (cos ℚ * sineDenom⁻¹)^2 = (1 + sin ℚ) * sineDenom⁻¹ := by
    rw [mul_pow, hcos, pow_two]
    linear_combination ((1 + sin ℚ) * sineDenom⁻¹) * sineDenom_inverse
  have hinv : sineDenom⁻¹ - sin ℚ * sineDenom⁻¹ = 1 := by
    simpa only [sineDenom, sub_mul, one_mul] using sineDenom_inverse
  have htwo : (2 : Series) ≠ 0 := by
    intro h
    have hc := congrArg (constantCoeff (R := ℚ)) h
    rw [map_ofNat] at hc
    norm_num at hc
  apply mul_left_cancel₀ (a := (2 : Series)) htwo
  have hderiv : D y = -(sin ℚ) * sineDenom⁻¹ +
      (cos ℚ * sineDenom⁻¹)^2 := by
    simp only [y, map_sub, derivative_one, sub_zero, Derivation.leibniz, smul_eq_mul,
      d_cos, derivative_inv', sineDenom, d_sin, zero_sub]
    ring
  rw [hderiv]
  change (2 : Series) * (-(sin ℚ) * sineDenom⁻¹ + (cos ℚ * sineDenom⁻¹)^2) =
    2 * (1 + (cos ℚ * sineDenom⁻¹ - 1) + C (1 / 2 : ℚ) *
      (cos ℚ * sineDenom⁻¹ - 1)^2)
  linear_combination hsq + hinv - (cos ℚ * sineDenom⁻¹ - 1)^2 * hhalf

/-- Multiplying the EGF by powers of y gives a three-term differential recurrence. -/
private noncomputable def basis (k : ℕ) : Series := egf * y ^ k

private theorem d_basis_zero : D (basis 0) = basis 1 := by
  simpa [basis] using d_egf

private theorem d_basis_succ (k : ℕ) :
    D (basis (k + 1)) =
      C (k + 1 : ℚ) * basis k +
      C (k + 1 : ℚ) * basis (k + 1) +
      C ((k + 3 : ℚ) / 2) * basis (k + 2) := by
  have hc : C ((k + 3 : ℚ) / 2) =
      1 + C (k + 1 : ℚ) * C (1 / 2 : ℚ) := by
    rw [← map_mul, ← map_one (C (R := ℚ)), ← map_add]
    congr 1
    ring
  rw [basis, Derivation.leibniz, derivative_pow, d_egf, d_y, hc]
  simp only [smul_eq_mul, Nat.add_sub_cancel, basis, Nat.cast_succ, map_add, map_one,
    map_natCast]
  rw [pow_succ y (k + 1), pow_succ y k]
  ring

private noncomputable def ordinary (f : Series) : Series :=
  mk fun n => (n.factorial : ℚ) * coeff n f

private theorem ordinary_add (f g : Series) : ordinary (f + g) = ordinary f + ordinary g := by
  ext n
  simp [ordinary, mul_add]

private theorem ordinary_C_mul (a : ℚ) (f : Series) :
    ordinary (C a * f) = C a * ordinary f := by
  ext n
  simp [ordinary, coeff_C_mul]
  ring

private theorem ordinary_step (f : Series) :
    ordinary f = C (constantCoeff f) + X * ordinary (D f) := by
  ext n
  cases n with
  | zero => simp [ordinary, coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    simp only [ordinary, coeff_mk, map_add, coeff_C, Nat.succ_ne_zero, if_false, zero_add,
      coeff_succ_X_mul, coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring

/-- Remove the initial X ^ k and k! from the ordinary series of the k-th basis element. -/
private noncomputable def normalized (k : ℕ) : Series :=
  mk fun n => ((n + k).factorial : ℚ) / (k.factorial : ℚ) * coeff (n + k) (basis k)

private theorem y_factor : ∃ u : Series, y = X * u ∧ constantCoeff u = 1 := by
  obtain ⟨u, hu⟩ := (PowerSeries.X_dvd_iff.mpr y_constant)
  have h := congrArg (coeff 0) d_y
  rw [coeff_derivative] at h
  norm_num at h
  have hc : coeff 1 y = 1 := by simpa [coeff_zero_eq_constantCoeff_apply] using h
  refine ⟨u, hu, ?_⟩
  rwa [hu, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] at hc

private theorem basis_factor (k : ℕ) :
    ∃ v : Series, basis k = X ^ k * v ∧ constantCoeff v = 1 := by
  obtain ⟨u, hu, hc⟩ := y_factor
  refine ⟨egf * u ^ k, ?_, by simp [hc]⟩
  rw [basis, hu, mul_pow]
  ring

@[simp] private theorem normalized_constant (k : ℕ) : constantCoeff (normalized k) = 1 := by
  obtain ⟨v, hv, hc⟩ := basis_factor k
  rw [normalized, constantCoeff_mk, zero_add, hv]
  have h : coeff k (X ^ k * v) = 1 := by
    simpa [coeff_zero_eq_constantCoeff_apply, hc] using (coeff_X_pow_mul v k 0)
  rw [h, mul_one]
  exact div_self (by positivity)

private noncomputable def factorialScalar (k : ℕ) : Series :=
  C (k.factorial : ℚ)

private theorem ordinary_basis (k : ℕ) :
    ordinary (basis k) = factorialScalar k * (X ^ k * normalized k) := by
  ext n
  simp only [ordinary, factorialScalar, coeff_mk, coeff_C_mul]
  by_cases h : k ≤ n
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm k d, coeff_X_pow_mul, normalized, coeff_mk]
    have hk : (k.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  · have hn : n < k := by omega
    obtain ⟨v, hv, _⟩ := basis_factor k
    rw [hv]
    have zeroBelow (f : Series) : coeff n (X ^ k * f) = 0 :=
      PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _) n hn
    rw [zeroBelow, zeroBelow, mul_zero, mul_zero]

private theorem factorialScalar_succ (k : ℕ) :
    factorialScalar (k + 1) = C (k + 1 : ℚ) * factorialScalar k := by
  simp [factorialScalar, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]

private theorem factorialScalar_ne_zero (k : ℕ) : factorialScalar k ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp [factorialScalar, Nat.factorial_ne_zero] at h'

private noncomputable def quadraticHalf (k : ℕ) : Series :=
  C ((k + 2 : ℚ) / 2) * C (k + 1 : ℚ) * X ^ 2

private theorem twice_quadraticHalf (k : ℕ) :
    2 * quadraticHalf k = quadraticTerm k := by
  unfold quadraticHalf quadraticTerm
  rw [← mul_assoc, ← mul_assoc, ← map_ofNat (C (R := ℚ)) 2, ← map_mul, ← map_mul]
  congr 2
  ring

private theorem normalized_zero_eq : normalized 0 = 1 + quadraticHalf 0 * normalized 1 := by
  have h := ordinary_step (basis 0)
  rw [d_basis_zero, ordinary_basis 0, ordinary_basis 1] at h
  simpa [basis, factorialScalar, quadraticHalf, pow_two, mul_assoc] using h

private theorem normalized_succ_eq (k : ℕ) :
    normalized (k + 1) = normalized k + C (k + 1 : ℚ) * X * normalized (k + 1) +
      quadraticHalf (k + 1) * normalized (k + 2) := by
  have h := ordinary_step (basis (k + 1))
  have hc : constantCoeff (basis (k + 1)) = 0 := by simp [basis, pow_succ]
  rw [hc, map_zero, zero_add, d_basis_succ, ordinary_add, ordinary_add,
    ordinary_C_mul, ordinary_C_mul, ordinary_C_mul, ordinary_basis, ordinary_basis k,
    ordinary_basis (k + 2)] at h
  have hfac := factorialScalar_succ k
  have hfac' : factorialScalar (k + 2) = C (↑(k + 1) + 1 : ℚ) * factorialScalar (k + 1) :=
    factorialScalar_succ (k + 1)
  apply mul_left_cancel₀ (a := factorialScalar (k + 1) * (X : Series)^(k + 1))
    (mul_ne_zero (factorialScalar_ne_zero _) (pow_ne_zero _ X_ne_zero))
  rw [hfac', pow_succ (X : Series) (k + 1)] at h
  rw [quadraticHalf, Nat.cast_succ]
  have hscalar : (k : ℚ) + 1 + 2 = k + 3 := by ring
  rw [hscalar, pow_two]
  rw [Nat.cast_succ] at h
  rw [pow_succ (X : Series) k] at h ⊢
  linear_combination h - X ^ k * X * normalized k * hfac

private noncomputable def previous : ℕ → Series
  | 0 => 1
  | k + 1 => normalized k

@[simp] private theorem previous_constant (k : ℕ) : constantCoeff (previous k) = 1 := by
  cases k <;> simp [previous]

private theorem normalized_eq (k : ℕ) :
    normalized k = previous k + C (k : ℚ) * X * normalized k +
      quadraticHalf k * normalized (k + 1) := by
  cases k with
  | zero => simpa [previous] using normalized_zero_eq
  | succ k => simpa [previous, Nat.cast_succ] using normalized_succ_eq k

/-- Ratios of successive normalized series give the Jacobi fraction tails. -/
private noncomputable def jacobi (k : ℕ) : Series := normalized k * (previous k)⁻¹

@[simp] private theorem jacobi_constant (k : ℕ) : constantCoeff (jacobi k) = 1 := by
  simp [jacobi]

private theorem jacobi_mul_previous (k : ℕ) : jacobi k * previous k = normalized k := by
  have hi := PowerSeries.inv_mul_cancel (previous k) (by simp)
  rw [jacobi, mul_assoc, hi, mul_one]

private theorem jacobi_eq (k : ℕ) :
    (linearTerm k - quadraticHalf k * jacobi (k + 1)) * jacobi k = 1 := by
  have hp : previous k ≠ 0 := by
    intro h
    simpa using congrArg constantCoeff h
  apply mul_right_cancel₀ (b := previous k) hp
  rw [mul_assoc, jacobi_mul_previous, one_mul, linearTerm]
  have hn : jacobi (k + 1) * normalized k = normalized (k + 1) :=
    jacobi_mul_previous (k + 1)
  linear_combination normalized_eq k - quadraticHalf k * hn

private noncomputable def tails (k : ℕ) : Series := linearTerm k * jacobi k

@[simp] private theorem linearTerm_constant (k : ℕ) : constantCoeff (linearTerm k) = 1 := by
  simp [linearTerm]

end OMA.S_oeis_a186364

open OMA.S_oeis_a186364 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a186364.main := by
  refine ⟨tails, ?_, fun k => ⟨by simp [tails], ?_⟩⟩
  · simp [tails, linearTerm, jacobi, previous, normalized, ogf, basis]
  · rw [← twice_quadraticHalf k]
    simp only [tails]
    linear_combination (2 * linearTerm (k + 1) * linearTerm k) * jacobi_eq k
