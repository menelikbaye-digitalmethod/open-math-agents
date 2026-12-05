import OMAStatements.S_oeis_a125189

namespace OMA.S_oeis_a125189

open PowerSeries

private lemma argument_zero : constantCoeff (radicand - 1) = 0 := by
  simp [radicand]

private lemma argument_hasSubst : HasSubst (radicand - 1) :=
  HasSubst.of_constantCoeff_zero' argument_zero

private lemma radical_constant : constantCoeff radical = 1 := by
  have hz := constantCoeff_subst_eq_zero argument_zero
    (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) (by simp)
  have hOne : subst (radicand - 1) (1 : Series) = (1 : Series) := by
    rw [← coe_substAlgHom argument_hasSubst, map_one]
  rw [← PowerSeries.constantCoeff_eq, subst_sub argument_hasSubst, hOne, ← radical,
    map_sub, map_one, sub_eq_zero] at hz
  exact hz

private lemma radical_square : radical ^ 2 = radicand := by
  let h : Series →ₐ[ℚ] Series := substAlgHom argument_hasSubst
  have h₁ : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) ^ 2 = 1 + X := by
    rw [pow_two, ← binomialSeries_add]
    have he : (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) := by norm_num
    rw [he, binomialSeries_nat, pow_one]
  have hs := congrArg h h₁
  have hRad : h (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) = radical := by
    simp only [h, radical, coe_substAlgHom]
  have hX : h X = radicand - 1 := substAlgHom_X argument_hasSubst
  rw [map_pow, map_add, map_one, hRad, hX] at hs
  linear_combination hs

private lemma remove_factor_X (f : Series) (h : constantCoeff f = 0) :
    X * removeX f = f := by
  ext n
  cases n with
  | zero => rw [coeff_zero_X_mul, coeff_zero_eq_constantCoeff_apply, h]
  | succ n => rw [coeff_succ_X_mul, removeX, coeff_mk]

private lemma gf_identity : (X * denominatorFactor) * gf =
    numeratorHead - radicalFactor * radical := by
  have h2 : C (2 : ℚ) = (2 : Series) := map_ofNat (C (R := ℚ)) 2
  have hd : constantCoeff denominatorFactor ≠ 0 := by
    unfold denominatorFactor
    simp only [map_mul, map_sub, map_add, map_pow, map_one, constantCoeff_X]
    rw [← h2, constantCoeff_C]
    norm_num
  have hinv : denominatorFactor * denominatorFactor⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ hd
  have hz : constantCoeff (numeratorHead - radicalFactor * radical) = 0 := by
    simp [numeratorHead, radicalFactor, radical_constant]
  calc
    _ = (X * removeX (numeratorHead - radicalFactor * radical)) *
        (denominatorFactor * denominatorFactor⁻¹) := by unfold gf; ring
    _ = _ := by rw [hinv, mul_one, remove_factor_X _ hz]

private lemma derive_product (f g : Series) :
    derivative ℚ (f * g) = f * derivative ℚ g + g * derivative ℚ f := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

private lemma derivative_radicand :
    derivative ℚ radicand = -4 * X - 12 * X ^ 3 := by
  unfold radicand
  simp only [map_sub, derive_product, derivative_one, derivative_pow, derivative_X,
    mul_one, show derivative ℚ (2 : Series) = 0 from (derivative ℚ).map_natCast 2,
    show derivative ℚ (3 : Series) = 0 from (derivative ℚ).map_natCast 3, mul_zero,
    add_zero]
  ring

private lemma derivative_head :
    derivative ℚ numeratorHead = -4 * X ^ 3 := by
  simp only [numeratorHead, map_sub, derivative_one, derivative_pow, derivative_X, mul_one]
  ring

private lemma derivative_factor :
    derivative ℚ radicalFactor = 2 * (1 + X) := by
  simp only [radicalFactor, derivative_pow, map_add, derivative_one, derivative_X,
    zero_add, mul_one, Nat.reduceSub, Nat.cast_ofNat, pow_one]

private lemma derivative_denominator :
    derivative ℚ (X * denominatorFactor) = 8 * X ^ 3 + 6 * X ^ 2 + 4 * X - 2 := by
  unfold denominatorFactor
  simp only [derive_product, derivative_X, map_add, map_sub, derivative_one, derivative_pow,
    show derivative ℚ (2 : Series) = 0 from (derivative ℚ).map_natCast 2, mul_one,
    mul_zero, add_zero, sub_zero]
  ring

private lemma radical_linear_derivative :
    2 * radicand * derivative ℚ radical = derivative ℚ radicand * radical := by
  have h := congrArg (derivative ℚ) radical_square
  rw [derivative_pow] at h
  norm_num at h
  linear_combination radical * h + (2 * derivative ℚ radical) * radical_square.symm

private lemma numerator_derivative :
    (X * denominatorFactor) * derivative ℚ gf + gf * derivative ℚ (X * denominatorFactor) =
      derivative ℚ numeratorHead - (radicalFactor * derivative ℚ radical +
        radical * derivative ℚ radicalFactor) := by
  have h := congrArg (derivative ℚ) gf_identity
  simpa only [derive_product, map_sub] using h

private lemma eliminated :
    (2 * radicand * radicalFactor * (X * denominatorFactor)) * derivative ℚ gf +
      (2 * radicand * radicalFactor * derivative ℚ (X * denominatorFactor) -
        2 * radicand * derivative ℚ radicalFactor * (X * denominatorFactor) -
        radicalFactor * derivative ℚ radicand * (X * denominatorFactor)) * gf +
      (-2 * radicand * radicalFactor * derivative ℚ numeratorHead +
        2 * radicand * derivative ℚ radicalFactor * numeratorHead +
        radicalFactor * derivative ℚ radicand * numeratorHead) = 0 := by
  linear_combination (2 * radicand * radicalFactor) * numerator_derivative -
    (radicalFactor ^ 2) * radical_linear_derivative -
    (2 * radicand * derivative ℚ radicalFactor + radicalFactor * derivative ℚ radicand) *
      gf_identity

private theorem ode : odeConstant + odeValue * gf + odeDerivative * derivative ℚ gf = 0 := by
  have h : (-4 * (1 + X) : Series) ≠ 0 := by
    intro h
    have hconst := congrArg constantCoeff h
    have h4 : C (4 : ℚ) = (4 : Series) := map_ofNat (C (R := ℚ)) 4
    simp only [map_mul, map_neg, map_add, map_one, constantCoeff_X, add_zero, mul_one,
      map_zero] at hconst
    rw [← h4, constantCoeff_C] at hconst
    norm_num at hconst
  apply mul_left_cancel₀ h
  rw [mul_zero]
  have he := eliminated
  rw [derivative_radicand, derivative_factor, derivative_head, derivative_denominator] at he
  unfold radicand radicalFactor numeratorHead denominatorFactor at he
  unfold odeConstant odeValue odeDerivative
  simp only [map_ofNat, map_one, pow_zero, pow_one, one_mul, mul_one]
  linear_combination he

private lemma coefficient_value (c : ℚ) (k n : ℕ) (hn : k ≤ n) :
    coeff n (C c * X ^ k * gf) = c * a (n - k) := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos hn, a]

private lemma coefficient_diff (c : ℚ) (k n : ℕ) (hn : k ≤ n + 1) :
    coeff n (C c * X ^ k * derivative ℚ gf) =
      c * ((n : ℚ) + 1 - (k : ℚ)) * a (n + 1 - k) := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases hk : k ≤ n
  · rw [if_pos hk, coeff_derivative]
    have he : n - k + 1 = n + 1 - k := by omega
    have hc : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := Nat.cast_sub hk
    rw [hc, ← a, he]
    ring
  · have he : k = n + 1 := by omega
    rw [if_neg hk, he]
    simp

private theorem recurrence (n : ℕ) (hn : 8 ≤ n) :
    ((n : ℚ) + 1) * a n - 3 * a (n - 1) + (-4 * (n : ℚ) + 5) * a (n - 2) +
      (-2 * (n : ℚ) + 7) * a (n - 3) + 3 * a (n - 4) +
      (4 * (n : ℚ) - 5) * a (n - 5) + (8 * (n : ℚ) - 49) * a (n - 6) +
      3 * (2 * (n : ℚ) - 13) * a (n - 7) + 3 * ((n : ℚ) - 8) * a (n - 8) = 0 := by
  have h := congrArg (coeff (R := ℚ) n) ode
  simp (disch := omega) only [odeConstant, odeValue, odeDerivative, add_mul, sub_mul,
    map_add, map_sub, map_zero, coefficient_value, coefficient_diff, coeff_C_mul_X_pow, if_neg] at h
  have h1 : n + 1 - 1 = n := by omega
  have h3 : n + 1 - 3 = n - 2 := by omega
  have h4 : n + 1 - 4 = n - 3 := by omega
  have h6 : n + 1 - 6 = n - 5 := by omega
  have h7 : n + 1 - 7 = n - 6 := by omega
  have h8 : n + 1 - 8 = n - 7 := by omega
  have h9 : n + 1 - 9 = n - 8 := by omega
  simp only [h1, h3, h4, h6, h7, h8, h9, Nat.sub_zero, Nat.cast_one, Nat.cast_ofNat] at h
  linear_combination h

end OMA.S_oeis_a125189

theorem OMA.solution : type_of% @OMA.S_oeis_a125189.main :=
  ⟨OMA.S_oeis_a125189.ode, OMA.S_oeis_a125189.recurrence⟩
