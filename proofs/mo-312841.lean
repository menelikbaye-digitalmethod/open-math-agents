import OMAStatements.S_mo_312841

/-!
Proof. Let `S = √A` (positive definite, `S² = A`), `C = S⁻¹ B S⁻¹` (positive definite) and
`R = √C`, so the mean is `G = S R S`, positive definite as a congruence of `R`. Then
`G A⁻¹ G = S R S S⁻¹ S⁻¹ S R S = S R² S = B`. If `X` is positive definite with `X A⁻¹ X = B`,
then `Y = S⁻¹ X S⁻¹` is positive definite with `Y² = C`, so `Y = R` by uniqueness of the
positive square root and `X = S R S = G`. Finally, for invertible `X`,
`(X A⁻¹ X)(X⁻¹ A X⁻¹) = 1`, which gives the equivalence of the two equations.
-/

namespace OMA.S_mo_312841

open scoped MatrixOrder ComplexOrder
open Matrix

theorem conj_posDef {n : ℕ} {M P : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosDef) (hP : P.PosDef) :
    (P * M * P).PosDef := by
  have hu : IsUnit P := hP.isUnit
  have hinj : Function.Injective P.mulVec := mulVec_injective_iff_isUnit.2 hu
  have := hM.conjTranspose_mul_mul_same hinj
  rwa [hP.isHermitian.eq] at this

end OMA.S_mo_312841

open scoped MatrixOrder ComplexOrder in
open Matrix OMA.S_mo_312841 in
theorem OMA.solution : type_of% @OMA.S_mo_312841.main := by
  intro n A B hA hB
  have hA0 : (0 : Matrix (Fin n) (Fin n) ℂ) ≤ A := nonneg_iff_posSemidef.2 hA.posSemidef
  set S := CFC.sqrt A with hSdef
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA0
  have hSpos : S.PosDef := isStrictlyPositive_iff_posDef.1
    (IsStrictlyPositive.sqrt A (isStrictlyPositive_iff_posDef.2 hA))
  have hSd : IsUnit S.det := (isUnit_iff_isUnit_det S).1 hSpos.isUnit
  have hSi : S⁻¹.PosDef := hSpos.inv
  have hS1 : S * S⁻¹ = 1 := mul_nonsing_inv S hSd
  have hS2 : S⁻¹ * S = 1 := nonsing_inv_mul S hSd
  have hAi : A⁻¹ = S⁻¹ * S⁻¹ := by rw [← hSS, Matrix.mul_inv_rev]
  set C := S⁻¹ * B * S⁻¹ with hCdef
  have hC : C.PosDef := conj_posDef hB hSi
  have hC0 : (0 : Matrix (Fin n) (Fin n) ℂ) ≤ C := nonneg_iff_posSemidef.2 hC.posSemidef
  set R := CFC.sqrt C with hRdef
  have hRR : R * R = C := CFC.sqrt_mul_sqrt_self C hC0
  have hRpos : R.PosDef := isStrictlyPositive_iff_posDef.1
    (IsStrictlyPositive.sqrt C (isStrictlyPositive_iff_posDef.2 hC))
  have hG : geomMean A B = S * R * S := rfl
  have hsolve : S * R * S * A⁻¹ * (S * R * S) = B := by
    rw [hAi]
    calc S * R * S * (S⁻¹ * S⁻¹) * (S * R * S)
        = S * R * (S * S⁻¹) * (S⁻¹ * S) * R * S := by simp only [Matrix.mul_assoc]
      _ = S * (R * R) * S := by rw [hS1, hS2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (S * S⁻¹) * B * (S⁻¹ * S) := by rw [hRR, hCdef]; simp only [Matrix.mul_assoc]
      _ = B := by rw [hS1, hS2, Matrix.one_mul, Matrix.mul_one]
  refine ⟨hG ▸ conj_posDef hRpos hSpos, hG ▸ hsolve, ?_, ?_⟩
  · intro X hX hXe
    set Y := S⁻¹ * X * S⁻¹ with hYdef
    have hY : Y.PosDef := conj_posDef hX hSi
    have hY0 : (0 : Matrix (Fin n) (Fin n) ℂ) ≤ Y := nonneg_iff_posSemidef.2 hY.posSemidef
    have hYY : Y * Y = C := by
      rw [hCdef, ← hXe, hAi]
      simp only [hYdef, Matrix.mul_assoc]
    have hRY : R = Y := (CFC.sqrt_eq_iff C Y hC0 hY0).2 hYY
    rw [hG, hRY, hYdef]
    calc X = (S * S⁻¹) * X * (S⁻¹ * S) := by rw [hS1, hS2, Matrix.one_mul, Matrix.mul_one]
      _ = S * (S⁻¹ * X * S⁻¹) * S := by simp only [Matrix.mul_assoc]
  · intro X hX
    have hXd : IsUnit X.det := (isUnit_iff_isUnit_det X).1 hX.isUnit
    have hAd : IsUnit A.det := (isUnit_iff_isUnit_det A).1 hA.isUnit
    have hX1 : X * X⁻¹ = 1 := mul_nonsing_inv X hXd
    have hX2 : X⁻¹ * X = 1 := nonsing_inv_mul X hXd
    have hA1 : A * A⁻¹ = 1 := mul_nonsing_inv A hAd
    have hA2 : A⁻¹ * A = 1 := nonsing_inv_mul A hAd
    have key1 : (X * A⁻¹ * X) * (X⁻¹ * A * X⁻¹) = 1 := by
      calc (X * A⁻¹ * X) * (X⁻¹ * A * X⁻¹) = X * A⁻¹ * (X * X⁻¹) * A * X⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = X * (A⁻¹ * A) * X⁻¹ := by rw [hX1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = 1 := by rw [hA2, Matrix.mul_one, hX1]
    have key2 : (X⁻¹ * A * X⁻¹) * (X * A⁻¹ * X) = 1 := by
      calc (X⁻¹ * A * X⁻¹) * (X * A⁻¹ * X) = X⁻¹ * A * (X⁻¹ * X) * A⁻¹ * X := by
            simp only [Matrix.mul_assoc]
        _ = X⁻¹ * (A * A⁻¹) * X := by rw [hX2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = 1 := by rw [hA1, Matrix.mul_one, hX2]
    constructor
    · intro h; rw [← h]; exact key2
    · intro h
      calc X * A⁻¹ * X = (X * A⁻¹ * X) * ((X⁻¹ * A * X⁻¹) * B) := by rw [h, Matrix.mul_one]
        _ = ((X * A⁻¹ * X) * (X⁻¹ * A * X⁻¹)) * B := by simp only [Matrix.mul_assoc]
        _ = B := by rw [key1, Matrix.one_mul]
