import OMAStatements.S_mo_309419
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.Order

open Matrix OMA.S_mo_309419
open scoped MatrixOrder Matrix.Norms.L2Operator

private theorem darboux_transpose (n m : ℕ) : (J n m)ᵀ = -J n m := by
  unfold J
  rw [transpose_sub, transpose_transpose, neg_sub]

private theorem congruence_of_normalization {n : ℕ}
    {X R A T S : Matrix (Fin n) (Fin n) ℝ}
    (hRt : Rᵀ = R) (hRdet : IsUnit R.det) (hSq : R * R = S)
    (hComm : Commute R T) (hForm : Xᵀ * A * X = S * T) :
    (X * R⁻¹)ᵀ * A * (X * R⁻¹) = T := by
  calc
    (X * R⁻¹)ᵀ * A * (X * R⁻¹) = R⁻¹ * (Xᵀ * A * X) * R⁻¹ := by
      rw [transpose_mul, transpose_nonsing_inv, hRt]
      simp only [mul_assoc]
    _ = (R⁻¹ * R) * (R * T) * R⁻¹ := by
      rw [hForm, ← hSq]
      simp only [mul_assoc]
    _ = T := by
      rw [R.nonsing_inv_mul hRdet, one_mul, hComm.eq, mul_assoc, R.mul_nonsing_inv hRdet,
        mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_309419.main := by
  intro n A B hA hB p q m _ _ _
  let D₀ := D n p q
  let J₀ := J n m
  change (∃ P, IsUnit P ∧ Pᵀ * A * P = D₀ ∧ Pᵀ * B * P = J₀) ↔
    ∃ X Y, A * X = Y * D₀ ∧ B * X = Y * J₀ ∧ (Xᵀ * Y).PosDef
  constructor
  · rintro ⟨P, hP, hPA, hPB⟩
    have hPdet : IsUnit Pᵀ.det := P.isUnit_det_transpose ((isUnit_iff_isUnit_det P).mp hP)
    have hLeft : (Pᵀ)⁻¹ * Pᵀ = 1 := Pᵀ.nonsing_inv_mul hPdet
    refine ⟨P, (Pᵀ)⁻¹, ?_, ?_, ?_⟩
    · rw [← hPA, ← mul_assoc, ← mul_assoc, hLeft, one_mul]
    · rw [← hPB, ← mul_assoc, ← mul_assoc, hLeft, one_mul]
    · rw [Pᵀ.mul_nonsing_inv hPdet]
      exact PosDef.one
  · rintro ⟨X, Y, hAX, hBX, hPos⟩
    set S := Xᵀ * Y with hS
    have hSt : Sᵀ = S := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hPos.isHermitian.eq
    have hAt : Aᵀ = A := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hA.eq
    have hDt : D₀ᵀ = D₀ := (isSymm_diagonal _).eq
    have hJt : J₀ᵀ = -J₀ := darboux_transpose n m
    have hXD : Xᵀ * A * X = S * D₀ := by rw [mul_assoc, hAX, ← mul_assoc]
    have hXJ : Xᵀ * B * X = S * J₀ := by rw [mul_assoc, hBX, ← mul_assoc]
    have hCommD : Commute S D₀ := by
      calc
        S * D₀ = Xᵀ * A * X := hXD.symm
        _ = D₀ * S := by
          simpa only [transpose_mul, transpose_transpose, hAt, hDt, hSt, mul_assoc] using
            congrArg Matrix.transpose hXD
    have hCommJ : Commute S J₀ := by
      calc
        S * J₀ = Xᵀ * B * X := hXJ.symm
        _ = J₀ * S := by
          apply neg_injective
          simpa only [transpose_mul, transpose_transpose, hB, hJt, hSt, neg_mul, mul_neg,
            mul_assoc] using congrArg Matrix.transpose hXJ
    let R := CFC.sqrt S
    have hSq : R * R = S := CFC.sqrt_mul_sqrt_self S hPos.posSemidef.nonneg
    have hRt : Rᵀ = R := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (CFC.sqrt_nonneg S).posSemidef.isHermitian.eq
    have hSdet : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hPos.isUnit
    have hXdet : IsUnit X.det := by
      rw [hS, det_mul, det_transpose] at hSdet
      exact isUnit_of_mul_isUnit_left hSdet
    have hRdet : IsUnit R.det := by
      rw [← hSq, det_mul] at hSdet
      exact isUnit_of_mul_isUnit_left hSdet
    have hRD : Commute R D₀ := hCommD.cfcₙ_nnreal NNReal.sqrt
    have hRJ : Commute R J₀ := hCommJ.cfcₙ_nnreal NNReal.sqrt
    exact ⟨X * R⁻¹, ((isUnit_iff_isUnit_det X).mpr hXdet).mul
      ((isUnit_iff_isUnit_det R⁻¹).mpr (R.isUnit_nonsing_inv_det hRdet)),
      congruence_of_normalization hRt hRdet hSq hRD hXD,
      congruence_of_normalization hRt hRdet hSq hRJ hXJ⟩
