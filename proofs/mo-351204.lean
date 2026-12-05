import OMAStatements.S_mo_351204
import Mathlib

open Matrix

private theorem notMinus {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (A B : Matrix.SpecialLinearGroup (Fin 2) R)
    (h : ((A * B * A⁻¹ * B⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = -1) : False := by
  have hh : (A * B * A⁻¹ * B⁻¹) * (B * A) = A * B := by group
  have hg := congrArg (fun T : Matrix.SpecialLinearGroup (Fin 2) R => (T : Matrix (Fin 2) (Fin 2) R)) hh
  change ((A * B * A⁻¹ * B⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * (B.val * A.val) = A.val * B.val at hg
  rw [h, neg_one_mul] at hg
  have h00 := congrFun (congrFun hg 0) 0
  have h01 := congrFun (congrFun hg 0) 1
  have h10 := congrFun (congrFun hg 1) 0
  have h11 := congrFun (congrFun hg 1) 1
  have hA := A.det_coe; have hB := B.det_coe
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply] at h00 h01 h10 h11
  rw [Matrix.det_fin_two] at hA hB
  have htrA : A.1 1 1 = -A.1 0 0 := by grobner
  have htrB : B.1 1 1 = -B.1 0 0 := by grobner
  have hcontra : (A.1 0 1 * B.1 1 0 - A.1 1 0 * B.1 0 1)^2 + 4*(1+(A.1 0 0)^2+(B.1 0 0)^2) = 0 := by grobner
  nlinarith only [hcontra, sq_nonneg (A.1 0 1 * B.1 1 0 - A.1 1 0 * B.1 0 1), sq_nonneg (A.1 0 0), sq_nonneg (B.1 0 0)]

theorem OMA.solution : type_of% @OMA.S_mo_351204.main := by
  constructor <;> rintro ⟨A,B,h⟩ <;> exact notMinus A B h
