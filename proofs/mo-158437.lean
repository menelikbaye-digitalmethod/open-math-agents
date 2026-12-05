import OMAStatements.S_mo_158437
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_158437.main := by
  intro K U V W _ _ _ _ _ _ A B C D E F G H J hA hS
  have hAX : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hST : (J - G * A⁻¹ * C) * (J - G * A⁻¹ * C)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hS
  generalize A⁻¹ = X at *
  generalize (J - G * X * C)⁻¹ = T at *
  have hJT : J * T = 1 + G * (X * (C * T)) := by
    rw [Matrix.sub_mul] at hST
    simp only [Matrix.mul_assoc] at hST
    rw [← hST]; abel
  have hinv : fromBlocks A C G J *
      fromBlocks (X + X * C * T * G * X) (-(X * C * T)) (-(T * G * X)) T = 1 := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc A X, hAX]
      simp
    · simp only [Matrix.mul_neg, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc A X, hAX]
      simp
    · simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc J T, hJT]
      simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
      abel
    · simp only [Matrix.mul_neg, Matrix.mul_assoc]
      rw [hJT]; abel
  have hinv' : (fromBlocks A C G J)⁻¹ =
      fromBlocks (X + X * C * T * G * X) (-(X * C * T)) (-(T * G * X)) T :=
    Matrix.inv_eq_right_inv hinv
  refine ⟨?_, ?_⟩
  · exact (Matrix.isUnit_iff_isUnit_det _).mp (IsUnit.of_mul_eq_one _ hinv)
  · rw [hinv', Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc]
    abel
