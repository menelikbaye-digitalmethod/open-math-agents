import OMAStatements.S_mo_393370
import Mathlib

open OMA.S_mo_393370 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_393370.main := by
  intro k _ _ n _ X
  constructor
  · intro i j a b
    classical
    simp [cubic, Matrix.mul_apply, Matrix.single_apply, Finset.sum_sub_distrib, ite_and, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  · intro Y h g A
    unfold invDiff cubic
    noncomm_ring [h, g]
    have gx (B : Mat k n) : Y * (X * B) = B := by rw [← mul_assoc, g, one_mul]
    have hx (B : Mat k n) : X * (Y * B) = B := by rw [← mul_assoc, h, one_mul]
    simp [gx,hx]
