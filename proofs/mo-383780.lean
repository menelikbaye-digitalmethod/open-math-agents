import OMAStatements.S_mo_383780
import Mathlib

open OMA.S_mo_383780
open scoped ComplexOrder

private theorem midpoint_unit {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.conjTranspose = -A) : IsUnit (1 - A) := by
  have hP : ((1 - A).conjTranspose * (1 - A)).PosDef := by
    have he : (1 - A).conjTranspose * (1 - A) = 1 + A.conjTranspose * A := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA]
      noncomm_ring
    rw [he]
    exact Matrix.PosDef.add_posSemidef Matrix.PosDef.one (Matrix.posSemidef_conjTranspose_mul_self A)
  apply (Matrix.isUnit_iff_isUnit_det _).2
  rw [isUnit_iff_ne_zero]
  intro hz
  have hd := hP.det_pos
  rw [Matrix.det_mul, hz, mul_zero] at hd
  exact (lt_irrefl _ hd)

theorem OMA.solution : type_of% @OMA.S_mo_383780.main := by
  intro N H _ hH t h ht hh U
  dsimp only
  let B := H (t + h / 2)
  let c : ℂ := ↑(h / 2 : ℝ)
  let A : Mat N := c • B
  let Y : Mat N := (1 - A)⁻¹ * U
  let V : Mat N := (1 + A) * Y
  change IsUnit (1 - A) ∧ (∃! W : Mat N, W = U + A * W) ∧
    Y = U + A * Y ∧ V = U + (↑h : ℂ) • (B * Y) ∧
    V.conjTranspose * V = U.conjTranspose * U ∧
    V.transpose * J N * V = U.transpose * J N * U
  obtain ⟨hB, hBJ⟩ := hH (t + h / 2) (by linarith)
  have hA : A.conjTranspose = -A := by
    simp [A, c, B, Matrix.conjTranspose_smul, hB, smul_neg]
  have hAJ : A.transpose * J N + J N * A = 0 := by
    change (c • B).transpose * J N + J N * (c • B) = 0
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hBJ, smul_zero]
  have hu := midpoint_unit A hA
  have hd := (Matrix.isUnit_iff_isUnit_det (1 - A)).1 hu
  have hUY : (1 - A) * Y = U := Matrix.mul_nonsing_inv_cancel_left _ _ hd
  have hy : Y = U + A * Y := by
    rw [← hUY]
    noncomm_ring
  refine ⟨hu, ⟨Y, hy, ?_⟩, hy, ?_, ?_, ?_⟩
  · intro W hw
    have hw' : (1 - A) * W = U := by
      rw [sub_mul, one_mul, sub_eq_iff_eq_add]
      exact hw
    calc
      W = (1 - A)⁻¹ * ((1 - A) * W) := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ hd, one_mul]
      _ = Y := by rw [hw']
  · have hc : c + c = (↑h : ℂ) := by
      dsimp [c]
      rw [← Complex.ofReal_add]
      congr 1
      ring
    calc
      V = U + (A * Y + A * Y) := by
        change (1 + A) * Y = U + (A * Y + A * Y)
        rw [← hUY]
        noncomm_ring
      _ = _ := by rw [show A = c • B from rfl, Matrix.smul_mul, ← add_smul, hc]
  · have he : (1 + A).conjTranspose * (1 + A) = (1 - A).conjTranspose * (1 - A) := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA]
      noncomm_ring
    calc
      V.conjTranspose * V = Y.conjTranspose * ((1 + A).conjTranspose * (1 + A)) * Y := by
        simp only [V, Matrix.conjTranspose_mul, mul_assoc]
      _ = Y.conjTranspose * ((1 - A).conjTranspose * (1 - A)) * Y := by rw [he]
      _ = U.conjTranspose * U := by rw [← hUY]; simp only [Matrix.conjTranspose_mul, mul_assoc]
  · have he : (1 + A).transpose * J N * (1 + A) = (1 - A).transpose * J N * (1 - A) := by
      rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one]
      have hz : A.transpose * J N = -(J N * A) := eq_neg_of_add_eq_zero_left hAJ
      simp only [add_mul, sub_mul, one_mul, mul_add, mul_sub, mul_one, hz]
      noncomm_ring
    calc
      V.transpose * J N * V = Y.transpose * ((1 + A).transpose * J N * (1 + A)) * Y := by
        simp only [V, Matrix.transpose_mul, mul_assoc]
      _ = Y.transpose * ((1 - A).transpose * J N * (1 - A)) * Y := by rw [he]
      _ = U.transpose * J N * U := by rw [← hUY]; simp only [Matrix.transpose_mul, mul_assoc]
