import OMAStatements.S_mo_386307
import Mathlib

-- Disproof: n = 1, a = (1, 0), b = (0, 1) gives V(a, b) = 1, and M = diag(1, -1) gives
-- V(a', b') = diag(1, -1), which sends (1, 1) to (1, -1), not a multiple of (1, 1).
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_386307
open OMA.S_mo_386307

lemma V_id : V 1 ![1, 0] ![0, 1] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [V]

theorem solution : ¬ (type_of% @OMA.S_mo_386307.main) := by
  intro h
  have hdet : (V 1 ![1, 0] ![0, 1]).det ≠ 0 := by rw [V_id]; simp
  have hM : IsUnit (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ).det := by
    rw [Matrix.det_fin_two_of]; norm_num
  obtain ⟨μ, hμ⟩ := h 1 ![1, 0] ![0, 1] hdet !![1, 0; 0, -1] hM
  rw [V_id, inv_one, mul_one] at hμ
  have h0 := congrFun hμ 0
  have h1 := congrFun hμ 1
  simp [V, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  linarith

end OMA.P_mo_386307

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386307.main) := OMA.P_mo_386307.solution
