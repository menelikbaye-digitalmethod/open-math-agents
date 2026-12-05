import OMAStatements.S_mo_418461
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418461.main) := by
  intro h
  set x : Matrix (Fin 4) (Fin 4) ℂ :=
    !![0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0] with hx
  set y : Matrix (Fin 4) (Fin 4) ℂ :=
    !![0, -3, 0, 0; 0, 0, 0, 0; 1, -1, 3, 0; 1, 0, 1, 3] with hy
  have hx3 : x ^ 3 = 0 := by
    rw [hx]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
  have hc : x * y - y * x + 1 = Matrix.vecMulVec ![1, 1, 1, 0] ![1, 0, 3, 0] := by
    rw [hx, hy]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMulVec_apply, Matrix.one_apply] <;>
      norm_num
  have hle : (x * y - y * x + 1).rank ≤ 1 := by
    rw [hc]
    exact Matrix.rank_vecMulVec_le _ _
  have hge : 1 ≤ (x * y - y * x + 1).rank := by
    have hdet : ((x * y - y * x + 1).submatrix ![0] ![0]).det ≠ 0 := by
      rw [hc]
      rw [Matrix.det_fin_one]
      simp [Matrix.vecMulVec_apply]
    have h1 := Matrix.rank_of_det_ne_zero hdet
    have h2 := Matrix.rank_submatrix_le (x * y - y * x + 1) ![(0 : Fin 4)] ![(0 : Fin 4)]
    rw [Fintype.card_fin] at h1
    omega
  exact h 4 x y ⟨3, hx3⟩ (le_antisymm hle hge) hx3
