import OMAStatements.S_mo_394496
import Mathlib

-- Problem: Maximum volume submatrices of a Khatri-Rao product of matrix exponentials
-- Upstream: formal-conjectures statements/mo-394496.lean:0 (declaration OMA.S_mo_394496.main)
-- Credit: @labachevskij
-- Refutation with n = 3. Take R2 = 1 (so P2 = 1), mu1 = 2 and the jump chain R1 with
-- 0 -> 1, 1 -> 1 or 2 with probability 1/2 each, 2 absorbing. Diagonalising 2 (R1 - 1)
-- gives P1 exactly; P1 0 1 = 2 e^(-1) - 2 e^(-2) exceeds P1 1 1 = e^(-1) because e > 2.
-- The rows (0,0), (0,1), (2,2) then give a larger determinant than the diagonal rows.

open Matrix OMA.S_mo_394496

namespace OMA.KR

/-- Jump chain: 0 → 1, 1 → 1 or 2 with probability 1/2 each, 2 absorbing. -/
noncomputable def R : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 1 / 2, 1 / 2; 0, 0, 1]

/-- Eigenvectors of `2 • (R - 1)` as columns, and the inverse matrix. -/
def U : Matrix (Fin 3) (Fin 3) ℝ := !![1, 2, 1; 0, 1, 1; 0, 0, 1]
def V : Matrix (Fin 3) (Fin 3) ℝ := !![1, -2, 1; 0, 1, -1; 0, 0, 1]

lemma UV : U * V = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U, V, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

lemma VU : V * U = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U, V, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

lemma decomp : (2 : ℝ) • (R - 1) = U * Matrix.diagonal ![-2, -1, 0] * U⁻¹ := by
  rw [Matrix.inv_eq_right_inv UV]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [R, U, V, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul_diagonal] <;> norm_num

lemma expA : NormedSpace.exp ((2 : ℝ) • (R - 1)) =
    U * Matrix.diagonal ![Real.exp (-2), Real.exp (-1), 1] * V := by
  have hU : IsUnit U := ⟨⟨U, V, UV, VU⟩, rfl⟩
  have hv : (fun i => NormedSpace.exp ((![-2, -1, 0] : Fin 3 → ℝ) i)) =
      ![Real.exp (-2), Real.exp (-1), 1] := by
    funext i
    rw [← Real.exp_eq_exp_ℝ]
    fin_cases i <;> simp
  rw [decomp, Matrix.exp_conj _ _ hU, Matrix.exp_diagonal, Matrix.inv_eq_right_inv UV,
    Pi.exp_def, hv]

lemma conj_eq (a b : ℝ) : U * Matrix.diagonal ![a, b, 1] * V =
    !![a, 2 * b - 2 * a, a - 2 * b + 1; 0, b, 1 - b; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U, V, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul_diagonal] <;> ring

lemma stochR : RightStochastic R := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [R]
  · intro i
    fin_cases i <;> simp [R, Fin.sum_univ_three] <;> norm_num

lemma stochOne : RightStochastic (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_three, Matrix.one_apply]

end OMA.KR

open OMA.KR in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394496.main) := by
  intro h
  have key := h 3 (by norm_num) R 1 2 1 stochR stochOne (by norm_num) one_pos
    ![(0, 0), (0, 1), (2, 2)] (by decide)
  have h1 : transition (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 = 1 := by simp [transition]
  have h2 : transition R 2 = _ := expA.trans (conj_eq _ _)
  rw [h1, h2] at key
  have ha : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9
    norm_num at this ⊢
    linarith
  have hb : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
    rw [← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (-1) := Real.exp_pos _
  simp [selectedMatrix, Matrix.det_fin_three, Matrix.one_apply] at key
  have hpos2 : 0 < Real.exp (-2) := Real.exp_pos _
  have h3 := le_abs_self (2 * Real.exp (-1) - 2 * Real.exp (-2))
  have h4 := le_of_mul_le_mul_left key hpos2
  nlinarith [mul_pos hpos (sub_pos.mpr ha)]
