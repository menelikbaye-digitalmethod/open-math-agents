import OMAStatements.S_mo_468571
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_468571.main := by
  intro S _ _ _ K _ _ r t _ _
  let a := r*t
  change _ = ∑' n : ℕ, (Real.exp (-a) * a^n / n.factorial) • K^n
  have h : t • (r • (K - 1)) = (-a) • (1 : Matrix S S ℝ) + a • K := by
    rw [smul_smul, mul_comm t r, smul_sub, neg_smul]; abel
  rw [h, Matrix.exp_add_of_commute _ _ (((Commute.one_left K).smul_left (-a)).smul_right a)]
  have hd : NormedSpace.exp ((-a) • (1 : Matrix S S ℝ)) = Real.exp (-a) • 1 := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal, Matrix.smul_one_eq_diagonal]
    congr 1
    ext i
    simp [← Real.exp_eq_exp_ℝ]
  rw [hd, smul_mul_assoc, one_mul, NormedSpace.exp_eq_tsum ℝ, ← tsum_const_smul'']
  apply tsum_congr
  intro n
  rw [smul_pow, smul_smul, smul_smul]
  congr 1
  ring
