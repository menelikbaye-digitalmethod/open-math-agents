import OMAStatements.S_oeis_a084611
import Mathlib

open OMA.S_oeis_a084611 Polynomial MeasureTheory Real Complex Filter

instance : Fact (0 < 2 * π) := ⟨by positivity⟩

theorem c (n k : ℕ) : |((P ^ n).coeff k : ℝ)| ≤ √5 ^ n := by
  have h := ((P ^ n).map (algebraMap ℤ ℂ)).fourierCoeff_toAddCircle_natCast k
  rw [coeff_map, fourierCoeff, eq_intCast] at h
  rw [← norm_intCast, ← h]
  refine (norm_integral_le_of_norm_le_const (C := √5 ^ n) (ae_of_all _ fun t => ?_)).trans (by simp)
  have := Complex.sq_norm t.toCircle
  simp [toAddCircle, P, Circle.norm_coe, normSq_apply] at this ⊢
  gcongr
  generalize (t.toCircle : ℂ) = z at *
  apply le_sqrt_of_sq_le
  rw [Complex.sq_norm, normSq_apply]
  simp [pow_two]
  linear_combination -(z.re ^ 2 - 2 * z.re + z.im ^ 2 + 4) * this + 4 * sq_nonneg z.re

theorem l (n : ℕ) : √5 ^ n ≤ (a n : ℝ) ∧ (a n : ℝ) ≤ (2 * n + 1) * √5 ^ n := by
  simp only [a, Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]
  constructor
  · have : ‖aeval I (P ^ n)‖ = √5 ^ n := by
      simp [P, norm_def, normSq_apply]
      norm_num
    rw [← this, aeval_def, eval₂_eq_sum, Polynomial.sum_def]
    exact (norm_sum_le _ _).trans (by simp)
  · refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => c n k).trans ?_
    rw [nsmul_eq_mul]
    gcongr
    have := natDegree_pow_le_of_le n (show P.natDegree ≤ 2 by unfold P; compute_degree)
    have := card_supp_le_succ_natDegree (P ^ n)
    norm_cast
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a084611.main := by
  have h := ((tendsto_rpow_div_mul_add 2 1 (-1) (by norm_num)).comp
    (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))).mul_const √5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using h) ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 1] with n hn
  · rw [one_div, le_rpow_inv_iff_of_pos (by positivity) (by positivity) (Nat.cast_pos.2 hn)]
    simpa using (l n).1
  · rw [one_div, div_mul_cancel_left₀ two_ne_zero, rpow_inv_le_iff_of_pos (by positivity) (by positivity) (Nat.cast_pos.2 hn),
      rpow_natCast, mul_pow, rpow_inv_natCast_pow (by positivity) (by omega)]
    exact (l n).2
