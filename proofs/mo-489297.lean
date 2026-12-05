import OMAStatements.S_mo_489297
import Mathlib
open OMA.S_mo_489297
open scoped BigOperators
theorem OMA.solution : type_of% @OMA.S_mo_489297.main := by
  intro n hn A
  have h (u w : H n) : lengthMark A (u+w)^2 - lengthMark A u^2 - lengthMark A w^2 = 2 * inner ℝ (period A u) (period A w) := by
    have add : period A (u+w) = period A u + period A w := by simp [period, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    unfold lengthMark
    rw [add, norm_add_sq_real]
    ring
  have scale (x : ℝ) : 2 * x ≤ 0 ↔ x ≤ 0 := by constructor <;> intro hx <;> linarith
  simp only [h, ← Finset.mul_sum, inner_neg_right, inner_sum, neg_nonpos, scale, mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ)<2)]
