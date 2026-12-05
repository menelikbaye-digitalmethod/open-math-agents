import OMAStatements.S_mo_293064
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_293064.main := by
  intro k hk hev
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 2 := by
    obtain ⟨r, hr⟩ := hev
    exact ⟨r - 1, by omega⟩
  rw [show 2 * j + 2 - 1 = 2 * j + 1 by omega, show 2 * j + 2 - 2 = 2 * j by omega]
  push_cast
  have key : ((2:ℤ) ^ (2 * j + 1) + 1) * (2 * (j:ℤ) + 2 - 1) - 1 =
      2 * ((2 * (j:ℤ) + 1) * 2 ^ (2 * j) + j) := by ring
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Real.logb 2 ((2:ℝ) ^ (2 * j + 1)) = 2 * j + 1 := by
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; push_cast; ring
    have h2 : Real.logb 2 ((2:ℝ) ^ (2 * j + 1)) ≤ Real.logb 2 ((2:ℝ) ^ (2 * j + 1) + 1) :=
      Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
    rw [ge_iff_le]
    apply Int.floor_mono
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  · rw [key, Int.mul_ediv_cancel_left _ two_ne_zero, Int.floor_eq_iff]
    have e : ((2:ℝ) ^ (2 * j + 1) + 1) * (2 * (j:ℝ) + 2 - 1) / 2 =
        ((2 * (j:ℝ) + 1) * 2 ^ (2 * j) + j) + 1 / 2 := by
      rw [pow_succ]; ring
    rw [e]
    push_cast
    constructor <;> linarith
  · rw [key, Int.mul_ediv_cancel_left _ two_ne_zero,
      show (2 * (j:ℤ) + 2 - 2) = 2 * j by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
    ring
