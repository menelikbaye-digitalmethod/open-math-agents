import OMAStatements.S_mo_319154
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319154.main := by
  intro C A B hC hA hB
  obtain ⟨e, he0, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ C * A * e ^ 2 < B := by
    refine ⟨min 1 (B / (2 * (C * A + 1))), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    have hCA : 0 ≤ C * A := by positivity
    set m := min 1 (B / (2 * (C * A + 1)))
    have hm0 : 0 < m := lt_min one_pos (by positivity)
    have hm1 : m ≤ 1 := min_le_left _ _
    have hm2 : m ≤ B / (2 * (C * A + 1)) := min_le_right _ _
    have : m ^ 2 ≤ m := by nlinarith
    have h3 : m * (2 * (C * A + 1)) ≤ B := by rwa [le_div_iff₀ (by positivity)] at hm2
    nlinarith
  refine ⟨e, he0, ?_⟩
  have : 0 < e ^ 2 := by positivity
  have : C * A * e ^ 4 = (C * A * e ^ 2) * e ^ 2 := by ring
  rw [this]; exact mul_lt_mul_of_pos_right he2 (by positivity)
