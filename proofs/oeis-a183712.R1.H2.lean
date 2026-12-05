import OMAReductions.R_oeis_a183712_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a183712_R1.H2 := by
  show ∃ c : ℝ, IsGreatest {x : ℝ | 148 * x ^ 3 - 296 * x ^ 2 + 90 * x - 1 = 0} c
  have hcont : ContinuousOn (fun x : ℝ => 148 * x ^ 3 - 296 * x ^ 2 + 90 * x - 1) (Set.Icc (3/2) 2) := by
    fun_prop
  have h := intermediate_value_Icc (show (3/2:ℝ) ≤ 2 by norm_num) hcont
  have h0 : (0:ℝ) ∈ Set.Icc ((fun x : ℝ => 148 * x ^ 3 - 296 * x ^ 2 + 90 * x - 1) (3/2)) ((fun x : ℝ => 148 * x ^ 3 - 296 * x ^ 2 + 90 * x - 1) 2) := by
    simp only [Set.mem_Icc]; constructor <;> norm_num
  obtain ⟨c, hc, hc0⟩ := h h0
  simp only at hc0
  refine ⟨c, hc0, ?_⟩
  intro x hx
  simp only [Set.mem_setOf_eq] at hx
  by_contra hlt
  push_neg at hlt
  have h1 : 3/2 ≤ c := hc.1
  nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hlt), sq_nonneg (x - c), mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 hlt).le, sq_nonneg (c - 3/2), sq_nonneg (x-3/2)]
