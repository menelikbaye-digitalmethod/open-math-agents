import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R2
import Mathlib

/-! In each class `n % 32 = 11` or `n % 32 = 23` the parities of the first five iterates of `T`
are fixed (three of them odd), so for `k = 5` we get `s = 3` and the inequality is linear in `n`.
The iterates are expanded and every parity test is decided by `omega`. -/

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R2.H2 := by
  intro n hn _ hr
  refine ⟨5, ?_⟩
  simp only [Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_zero, Function.iterate_succ_apply']
  rw [Function.iterate_zero_apply]
  simp at hr
  rcases hr with h | h <;> simp (disch := omega) only [if_pos, if_neg] <;> norm_num <;> omega
