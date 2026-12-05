import OMAStatements.S_mo_372353
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_372353.main := by
  intro n hn
  calc
    _ < ∑ j ∈ Finset.range n, (0 : ℝ) := by
      apply Finset.sum_lt_sum
      · intro j hj
        have hsq : (2 * (j : ℝ) + 1)^2 < (2 * (j : ℝ) + 2)^2 := by
          have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          nlinarith
        exact (sub_neg.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hsq))).le
      · refine ⟨0, Finset.mem_range.mpr hn, ?_⟩
        apply sub_neg.mpr
        apply Real.exp_lt_exp.mpr
        norm_num
    _ = 0 := by simp
