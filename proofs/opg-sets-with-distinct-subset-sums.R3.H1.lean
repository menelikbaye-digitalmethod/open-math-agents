import OMAReductions.R_opg_sets_with_distinct_subset_sums_R3
import Mathlib

open OMA.S_opg_sets_with_distinct_subset_sums

theorem OMA.solution : OMA.R_opg_sets_with_distinct_subset_sums_R3.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨C, fun n S hS hD => ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    have hS0 : S = ∅ := by
      apply Finset.subset_empty.mp
      intro x hx
      have := Finset.mem_Icc.mp (hS hx)
      omega
    subst hS0
    simp
  have hb := hC n S hn hS hD
  have hb' : (2 : ℝ) ^ S.card ≤ (2 : ℝ) ^ C * n := by exact_mod_cast hb
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_le_log (by positivity) hb'
  rw [Real.log_pow, Real.log_mul (by positivity) hnp.ne', Real.log_pow] at hl
  have : (S.card : ℝ) * Real.log 2 ≤ (Real.log n / Real.log 2 + C) * Real.log 2 := by
    rw [add_mul, div_mul_cancel₀ _ hlog2.ne']
    linarith
  exact le_of_mul_le_mul_right this hlog2
