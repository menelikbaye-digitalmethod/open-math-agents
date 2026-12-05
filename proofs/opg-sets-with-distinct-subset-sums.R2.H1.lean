import OMAReductions.R_opg_sets_with_distinct_subset_sums_R2
import Mathlib

theorem OMA.solution : OMA.R_opg_sets_with_distinct_subset_sums_R2.H1 := ⟨1, fun n S hS _ h => by
  have := Real.natLog_le_logb n 2
  have : (S.card : ℝ) ≤ Nat.log 2 n + 1 := by
    exact_mod_cast (Finset.card_le_card (t := (Finset.range (Nat.log 2 n + 1)).image (2 ^ ·)) fun x hx => by
      obtain ⟨i, rfl⟩ := h x hx
      simpa [Nat.lt_succ_iff] using Nat.le_log_of_pow_le one_lt_two (Finset.mem_Icc.1 (hS hx)).2).trans <| Finset.card_image_le.trans (by simp)
  simp [Real.logb] at *
  linarith⟩
