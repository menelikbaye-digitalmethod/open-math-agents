import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1

/-!
# Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H2

The same digit condition over a smaller range: `log_p m + 2 ≤ m + 2 ≤ 2 m + 1` for `m ≥ 1`, so `Ico 1 (log_p m + 2) ⊆ Ico 1 (2 m + 1)`.
-/

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1
-- Credit: @SulkBash



open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1.H2 := by
  intro m p hp hm
  apply card_le_card
  apply filter_subset_filter
  apply Ico_subset_Ico_right
  have := Nat.log_le_self p m
  omega
