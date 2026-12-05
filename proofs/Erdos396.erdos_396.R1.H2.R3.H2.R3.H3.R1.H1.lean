import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1

/-!
# Step Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R1.H1

Each Kummer term `⌊2n/p^j⌋ - 2⌊n/p^j⌋` equals the carry indicator `[p ^ j ≤ 2 (n % p ^ j)]`, so the number of carries equals the sum of Kummer terms.
-/

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R1
-- Credit: @SulkBash

open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1.H1 := by
  intro p n hp
  rw [card_filter]
  apply sum_le_sum
  intro j _
  rw [two_mul n, Nat.add_div (pow_pos hp.pos j)]
  simp only [← two_mul, Nat.add_sub_cancel_left, le_refl]
