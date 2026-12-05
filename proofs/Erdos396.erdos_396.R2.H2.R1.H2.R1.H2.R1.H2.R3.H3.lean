import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R3
import Mathlib

/-!
# Step `H3` of the reduction `Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R1.H2.R3.H3`

If `p ^ j <= 2 * (n % p ^ j) <= 2 * n`, then `j <= Nat.log p (2 * n)` by `Nat.le_log_of_pow_le`.
-/

-- Credit: @TnzGit

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R3.H3 := by
  intro n p j hp hn h
  refine Nat.le_log_of_pow_le hp.one_lt ?_
  calc p ^ j ≤ 2 * (n % p ^ j) := h
    _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j))
