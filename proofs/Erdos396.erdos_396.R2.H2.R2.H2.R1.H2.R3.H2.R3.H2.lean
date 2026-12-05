import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R3
import Mathlib
-- Adapted for Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R3.H2.R3.H2 from the merged proof proofs/Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R1.H3.R3.H2.lean (same hypothesis, Apache-2.0); credits below are kept.

/-!
# Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R1.H3.R3.H2

For a prime `p`, `Nat.log p (2 * n) < j` gives `2 * n < p ^ j` (`Nat.lt_pow_of_log_lt`, since `1 < p`),
so the quotient `(2 * n) / p ^ j` is `0`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R3.H2 := by
  intro n p hp _ j hj
  exact Nat.div_eq_of_lt (Nat.lt_pow_of_log_lt hp.one_lt hj)
