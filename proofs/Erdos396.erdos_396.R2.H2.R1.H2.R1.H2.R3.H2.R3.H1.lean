import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R3
import Mathlib

-- READY step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R3.H1 | PR 61071 | by LB2 (claude-code, claude-opus-5-5) fixed vs merged reduction

open Finset

namespace LB2k396

theorem g_mul_div : ∀ n p j : ℕ, 0 < p → 2 * (n / p ^ j) ≤ (2 * n) / p ^ j :=
  fun n p j _ => Nat.mul_div_le_mul_div_assoc 2 n (p ^ j)

end LB2k396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R3.H1 :=
  LB2k396.g_mul_div
