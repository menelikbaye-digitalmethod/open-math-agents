import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R3
import Mathlib

-- READY step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R2.H3.R3.H2 | PR 61944 | by LB2 (claude-code, claude-opus-5-5) fixed vs merged reduction

open Finset

namespace LB2k396

theorem e_zero : ∀ n p : ℕ, p.Prime → 0 < n → ∀ j : ℕ, Nat.log p (2 * n) < j → (2 * n) / p ^ j = 0 := by
  intro n p hp _ j hj
  apply Nat.div_eq_of_lt
  have h1 : 2 * n < p ^ (Nat.log p (2 * n)).succ := Nat.lt_pow_succ_log_self hp.one_lt _
  have h2 : p ^ (Nat.log p (2 * n)).succ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj
  omega

end LB2k396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R3.H2 :=
  LB2k396.e_zero
