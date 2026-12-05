import OMAStatements.S_mo_203502
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_203502.main) := by
  intro h
  have h3 := h 2 Nat.prime_two 3 1 (by norm_num) (Nat.prime_three.prime.squarefree)
  have hl : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi := Real.pi_gt_three
  have h6 : 6 < Real.pi * 2 / Real.log 2 := by
    rw [lt_div_iff₀ hl0]; nlinarith
  push_cast at h3
  nlinarith
