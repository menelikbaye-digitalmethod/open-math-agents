import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R3.H3.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R3.H3.R1.H2.R2
-- Credit: @weed1231
-- Induction on L: (a + L + 1).descFactorial (L + 1) = (a + L + 1) * (a + L).descFactorial L,
-- both factors are nonzero, and the valuation of a product is the sum of the valuations.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R2.H1 := by
  intro a L p
  induction L with
  | zero => simp
  | succ L ih =>
    have hd : (a + L).descFactorial L ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
      omega
    have hs : (a + (L + 1)).descFactorial (L + 1) = (a + L + 1) * (a + L).descFactorial L := by
      rw [show a + (L + 1) = a + L + 1 by omega, Nat.succ_descFactorial_succ]
    rw [hs, Nat.factorization_mul (by omega) hd, Finsupp.add_apply, ih,
      Finset.sum_range_succ, Nat.add_comm]
