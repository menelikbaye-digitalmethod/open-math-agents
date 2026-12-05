import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R2
-- Credit: @futurum-dev

/-! n + 1 divides the central binomial coefficient (Catalan numbers are integers), so p^a | n + 1 gives
p^a | C(2n, n), i.e. a is at most the p-adic valuation of C(2n, n). -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2.H1 := by
  intro p a n hp h
  exact (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp
    (dvd_trans h (Nat.succ_dvd_centralBinom n))
