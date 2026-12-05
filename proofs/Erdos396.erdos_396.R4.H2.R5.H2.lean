import OMAReductions.R_Erdos396_erdos_396_R4_H2_R5
import Mathlib

-- Step Erdos396.erdos_396.R4.H2.R5.H2: hypothesis H2 of reduction Erdos396.erdos_396.R4.H2.R5
-- Credit: @futurum-dev

/-! n + 1 = m (k+2)!^(k+1) is at least k + 2, every prime p <= k + 1 divides (k+2)! so p^(k+1) divides
n + 1, and a prime not dividing a number has valuation zero in it. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R5.H2 := by
  intro k m hm
  have hF : k + 2 ≤ (k + 2).factorial ^ (k + 1) :=
    le_trans (Nat.self_le_factorial _) (Nat.le_self_pow (by omega) _)
  have hpos : k + 2 ≤ m * (k + 2).factorial ^ (k + 1) :=
    le_trans hF (Nat.le_mul_of_pos_left _ hm)
  intro n
  have hn : n + 1 = m * (k + 2).factorial ^ (k + 1) := by
    show m * (k + 2).factorial ^ (k + 1) - 1 + 1 = m * (k + 2).factorial ^ (k + 1)
    omega
  refine ⟨by omega, ?_, ?_⟩
  · intro p hp hpk
    rw [hn]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr (by omega)) _) _
  · intro p i hp _ _ hnd
    exact Nat.factorization_eq_zero_of_not_dvd hnd
