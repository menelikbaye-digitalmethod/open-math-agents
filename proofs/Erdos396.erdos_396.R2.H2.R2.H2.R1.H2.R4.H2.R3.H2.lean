import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4_H2_R3
import Mathlib

/-! # Proof of `Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R4.H2.R3.H2` -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4_H2_R3.H2 := by
  intro p q hp ⟨j, hj1, hjump⟩
  refine ⟨j, hj1, ?_⟩
  by_contra hlt
  have hnc : 2 * (q % p ^ j) < p ^ j := by omega
  have hpos : 0 < p ^ j := pow_pos hp.pos j
  have h2q : 2 * q = p ^ j * (2 * (q / p ^ j)) + 2 * (q % p ^ j) := by
    calc 2 * q = 2 * (p ^ j * (q / p ^ j) + q % p ^ j) := by rw [Nat.div_add_mod]
      _ = p ^ j * (2 * (q / p ^ j)) + 2 * (q % p ^ j) := by ring
  have hquot : (2 * q) / p ^ j = 2 * (q / p ^ j) + (2 * (q % p ^ j)) / p ^ j := by
    rw [h2q, Nat.mul_add_div hpos]
  rw [Nat.div_eq_of_lt hnc, add_zero] at hquot
  omega
