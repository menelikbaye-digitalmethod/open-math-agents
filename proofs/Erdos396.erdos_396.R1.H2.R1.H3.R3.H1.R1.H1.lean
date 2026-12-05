import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1.H1 := by
  classical
  intro m hm hcarry
  refine (Nat.factorization_prime_le_iff_dvd hm.ne' (Nat.centralBinom_ne_zero m)).mp fun p hp => ?_
  by_cases hdvd : p ∣ m
  · have hlog : Nat.log p (m + m) < Nat.log p (2 * m) + 1 := by
      rw [← two_mul]
      exact Nat.lt_succ_self _
    have hchoose := Nat.factorization_choose' (p := p) (n := m) (k := m)
      (b := Nat.log p (2 * m) + 1) hp hlog
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hchoose]
    refine (hcarry p hp hdvd).trans (Finset.card_le_card fun j hj => ?_)
    rw [Finset.mem_filter] at hj ⊢
    rw [← two_mul]
    exact hj
  · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
    exact Nat.zero_le _
