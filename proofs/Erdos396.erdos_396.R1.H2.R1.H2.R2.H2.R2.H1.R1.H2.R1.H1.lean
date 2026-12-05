import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R1.H2.R1
-- Credit: @weed1231
-- Kummer (Mathlib: Nat.factorization_choose'): the carry place j lies in [1, 2 v] and is counted,
-- so the p-adic valuation of v.centralBinom is positive.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H2_R1.H1 := by
  intro p v j hp hj hc
  have hlog : Nat.log p (v + v) < v + v + 1 := by
    have := Nat.log_le_self p (v + v)
    omega
  have hfac : v.centralBinom.factorization p =
      ((Finset.Ico 1 (2 * v + 1)).filter fun i => p ^ i ≤ v % p ^ i + v % p ^ i).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.factorization_choose' hp hlog
  have hjv : j < p ^ j := Nat.lt_pow_self hp.one_lt
  have hmod : v % p ^ j ≤ v := Nat.mod_le v (p ^ j)
  have hmem : j ∈ (Finset.Ico 1 (2 * v + 1)).filter fun i => p ^ i ≤ v % p ^ i + v % p ^ i := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hj, by omega⟩, by omega⟩
  have hpos : 0 < v.centralBinom.factorization p := by
    rw [hfac]
    exact Finset.card_pos.mpr ⟨j, hmem⟩
  exact Nat.dvd_of_factorization_pos hpos.ne'
