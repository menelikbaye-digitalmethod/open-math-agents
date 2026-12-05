import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R4
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R4.H1 := by
  intro p n hp
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hj1, hjlog⟩, hc⟩
    exact ⟨⟨hj1, Nat.lt_succ_of_le (by simpa [two_mul] using hjlog)⟩, by omega⟩
  · rintro ⟨⟨hj1, hjlog⟩, hc⟩
    have hj_le : j ≤ Nat.log p (n + n) := Nat.lt_succ_iff.mp hjlog
    exact ⟨⟨hj1, by simpa [two_mul] using hj_le⟩, by omega⟩
