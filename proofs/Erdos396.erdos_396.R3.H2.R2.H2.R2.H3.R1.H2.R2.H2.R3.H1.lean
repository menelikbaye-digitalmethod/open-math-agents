import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R3

open Finset

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R3.H1 := by
  intro n k p hp hkn
  have hpos : ∀ i ∈ range (k + 1), n - i ≠ 0 := by
    intro i hi
    have : i < k + 1 := mem_range.mp hi
    omega
  rw [Nat.descFactorial_eq_prod_range,
    Nat.factorization_prod hpos, Finsupp.finset_sum_apply]
  refine sum_congr rfl fun i hi => ?_
  exact Nat.factorization_def (n - i) hp
