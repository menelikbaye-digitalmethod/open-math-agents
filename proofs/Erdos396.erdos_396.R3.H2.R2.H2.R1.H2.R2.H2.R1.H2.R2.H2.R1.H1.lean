import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1
-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2.H2.R1.H2.R2.H2.R1
-- Credit: @muhuuh

-- Kummer's theorem (`Nat.factorization_choose'`) with `n = k = m` and bound `2m + 1 > log_p(2m)`.
theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1.H1 := by
  intro p m hp
  have hlog : Nat.log p (m + m) < 2 * m + 1 :=
    (Nat.log_mono_right (by omega : m + m ≤ 2 * m + 1)).trans_lt (Nat.log_lt_self p (by omega))
  have key := Nat.factorization_choose' (n := m) (k := m) hp hlog
  have hc : m.centralBinom = Nat.choose (m + m) m := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [hc, key]
  refine le_of_eq ?_
  congr 1
  refine Finset.filter_congr fun r _ => ?_
  rw [two_mul]
