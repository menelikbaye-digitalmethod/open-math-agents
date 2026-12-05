import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R2_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R2.H2.R3
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R2_H2_R3.H1 := by
  intro n k p hp
  induction k with
  | zero =>
    intro _
    simp only [zero_add, Nat.descFactorial_one, Finset.range_one, Finset.sum_singleton,
      Nat.sub_zero]
    exact Nat.factorization_def n hp
  | succ k ih =>
    intro hk
    have hk' : k < n := by omega
    have h0 : n.descFactorial (k + 1) ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    rw [Nat.descFactorial_succ, Nat.factorization_mul (by omega) h0, Finsupp.add_apply,
      ih hk', Finset.sum_range_succ (fun i => padicValNat p (n - i)) (k + 1),
      Nat.factorization_def _ hp, add_comm]
