import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R1_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R1.H2.R3.H1: the p-adic valuation of n (n - 1) ⋯ (n - k) is the sum over the factors.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R1_H2_R3.H1 := by
  intro n k p hp hkn
  revert hkn
  induction k with
  | zero =>
    intro hn
    simp [Nat.factorization_def _ hp]
  | succ k ih =>
    intro hkn
    have h1 : n - (k + 1) ≠ 0 := by omega
    have h2 : n.descFactorial (k + 1) ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    rw [Nat.descFactorial_succ, Nat.factorization_mul h1 h2, Finsupp.add_apply, ih (by omega),
      Finset.sum_range_succ _ (k + 1), Nat.factorization_def _ hp]
    ring
