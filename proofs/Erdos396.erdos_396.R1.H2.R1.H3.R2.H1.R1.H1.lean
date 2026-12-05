import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1

-- Shorter proof (the first solve keeps its credit).
-- Induct on L: if p | n - L then no earlier factor n - i (i < L < p) is divisible by p, so only that term counts.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1.H1 := by
  intro n L p hLn hp hLp hc
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.descFactorial_succ, Nat.factorization_mul (by omega) (Nat.descFactorial_pos.2 (by omega)).ne', Finsupp.add_apply]
    by_cases hd : p ∣ n - L
    · rw [Nat.factorization_eq_zero_of_not_dvd (n := n.descFactorial L), add_zero]
      · exact hc L (by omega) hd
      rw [Nat.descFactorial_eq_prod_range, Prime.dvd_finsetProd_iff hp.prime]
      rintro ⟨i, hi, h⟩
      simp at hi
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub h hd)
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd hd, zero_add]
    exact ih (by omega) (by omega) fun i hi => hc i (by omega)
