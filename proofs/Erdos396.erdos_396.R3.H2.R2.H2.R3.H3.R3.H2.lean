import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3.H2 := by
  intro m p hm hp hmp
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have h1 : m.descFactorial 9 ∣ m.factorial :=
    ⟨(m - 9).factorial, by rw [mul_comm]; exact (Nat.factorial_mul_descFactorial (by omega)).symm⟩
  have := (hp.dvd_factorial).1 (hd.trans h1)
  omega
