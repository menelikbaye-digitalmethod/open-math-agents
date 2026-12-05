import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1

/-! A square bound for products of quotients at odd exponents. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1.H1 := by
  intro T e h
  rw [← Finset.prod_pow]
  apply Finset.prod_le_prod'
  intro q hq
  obtain ⟨hq3, he, hodd⟩ := h q hq
  have hd : 1 + q ∣ 1 + q ^ e q := by
    simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow 1 q
  have hc : q ^ 3 ≤ q ^ e q := Nat.pow_le_pow_right (by omega) he
  have hs : (1 + q) * (1 + q) ≤ q ^ 3 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq3
    nlinarith
  let d := (1 + q ^ e q) / (1 + q)
  have hle : 1 + q ≤ d := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have heq : d * (1 + q) = 1 + q ^ e q := Nat.div_mul_cancel hd
  change q ^ e q ≤ d ^ 2
  rw [pow_two]
  exact (Nat.le_add_left _ _).trans (heq ▸ Nat.mul_le_mul_left d hle)
