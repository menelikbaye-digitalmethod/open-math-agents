import OMAReductions.R_oeis_a275598_R1

theorem OMA.solution : OMA.R_oeis_a275598_R1.H4 := by
  intro q a b u hq hq3 hu hu2 ha hb h
  obtain ⟨t, ht⟩ := hq.odd_of_ne_two (by omega)
  rw [show q - 1 = 2 * t by omega, pow_mul, pow_mul] at h
  have := hu.two_le
  have := Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega : 3 ≤ u) 2) t
  have d : 3 ∣ (3 ^ 2) ^ t := dvd_pow (by norm_num) (by omega)
  have : (u ^ 2) ^ t % 3 = 0 ∨ (u ^ 2) ^ t % 3 = 1 := by
    rw [Nat.pow_mod, Nat.pow_mod u]
    have := Nat.mod_lt u (by norm_num : 3 > 0)
    interval_cases u % 3 <;> simp [show t ≠ 0 by omega]
  generalize (u ^ 2) ^ t = X at *
  generalize (3 ^ 2) ^ t = Y at *
  obtain ⟨_ | a, rfl⟩ := Nat.exists_eq_add_of_le' ha <;> obtain ⟨_ | b, rfl⟩ := Nat.exists_eq_add_of_le' hb <;> ring_nf at h
  · omega
  · have := d.mul_right (2 ^ b)
    omega
  · nlinarith [Nat.one_le_two_pow (n := a)]
  · omega
