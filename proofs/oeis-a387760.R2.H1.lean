import OMAReductions.R_oeis_a387760_R2

theorem OMA.solution : OMA.R_oeis_a387760_R2.H1 := by
  intro k hk hmod ⟨_, hp⟩
  obtain ⟨t, rfl⟩ : ∃ t, k = 4 * t := ⟨k / 4, by omega⟩
  have h3 : 3 ^ (4 * t) % 5 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    norm_num
  have h5 : (64 * 3 ^ (4 * t) + 1) % 5 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, h3]
  have hdvd : 5 ∣ 64 * 3 ^ (4 * t) + 1 := Nat.dvd_of_mod_eq_zero h5
  have hbig : 5 < 64 * 3 ^ (4 * t) + 1 := by
    have : 1 ≤ 3 ^ (4 * t) := Nat.one_le_pow _ _ (by omega)
    omega
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2 <;> omega
