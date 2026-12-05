import OMAStatements.S_oeis_a224217

theorem OMA.solution : type_of% @OMA.S_oeis_a224217.main := by
  intro b hp
  by_contra hb
  have hge : 9 ≤ b ^ 2 + 4 * b + 9 := by omega
  have key : 2 ∣ b ^ 2 + 4 * b + 9 ∨ 3 ∣ b ^ 2 + 4 * b + 9 := by
    have h6 : b % 6 = 0 ∨ b % 6 = 1 ∨ b % 6 = 2 ∨ b % 6 = 3 ∨ b % 6 = 5 := by omega
    rcases h6 with h | h | h | h | h
    · right; rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod (b ^ 2), Nat.pow_mod, Nat.mul_mod]
      have : b % 3 = 0 := by omega
      simp [this]
    · left; rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod (b ^ 2), Nat.pow_mod, Nat.mul_mod]
      have : b % 2 = 1 := by omega
      simp [this]
    · right; rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod (b ^ 2), Nat.pow_mod, Nat.mul_mod]
      have : b % 3 = 2 := by omega
      simp [this]
    · left; rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod (b ^ 2), Nat.pow_mod, Nat.mul_mod]
      have : b % 2 = 1 := by omega
      simp [this]
    · left; rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod (b ^ 2), Nat.pow_mod, Nat.mul_mod]
      have : b % 2 = 1 := by omega
      simp [this]
  rcases key with h | h
  · rcases hp.eq_one_or_self_of_dvd 2 h with h' | h' <;> omega
  · rcases hp.eq_one_or_self_of_dvd 3 h with h' | h' <;> omega
