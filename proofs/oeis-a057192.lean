import OMAStatements.S_oeis_a057192
open OMA.S_oeis_a057192 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a057192.main) := by
  intro h
  obtain ⟨k, hk⟩ := Nat.subset_range_nth (p := Nat.Prime) (show Nat.Prime 271129 by norm_num)
  have := (h (k + 1) (by rcases k with _ | k <;> simp_all)).2 (by simp [hk])
  rw [a, dif_neg] at this
  · simp at this
  rintro ⟨m, hm⟩
  simp only [Nat.add_sub_cancel, hk] at hm
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 24 ∧ m = 24 * q + r := ⟨m / 24, m % 24, Nat.mod_lt _ (by omega), (Nat.div_add_mod m 24).symm⟩
  have e := ((((show 2 ^ 24 ≡ 1 [MOD 5592405] by decide).pow q).mul_right (2 ^ r)).mul_left 271129 |>.add_left 1).gcd_eq
  rw [← pow_mul, ← pow_add, one_pow, one_mul] at e
  have := (by decide : ∀ r < 24, 2 ≤ (1 + 271129 * 2 ^ r).gcd 5592405 ∧ (1 + 271129 * 2 ^ r).gcd 5592405 ≤ 241) r hr
  rw [← e] at this
  exact Nat.not_prime_of_dvd_of_lt (Nat.gcd_dvd_left _ 5592405) this.1 (by have := Nat.one_le_two_pow (n := 24 * q + r); omega) hm
