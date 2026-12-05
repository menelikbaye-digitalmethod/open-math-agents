import OMAStatements.S_mo_206157

-- p is odd and prime to 3, so 3 divides (p ^ 2 - 1) / 2 ^ k whenever that division is exact.
-- The only other cases are k = 4 with p = 8 t + 3 or p = 8 t + 5, where the quotient is
-- t (4 t + 3) or (4 t + 1) (t + 1).
theorem OMA.solution : type_of% @OMA.S_mo_206157.main := by
  intro p hp h13 k hk1 hk4
  have h2 := hp.eq_one_or_self_of_dvd 2
  have h3 := hp.eq_one_or_self_of_dvd 3
  have hm : p ^ 2 % 3 = 1 := by
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h <;> rw [Nat.pow_mod, h]
  have hs := Nat.pow_le_pow_left h13 2
  have key : ∀ N, 3 ∣ N → 3 < N → ¬ N.Prime := fun N h h' => Nat.not_prime_of_dvd_of_lt h (by norm_num) h'
  obtain ⟨t, rfl | rfl | rfl | rfl⟩ :
      ∃ t, p = 8 * t + 1 ∨ p = 8 * t + 3 ∨ p = 8 * t + 5 ∨ p = 8 * t + 7 := ⟨p / 8, by omega⟩
  · have := (by ring : (8 * t + 1) ^ 2 = 16 * (t * (4 * t + 1)) + 1)
    interval_cases k <;> exact key _ (by omega) (by omega)
  · have := (by ring : (8 * t + 3) ^ 2 = 16 * (t * (4 * t + 3)) + 9)
    interval_cases k <;> first
      | exact key _ (by omega) (by omega)
      | rw [show ((8 * t + 3) ^ 2 - 1) / 2 ^ 4 = t * (4 * t + 3) by omega]
        exact Nat.not_prime_mul (by omega) (by omega)
  · have := (by ring : (8 * t + 5) ^ 2 = 16 * ((4 * t + 1) * (t + 1)) + 9)
    interval_cases k <;> first
      | exact key _ (by omega) (by omega)
      | rw [show ((8 * t + 5) ^ 2 - 1) / 2 ^ 4 = (4 * t + 1) * (t + 1) by omega]
        exact Nat.not_prime_mul (by omega) (by omega)
  · have := (by ring : (8 * t + 7) ^ 2 = 16 * ((4 * t + 3) * (t + 1)) + 1)
    interval_cases k <;> exact key _ (by omega) (by omega)
