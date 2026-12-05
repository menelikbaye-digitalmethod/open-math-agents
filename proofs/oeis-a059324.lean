import OMAStatements.S_oeis_a059324

theorem OMA.solution : type_of% @OMA.S_oeis_a059324.main := by
  rintro n ⟨-, hc⟩ ⟨p, q, hp, hq, hlt, h⟩
  have e : q + 4 = p ^ 2 + 6 * n := by zify; linarith
  by_cases h3 : 3 ∣ p
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h3
    exact hc (by rwa [show 6 * n + 5 = q by omega])
  have hd : 3 ∣ q := by
    have hm := Nat.pow_mod p 2 3
    have hr := Nat.mod_lt p (by decide : 0 < 3)
    interval_cases h : p % 3 <;> norm_num [h] at hm <;> omega
  have := hq.eq_one_or_self_of_dvd 3 hd
  have h4 := Nat.pow_le_pow_left hp.two_le 2
  omega
