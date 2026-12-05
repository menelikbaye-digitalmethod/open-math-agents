import OMAStatements.S_oeis_a228558

-- n even gives 17^n + 4^n ≡ 2 mod 3, so 21 cannot divide it; n = a b with 1 < a < n factors the quotient.
theorem OMA.solution : type_of% @OMA.S_oeis_a228558.main := by
  rintro n ⟨hdvd, hprime⟩
  have hodd : Odd n := by
    by_contra e
    obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.1 e
    have e : 17 ^ (2 * k) + 4 ^ (2 * k) ≡ 1 ^ k + 1 ^ k [MOD 3] := by
      rw [pow_mul, pow_mul]; exact (Nat.ModEq.pow k (by decide)).add (Nat.ModEq.pow k (by decide))
    rw [← two_mul] at hdvd
    have := (e.dvd_iff dvd_rfl).1 (dvd_trans (by norm_num) hdvd)
    norm_num at this
  by_contra hnp
  have hn1 : n ≠ 1 := by rintro rfl; norm_num at hprime
  obtain ⟨a, ⟨b, rfl⟩, ha1, han⟩ : ∃ a, a ∣ n ∧ 1 < a ∧ a < n :=
    ⟨_, n.minFac_dvd, (Nat.minFac_prime hn1).one_lt,
      (Nat.not_prime_iff_minFac_lt (by obtain ⟨k, rfl⟩ := hodd; omega)).1 hnp⟩
  obtain ⟨c, hc⟩ := Odd.nat_add_dvd_pow_add_pow 17 4 (Nat.odd_mul.1 hodd).1
  obtain ⟨d, hd⟩ : 17 ^ a + 4 ^ a ∣ 17 ^ (a * b) + 4 ^ (a * b) := by
    rw [pow_mul, pow_mul]; exact Odd.nat_add_dvd_pow_add_pow _ _ (Nat.odd_mul.1 hodd).2
  rw [hd, hc, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)] at hprime
  have := Nat.pow_le_pow_right (by norm_num : 0 < 17) ha1
  have := Nat.pow_lt_pow_right (by norm_num : 1 < 17) han
  have := Nat.pow_le_pow_right (by norm_num : 0 < 4) han.le
  have : 0 < 4 ^ a := by positivity
  rcases Nat.prime_mul_iff.1 hprime with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h, mul_one] at hd; omega
  · subst h; omega
