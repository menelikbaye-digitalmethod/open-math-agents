import OMAStatements.S_oeis_a363796

open OMA.S_oeis_a363796

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a363796.main) := fun h => by
  obtain ⟨q, hq, hq2, k, hk⟩ := h 320000 (by norm_num) (by
    unfold a; rw [dif_neg]; rintro ⟨p, -, hp⟩
    rw [show p ^ 320000 + 2 * 320000 = (p ^ 80000) ^ 4 + 640000 by rw [← pow_mul]] at hp
    generalize p ^ 80000 = X at hp
    rcases hp.eq_one_or_self_of_dvd (X ^ 2 + 40 * X + 800)
      (Int.natCast_dvd_natCast.1 ⟨X ^ 2 - 40 * X + 800, by push_cast; ring⟩) with h | h <;>
      nlinarith [sq_nonneg ((X : ℤ) ^ 2 - 1), sq_nonneg ((X : ℤ) - 20)])
  obtain ⟨r, hr⟩ := hq.odd_of_ne_two hq2
  have hd : q ∣ 29 ^ 2 * 761 := Int.natCast_dvd_natCast.1 ⟨q + 2 * k * (q - 1), by
    subst hr; push_cast at hk ⊢
    rw [show (2 * (r : ℤ) + 1) ^ 2 - 1 = 2 * (2 * r ^ 2 + 2 * r) by ring, Int.mul_ediv_cancel_left _ two_ne_zero] at hk
    linear_combination 2 * hk⟩
  rcases (Nat.Prime.dvd_mul hq).1 hd with h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 (hq.dvd_of_dvd_pow h); norm_num at hk; omega
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h; norm_num at hk; omega
