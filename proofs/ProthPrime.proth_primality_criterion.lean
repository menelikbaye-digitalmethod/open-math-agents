import FormalConjectures.Wikipedia.ProthPrime

/-! Proth's primality criterion via quadratic nonresidues and multiplicative order. -/

theorem OMA.solution : type_of% @ProthPrime.proth_primality_criterion := by
  rintro N ⟨k, _ | m, hk, _, hkn, rfl⟩
  · omega
  have hpow : k * 2 ^ (m + 1) = 2 * (k * 2 ^ m) := by ring
  have hpos : 0 < k * 2 ^ m := Nat.mul_pos hk.pos (by positivity)
  generalize hN : k * 2 ^ (m + 1) + 1 = N
  refine ⟨fun hp => ?_, fun ⟨a, ha⟩ => ?_⟩
  · have := Fact.mk hp
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod N)
      (by rw [ZMod.ringChar_zmod_n]; omega)
    have h0 : a ≠ 0 := fun h => ha (h ▸ .zero)
    exact ⟨a, by
      rw [show (N - 1) / 2 = N / 2 by omega]
      exact (ZMod.pow_div_two_eq_neg_one_or_one N h0).resolve_left
        fun h => ha ((ZMod.euler_criterion N h0).mpr h)⟩
  · by_contra hnp
    have hq := Nat.minFac_prime (by omega : N ≠ 1)
    have hqd := Nat.minFac_dvd N
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have := Fact.mk hq
    have : Fact (2 < N.minFac) := ⟨lt_of_le_of_ne hq.two_le fun h => by
      obtain ⟨c, hc⟩ := hqd; rw [← h] at hc; omega⟩
    let c := ZMod.castHom hqd (ZMod N.minFac) a ^ k
    have hc : c ^ 2 ^ m = -1 := by
      rw [← pow_mul, ← map_pow, show k * 2 ^ m = (N - 1) / 2 by omega, ha, map_neg, map_one]
    have ho : orderOf c = 2 ^ (m + 1) := orderOf_eq_prime_pow
      (by rw [hc]; exact ZMod.neg_one_ne_one) (by rw [pow_succ, pow_mul, hc]; norm_num)
    have := Nat.add_le_of_le_sub hq.pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt)
      (ho ▸ ZMod.orderOf_dvd_card_sub_one fun h =>
        pow_ne_zero _ two_ne_zero (by rw [← ho, h, orderOf_zero])))
    nlinarith
