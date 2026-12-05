import OMAStatements.S_oeis_a400454

open OMA.S_oeis_a400454 in
theorem OMA.solution : type_of% @OMA.S_oeis_a400454.main := by
  intro k hk h
  have := Nat.one_lt_two_pow (by omega : k ≠ 0)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.2 this.le
  have hN : N k = 8 * (m * m + m) + 1 := by simp [N, pow_add, hm]; ring
  by_contra hnp
  have hp := Nat.minFac_prime (by omega : N k ≠ 1)
  have h2 := hp.two_le
  have hd := Nat.minFac_dvd (N k)
  set p := (N k).minFac
  have := Fact.mk hp
  have := Fact.mk (h2.lt_of_ne fun h => by rw [← h] at hd; omega)
  have hc : ((2 : ZMod p) ^ m) ^ 2 ^ (k + 1) = -1 := by
    simpa [pow_mul, show (N k - 1) / 4 = m * 2 ^ (k + 1) by rw [hN, pow_succ, hm]; ring_nf; omega] using (ZMod.intCast_eq_intCast_iff _ _ p).2 (h.of_dvd (by exact_mod_cast hd))
  have hf : ((2 : ZMod p) ^ m) ^ 2 ^ (k + 1 + 1) = 1 := by rw [pow_succ 2, pow_mul, hc]; simp
  have := ZMod.orderOf_dvd_card_sub_one (ne_zero_pow (by positivity) (hf ▸ one_ne_zero))
  rw [orderOf_eq_prime_pow (hc ▸ ZMod.neg_one_ne_one) hf, pow_succ, pow_succ, hm] at this
  nlinarith [Nat.le_of_dvd (by omega) this, Nat.sub_add_cancel hp.pos, Nat.minFac_sq_le_self (by omega) hnp]
