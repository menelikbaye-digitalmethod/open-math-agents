import OMAStatements.S_oeis_a182207

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_oeis_a182207.main := by
  rintro C p ⟨h1, -, hb⟩ hp hq hpC hqC
  have : NeZero C := ⟨by omega⟩
  have h := carmichael_pow_of_prime_ne_two 1 hq (by omega) ▸ (carmichael_dvd (pow_one (2*p-1) ▸ hqC)).trans (carmichael_eq_exponent' C ▸
    Monoid.exponent_dvd_of_forall_pow_eq_one fun v => Units.ext (by
      simpa using (ZMod.natCast_eq_natCast_iff ..).2 (hb _ (ZMod.val_coe_unit_coprime v))))
  have := hp.two_le
  rw [pow_one, Nat.totient_prime hq] at h
  obtain ⟨m, rfl⟩ := ((Nat.coprime_primes hp hq).2 (by omega)).mul_dvd_of_dvd_of_dvd hpC hqC
  rcases hp.eq_two_or_odd' with rfl | ⟨t, rfl⟩
  · norm_num at h
    omega
  rw [show 2*(2*t+1)-1 = 4*t+1 by omega, show 2*(2*t+1)-2 = 4*t by omega, Nat.add_sub_cancel] at *
  exact ⟨m / (4*t), by
    nth_rw 1 [← Nat.div_add_mod m (4*t), (ZMod.natCast_eq_natCast_iff' m (2*t+1) (4*t)).1 (by
      linear_combination (norm := (push_cast [Nat.cast_sub h1.le]; ring)) (2*t+1) *
        (ZMod.natCast_eq_zero_iff ..).2 h - m*(4*t^2+5*t+2)*ZMod.natCast_self (4*t)),
      Nat.mod_eq_of_lt (by omega)]
    ring⟩
