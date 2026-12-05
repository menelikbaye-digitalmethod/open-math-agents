import OMAStatements.S_oeis_a182381

open ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_oeis_a182381.main := by
  intro C hC h17 h29
  have hCpos := hC.1
  letI : NeZero C := ⟨by omega⟩
  -- Every unit modulo C has order dividing C - 1.
  have exponent : carmichael C ∣ C - 1 := by
    rw [carmichael_eq_exponent']
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro u
    apply Units.ext
    simpa using (ZMod.natCast_eq_natCast_iff _ _ C).2
      (hC.2.2 _ (ZMod.val_coe_unit_coprime u))
  -- For an odd prime factor p, the unit group modulo p has exponent p - 1.
  have period {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hd : p ∣ C) : p - 1 ∣ C - 1 := by
    have h : carmichael p = p - 1 := by
      simpa [Nat.totient_prime hp] using carmichael_pow_of_prime_ne_two 1 hp hodd
    exact h ▸ (carmichael_dvd hd).trans exponent
  have := period (by decide : Nat.Prime 17) (by decide) h17
  have := period (by decide : Nat.Prime 29) (by decide) h29
  exact ⟨C / 952, by omega⟩
