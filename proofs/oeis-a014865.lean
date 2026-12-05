import OMAStatements.S_oeis_a014865

open OMA.S_oeis_a014865

theorem OMA.solution : type_of% @OMA.S_oeis_a014865.main := by
  have cl k : 196 * s k + 15 + 14 * k = 15 ^ (k + 1) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      cases k with
      | zero => rfl
      | succ k => rw [s, pow_succ, ← ih]; ring
  have pw j : (2 : ℤ) ^ (j + 5) ∣ 15 ^ 2 ^ (j + 1) - 1 := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      obtain ⟨a, ha⟩ := ih
      exact ⟨a * (2 ^ (j + 4) * a + 1), by rw [pow_succ 2 (j + 1), pow_mul, eq_add_of_sub_eq ha]; ring⟩
  have odd k (hk : IsTerm k) : Odd k := by
    obtain ⟨j, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk.1.ne'
    cases j with
    | zero => simpa using hm
    | succ j =>
      obtain ⟨t, ht⟩ := hk.2
      obtain ⟨w, hw⟩ := (pw j).trans (sub_one_dvd_pow_sub_one _ m)
      have h := cl (2 ^ (j + 1) * m)
      rw [ht, pow_succ 15, pow_mul] at h
      zify at h
      have := mul_left_cancel₀ (by positivity) (show (2 : ℤ) ^ (j + 2) * (98 * (m * t) + 7 * m) =
        2 ^ (j + 2) * (120 * w) by linear_combination h + 15 * hw)
      have := Nat.odd_iff.1 hm
      omega
  have sf k (hk : IsTerm k) (h1 : 1 < k) : 3 ∣ k ∨ 5 ∣ k ∨ 7 ∣ k := by
    have hp := Nat.minFac_prime h1.ne'
    have hpk : k.minFac ∣ k := Nat.minFac_dvd k
    have e q (hq : q.Prime) (h : k.minFac ∣ q) : q ∣ k := (Nat.prime_dvd_prime_iff_eq hp hq).1 h ▸ hpk
    have : Fact k.minFac.Prime := ⟨hp⟩
    have h := congrArg (Nat.cast : ℕ → ZMod k.minFac) (cl k)
    push_cast [(ZMod.natCast_eq_zero_iff _ _).2 hpk, (ZMod.natCast_eq_zero_iff _ _).2 (hpk.trans hk.2)] at h
    have : k.minFac ∣ 3 * 5 * (2 * 7) := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      by_cases h15 : (15 : ZMod k.minFac) = 0
      · linear_combination 14 * h15
      have := pow_gcd_eq_one.2 ⟨mul_left_cancel₀ h15 (by rw [mul_one, ← pow_succ']; simpa using h.symm),
        ZMod.pow_card_sub_one_eq_one h15⟩
      rw [Nat.gcd_eq_one_of_lt_minFac (n := k) (m := k.minFac - 1) (by have := hp.two_le; omega) (Nat.sub_one_lt hp.ne_zero), pow_one] at this
      linear_combination 15 * this
    rcases (Nat.Prime.dvd_mul hp).1 this with h | h <;> rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact .inl (e 3 (by norm_num) h)
    · exact .inr (.inl (e 5 (by norm_num) h))
    · exact absurd (e 2 Nat.prime_two h) (odd k hk).not_two_dvd_nat
    · exact .inr (.inr (e 7 (by norm_num) h))
  refine ⟨odd, fun k hk h7 hpr => ?_, fun k hk h => sf k hk h⟩
  rcases sf k hk (by omega) with h | h | h <;> have := (Nat.dvd_prime hpr).1 h <;> omega

