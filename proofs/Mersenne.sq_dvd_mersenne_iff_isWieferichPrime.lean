import FormalConjectures.Wikipedia.Mersenne

/-! If `x ≡ 1` mod `p` then `x ^ p ≡ 1` mod `p ^ 2`, so any further `x ^ c ≡ 1` with `c` coprime
to `p` forces `x ≡ 1`. Apply this to `x = 2 ^ (p - 1)`, `c = q` and to `x = 2 ^ q`, `c = p - 1`. -/

theorem OMA.solution : type_of% @Mersenne.sq_dvd_mersenne_iff_isWieferichPrime := by
  intro q p hq hp h
  have := Fact.mk hp
  have T m n : m ∣ 2 ^ n - 1 ↔ (2 : ZMod m) ^ n = 1 := by
    simp [← ZMod.natCast_eq_zero_iff, sub_eq_zero]
  have K {c n} (C : p.Coprime c) (h : p ∣ 2 ^ n - 1) (e : p ^ 2 ∣ 2 ^ c - 1) : p ^ 2 ∣ 2 ^ n - 1 := by
    have d := Nat.cast_dvd_cast (α := ZMod (p ^ 2)) h
    rw [Nat.cast_pred (by simp)] at d
    have d := dvd_sub_pow_of_dvd_sub (by simpa using d) 1
    norm_cast at d
    simp [sub_eq_zero] at d
    rw [T] at *
    simpa [C] using pow_gcd_eq_one.2 ⟨d, (by rw [pow_right_comm, e, one_pow] : _ ^ c = _)⟩
  have g := (T _ _).1 h
  simp only [isWieferichPrimeBase_iff, hp, true_and]
  refine ⟨K ((Nat.coprime_primes hp hq).2 ?_) ((T _ _).2 (ZMod.pow_card_sub_one_eq_one ?_)), K ?_ h⟩
  · rintro rfl
    simp at g
    exact one_ne_zero (α := ZMod p) (by linear_combination g)
  · intro z
    simp [z, hq.ne_zero] at g
  · simp [Nat.coprime_self_sub_right hp.one_le]
