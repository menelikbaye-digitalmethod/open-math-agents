import OMAReductions.R_mse_3202090_R1

theorem L (r s j k : ℕ) (a : r.Prime) (b : s.Prime) (o : Odd r) (n : r ≠ s)
    (x : 1 < j) (y : 1 < k) (h : r ^ j - r = s ^ k - s) :
    ¬ r ^ 2 ∣ s ^ (r - 1) - 1 ∧ ¬ r ∣ k - 1 := by
  have : Fact r.Prime := ⟨a⟩
  have := a.two_le
  have c := (Nat.prime_dvd_prime_iff_eq a b).not.2 n
  have A := Nat.one_lt_pow (n := j - 1) (by omega) a.one_lt
  have B := Nat.one_lt_pow (n := k - 1) (by omega) b.one_lt
  rw [← Nat.sub_add_cancel x.le, ← Nat.sub_add_cancel y.le, pow_succ', pow_succ',
    ← Nat.mul_sub_one, ← Nat.mul_sub_one] at h
  have v := congrArg (padicValNat r) h
  rw [padicValNat.mul a.ne_zero (by omega), padicValNat.mul b.ne_zero (by omega),
    padicValNat_self, padicValNat.eq_zero_of_not_dvd c,
    padicValNat.eq_zero_of_not_dvd ((Nat.dvd_sub_iff_right A.le
      (dvd_pow_self r (by omega))).not.2 a.not_dvd_one)] at v
  have d := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ b.pos)).1
    (Nat.ModEq.pow_card_sub_one_eq_one a ((Nat.coprime_primes b a).2 n.symm)).symm
  have l := Nat.one_lt_pow (n := r - 1) (by omega) b.one_lt
  have e := padicValNat.pow_sub_pow (y := 1) o l d (c ∘ a.dvd_of_dvd_pow) (n := k - 1) (by omega)
  have f := padicValNat.pow_sub_pow (y := 1) o B
    (dvd_of_one_le_padicValNat (by omega)) (c ∘ a.dvd_of_dvd_pow) (n := r - 1) (by omega)
  rw [one_pow, ← pow_mul'] at e
  rw [one_pow, ← pow_mul, e, padicValNat.eq_zero_of_not_dvd
    (Nat.not_dvd_of_pos_of_lt (n := r - 1) (by omega) (by omega))] at f
  have := one_le_padicValNat_of_dvd (by omega) d
  rw [padicValNat_dvd_iff_le (by omega), dvd_iff_padicValNat_ne_zero (by omega)]
  omega

theorem OMA.solution : OMA.R_mse_3202090_R1.H1 := fun p q n m hp hq op oq lt hn hm h =>
  let ⟨a, b⟩ := L p q n m hp hq op (by omega) hn hm h
  let ⟨c, d⟩ := L q p m n hq hp oq (by omega) hm hn h.symm
  ⟨a, c, b, d⟩
