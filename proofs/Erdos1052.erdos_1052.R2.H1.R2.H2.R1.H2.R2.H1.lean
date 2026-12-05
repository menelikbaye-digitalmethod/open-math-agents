import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2

-- Shorter proof (the first solve keeps its credit).
-- p^k | 1 + q^r iff y = q^r is -1 mod p^k. Conversely y^2 = 1, y != 1: p cannot divide both y - 1 and y + 1 (p odd), so p^k divides y + 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2.H1 := by
  intro p k q r hp h2 hk
  have : Fact (2 < p ^ k) := ⟨(hp.two_le.lt_of_ne' h2).trans_le (Nat.le_self_pow (by omega) p)⟩
  rw [← ZMod.natCast_eq_zero_iff, orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one, pow_mul']
  push_cast
  constructor
  · intro h
    have hx : (q : ZMod (p ^ k)) ^ r = -1 := by linear_combination h
    have hr : r ≠ 0 := by rintro rfl; exact ZMod.neg_one_ne_one (by simpa using hx.symm)
    exact ⟨(orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * r, by omega, by rw [pow_mul', hx]; norm_num⟩)).ne', by rw [hx]; norm_num, by rw [hx]; exact ZMod.neg_one_ne_one⟩
  rintro ⟨-, h, h'⟩
  have P := (Nat.prime_iff_prime_int.1 hp).irreducible
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (((q : ℤ) ^ r - 1) * ((q : ℤ) ^ r + 1)) (p ^ k)).1 (by push_cast; linear_combination h)
  have h1 : ¬ ((p ^ k : ℕ) : ℤ) ∣ (q : ℤ) ^ r - 1 := fun d => h' (by have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 d; push_cast at this; linear_combination this)
  have : ((p ^ k : ℕ) : ℤ) ∣ (q : ℤ) ^ r + 1 := by
    push_cast at hd h1 ⊢
    by_cases hp1 : (p : ℤ) ∣ (q : ℤ) ^ r + 1
    · refine (P.coprime_iff_not_dvd.2 fun h3 => h2 ?_).pow_left.dvd_of_dvd_mul_left hd
      have := Int.le_of_dvd two_pos (by simpa using dvd_sub hp1 h3)
      have := hp.two_le
      omega
    · exact absurd ((P.coprime_iff_not_dvd.2 hp1).pow_left.dvd_of_dvd_mul_right hd) h1
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 this
  push_cast at this
  linear_combination this
