import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R2

-- Step Erdos1052.erdos_1052.R6.H3.R3.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R6.H3.R3.H2.R2
-- Credit: @josusanmartin
-- The Fermat number is 2 mod 3, so it has a prime factor q that is 2 mod 3, and by the Lucas argument (2 is a square mod q) every prime factor is 1 mod 2 ^ (k + 2), hence q is 17 mod 48.

lemma oma_two_adic_dvd (d s t : ℕ) (ht : Odd t) (hd : d ∣ 2 * (2 ^ s * t))
    (hnd : ¬ d ∣ 2 ^ s * t) : 2 ^ (s + 1) ∣ d := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at hd
    have htp := ht.pos
    have : 0 < 2 ^ s * t := by positivity
    omega
  obtain ⟨u, w, hw, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hd0
  have hwc : Nat.Coprime w (2 ^ (s + 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hw)
  have hw1 : w ∣ 2 ^ (s + 1) * t := by
    have : w ∣ 2 * (2 ^ s * t) := (Dvd.intro_left _ rfl).trans hd
    rw [pow_succ]; convert this using 1; ring
  have hwt : w ∣ t := hwc.dvd_of_dvd_mul_left hw1
  by_contra hcon
  have hu : u ≤ s := by
    by_contra h
    exact hcon (Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 (by omega)) _)
  exact hnd (mul_dvd_mul (Nat.pow_dvd_pow 2 hu) hwt)

lemma oma_ord (a q : ℕ) (ha : 1 ≤ a) (hq : q.Prime) (hdq : q ∣ 2 ^ a + 1) :
    2 ^ (padicValNat 2 a + 1) ∣ q - 1 ∧ 2 ^ (padicValNat 2 a + 1) + 1 ≤ q := by
  have hF : Fact q.Prime := Fact.mk hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  have h1 : ((2 : ZMod q)) ^ a = -1 := by
    have h0 : (((2 ^ a + 1 : ℕ)) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdq
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hne : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod q) = 0 := by
      have : (2 : ZMod q) = 1 - (-1) := by ring
      push_cast; rw [this, h]; ring
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
  have h20 : (2 : ZMod q) ≠ 0 := by
    intro h; rw [h, zero_pow (by omega)] at h1
    exact one_ne_zero (neg_eq_zero.mp h1.symm)
  have hord1 : orderOf (2 : ZMod q) ∣ 2 * a := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, h1]; norm_num
  have hord2 : ¬ orderOf (2 : ZMod q) ∣ a := by
    intro h
    rw [orderOf_dvd_iff_pow_eq_one, h1] at h
    exact hne h
  have hord3 : orderOf (2 : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one h20
  obtain ⟨s, t, ht, hat⟩ := Nat.exists_eq_two_pow_mul_odd (show a ≠ 0 by omega)
  have hv : padicValNat 2 a = s := by
    have hF2 : Fact (Nat.Prime 2) := Fact.mk Nat.prime_two
    rw [hat, padicValNat.mul (by positivity) (by have := ht.pos; omega), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact ht), add_zero]
  rw [hat] at hord1 hord2
  have key := (oma_two_adic_dvd _ s t ht hord1 hord2).trans hord3
  rw [hv]
  refine ⟨key, ?_⟩
  have := Nat.le_of_dvd (by have := hq.two_le; omega) key
  omega

lemma oma_lucas (k q : ℕ) (hk : 2 ≤ k) (hq : q.Prime) (hdq : q ∣ 2 ^ (2 ^ k) + 1) :
    2 ^ (k + 2) ∣ q - 1 := by
  have hF : Fact q.Prime := Fact.mk hq
  have hF2 : Fact (Nat.Prime 2) := Fact.mk Nat.prime_two
  have ha : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hO := (oma_ord (2 ^ k) q ha hq hdq).1
  rw [padicValNat.prime_pow] at hO
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2 ^ (2 ^ k) := dvd_pow_self 2 (by omega)
    omega
  have h8 : q % 8 = 1 := by
    have : 8 ∣ 2 ^ (k + 1) := by
      have e : 2 ^ (k + 1) = 8 * 2 ^ (k - 2) := by
        rw [show k + 1 = 3 + (k - 2) by omega, pow_add]; norm_num
      rw [e]; exact Dvd.intro _ rfl
    have h := this.trans hO
    have := hq.two_le
    omega
  obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl h8)
  have h1 : ((2 : ZMod q)) ^ (2 ^ k) = -1 := by
    have h0 : (((2 ^ (2 ^ k) + 1 : ℕ)) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdq
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hne : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod q) = 0 := by
      have : (2 : ZMod q) = 1 - (-1) := by ring
      push_cast; rw [this, h]; ring
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
  have hx1 : x ^ (2 ^ (k + 1)) = -1 := by
    rw [pow_succ, mul_comm, pow_mul, sq, ← hx, h1]
  have hx2 : x ^ (2 ^ (k + 1 + 1)) = 1 := by
    rw [pow_succ 2 (k + 1), pow_mul, hx1]; norm_num
  have hord : orderOf x = 2 ^ (k + 1 + 1) :=
    orderOf_eq_prime_pow (by rw [hx1]; exact hne) hx2
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (by positivity)] at hx1
    exact one_ne_zero (neg_eq_zero.mp hx1.symm)
  have := ZMod.orderOf_dvd_card_sub_one hx0
  rw [hord] at this
  exact this

lemma oma_mod3 : ∀ n : ℕ, n % 3 = 2 → ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hn1 : n ≠ 1 := by omega
    have hp := Nat.minFac_prime hn1
    have hd := Nat.minFac_dvd n
    by_cases h2 : n.minFac % 3 = 2
    · exact ⟨_, hp, hd, h2⟩
    · obtain ⟨m, hm⟩ := hd
      have h3 : n.minFac % 3 = 1 := by
        have : n.minFac % 3 ≠ 0 := by
          intro h0
          have : 3 ∣ n := (Nat.dvd_of_mod_eq_zero h0).trans ⟨m, hm⟩
          omega
        omega
      have hm3 : m % 3 = 2 := by
        rw [hm, Nat.mul_mod, h3] at hn; omega
      have hml : m < n := by
        have := hp.two_le
        have hm0 : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · rw [h] at hm3; norm_num at hm3
          · exact h
        rw [hm]; nlinarith
      obtain ⟨q, hq, hqm, hq3⟩ := ih m hml hm3
      exact ⟨q, hq, hqm.trans (Dvd.intro_left _ hm.symm), hq3⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R2.H1 := by
  intro k hk
  have h3 : (2 ^ (2 ^ k) + 1) % 3 = 2 := by
    have e : 2 ^ (2 ^ k) = 4 ^ (2 ^ (k - 1)) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ']
      congr 2; omega
    rw [e, Nat.add_mod, Nat.pow_mod]; norm_num
  obtain ⟨q, hq, hqd, hq3⟩ := oma_mod3 _ h3
  have hL := oma_lucas k q hk hq hqd
  refine ⟨q, hq, hqd, hL, ?_⟩
  have h16 : 16 ∣ q - 1 := by
    have : 16 ∣ 2 ^ (k + 2) := by
      have e : 2 ^ (k + 2) = 16 * 2 ^ (k - 2) := by
        rw [show k + 2 = 4 + (k - 2) by omega, pow_add]; norm_num
      rw [e]; exact Dvd.intro _ rfl
    exact this.trans hL
  have := hq.two_le
  omega
