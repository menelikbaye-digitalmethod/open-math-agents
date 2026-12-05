import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R3.H1: a power of 2 has order exactly 2 ^ (v + 1) mod p; Fermat reduces the exponent mod p - 1

namespace OMA.P_Erdos1052_twoseed

theorem aux : ∀ p q r : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + q ^ r →
    0 < r ∧ 2 ^ (padicValNat 2 r + 1) ∣ p - 1 := by
  intro p q r hp hp2 hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination -h
    have h3 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h3)
  have h0 := (ZMod.natCast_eq_zero_iff (1 + q ^ r) p).mpr hdvd
  push_cast at h0
  have hq : (q : ZMod p) ^ r = -1 := by linear_combination h0
  obtain ⟨m, hm⟩ : 2 ^ padicValNat 2 r ∣ r := pow_padicValNat_dvd
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos r with h | h
    · rw [h, pow_zero] at hq
      exact absurd hq.symm hne
    · exact h
  · have hx : ((q : ZMod p) ^ m) ^ (2 ^ padicValNat 2 r) = -1 := by
      rw [← pow_mul, mul_comm, ← hm]
      exact hq
    have hx0 : (q : ZMod p) ^ m ≠ 0 := by
      intro h
      rw [h, zero_pow (pow_ne_zero _ (by norm_num))] at hx
      exact one_ne_zero (neg_eq_zero.mp hx.symm)
    have h1 : ¬ ((q : ZMod p) ^ m) ^ (2 ^ padicValNat 2 r) = 1 := by
      rw [hx]
      exact hne
    have h2 : ((q : ZMod p) ^ m) ^ (2 ^ (padicValNat 2 r + 1)) = 1 := by
      rw [pow_succ, pow_mul, hx]
      norm_num
    have ho := orderOf_eq_prime_pow h1 h2
    rw [← ho]
    exact ZMod.orderOf_dvd_card_sub_one hx0

theorem aux2 : ∀ p k q r : ℕ, p.Prime → p ≠ 2 → 1 ≤ k → p ^ k ∣ 1 + q ^ r →
    0 < r ∧ 2 ^ (padicValNat 2 r + 1) ∣ p - 1 ∧ p ∣ 1 + q ^ (r % (p - 1)) := by
  intro p k q r hp hp2 hk hdvd
  have hd : p ∣ 1 + q ^ r := (dvd_pow_self p (by omega)).trans hdvd
  obtain ⟨h1, h2⟩ := aux p q r hp hp2 hd
  refine ⟨h1, h2, ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have h0 := (ZMod.natCast_eq_zero_iff (1 + q ^ r) p).mpr hd
  push_cast at h0
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at h0
    simp at h0
  have hf := ZMod.pow_card_sub_one_eq_one hq0
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have hr : (q : ZMod p) ^ r = (q : ZMod p) ^ (r % (p - 1)) := by
    conv_lhs => rw [← Nat.mod_add_div r (p - 1), pow_add, pow_mul, hf, one_pow, mul_one]
  rw [← hr]
  exact h0

theorem step : ∀ p a : ℕ, p.Prime → p ≠ 2 → p ∣ 2 ^ a + 1 →
    0 < a ∧ 2 ^ (padicValNat 2 a + 1) ∣ p - 1 ∧ p ∣ 2 ^ (a % (p - 1)) + 1 := by
  intro p a hp hp2 hdvd
  have h := aux2 p 1 2 a hp hp2 le_rfl (by rw [pow_one, add_comm]; exact hdvd)
  refine ⟨h.1, h.2.1, ?_⟩
  rw [add_comm]
  exact h.2.2

end OMA.P_Erdos1052_twoseed

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3.H1 :=
  OMA.P_Erdos1052_twoseed.step
