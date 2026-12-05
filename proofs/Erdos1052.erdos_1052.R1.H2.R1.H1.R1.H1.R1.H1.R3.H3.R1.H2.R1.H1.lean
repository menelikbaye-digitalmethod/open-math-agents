import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1.H2.R1.H1: 2 has order exactly 2 ^ (r + 1) modulo a prime divisor of the Fermat number

namespace OMA.P_Erdos1052_fermatorder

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

theorem step : ∀ r q : ℕ, q.Prime → q ∣ 2 ^ (2 ^ r) + 1 → 2 ^ (r + 1) ∣ q - 1 := by
  intro r q hq hdvd
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h3 : 2 ∣ 2 ^ (2 ^ r) := dvd_pow_self 2 (pow_ne_zero r (by norm_num))
    omega
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := (aux q 2 (2 ^ r) hq hq2 (by rw [add_comm]; exact hdvd)).2
  rw [padicValNat.prime_pow] at h
  exact h

end OMA.P_Erdos1052_fermatorder

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1.H1 :=
  OMA.P_Erdos1052_fermatorder.step
