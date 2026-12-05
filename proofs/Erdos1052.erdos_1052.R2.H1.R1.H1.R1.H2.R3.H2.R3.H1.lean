import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R3_H2_R3

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R3.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R3.H2.R3
-- Credit: @azmiozgen
-- Proof: order of 2 mod p when p divides 2^r + 1: 2^r = -1 in ZMod p.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R3_H2_R3.H1 := by
  intro p r hp hp2 hdvd
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((2 ^ r + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
  push_cast at h0
  have hr : (2 : ZMod p) ^ r = -1 := eq_neg_of_add_eq_zero_left h0
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  have hcard : orderOf (2 : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne)
  refine ⟨?_, hcard, ?_, ?_⟩
  · intro h
    rw [h, zero_dvd_iff] at hcard
    have := hp.two_le
    omega
  · apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hr]; norm_num
  · intro h
    have h1 : (2 : ZMod p) ^ r = 1 := orderOf_dvd_iff_pow_eq_one.1 h
    rw [hr] at h1
    apply h2ne
    have : (2 : ZMod p) = 1 - (-1) := by ring
    rw [this, h1]; ring
