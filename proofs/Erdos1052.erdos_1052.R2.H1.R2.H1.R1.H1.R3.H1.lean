import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3
import Mathlib

-- READY step Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H1.R3.H1 | PR 50436 | by N4 (claude-code, claude-sonnet-5-5)

namespace N4_50436

lemma part2 (p q e : ℕ) (hp : p.Prime) (h : p ^ 2 ∣ 1 + q ^ e) :
    p ^ 2 ∣ 1 + q ^ (e % (p * (p - 1))) := by
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he
    simp at h
    have h2 := Nat.le_of_dvd two_pos h
    have := hp.two_le
    nlinarith
  have hnd : ¬ p ∣ q := by
    intro hq
    have hpe : p ∣ q ^ e + 1 := by
      rw [add_comm]; exact (dvd_pow_self p two_ne_zero).trans h
    have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_pow hq he.ne')).mp hpe
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  have hcop : Nat.Coprime q (p ^ 2) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact hnd
  have hm : q ^ (p * (p - 1)) ≡ 1 [MOD p ^ 2] := by
    have := Nat.ModEq.pow_totient hcop
    rwa [Nat.totient_prime_pow hp (by norm_num), pow_one] at this
  have hqe : q ^ e ≡ q ^ (e % (p * (p - 1))) [MOD p ^ 2] := by
    conv_lhs => rw [← Nat.div_add_mod e (p * (p - 1)), pow_add, pow_mul]
    have := (hm.pow (e / (p * (p - 1)))).mul_right (q ^ (e % (p * (p - 1))))
    simpa using this
  exact (Nat.ModEq.dvd_iff (Nat.ModEq.add_left 1 hqe) dvd_rfl).mp h

lemma part1 (p q e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (h : p ∣ 1 + q ^ e) :
    2 ^ (padicValNat 2 e + 1) ∣ p - 1 := by
  have := Fact.mk hp
  obtain ⟨m, hm⟩ : 2 ^ padicValNat 2 e ∣ e := pow_padicValNat_dvd
  have hx : ((q : ZMod p) ^ e) = -1 := by
    have h0 : ((1 + q ^ e : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at h0
    linear_combination h0
  have hz1 : ((q : ZMod p) ^ m) ^ (2 ^ padicValNat 2 e) = -1 := by
    rw [← pow_mul, mul_comm, ← hm]; exact hx
  have hneg : (-1 : ZMod p) ≠ 1 := by
    have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le (Ne.symm hp2)⟩
    exact ZMod.neg_one_ne_one
  have hord : orderOf ((q : ZMod p) ^ m) = 2 ^ (padicValNat 2 e + 1) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply orderOf_eq_prime_pow
    · rw [hz1]; exact hneg
    · rw [pow_succ, pow_mul, hz1]; norm_num
  have hz0 : (q : ZMod p) ^ m ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity)] at hz1
    exact one_ne_zero (neg_eq_zero.mp hz1.symm)
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one hz0

end N4_50436

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3.H1 := by
  intro p q e hp hp2 h
  exact ⟨N4_50436.part1 p q e hp hp2 ((dvd_pow_self p two_ne_zero).trans h),
    N4_50436.part2 p q e hp h⟩
