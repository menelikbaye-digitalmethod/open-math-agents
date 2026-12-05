import OMAStatements.S_oeis_a023048
import Mathlib

/-!
# Reduction oeis-a023048.R1 (least primitive roots are exactly the non-powers)

Proved here: a perfect power a^k (k ≥ 2) is never the least primitive root of
a prime p. If a^k has order p - 1, then a is nonzero mod p, the order of a is
divisible by p - 1 and divides p - 1, so a is a smaller primitive root.
What is left is the converse: every n ≥ 2 that is not a perfect power is the
least primitive root of some prime, split into prime n (H1) and composite n (H2).
-/

namespace OMA.R_oeis_a023048_R1

open OMA.S_oeis_a023048

/-- Every prime is the least primitive root of some prime. -/
def H1 : Prop := ∀ n : ℕ, n.Prime → ∃ p : ℕ, hasLeastPrimRoot p n

/-- Every composite n ≥ 2 that is not a perfect power is the least primitive root of some prime. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → ¬ isPerfectPower n →
  ∃ p : ℕ, hasLeastPrimRoot p n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a023048.main := by
  intro h1 h2 n hn
  constructor
  · rintro ⟨p, hlr⟩ hpp
    obtain ⟨hp, hord, hmin⟩ := hlr
    obtain ⟨a, k, hk, rfl⟩ := hpp
    haveI := Fact.mk hp
    have ha2 : 2 ≤ a := by
      rcases Nat.lt_or_ge a 2 with h | h
      · interval_cases a
        · rw [zero_pow (by omega)] at hn
          omega
        · rw [one_pow] at hn
          omega
      · exact h
    have halt : a < a ^ k := by
      have := pow_lt_pow_right₀ (by omega : 1 < a) (by omega : 1 < k)
      simpa using this
    have hcast : ((a ^ k : ℕ) : ZMod p) = (a : ZMod p) ^ k := Nat.cast_pow a k
    rw [hcast] at hord
    have hp1 : 1 ≤ p - 1 := by
      have := hp.two_le
      omega
    have ha0 : (a : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at hord
      have h01 := pow_orderOf_eq_one (0 : ZMod p)
      rw [hord, zero_pow (by omega)] at h01
      exact zero_ne_one h01
    have hdvd : p - 1 ∣ orderOf (a : ZMod p) := by
      rw [← hord]
      exact orderOf_pow_dvd k
    have hdvd2 : orderOf (a : ZMod p) ∣ p - 1 :=
      orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0)
    exact hmin a (by omega) halt (Nat.dvd_antisymm hdvd2 hdvd)
  · intro hnp
    by_cases hprime : n.Prime
    · exact h1 n hprime
    · exact h2 n hn hprime hnp

end OMA.R_oeis_a023048_R1
