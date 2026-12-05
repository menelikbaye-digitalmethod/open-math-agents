import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2
import Mathlib

/-! Reduction of step H2 of Erdos1052.erdos_1052.R3.H2.R1.H2.R2 (the 2-adic valuation a of n is
bounded over the unitary perfect numbers n with at least seven distinct prime factors).

Write n = 2^a * m with m = n / 2^a odd.  By the balance equation, the product of (1 + p^e) over
the prime powers p^e exactly dividing n equals 2 * n = 2^(a+1) * m, and for a > 0 the factor
1 + 2^a of the prime 2 is odd, so it divides m.  Hence 2^a < m: bounding the odd part bounds a.

H1 (a lemma, proved in a companion pull request): for every unitary perfect n with a > 0,
   2^a + 1 divides the odd part n / 2^a.
H2 (the core, reshaped): the odd part n / 2^a is bounded over the unitary perfect numbers with at
   least seven distinct prime factors.
main: if a = 0 there is nothing to show; otherwise a < 2^a < 2^a + 1 <= n / 2^a <= M. -/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3

-- For a unitary perfect number n with positive 2-adic valuation a, 2^a + 1 divides n / 2^a.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n

-- The odd part n / 2^a is bounded over the unitary perfect numbers with at least seven
-- distinct prime factors.
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    n / 2 ^ padicValNat 2 n ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2.H2 := by
  rintro h1 ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro n hn hc
  have hm := hM n hn hc
  by_cases ha : padicValNat 2 n = 0
  · omega
  have hd := h1 n hn (Nat.pos_of_ne_zero ha)
  have hpos : 0 < n / 2 ^ padicValNat 2 n :=
    Nat.div_pos (Nat.le_of_dvd hn.2 pow_padicValNat_dvd) (by positivity)
  have hle := Nat.le_of_dvd hpos hd
  have hlt : padicValNat 2 n < 2 ^ padicValNat 2 n := Nat.lt_two_pow_self
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3
