import OMAReductions.R_Erdos1072_erdos_1072_parts_i_R1
import Mathlib.Data.ZMod.Basic

-- Reduction Erdos1072.erdos_1072.parts.i.R1.H2.R1 of step Erdos1072.erdos_1072.parts.i.R1.H2
-- Credit: @Alewawa

namespace OMA.R_Erdos1072_erdos_1072_parts_i_R1_H2_R1

open scoped Nat

def H1 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧
    ∀ k : ℕ, 1 ≤ k → 2 * k ≤ p - 1 →
      (k ! : ZMod p) ≠ -1 ∧
        (2 * k < p - 1 → Even k → (k ! : ZMod p) ≠ 1)

def H2 : Prop :=
  ∀ p a b : ℕ, p.Prime → a + b + 1 = p →
    (a ! : ZMod p) * (b ! : ZMod p) = -((-1 : ZMod p) ^ b)

theorem main : H1 → H2 → OMA.R_Erdos1072_erdos_1072_parts_i_R1.H2 := by
  intro lower reflect
  unfold OMA.R_Erdos1072_erdos_1072_parts_i_R1.H2
  intro N
  obtain ⟨p, hpN, hp, hlow⟩ := lower N
  refine ⟨p, hpN, hp, ?_⟩
  intro n hn hnp hdiv
  have hnneg : (n ! : ZMod p) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [Nat.cast_add, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff (n ! + 1) p).2 hdiv
  by_cases hhalf : 2 * n ≤ p - 1
  · exact (hlow n (by omega) hhalf).1 hnneg
  · let k := p - 1 - n
    have hsum : n + k + 1 = p := by
      dsimp [k]
      omega
    have hkpos : 1 ≤ k := by omega
    have hkhalf : 2 * k < p - 1 := by omega
    have hcast := reflect p n k hp hsum
    rw [hnneg, neg_one_mul, neg_inj] at hcast
    obtain ⟨hneg, hone⟩ := hlow k hkpos (le_of_lt hkhalf)
    rcases Nat.even_or_odd k with heven | hodd
    · exact hone hkhalf heven (hcast.trans heven.neg_one_pow)
    · exact hneg (hcast.trans hodd.neg_one_pow)

end OMA.R_Erdos1072_erdos_1072_parts_i_R1_H2_R1
