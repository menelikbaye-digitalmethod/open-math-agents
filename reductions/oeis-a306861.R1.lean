import OMAStatements.S_oeis_a306861

/-!
A sufficient prime family for Sycamore's composite sandwiches is the family
of **prime values** indexed by Thomas's A296029. Havermann reported the
individual center 1249. The factor identity in the second hypothesis applies
to composite as well as prime centers and to every wrapping length.
-/

namespace OMA.R_oeis_a306861_R1

open OMA.S_oeis_a306861

def H1 : Prop := {d : ℕ | Nat.Prime (10^d / 8 - 1)}.Infinite

def H2 : Prop := ∀ d k : ℕ, 3 ≤ d →
  wrap k (10^d / 8 - 1) = (8 * repunit k + 1) * (10^d / 8 * 10^k - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306861.main := by
  intro hi hf
  apply Set.infinite_iff_exists_gt.mpr
  intro n
  obtain ⟨d,hp,hd⟩ := Set.infinite_iff_exists_gt.mp hi (n+3)
  have h3 : 3 ≤ d := by omega
  refine ⟨10^d/8-1, ⟨hp, ?_⟩, ?_⟩
  · intro k hk
    rw [hf d k h3]
    have hpow : 10 ≤ (10:ℕ)^k := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hk
    have hrep : 1 ≤ repunit k := by unfold repunit; omega
    have hlarge : 1000 ≤ (10:ℕ)^d := Nat.pow_le_pow_right (by decide : 0 < 10) h3
    have hprod := Nat.mul_le_mul (show 125 ≤ 10 ^ d / 8 by omega) hpow
    exact Nat.not_prime_mul (by omega) (by omega)
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h3
    rw [Nat.add_comm 3 m, pow_add]
    have h : m < (10:ℕ)^m := Nat.lt_pow_self (by decide)
    norm_num
    omega

end OMA.R_oeis_a306861_R1
