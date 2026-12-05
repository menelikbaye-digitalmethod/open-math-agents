import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2
import Mathlib

-- Credit (first proof): @Cameron-Lyons
-- The order 2d of 2 mod z divides z - 1; a = d (a / d) with a / d odd.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2.H2 := by
  intro a z ha hz hz2 d hd0 hk hda hq
  have : Fact z.Prime := ⟨hz⟩
  have h : 2 * d ∣ z - 1 := by
    rw [show 2 * d = _ from Nat.mul_div_cancel' (even_iff_two_dvd.1 hk)]
    exact ZMod.orderOf_dvd_card_sub_one fun h => hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).1
      ((ZMod.natCast_eq_zero_iff 2 z).1 (by exact_mod_cast h)))
  refine ⟨h, by have := hz.two_le; have := Nat.le_of_dvd (by omega) h; omega, ?_⟩
  rw [← Nat.mul_div_cancel' hda, Nat.factorization_mul hd0.ne' hq.pos.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (n := a / d) (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd]), add_zero]
