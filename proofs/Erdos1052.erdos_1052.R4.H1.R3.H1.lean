import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3
import Mathlib

/-! Odd powers of `-1` in `ZMod 3` force the prime factors in the count to contribute a factor of
three. Coprimality removes the factor of two in the unitary balance equation. -/

-- First proof: @Hankyone (#53694). Balance identity from the R4 reduction by @vsolano9.
open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3.H1 := by
  intro n hn
  let S := n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
  have hdvd : 3 ^ S.card ∣ n := by
    apply ((Nat.Coprime.pow_left S.card (by decide : Nat.Coprime 3 2)).dvd_mul_left).mp
    rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn, ← prod_const]
    refine (prod_dvd_prod_of_dvd _ _ ?_).trans
      (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
    intro p hp
    obtain ⟨_, hmod, hodd⟩ := mem_filter.mp hp
    have hz : (p : ZMod 3) = -1 := by
      rw [← ZMod.natCast_mod p 3, hmod, Nat.cast_ofNat]
      decide
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    simp [hz, hodd.neg_one_pow]
  have := Fact.mk Nat.prime_three
  exact (padicValNat_dvd_iff_le hn.2.ne').mp hdvd
