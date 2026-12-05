import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H1_R3
import Mathlib

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H1_R3.H2 := by
  intro P e
  have hne : ∀ p ∈ P, 1 + p ^ e p ≠ 0 := fun p _ => by omega
  have hfact : (∏ p ∈ P, (1 + p ^ e p)).factorization 3 =
      ∑ p ∈ P, (1 + p ^ e p).factorization 3 := by
    rw [Nat.factorization_prod hne, Finsupp.finset_sum_apply]
  rw [hfact]
  calc (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∑ _p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨_, hp3, hodd⟩ := Finset.mem_filter.mp hp
        obtain ⟨k, hk⟩ := hodd
        have hsq : p ^ 2 % 3 = 1 := by rw [sq, Nat.mul_mod, hp3]
        have hpow_mod : p ^ e p % 3 = 2 := by
          rw [hk, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, pow_one, hp3]
          decide
        have hdvd3 : 3 ∣ 1 + p ^ e p := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
        have hpos : 0 < (1 + p ^ e p).factorization 3 :=
          (by decide : Nat.Prime 3).factorization_pos_of_dvd (by omega) hdvd3
        omega
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
