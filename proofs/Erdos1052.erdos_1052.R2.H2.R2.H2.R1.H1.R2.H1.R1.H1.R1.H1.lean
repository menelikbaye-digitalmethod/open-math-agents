import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1_H1_R1
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Prime.Basic

-- Credit: @M3r1al
-- This follows by applying prime divisibility to the exact balance.

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro u b S p t hS hbal hp ht hdiv
  have hprod := hdiv.trans (Finset.dvd_prod_of_mem (fun s => 1 + s) hp)
  have hright : t ∣ (2 * b) * ∏ s ∈ S, s := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right hprod u
  rcases ht.dvd_mul.mp hright with h | h
  · exact Or.inl h
  · obtain ⟨s, hs, hts⟩ := (Prime.dvd_finsetProd_iff ht.prime id).mp h
    exact Or.inr ((Nat.prime_dvd_prime_iff_eq ht (hS s hs)).mp hts ▸ hs)
