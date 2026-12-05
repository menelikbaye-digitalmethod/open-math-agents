import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R2_H2_R2
import Mathlib

open Finset

lemma oma_three_dvd_one_add_pow (p n : ℕ) (hp : p % 3 = 2) (hn : Odd n) :
    3 ∣ 1 + p ^ n := by
  have h1 : p + 1 ∣ p ^ n + 1 := by
    simpa only [one_pow] using hn.nat_add_dvd_pow_add_pow p 1
  have h2 : 3 ∣ p + 1 := by omega
  rw [add_comm]
  exact h2.trans h1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R2_H2_R2.H3 := by
  intro P e
  have hne : (∏ p ∈ P, (1 + p ^ e p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  rw [← Nat.prime_three.pow_dvd_iff_le_factorization hne]
  calc 3 ^ (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∏ _p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (3 : ℕ) := by
        rw [Finset.prod_const]
    _ ∣ ∏ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p) := by
        apply Finset.prod_dvd_prod_of_dvd
        intro p hp
        rw [Finset.mem_filter] at hp
        exact oma_three_dvd_one_add_pow p (e p) hp.2.1 hp.2.2
    _ ∣ ∏ p ∈ P, (1 + p ^ e p) :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
