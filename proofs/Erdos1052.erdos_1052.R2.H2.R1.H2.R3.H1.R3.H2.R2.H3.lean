import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3_H2_R2
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3_H2_R2.H3 := by
  intro P e
  have hne : (∏ p ∈ P, (1 + p ^ e p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  rw [← Nat.prime_three.pow_dvd_iff_le_factorization hne]
  rw [← Finset.prod_const]
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd (fun _ => 3) (fun p => 1 + p ^ e p) ?_)
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  intro p hp
  rw [Finset.mem_filter] at hp
  obtain ⟨_, hmod, hodd⟩ := hp
  have h3 : 3 ∣ 1 + p := Nat.dvd_of_mod_eq_zero (by omega)
  have h4 : 1 + p ∣ 1 + p ^ e p := by
    simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow 1 p hodd
  exact dvd_trans h3 h4
