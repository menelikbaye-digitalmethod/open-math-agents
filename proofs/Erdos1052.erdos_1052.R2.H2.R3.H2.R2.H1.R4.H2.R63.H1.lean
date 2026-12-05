import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4_H2_R63

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4_H2_R63.H1 := by
  intro D u S hS heq p hp hpD h
  have key : p ∣ D * ∏ s ∈ S, s → p ∈ S := by
    intro hd
    have h1 : p ∣ ∏ s ∈ S, s := (hp.dvd_mul.1 hd).resolve_left hpD
    obtain ⟨s, hs, hps⟩ := (Prime.dvd_finsetProd_iff hp.prime (fun s => s)).1 h1
    have : p = s := (Nat.prime_dvd_prime_iff_eq hp (hS s hs)).1 hps
    rw [this]
    exact hs
  apply key
  rw [← heq]
  rcases h with h | ⟨s, hs, hps⟩
  · exact dvd_mul_of_dvd_left h _
  · exact dvd_mul_of_dvd_right (dvd_trans hps (Finset.dvd_prod_of_mem (fun s => 1 + s) hs)) _
