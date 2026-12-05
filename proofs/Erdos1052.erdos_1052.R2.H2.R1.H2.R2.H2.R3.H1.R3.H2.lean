import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R3_H1_R3
import Mathlib

open Finset

lemma oma_three_dvd_one_add_pow (p n : ℕ) (hp : p % 3 = 2) (hn : Odd n) :
    3 ∣ 1 + p ^ n := by
  have h1 : 3 ∣ p + 1 := by omega
  have h2 : p + 1 ∣ p ^ n + 1 ^ n := hn.nat_add_dvd_pow_add_pow p 1
  rw [one_pow, add_comm (p ^ n) 1] at h2
  exact dvd_trans h1 h2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R3_H1_R3.H2 := by
  intro P e
  have hne : ∀ x ∈ P, (1 + x ^ e x) ≠ 0 := fun x _ => by positivity
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply, Finset.card_filter]
  apply Finset.sum_le_sum
  intro p _
  split_ifs with h
  · obtain ⟨hp, hodd⟩ := h
    have h3 : 3 ∣ 1 + p ^ e p := oma_three_dvd_one_add_pow p (e p) hp hodd
    exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp h3
  · exact Nat.zero_le _
