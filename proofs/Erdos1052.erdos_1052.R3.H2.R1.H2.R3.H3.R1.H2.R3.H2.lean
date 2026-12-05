import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R3.H2 := by
  intro P e
  have key : ∀ k : ℕ, 2 ^ (2 * k + 1) % 3 = 2 := by
    intro k
    induction k with
    | zero => norm_num
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, pow_add, Nat.mul_mod, ih]
      all_goals norm_num
  have hne : (∏ p ∈ P, (1 + p ^ e p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  rw [← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hne]
  refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ e p)
    (Finset.filter_subset (fun p => p % 3 = 2 ∧ Odd (e p)) P))
  rw [← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  obtain ⟨_, h2, k, hk⟩ := Finset.mem_filter.mp hp
  rw [hk]
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, Nat.pow_mod, h2, key k]
  all_goals norm_num
