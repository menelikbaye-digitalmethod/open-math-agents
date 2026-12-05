import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R3
import Mathlib

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R3.H2 := by
  classical
  intro P e
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_ne : 1 + a ^ e a ≠ 0 := by positivity
    have hs_ne : ∏ p ∈ s, (1 + p ^ e p) ≠ 0 :=
      (Finset.prod_pos fun p _ => by positivity).ne'
    rw [Finset.prod_insert ha, Nat.factorization_mul ha_ne hs_ne, Finsupp.add_apply,
      Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp [ha])]
      rcases h with ⟨ha3, k, hk⟩
      have hdvd : 3 ∣ 1 + a ^ e a := by
        rw [hk, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, ha3, pow_add, pow_mul,
          show 2 ^ 2 = 4 by rfl, pow_one, Nat.mul_mod, Nat.pow_mod]
        norm_num
      have h1 : 1 ≤ (1 + a ^ e a).factorization 3 :=
        (Nat.prime_three.dvd_iff_one_le_factorization ha_ne).mp hdvd
      omega
    · omega
