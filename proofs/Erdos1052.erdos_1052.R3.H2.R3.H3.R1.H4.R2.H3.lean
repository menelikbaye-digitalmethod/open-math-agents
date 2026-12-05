import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R2.H3 := by
  intro P e
  induction P using Finset.induction_on with
  | empty => simp
  | insert a P ha ih =>
    rw [Finset.prod_insert ha, Nat.factorization_mul (by positivity) (by
      rw [Finset.prod_ne_zero_iff]; intro x _; positivity), Finsupp.add_apply,
      Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp [ha])]
      have h3 : 3 ∣ 1 + a ^ e a := by
        obtain ⟨h2, ho⟩ := h
        obtain ⟨k, hk⟩ := ho
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h2, hk, pow_succ, pow_mul]
        norm_num [Nat.mul_mod, Nat.pow_mod]
      have : 1 ≤ (1 + a ^ e a).factorization 3 :=
        (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (by positivity)).mp h3
      omega
    · omega
