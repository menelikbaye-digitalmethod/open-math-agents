import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H2_R3

-- Credit: @eltociear
-- factorization turns the product into a sum over P; each p with p ≡ 2 (mod 3) and odd e p has 3 ∣ 1 + p^(e p) (since 2^(2k+1) ≡ 2 mod 3), so that summand is at least 1, while the others are at least 0.

namespace EltQ_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H2_R3

theorem keyC : ∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
    (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  intro P e
  rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_le_sum fun p _ => ?_
  split_ifs with h
  · obtain ⟨hp, k, hk⟩ := h
    have h3 : 3 ∣ 1 + p ^ e p := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.pow_mod, hp, hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (by positivity)).mp h3
  · exact Nat.zero_le _

end EltQ_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H2_R3.H2 := EltQ_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H2_R3.keyC
