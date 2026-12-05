import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R1.H1.R2.H3: for p = 2 mod 3 and e odd, 3 divides 1 + p ^ e, and the 3-adic valuation of the
-- product is the sum of the valuations of its factors.

namespace A8Three

theorem three_count : ∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  intro P e
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
  calc (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∑ _p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨h3, ⟨k, hk⟩⟩ := (Finset.mem_filter.mp hp).2
        have hdvd : 3 ∣ 1 + p ^ e p := by
          have hm : (p ^ 2) % 3 = 1 := by
            rw [Nat.pow_mod, h3]
            all_goals norm_num
          have hk' : (p ^ 2) ^ k % 3 = 1 := by
            rw [Nat.pow_mod, hm, one_pow]
            all_goals norm_num
          apply Nat.dvd_of_mod_eq_zero
          rw [hk, pow_succ, pow_mul, Nat.add_mod, Nat.mul_mod, hk', h3]
          all_goals norm_num
        exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp hdvd
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end A8Three

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H1_R2.H3 :=
  A8Three.three_count
