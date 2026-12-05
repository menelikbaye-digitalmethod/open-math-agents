import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3_H1_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H1.R3.H1.R3.H3: the hypothesis is the same as that of step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R3.H2; its proof, adapted.

namespace OMA.Fable_RU9c6827f1

theorem odd_primes_le (n : ℕ) (hn : 0 < n)
    (h : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  have h1 : ∏ _p ∈ n.primeFactors.erase 2, 2 ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => ?_)
    rw [Finset.mem_erase] at hp
    have hpp := (Nat.mem_primeFactors.mp hp.2).1
    have hodd : Odd p := hpp.eq_two_or_odd'.resolve_left hp.1
    exact even_iff_two_dvd.mp (odd_one.add_odd hodd.pow)
  have h2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  rw [Finset.prod_const] at h1
  have h3 : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← h]
    exact h1.trans h2
  have h4 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp h3
  rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
    Nat.prime_two.factorization_self] at h4
  omega

end OMA.Fable_RU9c6827f1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3_H1_R3.H3 := by
  intro n hn h
  exact OMA.Fable_RU9c6827f1.odd_primes_le n hn h
