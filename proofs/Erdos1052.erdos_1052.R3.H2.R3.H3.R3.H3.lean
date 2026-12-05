import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3.H3 :=
  fun n h0 hp _ => by
    have h2n : 2 * n ≠ 0 := by omega
    have hv : (2 * n).factorization 2 = n.factorization 2 + 1 := by
      rw [Nat.factorization_mul two_ne_zero h0.ne', Finsupp.add_apply,
        Nat.prime_two.factorization_self, add_comm]
    constructor
    · rw [← hv, ← Nat.prime_two.pow_dvd_iff_le_factorization h2n, ← hp, ← Finset.prod_const]
      refine (Finset.prod_dvd_prod_of_dvd _ _ fun p hA => ?_).trans
        (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
      rw [Finset.mem_filter] at hA
      exact even_iff_two_dvd.mp (odd_one.add_odd
        ((Nat.prime_of_mem_primeFactors hA.1).odd_of_ne_two hA.2.1).pow)
    · have hd : (∏ p ∈ n.primeFactors.filter
          (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)),
          (1 + p ^ n.factorization p)) ∣ 2 * n := by
        rw [← hp]
        exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
      rw [← hv, ← Finsupp.finsetSum_apply,
        ← Nat.factorization_prod (fun _ _ => by positivity)]
      exact (Nat.factorization_le_iff_dvd
        (Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity) h2n).mpr hd 2
