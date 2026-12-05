import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R3
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H1.R1.H2.R3.H3`: counting powers of 2 in `∏ (1 + p ^ e_p) = 2 * n` bounds the number of odd prime factors by `v_2(n) + 1`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R3.H3 := by
  intro n hn hprod
  have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by positivity
  have hfact := congrArg (fun m => m.factorization 2) hprod
  rw [Nat.factorization_prod hne, Finsupp.finset_sum_apply,
      Nat.factorization_mul two_ne_zero hn.ne', Finsupp.coe_add, Pi.add_apply,
      Nat.Prime.factorization_self Nat.prime_two] at hfact
  calc (n.primeFactors.erase 2).card
      = ∑ _ ∈ n.primeFactors.erase 2, 1 := by simp
    _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hp2, hpmem⟩ := Finset.mem_erase.mp hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpmem
        have hp_odd : p % 2 = 1 := by
          rcases hp_prime.eq_two_or_odd with rfl | h
          · exact absurd rfl hp2
          · exact h
        have hpow : p ^ n.factorization p % 2 = 1 := by rw [Nat.pow_mod, hp_odd, one_pow]; decide
        have h2dvd : 2 ^ 1 ∣ 1 + p ^ n.factorization p := by omega
        exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mp h2dvd
    _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    _ = 1 + n.factorization 2 := hfact
    _ = n.factorization 2 + 1 := Nat.add_comm _ _
