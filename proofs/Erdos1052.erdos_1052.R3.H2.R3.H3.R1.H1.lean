import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1.H1 := fun n h0 hp => by
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self h0.ne'
  have ha1 : 1 ≤ n.factorization 2 := by
    by_contra! hf
    have hn2 : ∀ p ∈ n.primeFactors, p ≠ 2 := fun p hm e => by
      have := (Nat.prime_two.dvd_iff_one_le_factorization h0.ne').mp
        (e ▸ Nat.dvd_of_mem_primeFactors hm)
      omega
    have hd : 2 ^ n.primeFactors.card ∣ 2 * n := by
      rw [← hp, ← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun p hm => even_iff_two_dvd.mp
        (odd_one.add_odd ((Nat.prime_of_mem_primeFactors hm).odd_of_ne_two (hn2 p hm)).pow)
    have hc := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd
    rw [Nat.factorization_mul two_ne_zero h0.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self] at hc
    have hc1 : n.primeFactors.card ≤ 1 := by omega
    interval_cases hk : n.primeFactors.card
    · rcases Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp hk) with rfl | rfl <;>
        simp at h0 hp
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hk
      simp only [hq, Finset.prod_singleton] at hself hp
      have hn1 : n = 1 := by omega
      subst hn1; simp at hq
  have h2 : 2 ∈ n.primeFactors :=
    Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr (by omega)
  let Q (p : ℕ) := Even (n.factorization p) ∨ p % 4 = 1
  have heA : (n.primeFactors.erase 2).filter Q =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ Q p) := by ext p; simp; tauto
  have heC : (n.primeFactors.erase 2).filter (fun p => ¬ Q p) =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ Q p) := by ext p; simp; tauto
  refine ⟨ha1, ?_⟩
  change (1 + 2 ^ n.factorization 2) * (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ Q p), _) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ Q p), _) =
      2 ^ (n.factorization 2 + 1) * (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ Q p), _) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ Q p), _)
  rw [← heA, ← heC, mul_assoc, Finset.prod_filter_mul_prod_filter_not,
    Finset.mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) h2, hp,
    mul_assoc, Finset.prod_filter_mul_prod_filter_not,
    pow_succ', mul_assoc, Finset.mul_prod_erase _ (fun p => p ^ n.factorization p) h2, hself]
