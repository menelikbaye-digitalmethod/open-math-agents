import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2.H1 := fun n h0 hp => by
  refine ⟨?_, fun p hm => ?_⟩
  · by_contra! hf
    have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      rw [← Nat.prod_factorization_eq_prod_primeFactors]
      exact Nat.prod_factorization_pow_eq_self h0.ne'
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
  · obtain ⟨hpf, hp2, hnot⟩ := Finset.mem_filter.mp hm
    have hpo : p % 2 = 1 := (Nat.prime_of_mem_primeFactors hpf).eq_two_or_odd.resolve_left hp2
    have hp4 : p % 4 = 3 := by omega
    have hodd : Odd (n.factorization p) := Nat.not_even_iff_odd.mp fun he => hnot (Or.inl he)
    refine ⟨hp4, hodd, ?_⟩
    obtain ⟨k, hk⟩ := hodd
    have hsq : p * p % 4 = 1 := by rw [Nat.mul_mod, hp4]
    have hm4 : p ^ n.factorization p % 4 = 3 := by
      rw [hk, pow_succ, pow_mul, pow_two, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hp4]; rfl
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp
      (show 2 ^ 2 ∣ 1 + p ^ n.factorization p by omega)
