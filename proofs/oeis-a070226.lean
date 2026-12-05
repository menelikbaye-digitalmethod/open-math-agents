import OMAStatements.S_oeis_a070226
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/- C. O. Zizka's conjecture, Amiram Eldar's factor-count argument (OEIS A070226),
   statement #13550 and original Lean proof #25373. Each exponent plus one
   contributes at least as many prime factors as its corresponding prime. -/
open ArithmeticFunction OMA.S_oeis_a070226

private lemma countProduct (s : Finset ℕ) (f : ℕ → ℕ) (h : ∏ p ∈ s, f p ≠ 0) :
    cardFactors (∏ p ∈ s, f p) = ∑ p ∈ s, cardFactors (f p) := by
  simpa only [Finset.prod_eq_multiset_prod, Finset.sum_eq_multiset_sum, Multiset.map_map,
    Function.comp_def] using cardFactors_multiset_prod h

theorem OMA.solution : type_of% @OMA.S_oeis_a070226.main := by
  intro k hk h
  have hk0 : k ≠ 0 := by omega
  obtain ⟨c, hc⟩ := h
  have hr : rad k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).ne_zero
  have ht := left_ne_zero_of_mul (hc ▸ hr)
  have hq := right_ne_zero_of_mul (hc ▸ hr)
  have balance : cardFactors (rad k) ≤ cardFactors (tau k) := by
    rw [rad, countProduct _ _ hr, tau, Nat.card_divisors hk0, countProduct]
    · apply Finset.sum_le_sum
      intro p hp
      rw [cardFactors_apply_prime (Nat.prime_of_mem_primeFactors hp)]
      exact cardFactors_pos_iff_one_lt.mpr (by
        have := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hk0
          (Nat.dvd_of_mem_primeFactors hp)
        omega)
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.succ_ne_zero _
  rw [hc, cardFactors_mul ht hq] at balance
  have hzero : cardFactors c = 0 := by omega
  simpa [(cardFactors_eq_zero_iff_eq_zero_or_one.mp hzero).resolve_left hq] using hc
