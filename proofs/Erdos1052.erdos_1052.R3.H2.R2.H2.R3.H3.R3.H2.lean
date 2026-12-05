import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H3.R3.H2: from the split 2-adic balance and its lower bounds, the count
-- of R-primes q = 3 mod 4 with odd exponent plus |R| plus |S| is at most a + 1, and the product of the odd parts of
-- 1 + p over S divides the odd part of n, since the product of 1 + p^(a_p) over all primes of n is 2n.
-- Port of the accepted proof of the same statement on the R2 chain (lanes desk-5/desk-2, PR 64670), with its two
-- R2 engine lines replaced by ucnt1052_formula from reductions/Erdos1052.erdos_1052.R3.H2.R2.lean (Salofe).

namespace Desk2Unitary63206

theorem ordCompl_prod (s : Finset ℕ) (f : ℕ → ℕ) :
    ordCompl[2] (∏ i ∈ s, f i) = ∏ i ∈ s, ordCompl[2] (f i) := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.ordCompl_mul, ih]

theorem ordCompl_odd_prime_pow {q e : ℕ} (hq : q.Prime) (h2 : q ≠ 2) :
    ordCompl[2] (q ^ e) = q ^ e := by
  rw [Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two]
  right
  intro hd
  have h2q : 2 ∣ q := Nat.prime_two.dvd_of_dvd_pow hd
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q
  exact h2 this.symm

theorem odd_part {n : ℕ} (hn : n ≠ 0) :
    ordCompl[2] n = ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2), p ^ n.factorization p := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  rw [ordCompl_prod, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p hp
  split_ifs with h
  · exact ordCompl_odd_prime_pow (Nat.prime_of_mem_primeFactors hp) h
  · have hp2 : p = 2 := not_not.mp h
    subst hp2
    exact Nat.ordCompl_self_pow Nat.prime_two

end Desk2Unitary63206

open Desk2Unitary63206 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R3.H2 := by
  intro n hn
  dsimp only
  intro _ hbal hR1 hP1 hR2
  have hpos : 0 < n := hn.2
  have hsum := OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_formula n hn
  constructor
  · -- counting half
    have hRb : ∑ q ∈ n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1),
          (1 + (if q % 4 = 3 ∧ Odd (n.factorization q) then 1 else 0)) ≤
        ∑ q ∈ n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1),
          (1 + q ^ n.factorization q).factorization 2 := by
      apply Finset.sum_le_sum
      intro q hq
      split_ifs with h
      · exact hR2 q hq h.1 h.2
      · have := hR1 q hq
        omega
    rw [Finset.sum_add_distrib, ← Finset.card_filter] at hRb
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hRb
    have hPb := Finset.card_nsmul_le_sum _ (fun p => (1 + p).factorization 2) 1 hP1
    rw [smul_eq_mul, mul_one] at hPb
    omega
  · -- divisibility half
    have h2n : ordCompl[2] (2 * n) = ordCompl[2] n := by
      have h22 : ordCompl[2] 2 = 1 := by
        have h := Nat.ordCompl_self_pow (k := 1) Nat.prime_two
        rwa [pow_one] at h
      rw [Nat.ordCompl_mul, h22, one_mul]
    have hall : ∏ p ∈ n.primeFactors, ordCompl[2] (1 + p ^ n.factorization p) = ordCompl[2] n := by
      rw [← ordCompl_prod, hsum, h2n]
    have hsub : n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1) ⊆ n.primeFactors :=
      Finset.filter_subset _ _
    have hdvd := Finset.prod_dvd_prod_of_subset _ _
      (fun p => ordCompl[2] (1 + p ^ n.factorization p)) hsub
    rw [hall, odd_part hpos.ne'] at hdvd
    have hPeq : ∏ p ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1),
          ordCompl[2] (1 + p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1), ordCompl[2] (1 + p) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [hp.2.2, pow_one]
    have hsplit : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2), p ^ n.factorization p =
        (∏ q ∈ n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1), q ^ n.factorization q) *
        (∏ p ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1), p) := by
      simp only [Finset.prod_filter]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p _
      by_cases h2 : p = 2 <;> by_cases h1 : n.factorization p = 1 <;> simp [h2, h1]
    rw [hPeq, hsplit] at hdvd
    exact hdvd
