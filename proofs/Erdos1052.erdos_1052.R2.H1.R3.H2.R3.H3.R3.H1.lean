import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R3.H3.R3.H1: for a unitary perfect n = 2^a m with at least four
-- odd primes of exponent one (S), a is at least 3, the 2-adic valuations of the factors 1 + q^(a_q) split
-- over R (odd primes of exponent at least 2) and S add up to a + 1, each is at least 1, and it is at least 2
-- when q = 3 mod 4 has odd exponent.
-- The lemmas two_factor_odd, dyadic_total and odd_total are copied from Claude's merged
-- proofs/Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R1.H1.lean (dyadic1052_two_factor_odd, dyadic1052_total),
-- built on Chad Mazzola's sum_udiv_of_isUnitaryPerfect and sum_udiv_eq_prod in reductions/Erdos1052.erdos_1052.R2.lean.

namespace Desk5Unitary62796

theorem two_factor_odd {e : ℕ} (he : 0 < e) :
    (1 + 2 ^ e).factorization 2 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have h2 : 2 ∣ 2 ^ e := dvd_pow_self 2 he.ne'
  have h1 : 2 ∣ 1 := (Nat.dvd_add_left h2).mp hd
  omega

theorem dyadic_total {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  rw [← Nat.factorization_prod_apply (fun p _ => by omega), hsum,
    Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self]
  omega

theorem odd_total {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2), (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
  rw [← dyadic_total hn, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  split_ifs with h
  · rfl
  · have hp2 : p = 2 := not_not.mp h
    subst hp2
    have he : 0 < n.factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    exact (two_factor_odd he).symm

theorem v2_pos {q e : ℕ} (hq : q.Prime) (h2 : q ≠ 2) :
    1 ≤ (1 + q ^ e).factorization 2 := by
  have hodd : Odd q := hq.odd_of_ne_two h2
  have hev : Even (1 + q ^ e) := Odd.add_odd odd_one hodd.pow
  exact Nat.prime_two.factorization_pos_of_dvd (by omega) (even_iff_two_dvd.mp hev)

theorem v2_ge_two {q e : ℕ} (hq : q % 4 = 3) (he : Odd e) :
    2 ≤ (1 + q ^ e).factorization 2 := by
  obtain ⟨k, rfl⟩ := he
  have hsq : q ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod, hq]
  have hpow : q ^ (2 * k + 1) % 4 = 3 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, hq]
    norm_num
  have h4 : 2 ^ 2 ∣ 1 + q ^ (2 * k + 1) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
    omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h4

end Desk5Unitary62796

open Desk5Unitary62796 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R3.H1 := by
  intro n hn
  dsimp only
  intro h4
  have htot := odd_total hn
  have hsplit : ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2),
        (1 + p ^ n.factorization p).factorization 2 =
      (∑ q ∈ n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1),
        (1 + q ^ n.factorization q).factorization 2) +
      (∑ p ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1),
        (1 + p).factorization 2) := by
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h2 : p = 2 <;> by_cases h1 : n.factorization p = 1 <;> simp [h2, h1]
  have hP : ∀ p ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1),
      1 ≤ (1 + p).factorization 2 := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have h := v2_pos (e := 1) (Nat.prime_of_mem_primeFactors hp.1) hp.2.1
    rwa [pow_one] at h
  have hcard := Finset.card_nsmul_le_sum _ (fun p => (1 + p).factorization 2) 1 hP
  rw [smul_eq_mul, mul_one] at hcard
  refine ⟨by omega, by omega, ?_, hP, ?_⟩
  · intro q hq
    rw [Finset.mem_filter] at hq
    exact v2_pos (Nat.prime_of_mem_primeFactors hq.1) hq.2.1
  · intro q _ h3 hodd
    exact v2_ge_two h3 hodd
