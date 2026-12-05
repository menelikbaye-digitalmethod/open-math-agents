import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H4_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R2.H4.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R2.H4.R1
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 19, a = padicValNat 2 n = 4 mod 8, a >= 292, and a avoids the classes excluded there)
-- by whether a = padicValNat 2 n is an odd multiple of 524 (the smallest class d = 4 mod 8 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^19 + 1) prod (p + 1) = 2^(a+1) 3^19 prod p over the simple primes p.
-- Since a = 4 mod 8, only classes d = 4 mod 8 matter. The new classes d = 4k beyond the parent's range
-- 400 are listed as k in the hypotheses below (a mod 8k <> 4k).
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   z22_sieve: a is no odd multiple of any of 155 new values d = 4 mod 8, 11428 <= d <= 27844,
--   none of them an odd multiple of a class d <= 400 excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^19 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in a prime with two sources (106), a prime dividing both 2^d+1 and some p+1 (13), a square dividing some p+1 (36).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the new classes give every k listed (checked by decide +kernel), then the case split.
--
-- H1 (OPEN): a mod 1048 = 524.   H2 (OPEN): a mod 1048 <> 524.
-- Both keep all parent conditions except the parent's list of k (classes 4k up to 11372), which is dropped
-- to make room: those classes follow from the other conditions by the parent file's sieve (x62_sieve),
-- so a proof of H1 or H2 can recover them with no hypothesis. The new classes below are disjoint from them.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H4_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H4_R1 hiding H1 H2 main

-- H1: a is bounded when a mod 1048 = 524.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 8 = 4 →
    292 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 1048 = 524 →
    (∀ k ∈ ({2857, 2879, 2887, 2903, 2909, 2917, 2927, 2953, 3001, 3011, 3019, 3037, 3089, 3121, 3167, 3181, 3187, 3217, 3251, 3257, 3301, 3307, 3313, 3323, 3329, 3361, 3371, 3391, 3449, 3463, 3499, 3517, 3527, 3557, 3571, 3607, 3613, 3631, 3637, 3691} ∪
      {3701, 3709, 3719, 3733, 3767, 3769, 3823, 3847, 3851, 3863, 3907, 3923, 3931, 3943, 4001, 4003, 4007, 4013, 4027, 4049, 4073, 4093, 4111, 4133, 4153, 4157, 4201, 4211, 4229, 4243, 4271, 4357, 4363, 4373, 4391, 4441, 4447, 4451, 4457, 4523} ∪
      {4547, 4591, 4597, 4643, 4729, 4759, 4817, 4861, 4889, 4931, 4951, 4967, 4969, 5023, 5077, 5113, 5119, 5209, 5231, 5273, 5323, 5333, 5407, 5437, 5483, 5501, 5581, 5647, 5653, 5657, 5683, 5689, 5693, 5701, 5711, 5783, 5849, 5857, 5861, 5881} ∪
      {5953, 6037, 6067, 6101, 6113, 6131, 6133, 6197, 6211, 6217, 6247, 6269, 6311, 6323, 6343, 6373, 6389, 6449, 6451, 6473, 6491, 6521, 6553, 6577, 6599, 6691, 6701, 6763, 6793, 6863, 6869, 6871, 6883, 6899, 6961} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k) →
    padicValNat 2 n % 808 ≠ 404 →
    (∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n / 4 →
      (q = 73 ∨ 101 ≤ q) ∧ q ∉ ({103, 107, 113, 127, 137, 151, 163, 179, 181, 197, 223, 227, 233, 269, 271, 277} : Finset ℕ)) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) →
    (∀ p : ℕ, p.Prime → p < 150 → p ∣ n → p ∈ ({2, 3, 5, 7, 11, 13, 17, 23, 31, 47, 53, 71, 107, 127, 131} : Finset ℕ)) →
    47 ∣ n →
    53 ∣ n →
    71 ∣ n →
    107 ∣ n →
    (127 ∣ n → ∀ q : ℕ, q.Prime → q ≤ 302 → q ∣ n → q ∈ ({2, 3, 5, 7, 11, 13, 17, 23, 31, 47, 53, 71, 107, 127, 131} : Finset ℕ)) →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 1048 <> 524.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 8 = 4 →
    292 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 1048 ≠ 524 →
    (∀ k ∈ ({2857, 2879, 2887, 2903, 2909, 2917, 2927, 2953, 3001, 3011, 3019, 3037, 3089, 3121, 3167, 3181, 3187, 3217, 3251, 3257, 3301, 3307, 3313, 3323, 3329, 3361, 3371, 3391, 3449, 3463, 3499, 3517, 3527, 3557, 3571, 3607, 3613, 3631, 3637, 3691} ∪
      {3701, 3709, 3719, 3733, 3767, 3769, 3823, 3847, 3851, 3863, 3907, 3923, 3931, 3943, 4001, 4003, 4007, 4013, 4027, 4049, 4073, 4093, 4111, 4133, 4153, 4157, 4201, 4211, 4229, 4243, 4271, 4357, 4363, 4373, 4391, 4441, 4447, 4451, 4457, 4523} ∪
      {4547, 4591, 4597, 4643, 4729, 4759, 4817, 4861, 4889, 4931, 4951, 4967, 4969, 5023, 5077, 5113, 5119, 5209, 5231, 5273, 5323, 5333, 5407, 5437, 5483, 5501, 5581, 5647, 5653, 5657, 5683, 5689, 5693, 5701, 5711, 5783, 5849, 5857, 5861, 5881} ∪
      {5953, 6037, 6067, 6101, 6113, 6131, 6133, 6197, 6211, 6217, 6247, 6269, 6311, 6323, 6343, 6373, 6389, 6449, 6451, 6473, 6491, 6521, 6553, 6577, 6599, 6691, 6701, 6763, 6793, 6863, 6869, 6871, 6883, 6899, 6961} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k) →
    padicValNat 2 n % 808 ≠ 404 →
    (∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n / 4 →
      (q = 73 ∨ 101 ≤ q) ∧ q ∉ ({103, 107, 113, 127, 137, 151, 163, 179, 181, 197, 223, 227, 233, 269, 271, 277} : Finset ℕ)) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) →
    (∀ p : ℕ, p.Prime → p < 150 → p ∣ n → p ∈ ({2, 3, 5, 7, 11, 13, 17, 23, 31, 47, 53, 71, 107, 127, 131} : Finset ℕ)) →
    47 ∣ n →
    53 ∣ n →
    71 ∣ n →
    107 ∣ n →
    (127 ∣ n → ∀ q : ℕ, q.Prime → q ≤ 302 → q ∣ n → q ∈ ({2, 3, 5, 7, 11, 13, 17, 23, 31, 47, 53, 71, 107, 127, 131} : Finset ℕ)) →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem z22_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({11428, 11516, 11548, 11612, 11636, 11668, 11708, 11812, 12004, 12044, 12076, 12148, 12356, 12484, 12668, 12724, 12748, 12868, 13004, 13028, 13204, 13228, 13252, 13292, 13316} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11428) h  -- d = 11428: 5 | 411409+1, 389+1
    rw [show (2:ℕ) ^ 11428 = (2 ^ 200) ^ 57 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g411409 : 411409 ∈ P := S2 411409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 411409 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 411409 g411409 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11516) h  -- d = 11516: 31 | 2851+1, 929+1
    rw [show (2:ℕ) ^ 11516 = (2 ^ 200) ^ 57 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g13082177 : 13082177 ∈ P := S2 13082177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13082177 (by norm_num))
    have g929 : 929 ∈ P := S1 929 (by norm_num) (by norm_num) (hnz (by norm_num)) 13082177 g13082177 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 929 g929 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11548) h  -- d = 11548: 31 | 7113569+1, 2851+1
    rw [show (2:ℕ) ^ 11548 = (2 ^ 200) ^ 57 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7113569 : 7113569 ∈ P := S2 7113569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7113569 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 7113569 g7113569 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11612) h  -- d = 11612: 5^2 | 1207649+1
    rw [show (2:ℕ) ^ 11612 = (2 ^ 200) ^ 58 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1207649 : 1207649 ∈ P := S2 1207649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1207649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1207649 g1207649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11636) h  -- d = 11636: 5 | 93089+1, 29+1
    rw [show (2:ℕ) ^ 11636 = (2 ^ 200) ^ 58 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g93089 : 93089 ∈ P := S2 93089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 93089 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 93089 g93089 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 93089 g93089 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11668) h  -- d = 11668: 5 | 4387169+1, 146239+1
    rw [show (2:ℕ) ^ 11668 = (2 ^ 200) ^ 58 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4387169 : 4387169 ∈ P := S2 4387169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4387169 (by norm_num))
    have g146239 : 146239 ∈ P := S1 146239 (by norm_num) (by norm_num) (hnz (by norm_num)) 4387169 g4387169 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4387169 g4387169 146239 g146239 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11708) h  -- d = 11708: 5 | 13009+1, 389+1
    rw [show (2:ℕ) ^ 11708 = (2 ^ 200) ^ 58 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g234161 : 234161 ∈ P := S2 234161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 234161 (by norm_num))
    have g13009 : 13009 ∈ P := S1 13009 (by norm_num) (by norm_num) (hnz (by norm_num)) 234161 g234161 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 13009 g13009 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11812) h  -- d = 11812: 389 | 101917+1, 226397+1
    rw [show (2:ℕ) ^ 11812 = (2 ^ 200) ^ 59 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 59 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g5433521 : 5433521 ∈ P := S2 5433521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5433521 (by norm_num))
    have g905587 : 905587 ∈ P := S1 905587 (by norm_num) (by norm_num) (hnz (by norm_num)) 5433521 g5433521 (by norm_num)
    have g226397 : 226397 ∈ P := S1 226397 (by norm_num) (by norm_num) (hnz (by norm_num)) 905587 g905587 (by norm_num)
    exact absurd (S3 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 226397 g226397 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12004) h  -- d = 12004: 5 | 19+1, 59+1
    rw [show (2:ℕ) ^ 12004 = (2 ^ 200) ^ 60 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g576193 : 576193 ∈ P := S2 576193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 576193 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 576193 g576193 (by norm_num)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 576193 g576193 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12044) h  -- d = 12044: 7^2 | 29628241+1
    rw [show (2:ℕ) ^ 12044 = (2 ^ 200) ^ 60 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g29628241 : 29628241 ∈ P := S2 29628241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29628241 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 29628241 g29628241 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12076) h  -- d = 12076: 5^2 | 449+1
    rw [show (2:ℕ) ^ 12076 = (2 ^ 200) ^ 60 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2077073 : 2077073 ∈ P := S2 2077073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2077073 (by norm_num))
    have g449 : 449 ∈ P := S1 449 (by norm_num) (by norm_num) (hnz (by norm_num)) 2077073 g2077073 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 449 g449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12148) h  -- d = 12148: 11 | 728881+1, 131+1
    rw [show (2:ℕ) ^ 12148 = (2 ^ 200) ^ 60 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g728881 : 728881 ∈ P := S2 728881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 728881 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 728881 g728881 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12356) h  -- d = 12356: 5^2 | 98849+1
    rw [show (2:ℕ) ^ 12356 = (2 ^ 200) ^ 61 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 61 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g98849 : 98849 ∈ P := S2 98849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 98849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 98849 g98849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12484) h  -- d = 12484: 7 | 49937+1, 41+1
    rw [show (2:ℕ) ^ 12484 = (2 ^ 200) ^ 62 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 62 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g49937 : 49937 ∈ P := S2 49937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 49937 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 49937 g49937 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 49937 g49937 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12668) h  -- d = 12668: 17 | 2^12668+1, 709409+1
    rw [show (2:ℕ) ^ 12668 = (2 ^ 200) ^ 63 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g709409 : 709409 ∈ P := S2 709409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 709409 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 709409 g709409 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12724) h  -- d = 12724: 5 | 4733329+1, 389+1
    rw [show (2:ℕ) ^ 12724 = (2 ^ 200) ^ 63 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9466657 : 9466657 ∈ P := S2 9466657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9466657 (by norm_num))
    have g4733329 : 4733329 ∈ P := S1 4733329 (by norm_num) (by norm_num) (hnz (by norm_num)) 9466657 g9466657 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4733329 g4733329 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12748) h  -- d = 12748: 23 | 22181521+1, 2851+1
    rw [show (2:ℕ) ^ 12748 = (2 ^ 200) ^ 63 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22181521 : 22181521 ∈ P := S2 22181521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22181521 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 22181521 g22181521 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12868) h  -- d = 12868: 23 | 51473+1, 2851+1
    rw [show (2:ℕ) ^ 12868 = (2 ^ 200) ^ 64 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 64 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g51473 : 51473 ∈ P := S2 51473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 51473 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 51473 g51473 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13004) h  -- d = 13004: 23^2 | 7906433+1
    rw [show (2:ℕ) ^ 13004 = (2 ^ 200) ^ 65 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 65 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7906433 : 7906433 ∈ P := S2 7906433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7906433 (by norm_num))
    exact S6 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 7906433 g7906433 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13028) h  -- d = 13028: 5 | 469009+1, 389+1
    rw [show (2:ℕ) ^ 13028 = (2 ^ 200) ^ 65 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 65 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g469009 : 469009 ∈ P := S2 469009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 469009 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 469009 g469009 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13204) h  -- d = 13204: 17 | 2^13204+1, 3327409+1
    rw [show (2:ℕ) ^ 13204 = (2 ^ 200) ^ 66 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 66 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3327409 : 3327409 ∈ P := S2 3327409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3327409 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 3327409 g3327409 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13228) h  -- d = 13228: 31 | 2851+1, 61+1
    rw [show (2:ℕ) ^ 13228 = (2 ^ 200) ^ 66 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 66 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g7354769 : 7354769 ∈ P := S2 7354769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7354769 (by norm_num))
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 7354769 g7354769 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 61 g61 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13252) h  -- d = 13252: 5 | 389+1, 859+1
    rw [show (2:ℕ) ^ 13252 = (2 ^ 200) ^ 66 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 66 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g371057 : 371057 ∈ P := S2 371057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 371057 (by norm_num))
    have g61843 : 61843 ∈ P := S1 61843 (by norm_num) (by norm_num) (hnz (by norm_num)) 371057 g371057 (by norm_num)
    have g15461 : 15461 ∈ P := S1 15461 (by norm_num) (by norm_num) (hnz (by norm_num)) 61843 g61843 (by norm_num)
    have g859 : 859 ∈ P := S1 859 (by norm_num) (by norm_num) (hnz (by norm_num)) 15461 g15461 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 859 g859 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13292) h  -- d = 13292: 13 | 744353+1, 389+1
    rw [show (2:ℕ) ^ 13292 = (2 ^ 200) ^ 66 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 66 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g744353 : 744353 ∈ P := S2 744353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 744353 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 744353 g744353 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13316) h  -- d = 13316: 5^2 | 1704449+1
    rw [show (2:ℕ) ^ 13316 = (2 ^ 200) ^ 66 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 66 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1704449 : 1704449 ∈ P := S2 1704449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1704449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1704449 g1704449 (by norm_num)

theorem z22_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({13444, 13484, 13564, 13796, 13852, 13996, 14068, 14108, 14228, 14284, 14428, 14452, 14524, 14548, 14764, 14804, 14836, 14876, 14932, 15068, 15076, 15292, 15388, 15404, 15452} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13444) h  -- d = 13444: 11 | 307+1, 131+1
    rw [show (2:ℕ) ^ 13444 = (2 ^ 200) ^ 67 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 67 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g645313 : 645313 ∈ P := S2 645313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 645313 (by norm_num))
    have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 645313 g645313 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 307 g307 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13484) h  -- d = 13484: 7 | 13+1, 461+1
    rw [show (2:ℕ) ^ 13484 = (2 ^ 200) ^ 67 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 67 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g107873 : 107873 ∈ P := S2 107873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 107873 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 107873 g107873 (by norm_num)
    have g461 : 461 ∈ P := S1 461 (by norm_num) (by norm_num) (hnz (by norm_num)) 107873 g107873 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 461 g461 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13564) h  -- d = 13564: 5 | 139+1, 919+1
    rw [show (2:ℕ) ^ 13564 = (2 ^ 200) ^ 67 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 67 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g325537 : 325537 ∈ P := S2 325537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 325537 (by norm_num))
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 325537 g325537 (by norm_num)
    have g11393761 : 11393761 ∈ P := S2 11393761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11393761 (by norm_num))
    have g919 : 919 ∈ P := S1 919 (by norm_num) (by norm_num) (hnz (by norm_num)) 11393761 g11393761 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 139 g139 919 g919 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13796) h  -- d = 13796: 5 | 15329+1, 389+1
    rw [show (2:ℕ) ^ 13796 = (2 ^ 200) ^ 68 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g275921 : 275921 ∈ P := S2 275921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 275921 (by norm_num))
    have g15329 : 15329 ∈ P := S1 15329 (by norm_num) (by norm_num) (hnz (by norm_num)) 275921 g275921 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 15329 g15329 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13852) h  -- d = 13852: 17 | 2^13852+1, 509+1
    rw [show (2:ℕ) ^ 13852 = (2 ^ 200) ^ 69 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 69 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g387857 : 387857 ∈ P := S2 387857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 387857 (by norm_num))
    have g509 : 509 ∈ P := S1 509 (by norm_num) (by norm_num) (hnz (by norm_num)) 387857 g387857 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 509 g509 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13996) h  -- d = 13996: 23 | 14107969+1, 2851+1
    rw [show (2:ℕ) ^ 13996 = (2 ^ 200) ^ 69 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 69 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14107969 : 14107969 ∈ P := S2 14107969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14107969 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 14107969 g14107969 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14068) h  -- d = 14068: 5^2 | 506449+1
    rw [show (2:ℕ) ^ 14068 = (2 ^ 200) ^ 70 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 70 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g506449 : 506449 ∈ P := S2 506449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 506449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 506449 g506449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14108) h  -- d = 14108: 5^2 | 149+1
    rw [show (2:ℕ) ^ 14108 = (2 ^ 200) ^ 70 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 70 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3668081 : 3668081 ∈ P := S2 3668081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3668081 (by norm_num))
    have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 3668081 g3668081 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14228) h  -- d = 14228: 23 | 2851+1, 4093+1
    rw [show (2:ℕ) ^ 14228 = (2 ^ 200) ^ 71 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 71 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1195153 : 1195153 ∈ P := S2 1195153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1195153 (by norm_num))
    have g597577 : 597577 ∈ P := S1 597577 (by norm_num) (by norm_num) (hnz (by norm_num)) 1195153 g1195153 (by norm_num)
    have g4093 : 4093 ∈ P := S1 4093 (by norm_num) (by norm_num) (hnz (by norm_num)) 597577 g597577 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 4093 g4093 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14284) h  -- d = 14284: 23 | 2851+1, 137+1
    rw [show (2:ℕ) ^ 14284 = (2 ^ 200) ^ 71 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 71 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g4456609 : 4456609 ∈ P := S2 4456609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4456609 (by norm_num))
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 4456609 g4456609 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14428) h  -- d = 14428: 5 | 9619+1, 389+1
    rw [show (2:ℕ) ^ 14428 = (2 ^ 200) ^ 72 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 72 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g57713 : 57713 ∈ P := S2 57713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 57713 (by norm_num))
    have g9619 : 9619 ∈ P := S1 9619 (by norm_num) (by norm_num) (hnz (by norm_num)) 57713 g57713 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 9619 g9619 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14452) h  -- d = 14452: 7 | 41+1, 1560817+1
    rw [show (2:ℕ) ^ 14452 = (2 ^ 200) ^ 72 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 72 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g57809 : 57809 ∈ P := S2 57809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 57809 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 57809 g57809 (by norm_num)
    have g3121633 : 3121633 ∈ P := S2 3121633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3121633 (by norm_num))
    have g1560817 : 1560817 ∈ P := S1 1560817 (by norm_num) (by norm_num) (hnz (by norm_num)) 3121633 g3121633 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 1560817 g1560817 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14524) h  -- d = 14524: 5 | 7726769+1, 1069+1
    rw [show (2:ℕ) ^ 14524 = (2 ^ 200) ^ 72 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 72 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7726769 : 7726769 ∈ P := S2 7726769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7726769 (by norm_num))
    have g3020993 : 3020993 ∈ P := S2 3020993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3020993 (by norm_num))
    have g1069 : 1069 ∈ P := S1 1069 (by norm_num) (by norm_num) (hnz (by norm_num)) 3020993 g3020993 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7726769 g7726769 1069 g1069 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14548) h  -- d = 14548: 31 | 2851+1, 61+1
    rw [show (2:ℕ) ^ 14548 = (2 ^ 200) ^ 72 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 72 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g58193 : 58193 ∈ P := S2 58193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 58193 (by norm_num))
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 58193 g58193 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 61 g61 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14764) h  -- d = 14764: 23 | 39744689+1, 2851+1
    rw [show (2:ℕ) ^ 14764 = (2 ^ 200) ^ 73 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 73 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39744689 : 39744689 ∈ P := S2 39744689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39744689 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 39744689 g39744689 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14804) h  -- d = 14804: 23 | 15751457+1, 2851+1
    rw [show (2:ℕ) ^ 14804 = (2 ^ 200) ^ 74 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 74 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15751457 : 15751457 ∈ P := S2 15751457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15751457 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 15751457 g15751457 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14836) h  -- d = 14836: 11 | 771473+1, 131+1
    rw [show (2:ℕ) ^ 14836 = (2 ^ 200) ^ 74 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 74 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g771473 : 771473 ∈ P := S2 771473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 771473 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 771473 g771473 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14876) h  -- d = 14876: 23 | 30525553+1, 2851+1
    rw [show (2:ℕ) ^ 14876 = (2 ^ 200) ^ 74 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 74 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30525553 : 30525553 ∈ P := S2 30525553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30525553 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 30525553 g30525553 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14932) h  -- d = 14932: 11 | 59729+1, 131+1
    rw [show (2:ℕ) ^ 14932 = (2 ^ 200) ^ 74 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 74 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g59729 : 59729 ∈ P := S2 59729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 59729 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 59729 g59729 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15068) h  -- d = 15068: 5 | 389+1, 29+1
    rw [show (2:ℕ) ^ 15068 = (2 ^ 200) ^ 75 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 75 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g301361 : 301361 ∈ P := S2 301361 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 301361 (by norm_num))
    have g50227 : 50227 ∈ P := S1 50227 (by norm_num) (by norm_num) (hnz (by norm_num)) 301361 g301361 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 50227 g50227 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15076) h  -- d = 15076: 5 | 422129+1, 19+1
    rw [show (2:ℕ) ^ 15076 = (2 ^ 200) ^ 75 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 75 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g422129 : 422129 ∈ P := S2 422129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 422129 (by norm_num))
    have g2351857 : 2351857 ∈ P := S2 2351857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2351857 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2351857 g2351857 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 422129 g422129 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15292) h  -- d = 15292: 5 | 61169+1, 2039+1
    rw [show (2:ℕ) ^ 15292 = (2 ^ 200) ^ 76 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 76 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g61169 : 61169 ∈ P := S2 61169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 61169 (by norm_num))
    have g2039 : 2039 ∈ P := S1 2039 (by norm_num) (by norm_num) (hnz (by norm_num)) 61169 g61169 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 61169 g61169 2039 g2039 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15388) h  -- d = 15388: 5 | 246209+1, 29+1
    rw [show (2:ℕ) ^ 15388 = (2 ^ 200) ^ 76 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 76 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g246209 : 246209 ∈ P := S2 246209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 246209 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 246209 g246209 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 246209 g246209 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15404) h  -- d = 15404: 389 | 101917+1, 51347+1
    rw [show (2:ℕ) ^ 15404 = (2 ^ 200) ^ 77 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 77 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g308081 : 308081 ∈ P := S2 308081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 308081 (by norm_num))
    have g51347 : 51347 ∈ P := S1 51347 (by norm_num) (by norm_num) (hnz (by norm_num)) 308081 g308081 (by norm_num)
    exact absurd (S3 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 51347 g51347 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15452) h  -- d = 15452: 11 | 1483393+1, 131+1
    rw [show (2:ℕ) ^ 15452 = (2 ^ 200) ^ 77 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 77 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1483393 : 1483393 ∈ P := S2 1483393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1483393 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1483393 g1483393 131 g131 (by norm_num) (by norm_num)) (by norm_num)

theorem z22_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({15628, 15692, 15724, 15772, 16004, 16012, 16028, 16052, 16108, 16196, 16292, 16372, 16444, 16532, 16612, 16628, 16804, 16844, 16916, 16972, 17084, 17428, 17452, 17492, 17564} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15628) h  -- d = 15628: 7 | 13+1, 12823+1
    rw [show (2:ℕ) ^ 15628 = (2 ^ 200) ^ 78 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 78 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1000193 : 1000193 ∈ P := S2 1000193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1000193 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1000193 g1000193 (by norm_num)
    have g12823 : 12823 ∈ P := S1 12823 (by norm_num) (by norm_num) (hnz (by norm_num)) 1000193 g1000193 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 12823 g12823 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15692) h  -- d = 15692: 7 | 13+1, 2897+1
    rw [show (2:ℕ) ^ 15692 = (2 ^ 200) ^ 78 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 78 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g376609 : 376609 ∈ P := S2 376609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 376609 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 376609 g376609 (by norm_num)
    have g2897 : 2897 ∈ P := S1 2897 (by norm_num) (by norm_num) (hnz (by norm_num)) 376609 g376609 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 2897 g2897 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15724) h  -- d = 15724: 11 | 62897+1, 131+1
    rw [show (2:ℕ) ^ 15724 = (2 ^ 200) ^ 78 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 78 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g62897 : 62897 ∈ P := S2 62897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 62897 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 62897 g62897 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15772) h  -- d = 15772: 389 | 101917+1, 3889+1
    rw [show (2:ℕ) ^ 15772 = (2 ^ 200) ^ 78 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 78 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g567793 : 567793 ∈ P := S2 567793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 567793 (by norm_num))
    have g3889 : 3889 ∈ P := S1 3889 (by norm_num) (by norm_num) (hnz (by norm_num)) 567793 g567793 (by norm_num)
    exact absurd (S3 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 3889 g3889 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16004) h  -- d = 16004: 11 | 131+1, 593+1
    rw [show (2:ℕ) ^ 16004 = (2 ^ 200) ^ 80 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g128033 : 128033 ∈ P := S2 128033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 128033 (by norm_num))
    have g2371 : 2371 ∈ P := S1 2371 (by norm_num) (by norm_num) (hnz (by norm_num)) 128033 g128033 (by norm_num)
    have g593 : 593 ∈ P := S1 593 (by norm_num) (by norm_num) (hnz (by norm_num)) 2371 g2371 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 593 g593 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16012) h  -- d = 16012: 11 | 122561+1, 131+1
    rw [show (2:ℕ) ^ 16012 = (2 ^ 200) ^ 80 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19854881 : 19854881 ∈ P := S2 19854881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19854881 (by norm_num))
    have g122561 : 122561 ∈ P := S1 122561 (by norm_num) (by norm_num) (hnz (by norm_num)) 19854881 g19854881 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 122561 g122561 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16028) h  -- d = 16028: 5 | 577009+1, 389+1
    rw [show (2:ℕ) ^ 16028 = (2 ^ 200) ^ 80 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1154017 : 1154017 ∈ P := S2 1154017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1154017 (by norm_num))
    have g577009 : 577009 ∈ P := S1 577009 (by norm_num) (by norm_num) (hnz (by norm_num)) 1154017 g1154017 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 577009 g577009 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16052) h  -- d = 16052: 13 | 6313787+1, 389+1
    rw [show (2:ℕ) ^ 16052 = (2 ^ 200) ^ 80 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g37882721 : 37882721 ∈ P := S2 37882721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37882721 (by norm_num))
    have g6313787 : 6313787 ∈ P := S1 6313787 (by norm_num) (by norm_num) (hnz (by norm_num)) 37882721 g37882721 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 6313787 g6313787 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16108) h  -- d = 16108: 5^2 | 7345249+1
    rw [show (2:ℕ) ^ 16108 = (2 ^ 200) ^ 80 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7345249 : 7345249 ∈ P := S2 7345249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7345249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7345249 g7345249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16196) h  -- d = 16196: 23 | 1295681+1, 2851+1
    rw [show (2:ℕ) ^ 16196 = (2 ^ 200) ^ 80 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1295681 : 1295681 ∈ P := S2 1295681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1295681 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 1295681 g1295681 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16292) h  -- d = 16292: 5 | 1368529+1, 1279+1
    rw [show (2:ℕ) ^ 16292 = (2 ^ 200) ^ 81 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 81 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1368529 : 1368529 ∈ P := S2 1368529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1368529 (by norm_num))
    have g1279 : 1279 ∈ P := S1 1279 (by norm_num) (by norm_num) (hnz (by norm_num)) 1368529 g1368529 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1368529 g1368529 1279 g1279 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16372) h  -- d = 16372: 5^2 | 1496149+1
    rw [show (2:ℕ) ^ 16372 = (2 ^ 200) ^ 81 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 81 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g38899873 : 38899873 ∈ P := S2 38899873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38899873 (by norm_num))
    have g1496149 : 1496149 ∈ P := S1 1496149 (by norm_num) (by norm_num) (hnz (by norm_num)) 38899873 g38899873 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1496149 g1496149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16444) h  -- d = 16444: 5 | 855089+1, 19+1
    rw [show (2:ℕ) ^ 16444 = (2 ^ 200) ^ 82 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 82 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g855089 : 855089 ∈ P := S2 855089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 855089 (by norm_num))
    have g65777 : 65777 ∈ P := S2 65777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 65777 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 65777 g65777 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 855089 g855089 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16532) h  -- d = 16532: 13 | 330641+1, 389+1
    rw [show (2:ℕ) ^ 16532 = (2 ^ 200) ^ 82 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 82 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g330641 : 330641 ∈ P := S2 330641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 330641 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 330641 g330641 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16612) h  -- d = 16612: 5^2 | 66449+1
    rw [show (2:ℕ) ^ 16612 = (2 ^ 200) ^ 83 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 83 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g66449 : 66449 ∈ P := S2 66449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 66449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 66449 g66449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16628) h  -- d = 16628: 43 | 332561+1, 1289+1
    rw [show (2:ℕ) ^ 16628 = (2 ^ 200) ^ 83 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 83 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g332561 : 332561 ∈ P := S2 332561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 332561 (by norm_num))
    have g1289 : 1289 ∈ P := S1 1289 (by norm_num) (by norm_num) (hnz (by norm_num)) 332561 g332561 (by norm_num)
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 332561 g332561 1289 g1289 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16804) h  -- d = 16804: 5^2 | 5242849+1
    rw [show (2:ℕ) ^ 16804 = (2 ^ 200) ^ 84 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 84 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5242849 : 5242849 ∈ P := S2 5242849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5242849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5242849 g5242849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16844) h  -- d = 16844: 19 | 37+1, 607+1
    rw [show (2:ℕ) ^ 16844 = (2 ^ 200) ^ 84 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 84 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g134753 : 134753 ∈ P := S2 134753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 134753 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 134753 g134753 (by norm_num)
    have g607 : 607 ∈ P := S1 607 (by norm_num) (by norm_num) (hnz (by norm_num)) 134753 g134753 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 607 g607 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16916) h  -- d = 16916: 5 | 135329+1, 19+1
    rw [show (2:ℕ) ^ 16916 = (2 ^ 200) ^ 84 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 84 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g135329 : 135329 ∈ P := S2 135329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 135329 (by norm_num))
    have g2029921 : 2029921 ∈ P := S2 2029921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2029921 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2029921 g2029921 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 135329 g135329 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16972) h  -- d = 16972: 31 | 2851+1, 45259+1
    rw [show (2:ℕ) ^ 16972 = (2 ^ 200) ^ 84 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 84 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g271553 : 271553 ∈ P := S2 271553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 271553 (by norm_num))
    have g45259 : 45259 ∈ P := S1 45259 (by norm_num) (by norm_num) (hnz (by norm_num)) 271553 g271553 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 45259 g45259 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17084) h  -- d = 17084: 31 | 2460097+1, 2851+1
    rw [show (2:ℕ) ^ 17084 = (2 ^ 200) ^ 85 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 85 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2460097 : 2460097 ∈ P := S2 2460097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2460097 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2460097 g2460097 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17428) h  -- d = 17428: 5 | 739+1, 389+1
    rw [show (2:ℕ) ^ 17428 = (2 ^ 200) ^ 87 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 87 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g418273 : 418273 ∈ P := S2 418273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 418273 (by norm_num))
    have g739 : 739 ∈ P := S1 739 (by norm_num) (by norm_num) (hnz (by norm_num)) 418273 g418273 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 739 g739 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17452) h  -- d = 17452: 5 | 69809+1, 179+1
    rw [show (2:ℕ) ^ 17452 = (2 ^ 200) ^ 87 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 87 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g69809 : 69809 ∈ P := S2 69809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 69809 (by norm_num))
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 69809 g69809 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 69809 g69809 179 g179 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17492) h  -- d = 17492: 13 | 389+1, 1091+1
    rw [show (2:ℕ) ^ 17492 = (2 ^ 200) ^ 87 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 87 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g8326193 : 8326193 ∈ P := S2 8326193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8326193 (by norm_num))
    have g26183 : 26183 ∈ P := S1 26183 (by norm_num) (by norm_num) (hnz (by norm_num)) 8326193 g8326193 (by norm_num)
    have g1091 : 1091 ∈ P := S1 1091 (by norm_num) (by norm_num) (hnz (by norm_num)) 26183 g26183 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 1091 g1091 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17564) h  -- d = 17564: 5^2 | 499+1
    rw [show (2:ℕ) ^ 17564 = (2 ^ 200) ^ 87 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 87 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4426129 : 4426129 ∈ P := S2 4426129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4426129 (by norm_num))
    have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 4426129 g4426129 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (by norm_num)

theorem z22_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({17764, 17788, 17804, 17828, 18092, 18188, 18364, 18388, 18572, 18916, 19036, 19268, 19444, 19556, 19724, 19804, 19868, 19876, 20092, 20308, 20452, 20476, 20836, 20924, 21092} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17764) h  -- d = 17764: 23 | 710561+1, 2851+1
    rw [show (2:ℕ) ^ 17764 = (2 ^ 200) ^ 88 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 88 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g710561 : 710561 ∈ P := S2 710561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 710561 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 710561 g710561 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17788) h  -- d = 17788: 7 | 2205713+1, 13+1
    rw [show (2:ℕ) ^ 17788 = (2 ^ 200) ^ 88 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 88 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2205713 : 2205713 ∈ P := S2 2205713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2205713 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2205713 g2205713 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17804) h  -- d = 17804: 7 | 569729+1, 41+1
    rw [show (2:ℕ) ^ 17804 = (2 ^ 200) ^ 89 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 89 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g569729 : 569729 ∈ P := S2 569729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 569729 (by norm_num))
    have g142433 : 142433 ∈ P := S2 142433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 142433 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 142433 g142433 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 569729 g569729 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17828) h  -- d = 17828: 11 | 13477969+1, 131+1
    rw [show (2:ℕ) ^ 17828 = (2 ^ 200) ^ 89 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 89 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13477969 : 13477969 ∈ P := S2 13477969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13477969 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 13477969 g13477969 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18092) h  -- d = 18092: 17 | 2^18092+1, 144737+1
    rw [show (2:ℕ) ^ 18092 = (2 ^ 200) ^ 90 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 90 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g144737 : 144737 ∈ P := S2 144737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 144737 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 144737 g144737 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18188) h  -- d = 18188: 5^2 | 5383649+1
    rw [show (2:ℕ) ^ 18188 = (2 ^ 200) ^ 90 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 90 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5383649 : 5383649 ∈ P := S2 5383649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5383649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5383649 g5383649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18364) h  -- d = 18364: 5 | 220369+1, 389+1
    rw [show (2:ℕ) ^ 18364 = (2 ^ 200) ^ 91 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 91 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g220369 : 220369 ∈ P := S2 220369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 220369 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 220369 g220369 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18388) h  -- d = 18388: 131 | 1103281+1, 101917+1
    rw [show (2:ℕ) ^ 18388 = (2 ^ 200) ^ 91 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 91 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1103281 : 1103281 ∈ P := S2 1103281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1103281 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 1103281 g1103281 101917 g101917 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18572) h  -- d = 18572: 7^2 | 13033+1
    rw [show (2:ℕ) ^ 18572 = (2 ^ 200) ^ 92 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 92 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1485761 : 1485761 ∈ P := S2 1485761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1485761 (by norm_num))
    have g13033 : 13033 ∈ P := S1 13033 (by norm_num) (by norm_num) (hnz (by norm_num)) 1485761 g1485761 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13033 g13033 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18916) h  -- d = 18916: 5^2 | 162749+1
    rw [show (2:ℕ) ^ 18916 = (2 ^ 200) ^ 94 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 94 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17251393 : 17251393 ∈ P := S2 17251393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17251393 (by norm_num))
    have g162749 : 162749 ∈ P := S1 162749 (by norm_num) (by norm_num) (hnz (by norm_num)) 17251393 g17251393 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 162749 g162749 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19036) h  -- d = 19036: 11 | 2089+1, 131+1
    rw [show (2:ℕ) ^ 19036 = (2 ^ 200) ^ 95 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 95 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3045761 : 3045761 ∈ P := S2 3045761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3045761 (by norm_num))
    have g2089 : 2089 ∈ P := S1 2089 (by norm_num) (by norm_num) (hnz (by norm_num)) 3045761 g3045761 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2089 g2089 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19268) h  -- d = 19268: 17 | 2^19268+1, 2427769+1
    rw [show (2:ℕ) ^ 19268 = (2 ^ 200) ^ 96 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 96 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4855537 : 4855537 ∈ P := S2 4855537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4855537 (by norm_num))
    have g2427769 : 2427769 ∈ P := S1 2427769 (by norm_num) (by norm_num) (hnz (by norm_num)) 4855537 g4855537 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 2427769 g2427769 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19444) h  -- d = 19444: 7^2 | 4801+1
    rw [show (2:ℕ) ^ 19444 = (2 ^ 200) ^ 97 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 97 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g777761 : 777761 ∈ P := S2 777761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 777761 (by norm_num))
    have g4801 : 4801 ∈ P := S1 4801 (by norm_num) (by norm_num) (hnz (by norm_num)) 777761 g777761 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4801 g4801 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19556) h  -- d = 19556: 5^2 | 199+1
    rw [show (2:ℕ) ^ 19556 = (2 ^ 200) ^ 97 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 97 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2737841 : 2737841 ∈ P := S2 2737841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2737841 (by norm_num))
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 2737841 g2737841 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19724) h  -- d = 19724: 17^2 | 157793+1
    rw [show (2:ℕ) ^ 19724 = (2 ^ 200) ^ 98 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 98 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g157793 : 157793 ∈ P := S2 157793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 157793 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 157793 g157793 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19804) h  -- d = 19804: 17 | 2^19804+1, 67+1
    rw [show (2:ℕ) ^ 19804 = (2 ^ 200) ^ 99 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 99 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g475297 : 475297 ∈ P := S2 475297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 475297 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 475297 g475297 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19868) h  -- d = 19868: 23 | 238417+1, 2851+1
    rw [show (2:ℕ) ^ 19868 = (2 ^ 200) ^ 99 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 99 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g238417 : 238417 ∈ P := S2 238417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 238417 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 238417 g238417 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19876) h  -- d = 19876: 17 | 2^19876+1, 6519329+1
    rw [show (2:ℕ) ^ 19876 = (2 ^ 200) ^ 99 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 99 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6519329 : 6519329 ∈ P := S2 6519329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6519329 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 6519329 g6519329 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20092) h  -- d = 20092: 5 | 80369+1, 19+1
    rw [show (2:ℕ) ^ 20092 = (2 ^ 200) ^ 100 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 100 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g80369 : 80369 ∈ P := S2 80369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 80369 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 80369 g80369 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 80369 g80369 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20308) h  -- d = 20308: 31 | 2851+1, 61+1
    rw [show (2:ℕ) ^ 20308 = (2 ^ 200) ^ 101 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 101 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g81233 : 81233 ∈ P := S2 81233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 81233 (by norm_num))
    have g4513 : 4513 ∈ P := S1 4513 (by norm_num) (by norm_num) (hnz (by norm_num)) 81233 g81233 (by norm_num)
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 4513 g4513 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 61 g61 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20452) h  -- d = 20452: 7 | 13+1, 660757+1
    rw [show (2:ℕ) ^ 20452 = (2 ^ 200) ^ 102 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 102 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17179681 : 17179681 ∈ P := S2 17179681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17179681 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 17179681 g17179681 (by norm_num)
    have g660757 : 660757 ∈ P := S1 660757 (by norm_num) (by norm_num) (hnz (by norm_num)) 17179681 g17179681 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 660757 g660757 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20476) h  -- d = 20476: 5 | 573329+1, 29+1
    rw [show (2:ℕ) ^ 20476 = (2 ^ 200) ^ 102 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 102 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g573329 : 573329 ∈ P := S2 573329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 573329 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 573329 g573329 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 573329 g573329 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20836) h  -- d = 20836: 5^2 | 375049+1
    rw [show (2:ℕ) ^ 20836 = (2 ^ 200) ^ 104 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 104 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g750097 : 750097 ∈ P := S2 750097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 750097 (by norm_num))
    have g375049 : 375049 ∈ P := S1 375049 (by norm_num) (by norm_num) (hnz (by norm_num)) 750097 g750097 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 375049 g375049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20924) h  -- d = 20924: 23 | 167393+1, 2851+1
    rw [show (2:ℕ) ^ 20924 = (2 ^ 200) ^ 104 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 104 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g167393 : 167393 ∈ P := S2 167393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 167393 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 167393 g167393 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21092) h  -- d = 21092: 31 | 2851+1, 61+1
    rw [show (2:ℕ) ^ 21092 = (2 ^ 200) ^ 105 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 105 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g12317729 : 12317729 ∈ P := S2 12317729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12317729 (by norm_num))
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 12317729 g12317729 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 61 g61 (by norm_num) (by norm_num)) (by norm_num)

theorem z22_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({21292, 21332, 21628, 21748, 21932, 22004, 22324, 22588, 22612, 22628, 22732, 22756, 22772, 22804, 22844, 23132, 23396, 23428, 23444, 23524, 23812, 24148, 24268, 24404, 24452} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21292) h  -- d = 21292: 7^2 | 1362689+1
    rw [show (2:ℕ) ^ 21292 = (2 ^ 200) ^ 106 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 106 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1362689 : 1362689 ∈ P := S2 1362689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1362689 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1362689 g1362689 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21332) h  -- d = 21332: 17 | 2^21332+1, 13311169+1
    rw [show (2:ℕ) ^ 21332 = (2 ^ 200) ^ 106 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 106 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13311169 : 13311169 ∈ P := S2 13311169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13311169 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 13311169 g13311169 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21628) h  -- d = 21628: 5 | 129769+1, 389+1
    rw [show (2:ℕ) ^ 21628 = (2 ^ 200) ^ 108 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 108 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g259537 : 259537 ∈ P := S2 259537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 259537 (by norm_num))
    have g129769 : 129769 ∈ P := S1 129769 (by norm_num) (by norm_num) (hnz (by norm_num)) 259537 g259537 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 129769 g129769 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21748) h  -- d = 21748: 5 | 179+1, 389+1
    rw [show (2:ℕ) ^ 21748 = (2 ^ 200) ^ 108 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 108 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g86993 : 86993 ∈ P := S2 86993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 86993 (by norm_num))
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 86993 g86993 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 179 g179 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21932) h  -- d = 21932: 5 | 33863009+1, 29+1
    rw [show (2:ℕ) ^ 21932 = (2 ^ 200) ^ 109 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 109 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33863009 : 33863009 ∈ P := S2 33863009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33863009 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 33863009 g33863009 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 33863009 g33863009 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22004) h  -- d = 22004: 31 | 2851+1, 3719+1
    rw [show (2:ℕ) ^ 22004 = (2 ^ 200) ^ 110 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 110 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g528097 : 528097 ∈ P := S2 528097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 528097 (by norm_num))
    have g3719 : 3719 ∈ P := S1 3719 (by norm_num) (by norm_num) (hnz (by norm_num)) 528097 g528097 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 3719 g3719 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22324) h  -- d = 22324: 13^2 | 26878097+1
    rw [show (2:ℕ) ^ 22324 = (2 ^ 200) ^ 111 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 111 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26878097 : 26878097 ∈ P := S2 26878097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26878097 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 26878097 g26878097 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22588) h  -- d = 22588: 31 | 2851+1, 433+1
    rw [show (2:ℕ) ^ 22588 = (2 ^ 200) ^ 112 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 112 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g271057 : 271057 ∈ P := S2 271057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 271057 (by norm_num))
    have g433 : 433 ∈ P := S1 433 (by norm_num) (by norm_num) (hnz (by norm_num)) 271057 g271057 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 433 g433 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22612) h  -- d = 22612: 5 | 389+1, 7326289+1
    rw [show (2:ℕ) ^ 22612 = (2 ^ 200) ^ 113 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 113 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g29305153 : 29305153 ∈ P := S2 29305153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29305153 (by norm_num))
    have g14652577 : 14652577 ∈ P := S1 14652577 (by norm_num) (by norm_num) (hnz (by norm_num)) 29305153 g29305153 (by norm_num)
    have g7326289 : 7326289 ∈ P := S1 7326289 (by norm_num) (by norm_num) (hnz (by norm_num)) 14652577 g14652577 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 7326289 g7326289 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22628) h  -- d = 22628: 11^2 | 5430721+1
    rw [show (2:ℕ) ^ 22628 = (2 ^ 200) ^ 113 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 113 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10861441 : 10861441 ∈ P := S2 10861441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10861441 (by norm_num))
    have g5430721 : 5430721 ∈ P := S1 5430721 (by norm_num) (by norm_num) (hnz (by norm_num)) 10861441 g10861441 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 5430721 g5430721 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22732) h  -- d = 22732: 5^2 | 6001249+1
    rw [show (2:ℕ) ^ 22732 = (2 ^ 200) ^ 113 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 113 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6001249 : 6001249 ∈ P := S2 6001249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6001249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6001249 g6001249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22756) h  -- d = 22756: 7^2 | 587+1
    rw [show (2:ℕ) ^ 22756 = (2 ^ 200) ^ 113 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 113 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1365361 : 1365361 ∈ P := S2 1365361 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1365361 (by norm_num))
    have g587 : 587 ∈ P := S1 587 (by norm_num) (by norm_num) (hnz (by norm_num)) 1365361 g1365361 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 587 g587 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22772) h  -- d = 22772: 7^2 | 1548497+1
    rw [show (2:ℕ) ^ 22772 = (2 ^ 200) ^ 113 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 113 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1548497 : 1548497 ∈ P := S2 1548497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1548497 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1548497 g1548497 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22804) h  -- d = 22804: 5 | 839+1, 389+1
    rw [show (2:ℕ) ^ 22804 = (2 ^ 200) ^ 114 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 114 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2280401 : 2280401 ∈ P := S2 2280401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2280401 (by norm_num))
    have g839 : 839 ∈ P := S1 839 (by norm_num) (by norm_num) (hnz (by norm_num)) 2280401 g2280401 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 839 g839 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22844) h  -- d = 22844: 11 | 3198161+1, 131+1
    rw [show (2:ℕ) ^ 22844 = (2 ^ 200) ^ 114 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 114 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3198161 : 3198161 ∈ P := S2 3198161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3198161 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3198161 g3198161 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 23132) h  -- d = 23132: 23 | 185057+1, 2851+1
    rw [show (2:ℕ) ^ 23132 = (2 ^ 200) ^ 115 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 115 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g185057 : 185057 ∈ P := S2 185057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 185057 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 185057 g185057 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 23396) h  -- d = 23396: 5 | 19+1, 79+1
    rw [show (2:ℕ) ^ 23396 = (2 ^ 200) ^ 116 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 116 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2152433 : 2152433 ∈ P := S2 2152433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2152433 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2152433 g2152433 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 2152433 g2152433 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 23428) h  -- d = 23428: 5^2 | 374849+1
    rw [show (2:ℕ) ^ 23428 = (2 ^ 200) ^ 117 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 117 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g374849 : 374849 ∈ P := S2 374849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 374849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 374849 g374849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 23444) h  -- d = 23444: 23 | 14629057+1, 2851+1
    rw [show (2:ℕ) ^ 23444 = (2 ^ 200) ^ 117 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 117 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14629057 : 14629057 ∈ P := S2 14629057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14629057 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 14629057 g14629057 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 23524) h  -- d = 23524: 31 | 2851+1, 61+1
    rw [show (2:ℕ) ^ 23524 = (2 ^ 200) ^ 117 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 117 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g4046129 : 4046129 ∈ P := S2 4046129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4046129 (by norm_num))
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 4046129 g4046129 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 61 g61 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 23812) h  -- d = 23812: 5 | 2000209+1, 139+1
    rw [show (2:ℕ) ^ 23812 = (2 ^ 200) ^ 119 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 119 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2000209 : 2000209 ∈ P := S2 2000209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2000209 (by norm_num))
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 2000209 g2000209 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2000209 g2000209 139 g139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24148) h  -- d = 24148: 11^2 | 29557153+1
    rw [show (2:ℕ) ^ 24148 = (2 ^ 200) ^ 120 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 120 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g29557153 : 29557153 ∈ P := S2 29557153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29557153 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 29557153 g29557153 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24268) h  -- d = 24268: 291217 | 2^24268+1, 582433+1
    rw [show (2:ℕ) ^ 24268 = (2 ^ 200) ^ 121 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 121 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g582433 : 582433 ∈ P := S2 582433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 582433 (by norm_num))
    exact S4 291217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 291217 (by norm_num)) 582433 g582433 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24404) h  -- d = 24404: 5^2 | 292849+1
    rw [show (2:ℕ) ^ 24404 = (2 ^ 200) ^ 122 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 122 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g292849 : 292849 ∈ P := S2 292849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 292849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 292849 g292849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24452) h  -- d = 24452: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 24452 = (2 ^ 200) ^ 122 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 122 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19561601 : 19561601 ∈ P := S2 19561601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19561601 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 19561601 g19561601 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 19561601 g19561601 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)

theorem z22_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({24524, 24532, 24788, 24844, 24868, 24988, 25076, 25244, 25292, 25372, 25492, 25556, 25796, 25804, 25892, 25964, 26084, 26212, 26308, 26396, 26764, 26804, 27052, 27172, 27452} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24524) h  -- d = 24524: 31 | 490481+1, 2851+1
    rw [show (2:ℕ) ^ 24524 = (2 ^ 200) ^ 122 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 122 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g490481 : 490481 ∈ P := S2 490481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 490481 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 490481 g490481 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24532) h  -- d = 24532: 5 | 98129+1, 389+1
    rw [show (2:ℕ) ^ 24532 = (2 ^ 200) ^ 122 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 122 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g98129 : 98129 ∈ P := S2 98129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 98129 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 98129 g98129 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24788) h  -- d = 24788: 13^2 | 6246577+1
    rw [show (2:ℕ) ^ 24788 = (2 ^ 200) ^ 123 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 123 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6246577 : 6246577 ∈ P := S2 6246577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6246577 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 6246577 g6246577 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24844) h  -- d = 24844: 31 | 2851+1, 4463+1
    rw [show (2:ℕ) ^ 24844 = (2 ^ 200) ^ 124 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 124 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1490641 : 1490641 ∈ P := S2 1490641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1490641 (by norm_num))
    have g4463 : 4463 ∈ P := S1 4463 (by norm_num) (by norm_num) (hnz (by norm_num)) 1490641 g1490641 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 4463 g4463 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24868) h  -- d = 24868: 11 | 571+1, 131+1
    rw [show (2:ℕ) ^ 24868 = (2 ^ 200) ^ 124 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 124 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g29841601 : 29841601 ∈ P := S2 29841601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29841601 (by norm_num))
    have g571 : 571 ∈ P := S1 571 (by norm_num) (by norm_num) (hnz (by norm_num)) 29841601 g29841601 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 571 g571 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24988) h  -- d = 24988: 5^2 | 2398849+1
    rw [show (2:ℕ) ^ 24988 = (2 ^ 200) ^ 124 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 124 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2398849 : 2398849 ∈ P := S2 2398849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2398849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2398849 g2398849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25076) h  -- d = 25076: 31 | 2851+1, 743+1
    rw [show (2:ℕ) ^ 25076 = (2 ^ 200) ^ 125 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 125 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g200609 : 200609 ∈ P := S2 200609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 200609 (by norm_num))
    have g743 : 743 ∈ P := S1 743 (by norm_num) (by norm_num) (hnz (by norm_num)) 200609 g200609 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 743 g743 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25244) h  -- d = 25244: 7 | 251+1, 13+1
    rw [show (2:ℕ) ^ 25244 = (2 ^ 200) ^ 126 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 126 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5654657 : 5654657 ∈ P := S2 5654657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5654657 (by norm_num))
    have g3011 : 3011 ∈ P := S1 3011 (by norm_num) (by norm_num) (hnz (by norm_num)) 5654657 g5654657 (by norm_num)
    have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 3011 g3011 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 251 g251 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25292) h  -- d = 25292: 13 | 103+1, 389+1
    rw [show (2:ℕ) ^ 25292 = (2 ^ 200) ^ 126 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 126 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23673313 : 23673313 ∈ P := S2 23673313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23673313 (by norm_num))
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 23673313 g23673313 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25372) h  -- d = 25372: 17 | 2^25372+1, 101489+1
    rw [show (2:ℕ) ^ 25372 = (2 ^ 200) ^ 126 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 126 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101489 : 101489 ∈ P := S2 101489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 101489 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 101489 g101489 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25492) h  -- d = 25492: 17 | 2^25492+1, 65551+1
    rw [show (2:ℕ) ^ 25492 = (2 ^ 200) ^ 127 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 127 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g917713 : 917713 ∈ P := S2 917713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 917713 (by norm_num))
    have g65551 : 65551 ∈ P := S1 65551 (by norm_num) (by norm_num) (hnz (by norm_num)) 917713 g917713 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 65551 g65551 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25556) h  -- d = 25556: 7^2 | 3986737+1
    rw [show (2:ℕ) ^ 25556 = (2 ^ 200) ^ 127 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 127 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3986737 : 3986737 ∈ P := S2 3986737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3986737 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3986737 g3986737 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25796) h  -- d = 25796: 31 | 2851+1, 2293+1
    rw [show (2:ℕ) ^ 25796 = (2 ^ 200) ^ 128 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 128 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g206369 : 206369 ∈ P := S2 206369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 206369 (by norm_num))
    have g2293 : 2293 ∈ P := S1 2293 (by norm_num) (by norm_num) (hnz (by norm_num)) 206369 g206369 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 2293 g2293 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25804) h  -- d = 25804: 17 | 2^25804+1, 17203+1
    rw [show (2:ℕ) ^ 25804 = (2 ^ 200) ^ 129 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 129 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g103217 : 103217 ∈ P := S2 103217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 103217 (by norm_num))
    have g17203 : 17203 ∈ P := S1 17203 (by norm_num) (by norm_num) (hnz (by norm_num)) 103217 g103217 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 17203 g17203 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25892) h  -- d = 25892: 11 | 1449953+1, 2441+1
    rw [show (2:ℕ) ^ 25892 = (2 ^ 200) ^ 129 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 129 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1449953 : 1449953 ∈ P := S2 1449953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1449953 (by norm_num))
    have g2441 : 2441 ∈ P := S1 2441 (by norm_num) (by norm_num) (hnz (by norm_num)) 1449953 g1449953 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1449953 g1449953 2441 g2441 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25964) h  -- d = 25964: 7 | 311569+1, 4451+1
    rw [show (2:ℕ) ^ 25964 = (2 ^ 200) ^ 129 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 129 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g311569 : 311569 ∈ P := S2 311569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 311569 (by norm_num))
    have g4451 : 4451 ∈ P := S1 4451 (by norm_num) (by norm_num) (hnz (by norm_num)) 311569 g311569 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 311569 g311569 4451 g4451 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 26084) h  -- d = 26084: 5 | 29+1, 389+1
    rw [show (2:ℕ) ^ 26084 = (2 ^ 200) ^ 130 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 130 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g40378033 : 40378033 ∈ P := S2 40378033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40378033 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 40378033 g40378033 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 26212) h  -- d = 26212: 5^2 | 104849+1
    rw [show (2:ℕ) ^ 26212 = (2 ^ 200) ^ 131 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 131 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g104849 : 104849 ∈ P := S2 104849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 104849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 104849 g104849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 26308) h  -- d = 26308: 5 | 420929+1, 1559+1
    rw [show (2:ℕ) ^ 26308 = (2 ^ 200) ^ 131 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 131 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g420929 : 420929 ∈ P := S2 420929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 420929 (by norm_num))
    have g1559 : 1559 ∈ P := S1 1559 (by norm_num) (by norm_num) (hnz (by norm_num)) 420929 g420929 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 420929 g420929 1559 g1559 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 26396) h  -- d = 26396: 11 | 109+1, 131+1
    rw [show (2:ℕ) ^ 26396 = (2 ^ 200) ^ 131 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 131 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g316753 : 316753 ∈ P := S2 316753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 316753 (by norm_num))
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 316753 g316753 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 109 g109 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 26764) h  -- d = 26764: 31 | 2851+1, 1487+1
    rw [show (2:ℕ) ^ 26764 = (2 ^ 200) ^ 133 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 133 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g39824833 : 39824833 ∈ P := S2 39824833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39824833 (by norm_num))
    have g1487 : 1487 ∈ P := S1 1487 (by norm_num) (by norm_num) (hnz (by norm_num)) 39824833 g39824833 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 1487 g1487 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 26804) h  -- d = 26804: 19^2 | 214433+1
    rw [show (2:ℕ) ^ 26804 = (2 ^ 200) ^ 134 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 134 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g214433 : 214433 ∈ P := S2 214433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 214433 (by norm_num))
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 214433 g214433 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27052) h  -- d = 27052: 5 | 72139+1, 389+1
    rw [show (2:ℕ) ^ 27052 = (2 ^ 200) ^ 135 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 135 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g432833 : 432833 ∈ P := S2 432833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 432833 (by norm_num))
    have g72139 : 72139 ∈ P := S1 72139 (by norm_num) (by norm_num) (hnz (by norm_num)) 432833 g432833 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 72139 g72139 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27172) h  -- d = 27172: 17^2 | 2608513+1
    rw [show (2:ℕ) ^ 27172 = (2 ^ 200) ^ 135 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 135 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2608513 : 2608513 ∈ P := S2 2608513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2608513 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2608513 g2608513 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27452) h  -- d = 27452: 5 | 389+1, 29+1
    rw [show (2:ℕ) ^ 27452 = (2 ^ 200) ^ 137 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 137 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g1317697 : 1317697 ∈ P := S2 1317697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1317697 (by norm_num))
    have g463 : 463 ∈ P := S1 463 (by norm_num) (by norm_num) (hnz (by norm_num)) 1317697 g1317697 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 463 g463 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 29 g29 (by norm_num) (by norm_num)) (by norm_num)

theorem z22_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({27476, 27484, 27532, 27596, 27844} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27476) h  -- d = 27476: 17 | 2^27476+1, 219809+1
    rw [show (2:ℕ) ^ 27476 = (2 ^ 200) ^ 137 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 137 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g219809 : 219809 ∈ P := S2 219809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 219809 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 219809 g219809 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27484) h  -- d = 27484: 5 | 389+1, 509+1
    rw [show (2:ℕ) ^ 27484 = (2 ^ 200) ^ 137 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 137 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g769553 : 769553 ∈ P := S2 769553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 769553 (by norm_num))
    have g14251 : 14251 ∈ P := S1 14251 (by norm_num) (by norm_num) (hnz (by norm_num)) 769553 g769553 (by norm_num)
    have g509 : 509 ∈ P := S1 509 (by norm_num) (by norm_num) (hnz (by norm_num)) 14251 g14251 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 509 g509 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27532) h  -- d = 27532: 5^2 | 599+1
    rw [show (2:ℕ) ^ 27532 = (2 ^ 200) ^ 137 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 137 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19492657 : 19492657 ∈ P := S2 19492657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19492657 (by norm_num))
    have g599 : 599 ∈ P := S1 599 (by norm_num) (by norm_num) (hnz (by norm_num)) 19492657 g19492657 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 599 g599 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27596) h  -- d = 27596: 11 | 2649217+1, 131+1
    rw [show (2:ℕ) ^ 27596 = (2 ^ 200) ^ 137 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 137 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2649217 : 2649217 ∈ P := S2 2649217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2649217 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2649217 g2649217 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27844) h  -- d = 27844: 5 | 11471729+1, 389+1
    rw [show (2:ℕ) ^ 27844 = (2 ^ 200) ^ 139 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 139 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11471729 : 11471729 ∈ P := S2 11471729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11471729 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11471729 g11471729 389 g389 (by norm_num) (by norm_num)) (by norm_num)

theorem z22_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ (({11428, 11516, 11548, 11612, 11636, 11668, 11708, 11812, 12004, 12044, 12076, 12148, 12356, 12484, 12668, 12724, 12748, 12868, 13004, 13028, 13204, 13228, 13252, 13292, 13316} : Finset ℕ) ∪
      ({13444, 13484, 13564, 13796, 13852, 13996, 14068, 14108, 14228, 14284, 14428, 14452, 14524, 14548, 14764, 14804, 14836, 14876, 14932, 15068, 15076, 15292, 15388, 15404, 15452} : Finset ℕ) ∪
      ({15628, 15692, 15724, 15772, 16004, 16012, 16028, 16052, 16108, 16196, 16292, 16372, 16444, 16532, 16612, 16628, 16804, 16844, 16916, 16972, 17084, 17428, 17452, 17492, 17564} : Finset ℕ) ∪
      ({17764, 17788, 17804, 17828, 18092, 18188, 18364, 18388, 18572, 18916, 19036, 19268, 19444, 19556, 19724, 19804, 19868, 19876, 20092, 20308, 20452, 20476, 20836, 20924, 21092} : Finset ℕ) ∪
      ({21292, 21332, 21628, 21748, 21932, 22004, 22324, 22588, 22612, 22628, 22732, 22756, 22772, 22804, 22844, 23132, 23396, 23428, 23444, 23524, 23812, 24148, 24268, 24404, 24452} : Finset ℕ) ∪
      ({24524, 24532, 24788, 24844, 24868, 24988, 25076, 25244, 25292, 25372, 25492, 25556, 25796, 25804, 25892, 25964, 26084, 26212, 26308, 26396, 26764, 26804, 27052, 27172, 27452} : Finset ℕ) ∪
      ({27476, 27484, 27532, 27596, 27844} : Finset ℕ)),
      m % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with (((((h | h) | h) | h) | h) | h) | h
  · exact z22_c0 hP h3P E d h
  · exact z22_c1 hP h3P E d h
  · exact z22_c2 hP h3P E d h
  · exact z22_c3 hP h3P E d h
  · exact z22_c4 hP h3P E d h
  · exact z22_c5 hP h3P E d h
  · exact z22_c6 hP h3P E d h

-- Section 2. The step.
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H4_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he b2 b3 hf b5 _ b7 b8 b9 b10 b11 b12 b13 b14 => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  rw [he] at E
  have t1 := z22_sieve hP h3P E
  rw [ha] at t1
  have hsub : ∀ k ∈ ({2857, 2879, 2887, 2903, 2909, 2917, 2927, 2953, 3001, 3011, 3019, 3037, 3089, 3121, 3167, 3181, 3187, 3217, 3251, 3257, 3301, 3307, 3313, 3323, 3329, 3361, 3371, 3391, 3449, 3463, 3499, 3517, 3527, 3557, 3571, 3607, 3613, 3631, 3637, 3691} ∪
      {3701, 3709, 3719, 3733, 3767, 3769, 3823, 3847, 3851, 3863, 3907, 3923, 3931, 3943, 4001, 4003, 4007, 4013, 4027, 4049, 4073, 4093, 4111, 4133, 4153, 4157, 4201, 4211, 4229, 4243, 4271, 4357, 4363, 4373, 4391, 4441, 4447, 4451, 4457, 4523} ∪
      {4547, 4591, 4597, 4643, 4729, 4759, 4817, 4861, 4889, 4931, 4951, 4967, 4969, 5023, 5077, 5113, 5119, 5209, 5231, 5273, 5323, 5333, 5407, 5437, 5483, 5501, 5581, 5647, 5653, 5657, 5683, 5689, 5693, 5701, 5711, 5783, 5849, 5857, 5861, 5881} ∪
      {5953, 6037, 6067, 6101, 6113, 6131, 6133, 6197, 6211, 6217, 6247, 6269, 6311, 6323, 6343, 6373, 6389, 6449, 6451, 6473, 6491, 6521, 6553, 6577, 6599, 6691, 6701, 6763, 6793, 6863, 6869, 6871, 6883, 6899, 6961} : Finset ℕ),
      4 * k ∈ (({11428, 11516, 11548, 11612, 11636, 11668, 11708, 11812, 12004, 12044, 12076, 12148, 12356, 12484, 12668, 12724, 12748, 12868, 13004, 13028, 13204, 13228, 13252, 13292, 13316} : Finset ℕ) ∪
      ({13444, 13484, 13564, 13796, 13852, 13996, 14068, 14108, 14228, 14284, 14428, 14452, 14524, 14548, 14764, 14804, 14836, 14876, 14932, 15068, 15076, 15292, 15388, 15404, 15452} : Finset ℕ) ∪
      ({15628, 15692, 15724, 15772, 16004, 16012, 16028, 16052, 16108, 16196, 16292, 16372, 16444, 16532, 16612, 16628, 16804, 16844, 16916, 16972, 17084, 17428, 17452, 17492, 17564} : Finset ℕ) ∪
      ({17764, 17788, 17804, 17828, 18092, 18188, 18364, 18388, 18572, 18916, 19036, 19268, 19444, 19556, 19724, 19804, 19868, 19876, 20092, 20308, 20452, 20476, 20836, 20924, 21092} : Finset ℕ) ∪
      ({21292, 21332, 21628, 21748, 21932, 22004, 22324, 22588, 22612, 22628, 22732, 22756, 22772, 22804, 22844, 23132, 23396, 23428, 23444, 23524, 23812, 24148, 24268, 24404, 24452} : Finset ℕ) ∪
      ({24524, 24532, 24788, 24844, 24868, 24988, 25076, 25244, 25292, 25372, 25492, 25556, 25796, 25804, 25892, 25964, 26084, 26212, 26308, 26396, 26764, 26804, 27052, 27172, 27452} : Finset ℕ) ∪
      ({27476, 27484, 27532, 27596, 27844} : Finset ℕ)) := by decide +kernel
  have hK : ∀ k ∈ ({2857, 2879, 2887, 2903, 2909, 2917, 2927, 2953, 3001, 3011, 3019, 3037, 3089, 3121, 3167, 3181, 3187, 3217, 3251, 3257, 3301, 3307, 3313, 3323, 3329, 3361, 3371, 3391, 3449, 3463, 3499, 3517, 3527, 3557, 3571, 3607, 3613, 3631, 3637, 3691} ∪
      {3701, 3709, 3719, 3733, 3767, 3769, 3823, 3847, 3851, 3863, 3907, 3923, 3931, 3943, 4001, 4003, 4007, 4013, 4027, 4049, 4073, 4093, 4111, 4133, 4153, 4157, 4201, 4211, 4229, 4243, 4271, 4357, 4363, 4373, 4391, 4441, 4447, 4451, 4457, 4523} ∪
      {4547, 4591, 4597, 4643, 4729, 4759, 4817, 4861, 4889, 4931, 4951, 4967, 4969, 5023, 5077, 5113, 5119, 5209, 5231, 5273, 5323, 5333, 5407, 5437, 5483, 5501, 5581, 5647, 5653, 5657, 5683, 5689, 5693, 5701, 5711, 5783, 5849, 5857, 5861, 5881} ∪
      {5953, 6037, 6067, 6101, 6113, 6131, 6133, 6197, 6211, 6217, 6247, 6269, 6311, 6323, 6343, 6373, 6389, 6449, 6451, 6473, 6491, 6521, 6553, 6577, 6599, 6691, 6701, 6763, 6793, 6863, 6869, 6871, 6883, 6899, 6961} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k := fun k hk => by
    have := t1 _ (hsub k hk)
    rwa [show 2 * (4 * k) = 8 * k by ring] at this
  by_cases hc : padicValNat 2 n % 1048 = 524
  · exact (h1 n h hiff he b2 b3 hf hc hK b5 b7 b8 b9 b10 b11 b12 b13 b14).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 hf hc hK b5 b7 b8 b9 b10 b11 b12 b13 b14).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H4_R1_H2_R1
