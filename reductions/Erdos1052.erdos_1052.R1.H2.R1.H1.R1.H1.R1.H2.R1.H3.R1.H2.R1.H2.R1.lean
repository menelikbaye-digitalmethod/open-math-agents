import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 19, a = padicValNat 2 n = 4 mod 8, a >= 262, a mod 584 <> 292, and a avoids the classes excluded there)
-- by whether a = padicValNat 2 n is an odd multiple of 404 (the smallest class d = 4 mod 8 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^19 + 1) prod (p + 1) = 2^(a+1) 3^19 prod p over the simple primes p.
-- Since a = 4 mod 8, only classes d = 4 mod 8 matter. Writing d = 4k, the parent's list of excluded d
-- becomes the list of k in the hypotheses below (a mod 8k <> 4k), which leaves room for the new classes.
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   x53_sieve: a is no odd multiple of any of 39 new values d = 4 mod 8, 21332 <= d <= 25892,
--   none of them an odd multiple of a class excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^19 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in a prime with two sources (23), a prime dividing both 2^d+1 and some p+1 (5), a square dividing some p+1 (11).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the parent's list and the new classes give every k listed (checked by decide +kernel), then the case split.
--
-- H1 (OPEN): a mod 808 = 404.   H2 (OPEN): a mod 808 <> 404.
-- Both keep all parent conditions (the parent's list in the shorter form) and add the new classes.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1 hiding H1 H2 main

-- H1: a is bounded when a mod 808 = 404.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 8 = 4 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 584 ≠ 292 →
    padicValNat 2 n % 808 = 404 →
    (∀ k ∈ ({103, 107, 109, 127, 137, 151, 157, 163, 223, 227, 233, 269, 271, 293, 331, 347, 349, 367, 373, 401, 409, 439, 449, 467, 547, 571, 587, 593, 607, 617, 631, 641, 643, 653, 659, 727, 743, 757, 769, 773} ∪
      {811, 821, 823, 853, 857, 907, 911, 937, 1021, 1033, 1087, 1091, 1103, 1109, 1123, 1129, 1171, 1217, 1231, 1249, 1259, 1277, 1297, 1303, 1319, 1327, 1373, 1381, 1429, 1433, 1451, 1459, 1483, 1487, 1499, 1531, 1567, 1597, 1601, 1607} ∪
      {1663, 1669, 1721, 1733, 1777, 1783, 1831, 1861, 1879, 1889, 1949, 1951, 1973, 1979, 1987, 1997, 1999, 2053, 2069, 2081, 2083, 2099, 2113, 2131, 2161, 2203, 2213, 2267, 2281, 2293, 2347, 2393, 2423, 2437, 2447, 2473, 2477, 2503, 2521, 2543} ∪
      {2551, 2557, 2633, 2647, 2699, 2719, 2729, 2731, 2789, 2797, 2819, 2879, 2887, 2903, 2909, 2917, 2953, 3001, 3011, 3019, 3037, 3089, 3121, 3167, 3181, 3187, 3217, 3251, 3301, 3307, 3329, 3361, 3371, 3391, 3449, 3463, 3499, 3517, 3527, 3557} ∪
      {3571, 3607, 3613, 3631, 3691, 3709, 3719, 3733, 3769, 3823, 3847, 3851, 3863, 3907, 3923, 3943, 4007, 4013, 4027, 4049, 4073, 4093, 4111, 4153, 4157, 4201, 4211, 4229, 4243, 4271, 4357, 4363, 4373, 4391, 4441, 4447, 4451, 4523, 4547, 4643} ∪
      {4729, 4759, 4817, 4861, 4889, 4931, 4951, 4967, 4969, 5023, 5113, 5119, 5209, 5273, 5323, 5333, 5407, 5437, 5483, 5501, 5581, 5647, 5653, 5657, 5683, 5689, 5693, 5701, 5711, 5783, 5849, 5857, 5861, 5881, 5953, 6037, 6067, 6101, 6113, 6131} ∪
      {6133, 6197, 6211, 6217, 6247, 6269, 6311, 6323, 6343, 6373, 6389, 6449, 6451, 6473} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k) →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 808 <> 404.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 8 = 4 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 584 ≠ 292 →
    padicValNat 2 n % 808 ≠ 404 →
    (∀ k ∈ ({103, 107, 109, 127, 137, 151, 157, 163, 223, 227, 233, 269, 271, 293, 331, 347, 349, 367, 373, 401, 409, 439, 449, 467, 547, 571, 587, 593, 607, 617, 631, 641, 643, 653, 659, 727, 743, 757, 769, 773} ∪
      {811, 821, 823, 853, 857, 907, 911, 937, 1021, 1033, 1087, 1091, 1103, 1109, 1123, 1129, 1171, 1217, 1231, 1249, 1259, 1277, 1297, 1303, 1319, 1327, 1373, 1381, 1429, 1433, 1451, 1459, 1483, 1487, 1499, 1531, 1567, 1597, 1601, 1607} ∪
      {1663, 1669, 1721, 1733, 1777, 1783, 1831, 1861, 1879, 1889, 1949, 1951, 1973, 1979, 1987, 1997, 1999, 2053, 2069, 2081, 2083, 2099, 2113, 2131, 2161, 2203, 2213, 2267, 2281, 2293, 2347, 2393, 2423, 2437, 2447, 2473, 2477, 2503, 2521, 2543} ∪
      {2551, 2557, 2633, 2647, 2699, 2719, 2729, 2731, 2789, 2797, 2819, 2879, 2887, 2903, 2909, 2917, 2953, 3001, 3011, 3019, 3037, 3089, 3121, 3167, 3181, 3187, 3217, 3251, 3301, 3307, 3329, 3361, 3371, 3391, 3449, 3463, 3499, 3517, 3527, 3557} ∪
      {3571, 3607, 3613, 3631, 3691, 3709, 3719, 3733, 3769, 3823, 3847, 3851, 3863, 3907, 3923, 3943, 4007, 4013, 4027, 4049, 4073, 4093, 4111, 4153, 4157, 4201, 4211, 4229, 4243, 4271, 4357, 4363, 4373, 4391, 4441, 4447, 4451, 4523, 4547, 4643} ∪
      {4729, 4759, 4817, 4861, 4889, 4931, 4951, 4967, 4969, 5023, 5113, 5119, 5209, 5273, 5323, 5333, 5407, 5437, 5483, 5501, 5581, 5647, 5653, 5657, 5683, 5689, 5693, 5701, 5711, 5783, 5849, 5857, 5861, 5881, 5953, 6037, 6067, 6101, 6113, 6131} ∪
      {6133, 6197, 6211, 6217, 6247, 6269, 6311, 6323, 6343, 6373, 6389, 6449, 6451, 6473} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k) →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem x53_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({21332, 21628, 21748, 21932, 22004, 22324, 22588, 22612, 22628, 22732, 22756, 22772, 22804, 22844, 23132, 23396, 23428, 23444, 23524, 23812, 24148, 24268, 24404, 24452, 24524} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24524) h  -- d = 24524: 31 | 490481+1, 2851+1
    rw [show (2:ℕ) ^ 24524 = (2 ^ 200) ^ 122 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 122 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g490481 : 490481 ∈ P := S2 490481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 490481 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 490481 g490481 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)

theorem x53_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({24532, 24788, 24844, 24868, 24988, 25076, 25244, 25292, 25372, 25492, 25556, 25796, 25804, 25892} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem x53_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ (({21332, 21628, 21748, 21932, 22004, 22324, 22588, 22612, 22628, 22732, 22756, 22772, 22804, 22844, 23132, 23396, 23428, 23444, 23524, 23812, 24148, 24268, 24404, 24452, 24524} : Finset ℕ) ∪
      ({24532, 24788, 24844, 24868, 24988, 25076, 25244, 25292, 25372, 25492, 25556, 25796, 25804, 25892} : Finset ℕ)),
      m % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with h | h
  · exact x53_c0 hP h3P E d h
  · exact x53_c1 hP h3P E d h

-- Section 2. The step.
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he b2 b3 b4 b5 hf => ?_⟩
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
  have t1 := x53_sieve hP h3P E
  rw [ha] at t1
  have hall : ∀ d ∈ (({412, 428, 436, 508, 548, 604, 628, 652, 892, 908, 932, 1076, 1084, 1172, 1324, 1388, 1396, 1468, 1492, 1604, 1636, 1756, 1796, 1868, 2188} : Finset ℕ) ∪
      ({2284, 2348, 2372, 2428, 2468, 2524, 2564, 2572, 2612, 2636, 2908, 2972, 3028, 3076, 3092, 3244, 3284, 3292, 3412, 3428, 3628, 3644, 3748, 4084, 4132} : Finset ℕ) ∪
      ({4348, 4364, 4412, 4436, 4492, 4516, 4684, 4868, 4924, 4996, 5036, 5108, 5188, 5212, 5276, 5308, 5492, 5524, 5716, 5732, 5804, 5836, 5932, 5948, 5996} : Finset ℕ) ∪
      ({6124, 6268, 6388, 6404, 6428, 6652, 6676, 6884, 6932, 7108, 7132, 7324, 7444, 7516, 7556, 7796, 7804, 7892, 7916, 7948, 7988, 7996, 8212, 8276, 8324} : Finset ℕ) ∪
      ({8332, 8396, 8452, 8524, 8644, 8812, 8852, 9068, 9124, 9172, 9388, 9572, 9692, 9748, 9788, 9892, 9908, 10012, 10084, 10172, 10204, 10228, 10532, 10588, 10796} : Finset ℕ) ∪
      ({10876, 10916, 10924, 11156, 11188, 11276, 11516, 11548, 11612, 11636, 11668, 11812, 12004, 12044, 12076, 12148, 12356, 12484, 12668, 12724, 12748, 12868, 13004, 13204, 13228} : Finset ℕ) ∪
      ({13316, 13444, 13484, 13564, 13796, 13852, 13996, 14068, 14108, 14228, 14284, 14428, 14452, 14524, 14764, 14836, 14876, 14932, 15076, 15292, 15388, 15404, 15452, 15628, 15692} : Finset ℕ) ∪
      ({15772, 16028, 16052, 16108, 16196, 16292, 16372, 16444, 16612, 16628, 16804, 16844, 16916, 16972, 17084, 17428, 17452, 17492, 17564, 17764, 17788, 17804, 18092, 18188, 18572} : Finset ℕ) ∪
      ({18916, 19036, 19268, 19444, 19556, 19724, 19804, 19868, 19876, 20092, 20452, 20476, 20836, 21092, 21292} : Finset ℕ)) ∪
      (({21332, 21628, 21748, 21932, 22004, 22324, 22588, 22612, 22628, 22732, 22756, 22772, 22804, 22844, 23132, 23396, 23428, 23444, 23524, 23812, 24148, 24268, 24404, 24452, 24524} : Finset ℕ) ∪
      ({24532, 24788, 24844, 24868, 24988, 25076, 25244, 25292, 25372, 25492, 25556, 25796, 25804, 25892} : Finset ℕ)), padicValNat 2 n % (2 * d) ≠ d :=
    fun d hd => (Finset.mem_union.mp hd).elim (hf d) (t1 d)
  have hsub : ∀ k ∈ ({103, 107, 109, 127, 137, 151, 157, 163, 223, 227, 233, 269, 271, 293, 331, 347, 349, 367, 373, 401, 409, 439, 449, 467, 547, 571, 587, 593, 607, 617, 631, 641, 643, 653, 659, 727, 743, 757, 769, 773} ∪
      {811, 821, 823, 853, 857, 907, 911, 937, 1021, 1033, 1087, 1091, 1103, 1109, 1123, 1129, 1171, 1217, 1231, 1249, 1259, 1277, 1297, 1303, 1319, 1327, 1373, 1381, 1429, 1433, 1451, 1459, 1483, 1487, 1499, 1531, 1567, 1597, 1601, 1607} ∪
      {1663, 1669, 1721, 1733, 1777, 1783, 1831, 1861, 1879, 1889, 1949, 1951, 1973, 1979, 1987, 1997, 1999, 2053, 2069, 2081, 2083, 2099, 2113, 2131, 2161, 2203, 2213, 2267, 2281, 2293, 2347, 2393, 2423, 2437, 2447, 2473, 2477, 2503, 2521, 2543} ∪
      {2551, 2557, 2633, 2647, 2699, 2719, 2729, 2731, 2789, 2797, 2819, 2879, 2887, 2903, 2909, 2917, 2953, 3001, 3011, 3019, 3037, 3089, 3121, 3167, 3181, 3187, 3217, 3251, 3301, 3307, 3329, 3361, 3371, 3391, 3449, 3463, 3499, 3517, 3527, 3557} ∪
      {3571, 3607, 3613, 3631, 3691, 3709, 3719, 3733, 3769, 3823, 3847, 3851, 3863, 3907, 3923, 3943, 4007, 4013, 4027, 4049, 4073, 4093, 4111, 4153, 4157, 4201, 4211, 4229, 4243, 4271, 4357, 4363, 4373, 4391, 4441, 4447, 4451, 4523, 4547, 4643} ∪
      {4729, 4759, 4817, 4861, 4889, 4931, 4951, 4967, 4969, 5023, 5113, 5119, 5209, 5273, 5323, 5333, 5407, 5437, 5483, 5501, 5581, 5647, 5653, 5657, 5683, 5689, 5693, 5701, 5711, 5783, 5849, 5857, 5861, 5881, 5953, 6037, 6067, 6101, 6113, 6131} ∪
      {6133, 6197, 6211, 6217, 6247, 6269, 6311, 6323, 6343, 6373, 6389, 6449, 6451, 6473} : Finset ℕ),
      4 * k ∈ (({412, 428, 436, 508, 548, 604, 628, 652, 892, 908, 932, 1076, 1084, 1172, 1324, 1388, 1396, 1468, 1492, 1604, 1636, 1756, 1796, 1868, 2188} : Finset ℕ) ∪
      ({2284, 2348, 2372, 2428, 2468, 2524, 2564, 2572, 2612, 2636, 2908, 2972, 3028, 3076, 3092, 3244, 3284, 3292, 3412, 3428, 3628, 3644, 3748, 4084, 4132} : Finset ℕ) ∪
      ({4348, 4364, 4412, 4436, 4492, 4516, 4684, 4868, 4924, 4996, 5036, 5108, 5188, 5212, 5276, 5308, 5492, 5524, 5716, 5732, 5804, 5836, 5932, 5948, 5996} : Finset ℕ) ∪
      ({6124, 6268, 6388, 6404, 6428, 6652, 6676, 6884, 6932, 7108, 7132, 7324, 7444, 7516, 7556, 7796, 7804, 7892, 7916, 7948, 7988, 7996, 8212, 8276, 8324} : Finset ℕ) ∪
      ({8332, 8396, 8452, 8524, 8644, 8812, 8852, 9068, 9124, 9172, 9388, 9572, 9692, 9748, 9788, 9892, 9908, 10012, 10084, 10172, 10204, 10228, 10532, 10588, 10796} : Finset ℕ) ∪
      ({10876, 10916, 10924, 11156, 11188, 11276, 11516, 11548, 11612, 11636, 11668, 11812, 12004, 12044, 12076, 12148, 12356, 12484, 12668, 12724, 12748, 12868, 13004, 13204, 13228} : Finset ℕ) ∪
      ({13316, 13444, 13484, 13564, 13796, 13852, 13996, 14068, 14108, 14228, 14284, 14428, 14452, 14524, 14764, 14836, 14876, 14932, 15076, 15292, 15388, 15404, 15452, 15628, 15692} : Finset ℕ) ∪
      ({15772, 16028, 16052, 16108, 16196, 16292, 16372, 16444, 16612, 16628, 16804, 16844, 16916, 16972, 17084, 17428, 17452, 17492, 17564, 17764, 17788, 17804, 18092, 18188, 18572} : Finset ℕ) ∪
      ({18916, 19036, 19268, 19444, 19556, 19724, 19804, 19868, 19876, 20092, 20452, 20476, 20836, 21092, 21292} : Finset ℕ)) ∪
      (({21332, 21628, 21748, 21932, 22004, 22324, 22588, 22612, 22628, 22732, 22756, 22772, 22804, 22844, 23132, 23396, 23428, 23444, 23524, 23812, 24148, 24268, 24404, 24452, 24524} : Finset ℕ) ∪
      ({24532, 24788, 24844, 24868, 24988, 25076, 25244, 25292, 25372, 25492, 25556, 25796, 25804, 25892} : Finset ℕ)) := by decide +kernel
  have hK : ∀ k ∈ ({103, 107, 109, 127, 137, 151, 157, 163, 223, 227, 233, 269, 271, 293, 331, 347, 349, 367, 373, 401, 409, 439, 449, 467, 547, 571, 587, 593, 607, 617, 631, 641, 643, 653, 659, 727, 743, 757, 769, 773} ∪
      {811, 821, 823, 853, 857, 907, 911, 937, 1021, 1033, 1087, 1091, 1103, 1109, 1123, 1129, 1171, 1217, 1231, 1249, 1259, 1277, 1297, 1303, 1319, 1327, 1373, 1381, 1429, 1433, 1451, 1459, 1483, 1487, 1499, 1531, 1567, 1597, 1601, 1607} ∪
      {1663, 1669, 1721, 1733, 1777, 1783, 1831, 1861, 1879, 1889, 1949, 1951, 1973, 1979, 1987, 1997, 1999, 2053, 2069, 2081, 2083, 2099, 2113, 2131, 2161, 2203, 2213, 2267, 2281, 2293, 2347, 2393, 2423, 2437, 2447, 2473, 2477, 2503, 2521, 2543} ∪
      {2551, 2557, 2633, 2647, 2699, 2719, 2729, 2731, 2789, 2797, 2819, 2879, 2887, 2903, 2909, 2917, 2953, 3001, 3011, 3019, 3037, 3089, 3121, 3167, 3181, 3187, 3217, 3251, 3301, 3307, 3329, 3361, 3371, 3391, 3449, 3463, 3499, 3517, 3527, 3557} ∪
      {3571, 3607, 3613, 3631, 3691, 3709, 3719, 3733, 3769, 3823, 3847, 3851, 3863, 3907, 3923, 3943, 4007, 4013, 4027, 4049, 4073, 4093, 4111, 4153, 4157, 4201, 4211, 4229, 4243, 4271, 4357, 4363, 4373, 4391, 4441, 4447, 4451, 4523, 4547, 4643} ∪
      {4729, 4759, 4817, 4861, 4889, 4931, 4951, 4967, 4969, 5023, 5113, 5119, 5209, 5273, 5323, 5333, 5407, 5437, 5483, 5501, 5581, 5647, 5653, 5657, 5683, 5689, 5693, 5701, 5711, 5783, 5849, 5857, 5861, 5881, 5953, 6037, 6067, 6101, 6113, 6131} ∪
      {6133, 6197, 6211, 6217, 6247, 6269, 6311, 6323, 6343, 6373, 6389, 6449, 6451, 6473} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k := fun k hk => by
    have := hall _ (hsub k hk)
    rwa [show 2 * (4 * k) = 8 * k by ring] at this
  by_cases hc : padicValNat 2 n % 808 = 404
  · exact (h1 n h hiff he b2 b3 b4 b5 hc hK).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 b4 b5 hc hK).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
