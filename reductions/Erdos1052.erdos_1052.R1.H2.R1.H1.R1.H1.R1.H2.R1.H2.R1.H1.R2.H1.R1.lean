import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R2.H1.R1
-- Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R2
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 13, a = padicValNat 2 n is odd, a >= 262, and a avoids the classes excluded there)
-- by whether a = padicValNat 2 n is an odd multiple of 401 (the smallest class d = 1 mod 2 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^13 + 1) prod (p + 1) = 2^(a+1) 3^13 prod p over the simple primes p.
-- Since a = 1 mod 2, only classes d = 1 mod 2 matter. The new classes d = 1k beyond the parent's range
-- 400 are listed as k in the hypotheses below (a mod 2k <> 1k).
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   mo1_sieve: a is no odd multiple of any of 245 new values d = 1 mod 2, 419 <= d <= 3389,
--   none of them an odd multiple of a class d <= 400 excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^13 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in a prime with two sources (185), a prime dividing both 2^d+1 and some p+1 (7), a square dividing some p+1 (53).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the new classes give every k listed (checked by decide +kernel), then the case split.
--
-- H1 (OPEN): a mod 802 = 401.   H2 (OPEN): a mod 802 <> 401.
-- Both keep all parent conditions and add the new classes.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2 hiding H1 H2 main

-- H1: a is bounded when a mod 802 = 401.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 802 = 401 →
    (∀ k ∈ ({419, 421, 433, 439, 449, 461, 467, 479, 499, 509, 523, 541, 557, 569, 577, 587, 607, 617, 631, 641, 647, 653, 659, 661, 677, 683, 719, 727, 743, 751, 769, 773, 787, 797, 807, 809, 821, 823, 853, 859} ∪
      {877, 881, 883, 887, 911, 919, 929, 937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181, 1193, 1201, 1223, 1227, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1293, 1307} ∪
      {1319, 1327, 1329, 1345, 1361, 1367, 1399, 1409, 1427, 1439, 1451, 1461, 1481, 1483, 1487, 1493, 1499, 1509, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1713, 1721, 1733, 1759, 1765, 1779, 1789} ∪
      {1797, 1803, 1823, 1839, 1857, 1871, 1889, 1915, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2045, 2069, 2081, 2099, 2103, 2129, 2141, 2153, 2155, 2199, 2203, 2215, 2217, 2221, 2237, 2239, 2243, 2251, 2269, 2271, 2273, 2285, 2293, 2333} ∪
      {2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399, 2435, 2441, 2447, 2455, 2471, 2477, 2503, 2517, 2543, 2549, 2551, 2571, 2579, 2589, 2593, 2605, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2721, 2735, 2741, 2753, 2767, 2819, 2837} ∪
      {2851, 2855, 2863, 2903, 2927, 2939, 2949, 2953, 2957, 2965, 2969, 2995, 3005, 3037, 3061, 3065, 3067, 3089, 3093, 3101, 3121, 3137, 3167, 3169, 3189, 3191, 3203, 3209, 3215, 3217, 3221, 3241, 3253, 3273, 3307, 3323, 3329, 3331, 3347, 3361} ∪
      {3365, 3369, 3371, 3373, 3389} : Finset ℕ),
      padicValNat 2 n % (2 * k) ≠ 1 * k) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 8) →
    (23∣n ∨ 31∣n) →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 802 <> 401.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 802 ≠ 401 →
    (∀ k ∈ ({419, 421, 433, 439, 449, 461, 467, 479, 499, 509, 523, 541, 557, 569, 577, 587, 607, 617, 631, 641, 647, 653, 659, 661, 677, 683, 719, 727, 743, 751, 769, 773, 787, 797, 807, 809, 821, 823, 853, 859} ∪
      {877, 881, 883, 887, 911, 919, 929, 937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181, 1193, 1201, 1223, 1227, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1293, 1307} ∪
      {1319, 1327, 1329, 1345, 1361, 1367, 1399, 1409, 1427, 1439, 1451, 1461, 1481, 1483, 1487, 1493, 1499, 1509, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1713, 1721, 1733, 1759, 1765, 1779, 1789} ∪
      {1797, 1803, 1823, 1839, 1857, 1871, 1889, 1915, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2045, 2069, 2081, 2099, 2103, 2129, 2141, 2153, 2155, 2199, 2203, 2215, 2217, 2221, 2237, 2239, 2243, 2251, 2269, 2271, 2273, 2285, 2293, 2333} ∪
      {2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399, 2435, 2441, 2447, 2455, 2471, 2477, 2503, 2517, 2543, 2549, 2551, 2571, 2579, 2589, 2593, 2605, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2721, 2735, 2741, 2753, 2767, 2819, 2837} ∪
      {2851, 2855, 2863, 2903, 2927, 2939, 2949, 2953, 2957, 2965, 2969, 2995, 3005, 3037, 3061, 3065, 3067, 3089, 3093, 3101, 3121, 3137, 3167, 3169, 3189, 3191, 3203, 3209, 3215, 3217, 3221, 3241, 3253, 3273, 3307, 3323, 3329, 3331, 3347, 3361} ∪
      {3365, 3369, 3371, 3373, 3389} : Finset ℕ),
      padicValNat 2 n % (2 * k) ≠ 1 * k) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 8) →
    (23∣n ∨ 31∣n) →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem mo1_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({419, 421, 433, 439, 449, 461, 467, 479, 499, 509, 523, 541, 557, 569, 577, 587, 607, 617, 631, 641, 647, 653, 659, 661, 677} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 419) h  -- d = 419: 7 | 41+1, 13+1
    rw [show (2:ℕ) ^ 419 = (2 ^ 200) ^ 2 * 2 ^ 19 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 19 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5867 : 5867 ∈ P := S2 5867 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5867 (by norm_num))
    have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 5867 g5867 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 421) h  -- d = 421: 13 | 4211+1, 103+1
    rw [show (2:ℕ) ^ 421 = (2 ^ 200) ^ 2 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4211 : 4211 ∈ P := S2 4211 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4211 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 4211 g4211 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 433) h  -- d = 433: 5 | 19979+1, 19+1
    rw [show (2:ℕ) ^ 433 = (2 ^ 200) ^ 2 * 2 ^ 33 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 33 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2837017 : 2837017 ∈ P := S2 2837017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2837017 (by norm_num))
    have g19979 : 19979 ∈ P := S1 19979 (by norm_num) (by norm_num) (hnz (by norm_num)) 2837017 g2837017 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19979 g19979 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 439) h  -- d = 439: 7 | 3740281+1, 13+1
    rw [show (2:ℕ) ^ 439 = (2 ^ 200) ^ 2 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3740281 : 3740281 ∈ P := S2 3740281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3740281 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3740281 g3740281 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3740281 g3740281 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 449) h  -- d = 449: 13 | 311+1, 103+1
    rw [show (2:ℕ) ^ 449 = (2 ^ 200) ^ 2 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 49 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4332851 : 4332851 ∈ P := S2 4332851 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4332851 (by norm_num))
    have g311 : 311 ∈ P := S1 311 (by norm_num) (by norm_num) (hnz (by norm_num)) 4332851 g4332851 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 311 g311 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 461) h  -- d = 461: 7^2 | 110641+1
    rw [show (2:ℕ) ^ 461 = (2 ^ 200) ^ 2 * 2 ^ 61 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 61 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g110641 : 110641 ∈ P := S2 110641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 110641 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 110641 g110641 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 467) h  -- d = 467: 5 | 16851229+1, 19+1
    rw [show (2:ℕ) ^ 467 = (2 ^ 200) ^ 2 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 67 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33702457 : 33702457 ∈ P := S2 33702457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33702457 (by norm_num))
    have g16851229 : 16851229 ∈ P := S1 16851229 (by norm_num) (by norm_num) (hnz (by norm_num)) 33702457 g33702457 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 16851229 g16851229 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 479) h  -- d = 479: 71 | 3833+1, 2129+1
    rw [show (2:ℕ) ^ 479 = (2 ^ 200) ^ 2 * 2 ^ 79 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 79 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3833 : 3833 ∈ P := S2 3833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3833 (by norm_num))
    have g38321 : 38321 ∈ P := S2 38321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38321 (by norm_num))
    have g2129 : 2129 ∈ P := S1 2129 (by norm_num) (by norm_num) (hnz (by norm_num)) 38321 g38321 (by norm_num)
    exact absurd (S3 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 3833 g3833 2129 g2129 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 499) h  -- d = 499: 7 | 163673+1, 433+1
    rw [show (2:ℕ) ^ 499 = (2 ^ 200) ^ 2 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g163673 : 163673 ∈ P := S2 163673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 163673 (by norm_num))
    have g433 : 433 ∈ P := S1 433 (by norm_num) (by norm_num) (hnz (by norm_num)) 163673 g163673 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 163673 g163673 433 g433 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 509) h  -- d = 509: 17 | 1019+1, 398581+1
    rw [show (2:ℕ) ^ 509 = (2 ^ 200) ^ 2 * 2 ^ 109 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 109 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1019 : 1019 ∈ P := S2 1019 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1019 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1019 g1019 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 523) h  -- d = 523: 5 | 19+1, 79+1
    rw [show (2:ℕ) ^ 523 = (2 ^ 200) ^ 2 * 2 ^ 123 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 123 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g36667531 : 36667531 ∈ P := S2 36667531 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36667531 (by norm_num))
    have g833353 : 833353 ∈ P := S1 833353 (by norm_num) (by norm_num) (hnz (by norm_num)) 36667531 g36667531 (by norm_num)
    have g416677 : 416677 ∈ P := S1 416677 (by norm_num) (by norm_num) (hnz (by norm_num)) 833353 g833353 (by norm_num)
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 416677 g416677 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 541) h  -- d = 541: 5 | 229+1, 19+1
    rw [show (2:ℕ) ^ 541 = (2 ^ 200) ^ 2 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g86561 : 86561 ∈ P := S2 86561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 86561 (by norm_num))
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 86561 g86561 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 229 g229 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 557) h  -- d = 557: 5 | 124769+1, 4159+1
    rw [show (2:ℕ) ^ 557 = (2 ^ 200) ^ 2 * 2 ^ 157 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 157 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g124769 : 124769 ∈ P := S2 124769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 124769 (by norm_num))
    have g4159 : 4159 ∈ P := S1 4159 (by norm_num) (by norm_num) (hnz (by norm_num)) 124769 g124769 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 124769 g124769 4159 g4159 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 569) h  -- d = 569: 13 | 10243+1, 103+1
    rw [show (2:ℕ) ^ 569 = (2 ^ 200) ^ 2 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10243 : 10243 ∈ P := S2 10243 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10243 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 10243 g10243 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 577) h  -- d = 577: 19 | 75011+1, 398581+1
    rw [show (2:ℕ) ^ 577 = (2 ^ 200) ^ 2 * 2 ^ 177 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 177 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g75011 : 75011 ∈ P := S2 75011 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 75011 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 75011 g75011 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 587) h  -- d = 587: 7 | 13+1, 41+1
    rw [show (2:ℕ) ^ 587 = (2 ^ 200) ^ 2 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 187 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2769467 : 2769467 ∈ P := S2 2769467 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2769467 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2769467 g2769467 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 2769467 g2769467 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 607) h  -- d = 607: 5 | 19+1, 229+1
    rw [show (2:ℕ) ^ 607 = (2 ^ 200) ^ 3 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 7 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g115331 : 115331 ∈ P := S2 115331 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 115331 (by norm_num))
    have g1373 : 1373 ∈ P := S1 1373 (by norm_num) (by norm_num) (hnz (by norm_num)) 115331 g115331 (by norm_num)
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 1373 g1373 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 617) h  -- d = 617: 103 | 823+1, 617+1
    rw [show (2:ℕ) ^ 617 = (2 ^ 200) ^ 3 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 17 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4937 : 4937 ∈ P := S2 4937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4937 (by norm_num))
    have g823 : 823 ∈ P := S1 823 (by norm_num) (by norm_num) (hnz (by norm_num)) 4937 g4937 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 823 g823 617 g617 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 631) h  -- d = 631: 5 | 8309009+1, 2689+1
    rw [show (2:ℕ) ^ 631 = (2 ^ 200) ^ 3 * 2 ^ 31 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 31 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8309009 : 8309009 ∈ P := S2 8309009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8309009 (by norm_num))
    have g2689 : 2689 ∈ P := S1 2689 (by norm_num) (by norm_num) (hnz (by norm_num)) 8309009 g8309009 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8309009 g8309009 2689 g2689 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 641) h  -- d = 641: 17 | 139739+1, 398581+1
    rw [show (2:ℕ) ^ 641 = (2 ^ 200) ^ 3 * 2 ^ 41 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 41 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g139739 : 139739 ∈ P := S2 139739 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 139739 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 139739 g139739 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 647) h  -- d = 647: 5 | 4570409+1, 9021769+1
    rw [show (2:ℕ) ^ 647 = (2 ^ 200) ^ 3 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 47 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4570409 : 4570409 ∈ P := S2 4570409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4570409 (by norm_num))
    have g9021769 : 9021769 ∈ P := S2 9021769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9021769 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4570409 g4570409 9021769 g9021769 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 653) h  -- d = 653: 5 | 109+1, 19+1
    rw [show (2:ℕ) ^ 653 = (2 ^ 200) ^ 3 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 53 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1307 : 1307 ∈ P := S2 1307 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1307 (by norm_num))
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 1307 g1307 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 109 g109 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 659) h  -- d = 659: 5 | 67219+1, 284689+1
    rw [show (2:ℕ) ^ 659 = (2 ^ 200) ^ 3 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 59 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67219 : 67219 ∈ P := S2 67219 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 67219 (by norm_num))
    have g284689 : 284689 ∈ P := S2 284689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 284689 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 67219 g67219 284689 g284689 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 661) h  -- d = 661: 7 | 206233+1, 4611137+1
    rw [show (2:ℕ) ^ 661 = (2 ^ 200) ^ 3 * 2 ^ 61 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 61 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g206233 : 206233 ∈ P := S2 206233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 206233 (by norm_num))
    have g4611137 : 4611137 ∈ P := S2 4611137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4611137 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 206233 g206233 4611137 g4611137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 677) h  -- d = 677: 5 | 2920579+1, 6190489+1
    rw [show (2:ℕ) ^ 677 = (2 ^ 200) ^ 3 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2920579 : 2920579 ∈ P := S2 2920579 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2920579 (by norm_num))
    have g6190489 : 6190489 ∈ P := S2 6190489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6190489 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2920579 g2920579 6190489 g6190489 (by norm_num) (by norm_num)) (by norm_num)

theorem mo1_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({683, 719, 727, 743, 751, 769, 773, 787, 797, 807, 809, 821, 823, 853, 859, 877, 881, 883, 887, 911, 919, 929, 937, 941, 947} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 683) h  -- d = 683: 5^2 | 14449+1
    rw [show (2:ℕ) ^ 683 = (2 ^ 200) ^ 3 * 2 ^ 83 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 83 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1676083 : 1676083 ∈ P := S2 1676083 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1676083 (by norm_num))
    have g14449 : 14449 ∈ P := S1 14449 (by norm_num) (by norm_num) (hnz (by norm_num)) 1676083 g1676083 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 14449 g14449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 719) h  -- d = 719: 5 | 19+1, 8629+1
    rw [show (2:ℕ) ^ 719 = (2 ^ 200) ^ 3 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 119 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g34513 : 34513 ∈ P := S2 34513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34513 (by norm_num))
    have g17257 : 17257 ∈ P := S1 17257 (by norm_num) (by norm_num) (hnz (by norm_num)) 34513 g34513 (by norm_num)
    have g8629 : 8629 ∈ P := S1 8629 (by norm_num) (by norm_num) (hnz (by norm_num)) 17257 g17257 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 8629 g8629 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 727) h  -- d = 727: 5 | 19+1, 139+1
    rw [show (2:ℕ) ^ 727 = (2 ^ 200) ^ 3 * 2 ^ 127 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 127 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g11633 : 11633 ∈ P := S2 11633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11633 (by norm_num))
    have g277 : 277 ∈ P := S1 277 (by norm_num) (by norm_num) (hnz (by norm_num)) 11633 g11633 (by norm_num)
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 277 g277 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 139 g139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 743) h  -- d = 743: 5 | 4343579+1, 59+1
    rw [show (2:ℕ) ^ 743 = (2 ^ 200) ^ 3 * 2 ^ 143 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 143 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4343579 : 4343579 ∈ P := S2 4343579 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4343579 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 4343579 g4343579 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4343579 g4343579 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 751) h  -- d = 751: 11 | 274867+1, 6247+1
    rw [show (2:ℕ) ^ 751 = (2 ^ 200) ^ 3 * 2 ^ 151 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 151 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g274867 : 274867 ∈ P := S2 274867 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 274867 (by norm_num))
    have g6247 : 6247 ∈ P := S1 6247 (by norm_num) (by norm_num) (hnz (by norm_num)) 274867 g274867 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 274867 g274867 6247 g6247 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 769) h  -- d = 769: 5 | 19+1, 839+1
    rw [show (2:ℕ) ^ 769 = (2 ^ 200) ^ 3 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g36913 : 36913 ∈ P := S2 36913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36913 (by norm_num))
    have g18457 : 18457 ∈ P := S1 18457 (by norm_num) (by norm_num) (hnz (by norm_num)) 36913 g36913 (by norm_num)
    have g839 : 839 ∈ P := S1 839 (by norm_num) (by norm_num) (hnz (by norm_num)) 18457 g18457 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 839 g839 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 773) h  -- d = 773: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 773 = (2 ^ 200) ^ 3 * 2 ^ 173 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 173 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g533371 : 533371 ∈ P := S2 533371 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 533371 (by norm_num))
    have g443 : 443 ∈ P := S1 443 (by norm_num) (by norm_num) (hnz (by norm_num)) 533371 g533371 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 443 g443 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 787) h  -- d = 787: 5 | 78569+1, 19+1
    rw [show (2:ℕ) ^ 787 = (2 ^ 200) ^ 3 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 187 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g942827 : 942827 ∈ P := S2 942827 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 942827 (by norm_num))
    have g78569 : 78569 ∈ P := S1 78569 (by norm_num) (by norm_num) (hnz (by norm_num)) 942827 g942827 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 78569 g78569 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 797) h  -- d = 797: 17 | 398581+1, 16829+1
    rw [show (2:ℕ) ^ 797 = (2 ^ 200) ^ 3 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 197 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g875107 : 875107 ∈ P := S2 875107 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 875107 (by norm_num))
    have g16829 : 16829 ∈ P := S1 16829 (by norm_num) (by norm_num) (hnz (by norm_num)) 875107 g875107 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 16829 g16829 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 807) h  -- d = 807: 5^2 | 11299+1
    rw [show (2:ℕ) ^ 807 = (2 ^ 200) ^ 4 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 7 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11299 : 11299 ∈ P := S2 11299 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11299 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11299 g11299 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 809) h  -- d = 809: 11 | 14563+1, 601897+1
    rw [show (2:ℕ) ^ 809 = (2 ^ 200) ^ 4 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14563 : 14563 ∈ P := S2 14563 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14563 (by norm_num))
    have g601897 : 601897 ∈ P := S2 601897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 601897 (by norm_num))
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 14563 g14563 601897 g601897 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 821) h  -- d = 821: 5 | 6569+1, 19+1
    rw [show (2:ℕ) ^ 821 = (2 ^ 200) ^ 4 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6569 : 6569 ∈ P := S2 6569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6569 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6569 g6569 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 823) h  -- d = 823: 17 | 398581+1, 11287+1
    rw [show (2:ℕ) ^ 823 = (2 ^ 200) ^ 4 * 2 ^ 23 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 23 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g316033 : 316033 ∈ P := S2 316033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 316033 (by norm_num))
    have g158017 : 158017 ∈ P := S1 158017 (by norm_num) (by norm_num) (hnz (by norm_num)) 316033 g316033 (by norm_num)
    have g11287 : 11287 ∈ P := S1 11287 (by norm_num) (by norm_num) (hnz (by norm_num)) 158017 g158017 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 11287 g11287 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 853) h  -- d = 853: 17 | 398581+1, 101+1
    rw [show (2:ℕ) ^ 853 = (2 ^ 200) ^ 4 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 53 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g2465171 : 2465171 ∈ P := S2 2465171 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2465171 (by norm_num))
    have g68477 : 68477 ∈ P := S1 68477 (by norm_num) (by norm_num) (hnz (by norm_num)) 2465171 g2465171 (by norm_num)
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 68477 g68477 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 859) h  -- d = 859: 5^2 | 499+1
    rw [show (2:ℕ) ^ 859 = (2 ^ 200) ^ 4 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 59 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4045891 : 4045891 ∈ P := S2 4045891 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4045891 (by norm_num))
    have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 4045891 g4045891 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 877) h  -- d = 877: 5 | 29819+1, 19+1
    rw [show (2:ℕ) ^ 877 = (2 ^ 200) ^ 4 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g29819 : 29819 ∈ P := S2 29819 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29819 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29819 g29819 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 881) h  -- d = 881: 5^2 | 42295049+1
    rw [show (2:ℕ) ^ 881 = (2 ^ 200) ^ 4 * 2 ^ 81 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 81 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g42295049 : 42295049 ∈ P := S2 42295049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42295049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 42295049 g42295049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 883) h  -- d = 883: 7 | 294923+1, 10597+1
    rw [show (2:ℕ) ^ 883 = (2 ^ 200) ^ 4 * 2 ^ 83 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 83 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g294923 : 294923 ∈ P := S2 294923 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 294923 (by norm_num))
    have g21193 : 21193 ∈ P := S2 21193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21193 (by norm_num))
    have g10597 : 10597 ∈ P := S1 10597 (by norm_num) (by norm_num) (hnz (by norm_num)) 21193 g21193 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 294923 g294923 10597 g10597 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 887) h  -- d = 887: 11^2 | 5323+1
    rw [show (2:ℕ) ^ 887 = (2 ^ 200) ^ 4 * 2 ^ 87 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 87 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5323 : 5323 ∈ P := S2 5323 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5323 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 5323 g5323 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 911) h  -- d = 911: 5 | 19+1, 409+1
    rw [show (2:ℕ) ^ 911 = (2 ^ 200) ^ 4 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 111 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g830833 : 830833 ∈ P := S2 830833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 830833 (by norm_num))
    have g3271 : 3271 ∈ P := S1 3271 (by norm_num) (by norm_num) (hnz (by norm_num)) 830833 g830833 (by norm_num)
    have g409 : 409 ∈ P := S1 409 (by norm_num) (by norm_num) (hnz (by norm_num)) 3271 g3271 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 409 g409 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 919) h  -- d = 919: 5^2 | 118799+1
    rw [show (2:ℕ) ^ 919 = (2 ^ 200) ^ 4 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 119 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14968673 : 14968673 ∈ P := S2 14968673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14968673 (by norm_num))
    have g118799 : 118799 ∈ P := S1 118799 (by norm_num) (by norm_num) (hnz (by norm_num)) 14968673 g14968673 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 118799 g118799 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 929) h  -- d = 929: 19 | 8243947+1, 398581+1
    rw [show (2:ℕ) ^ 929 = (2 ^ 200) ^ 4 * 2 ^ 129 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 129 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8243947 : 8243947 ∈ P := S2 8243947 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8243947 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 8243947 g8243947 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 937) h  -- d = 937: 5 | 20795779+1, 40172939+1
    rw [show (2:ℕ) ^ 937 = (2 ^ 200) ^ 4 * 2 ^ 137 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 137 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20795779 : 20795779 ∈ P := S2 20795779 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20795779 (by norm_num))
    have g40172939 : 40172939 ∈ P := S2 40172939 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40172939 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 20795779 g20795779 40172939 g40172939 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 941) h  -- d = 941: 5 | 1738969+1, 19+1
    rw [show (2:ℕ) ^ 941 = (2 ^ 200) ^ 4 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1738969 : 1738969 ∈ P := S2 1738969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1738969 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1738969 g1738969 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 947) h  -- d = 947: 17 | 13259+1, 398581+1
    rw [show (2:ℕ) ^ 947 = (2 ^ 200) ^ 4 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13259 : 13259 ∈ P := S2 13259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13259 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 13259 g13259 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)

theorem mo1_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181, 1193, 1201, 1223, 1227, 1229, 1237, 1249, 1277} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 967) h  -- d = 967: 17 | 398581+1, 4691+1
    rw [show (2:ℕ) ^ 967 = (2 ^ 200) ^ 4 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g440953 : 440953 ∈ P := S2 440953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 440953 (by norm_num))
    have g4691 : 4691 ∈ P := S1 4691 (by norm_num) (by norm_num) (hnz (by norm_num)) 440953 g440953 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 4691 g4691 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 971) h  -- d = 971: 19 | 398581+1, 123803+1
    rw [show (2:ℕ) ^ 971 = (2 ^ 200) ^ 4 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 171 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g495211 : 495211 ∈ P := S2 495211 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 495211 (by norm_num))
    have g123803 : 123803 ∈ P := S1 123803 (by norm_num) (by norm_num) (hnz (by norm_num)) 495211 g495211 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 123803 g123803 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 977) h  -- d = 977: 13 | 41443+1, 103+1
    rw [show (2:ℕ) ^ 977 = (2 ^ 200) ^ 4 * 2 ^ 177 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 177 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7128193 : 7128193 ∈ P := S2 7128193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7128193 (by norm_num))
    have g3564097 : 3564097 ∈ P := S1 3564097 (by norm_num) (by norm_num) (hnz (by norm_num)) 7128193 g7128193 (by norm_num)
    have g41443 : 41443 ∈ P := S1 41443 (by norm_num) (by norm_num) (hnz (by norm_num)) 3564097 g3564097 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 41443 g41443 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 991) h  -- d = 991: 5 | 3060209+1, 1229+1
    rw [show (2:ℕ) ^ 991 = (2 ^ 200) ^ 4 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 191 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3060209 : 3060209 ∈ P := S2 3060209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3060209 (by norm_num))
    have g1229 : 1229 ∈ P := S1 1229 (by norm_num) (by norm_num) (hnz (by norm_num)) 3060209 g3060209 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3060209 g3060209 1229 g1229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 997) h  -- d = 997: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 997 = (2 ^ 200) ^ 4 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 197 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g27557081 : 27557081 ∈ P := S2 27557081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27557081 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 27557081 g27557081 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1009) h  -- d = 1009: 11 | 962587+1, 131+1
    rw [show (2:ℕ) ^ 1009 = (2 ^ 200) ^ 5 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g962587 : 962587 ∈ P := S2 962587 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 962587 (by norm_num))
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 962587 g962587 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 962587 g962587 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1013) h  -- d = 1013: 13^2 | 2027+1
    rw [show (2:ℕ) ^ 1013 = (2 ^ 200) ^ 5 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 13 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2027 : 2027 ∈ P := S2 2027 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2027 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2027 g2027 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1021) h  -- d = 1021: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 1021 = (2 ^ 200) ^ 5 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g10211 : 10211 ∈ P := S2 10211 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10211 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 10211 g10211 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1039) h  -- d = 1039: 5 | 829+1, 19+1
    rw [show (2:ℕ) ^ 1039 = (2 ^ 200) ^ 5 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g155851 : 155851 ∈ P := S2 155851 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 155851 (by norm_num))
    have g829 : 829 ∈ P := S1 829 (by norm_num) (by norm_num) (hnz (by norm_num)) 155851 g155851 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 829 g829 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1049) h  -- d = 1049: 5^2 | 2099+1
    rw [show (2:ℕ) ^ 1049 = (2 ^ 200) ^ 5 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 49 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2099 : 2099 ∈ P := S2 2099 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2099 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2099 g2099 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1093) h  -- d = 1093: 11 | 306041+1, 43+1
    rw [show (2:ℕ) ^ 1093 = (2 ^ 200) ^ 5 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g306041 : 306041 ∈ P := S2 306041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 306041 (by norm_num))
    have g4637 : 4637 ∈ P := S1 4637 (by norm_num) (by norm_num) (hnz (by norm_num)) 306041 g306041 (by norm_num)
    have g773 : 773 ∈ P := S1 773 (by norm_num) (by norm_num) (hnz (by norm_num)) 4637 g4637 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 773 g773 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 306041 g306041 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1097) h  -- d = 1097: 13^2 | 1237417+1
    rw [show (2:ℕ) ^ 1097 = (2 ^ 200) ^ 5 * 2 ^ 97 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 97 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1237417 : 1237417 ∈ P := S2 1237417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1237417 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1237417 g1237417 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1103) h  -- d = 1103: 5 | 227219+1, 19+1
    rw [show (2:ℕ) ^ 1103 = (2 ^ 200) ^ 5 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g227219 : 227219 ∈ P := S2 227219 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 227219 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 227219 g227219 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1151) h  -- d = 1151: 7 | 307+1, 13+1
    rw [show (2:ℕ) ^ 1151 = (2 ^ 200) ^ 5 * 2 ^ 151 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 151 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9209 : 9209 ∈ P := S2 9209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9209 (by norm_num))
    have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 9209 g9209 (by norm_num)
    have g264731 : 264731 ∈ P := S2 264731 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 264731 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 264731 g264731 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 307 g307 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1153) h  -- d = 1153: 17 | 398581+1, 101+1
    rw [show (2:ℕ) ^ 1153 = (2 ^ 200) ^ 5 * 2 ^ 153 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 153 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g27673 : 27673 ∈ P := S2 27673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27673 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 27673 g27673 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1171) h  -- d = 1171: 19 | 25763+1, 398581+1
    rw [show (2:ℕ) ^ 1171 = (2 ^ 200) ^ 5 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 171 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25763 : 25763 ∈ P := S2 25763 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25763 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 25763 g25763 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1181) h  -- d = 1181: 19 | 59051+1, 398581+1
    rw [show (2:ℕ) ^ 1181 = (2 ^ 200) ^ 5 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 181 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g59051 : 59051 ∈ P := S2 59051 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 59051 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 59051 g59051 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1193) h  -- d = 1193: 7^2 | 4507+1
    rw [show (2:ℕ) ^ 1193 = (2 ^ 200) ^ 5 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g324497 : 324497 ∈ P := S2 324497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 324497 (by norm_num))
    have g54083 : 54083 ∈ P := S1 54083 (by norm_num) (by norm_num) (hnz (by norm_num)) 324497 g324497 (by norm_num)
    have g4507 : 4507 ∈ P := S1 4507 (by norm_num) (by norm_num) (hnz (by norm_num)) 54083 g54083 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4507 g4507 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1201) h  -- d = 1201: 19 | 398581+1, 911+1
    rw [show (2:ℕ) ^ 1201 = (2 ^ 200) ^ 6 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 1 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1924003 : 1924003 ∈ P := S2 1924003 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1924003 (by norm_num))
    have g481001 : 481001 ∈ P := S1 481001 (by norm_num) (by norm_num) (hnz (by norm_num)) 1924003 g1924003 (by norm_num)
    have g80167 : 80167 ∈ P := S1 80167 (by norm_num) (by norm_num) (hnz (by norm_num)) 481001 g481001 (by norm_num)
    have g911 : 911 ∈ P := S1 911 (by norm_num) (by norm_num) (hnz (by norm_num)) 80167 g80167 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 911 g911 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1223) h  -- d = 1223: 19 | 398581+1, 113+1
    rw [show (2:ℕ) ^ 1223 = (2 ^ 200) ^ 6 * 2 ^ 23 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 23 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g594379 : 594379 ∈ P := S2 594379 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 594379 (by norm_num))
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 594379 g594379 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 113 g113 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1227) h  -- d = 1227: 5^2 | 2422099+1
    rw [show (2:ℕ) ^ 1227 = (2 ^ 200) ^ 6 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 27 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2422099 : 2422099 ∈ P := S2 2422099 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2422099 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2422099 g2422099 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1229) h  -- d = 1229: 5 | 2459+1, 19+1
    rw [show (2:ℕ) ^ 1229 = (2 ^ 200) ^ 6 * 2 ^ 29 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 29 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2459 : 2459 ∈ P := S2 2459 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2459 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2459 g2459 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1237) h  -- d = 1237: 5^2 | 3299+1
    rw [show (2:ℕ) ^ 1237 = (2 ^ 200) ^ 6 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 37 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19793 : 19793 ∈ P := S2 19793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19793 (by norm_num))
    have g3299 : 3299 ∈ P := S1 3299 (by norm_num) (by norm_num) (hnz (by norm_num)) 19793 g19793 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3299 g3299 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1249) h  -- d = 1249: 5 | 3539+1, 19+1
    rw [show (2:ℕ) ^ 1249 = (2 ^ 200) ^ 6 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 49 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g42467 : 42467 ∈ P := S2 42467 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42467 (by norm_num))
    have g3539 : 3539 ∈ P := S1 3539 (by norm_num) (by norm_num) (hnz (by norm_num)) 42467 g42467 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3539 g3539 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1277) h  -- d = 1277: 17 | 888793+1, 398581+1
    rw [show (2:ℕ) ^ 1277 = (2 ^ 200) ^ 6 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g888793 : 888793 ∈ P := S2 888793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 888793 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 888793 g888793 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)

theorem mo1_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({1279, 1283, 1289, 1293, 1307, 1319, 1327, 1329, 1345, 1361, 1367, 1399, 1409, 1427, 1439, 1451, 1461, 1481, 1483, 1487, 1493, 1499, 1509, 1511, 1523} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1279) h  -- d = 1279: 7^2 | 3107971+1
    rw [show (2:ℕ) ^ 1279 = (2 ^ 200) ^ 6 * 2 ^ 79 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 79 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3107971 : 3107971 ∈ P := S2 3107971 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3107971 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3107971 g3107971 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1283) h  -- d = 1283: 5^2 | 7699+1
    rw [show (2:ℕ) ^ 1283 = (2 ^ 200) ^ 6 * 2 ^ 83 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 83 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7699 : 7699 ∈ P := S2 7699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7699 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7699 g7699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1289) h  -- d = 1289: 5^2 | 499+1
    rw [show (2:ℕ) ^ 1289 = (2 ^ 200) ^ 6 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 89 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30937 : 30937 ∈ P := S2 30937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30937 (by norm_num))
    have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 30937 g30937 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1293) h  -- d = 1293: 5 | 29+1, 379+1
    rw [show (2:ℕ) ^ 1293 = (2 ^ 200) ^ 6 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43963 : 43963 ∈ P := S2 43963 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43963 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 43963 g43963 (by norm_num)
    have g379 : 379 ∈ P := S1 379 (by norm_num) (by norm_num) (hnz (by norm_num)) 43963 g43963 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 379 g379 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1307) h  -- d = 1307: 7 | 10457+1, 83+1
    rw [show (2:ℕ) ^ 1307 = (2 ^ 200) ^ 6 * 2 ^ 107 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 107 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10457 : 10457 ∈ P := S2 10457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10457 (by norm_num))
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 10457 g10457 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 10457 g10457 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1319) h  -- d = 1319: 7 | 83+1, 13+1
    rw [show (2:ℕ) ^ 1319 = (2 ^ 200) ^ 6 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 119 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11142913 : 11142913 ∈ P := S2 11142913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11142913 (by norm_num))
    have g5571457 : 5571457 ∈ P := S1 5571457 (by norm_num) (by norm_num) (hnz (by norm_num)) 11142913 g11142913 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 5571457 g5571457 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1327) h  -- d = 1327: 7 | 181+1, 13+1
    rw [show (2:ℕ) ^ 1327 = (2 ^ 200) ^ 6 * 2 ^ 127 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 127 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7963 : 7963 ∈ P := S2 7963 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7963 (by norm_num))
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 7963 g7963 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1329) h  -- d = 1329: 19 | 2659+1, 398581+1
    rw [show (2:ℕ) ^ 1329 = (2 ^ 200) ^ 6 * 2 ^ 129 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 129 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2659 : 2659 ∈ P := S2 2659 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2659 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2659 g2659 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1345) h  -- d = 1345: 5 | 19+1, 79+1
    rw [show (2:ℕ) ^ 1345 = (2 ^ 200) ^ 6 * 2 ^ 145 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 145 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g2679241 : 2679241 ∈ P := S2 2679241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2679241 (by norm_num))
    have g21961 : 21961 ∈ P := S1 21961 (by norm_num) (by norm_num) (hnz (by norm_num)) 2679241 g2679241 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 21961 g21961 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1361) h  -- d = 1361: 11^2 | 10889+1
    rw [show (2:ℕ) ^ 1361 = (2 ^ 200) ^ 6 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 161 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10889 : 10889 ∈ P := S2 10889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10889 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 10889 g10889 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1367) h  -- d = 1367: 5 | 688969+1, 19+1
    rw [show (2:ℕ) ^ 1367 = (2 ^ 200) ^ 6 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g688969 : 688969 ∈ P := S2 688969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 688969 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 688969 g688969 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1399) h  -- d = 1399: 103 | 33577+1, 617+1
    rw [show (2:ℕ) ^ 1399 = (2 ^ 200) ^ 6 * 2 ^ 199 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 199 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33577 : 33577 ∈ P := S2 33577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33577 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 33577 g33577 617 g617 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1409) h  -- d = 1409: 5 | 2819+1, 19+1
    rw [show (2:ℕ) ^ 1409 = (2 ^ 200) ^ 7 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2819 : 2819 ∈ P := S2 2819 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2819 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2819 g2819 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1427) h  -- d = 1427: 13 | 693523+1, 5628089+1
    rw [show (2:ℕ) ^ 1427 = (2 ^ 200) ^ 7 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 27 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g693523 : 693523 ∈ P := S2 693523 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 693523 (by norm_num))
    have g5628089 : 5628089 ∈ P := S2 5628089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5628089 (by norm_num))
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 693523 g693523 5628089 g5628089 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1439) h  -- d = 1439: 13^2 | 5640881+1
    rw [show (2:ℕ) ^ 1439 = (2 ^ 200) ^ 7 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5640881 : 5640881 ∈ P := S2 5640881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5640881 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 5640881 g5640881 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1451) h  -- d = 1451: 5 | 89+1, 19+1
    rw [show (2:ℕ) ^ 1451 = (2 ^ 200) ^ 7 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14626081 : 14626081 ∈ P := S2 14626081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14626081 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 14626081 g14626081 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1461) h  -- d = 1461: 17 | 398581+1, 101+1
    rw [show (2:ℕ) ^ 1461 = (2 ^ 200) ^ 7 * 2 ^ 61 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 61 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1054843 : 1054843 ∈ P := S2 1054843 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1054843 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 1054843 g1054843 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1481) h  -- d = 1481: 19 | 2963+1, 398581+1
    rw [show (2:ℕ) ^ 1481 = (2 ^ 200) ^ 7 * 2 ^ 81 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 81 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2963 : 2963 ∈ P := S2 2963 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2963 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2963 g2963 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1483) h  -- d = 1483: 13 | 296243+1, 103+1
    rw [show (2:ℕ) ^ 1483 = (2 ^ 200) ^ 7 * 2 ^ 83 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 83 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g31994243 : 31994243 ∈ P := S2 31994243 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31994243 (by norm_num))
    have g296243 : 296243 ∈ P := S1 296243 (by norm_num) (by norm_num) (hnz (by norm_num)) 31994243 g31994243 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 296243 g296243 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1487) h  -- d = 1487: 17 | 5112307+1, 398581+1
    rw [show (2:ℕ) ^ 1487 = (2 ^ 200) ^ 7 * 2 ^ 87 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 87 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5112307 : 5112307 ∈ P := S2 5112307 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5112307 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 5112307 g5112307 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1493) h  -- d = 1493: 5^2 | 391249+1
    rw [show (2:ℕ) ^ 1493 = (2 ^ 200) ^ 7 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14084963 : 14084963 ∈ P := S2 14084963 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14084963 (by norm_num))
    have g391249 : 391249 ∈ P := S1 391249 (by norm_num) (by norm_num) (hnz (by norm_num)) 14084963 g14084963 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 391249 g391249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1499) h  -- d = 1499: 17 | 398581+1, 2447+1
    rw [show (2:ℕ) ^ 1499 = (2 ^ 200) ^ 7 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g2143571 : 2143571 ∈ P := S2 2143571 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2143571 (by norm_num))
    have g2447 : 2447 ∈ P := S1 2447 (by norm_num) (by norm_num) (hnz (by norm_num)) 2143571 g2143571 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 2447 g2447 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1509) h  -- d = 1509: 7^2 | 20127043+1
    rw [show (2:ℕ) ^ 1509 = (2 ^ 200) ^ 7 * 2 ^ 109 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 109 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20127043 : 20127043 ∈ P := S2 20127043 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20127043 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 20127043 g20127043 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1511) h  -- d = 1511: 7 | 2267+1, 13+1
    rw [show (2:ℕ) ^ 1511 = (2 ^ 200) ^ 7 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 111 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9067 : 9067 ∈ P := S2 9067 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9067 (by norm_num))
    have g2267 : 2267 ∈ P := S1 2267 (by norm_num) (by norm_num) (hnz (by norm_num)) 9067 g9067 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2267 g2267 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1523) h  -- d = 1523: 7 | 1777+1, 13+1
    rw [show (2:ℕ) ^ 1523 = (2 ^ 200) ^ 7 * 2 ^ 123 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 123 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21323 : 21323 ∈ P := S2 21323 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21323 (by norm_num))
    have g1777 : 1777 ∈ P := S1 1777 (by norm_num) (by norm_num) (hnz (by norm_num)) 21323 g21323 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1777 g1777 13 g13 (by norm_num) (by norm_num)) (by norm_num)

theorem mo1_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1713, 1721, 1733, 1759, 1765, 1779, 1789, 1797, 1803, 1823, 1839, 1857} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1531) h  -- d = 1531: 5 | 179+1, 19+1
    rw [show (2:ℕ) ^ 1531 = (2 ^ 200) ^ 7 * 2 ^ 131 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 131 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24260227 : 24260227 ∈ P := S2 24260227 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24260227 (by norm_num))
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 24260227 g24260227 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 179 g179 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1559) h  -- d = 1559: 7 | 12473+1, 13+1
    rw [show (2:ℕ) ^ 1559 = (2 ^ 200) ^ 7 * 2 ^ 159 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 159 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12473 : 12473 ∈ P := S2 12473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12473 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 12473 g12473 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1567) h  -- d = 1567: 7^2 | 2351+1
    rw [show (2:ℕ) ^ 1567 = (2 ^ 200) ^ 7 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9403 : 9403 ∈ P := S2 9403 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9403 (by norm_num))
    have g2351 : 2351 ∈ P := S1 2351 (by norm_num) (by norm_num) (hnz (by norm_num)) 9403 g9403 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2351 g2351 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1571) h  -- d = 1571: 5 | 12569+1, 419+1
    rw [show (2:ℕ) ^ 1571 = (2 ^ 200) ^ 7 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 171 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12569 : 12569 ∈ P := S2 12569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12569 (by norm_num))
    have g419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 12569 g12569 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12569 g12569 419 g419 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1579) h  -- d = 1579: 5 | 34739+1, 19+1
    rw [show (2:ℕ) ^ 1579 = (2 ^ 200) ^ 7 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 179 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g34739 : 34739 ∈ P := S2 34739 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34739 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 34739 g34739 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1601) h  -- d = 1601: 5 | 89+1, 19+1
    rw [show (2:ℕ) ^ 1601 = (2 ^ 200) ^ 8 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 1 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3203 : 3203 ∈ P := S2 3203 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3203 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 3203 g3203 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1609) h  -- d = 1609: 5^2 | 149+1
    rw [show (2:ℕ) ^ 1609 = (2 ^ 200) ^ 8 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16091 : 16091 ∈ P := S2 16091 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16091 (by norm_num))
    have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 16091 g16091 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1613) h  -- d = 1613: 5^2 | 3138899+1
    rw [show (2:ℕ) ^ 1613 = (2 ^ 200) ^ 8 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 13 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3138899 : 3138899 ∈ P := S2 3138899 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3138899 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3138899 g3138899 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1621) h  -- d = 1621: 5 | 29179+1, 2995609+1
    rw [show (2:ℕ) ^ 1621 = (2 ^ 200) ^ 8 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g29179 : 29179 ∈ P := S2 29179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29179 (by norm_num))
    have g2995609 : 2995609 ∈ P := S2 2995609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2995609 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29179 g29179 2995609 g2995609 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1627) h  -- d = 1627: 5 | 5375609+1, 59729+1
    rw [show (2:ℕ) ^ 1627 = (2 ^ 200) ^ 8 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 27 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5375609 : 5375609 ∈ P := S2 5375609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5375609 (by norm_num))
    have g59729 : 59729 ∈ P := S1 59729 (by norm_num) (by norm_num) (hnz (by norm_num)) 5375609 g5375609 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5375609 g5375609 59729 g59729 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1667) h  -- d = 1667: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 1667 = (2 ^ 200) ^ 8 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 67 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g6064547 : 6064547 ∈ P := S2 6064547 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6064547 (by norm_num))
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 6064547 g6064547 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1669) h  -- d = 1669: 13 | 16691+1, 103+1
    rw [show (2:ℕ) ^ 1669 = (2 ^ 200) ^ 8 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16691 : 16691 ∈ P := S2 16691 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16691 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 16691 g16691 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1699) h  -- d = 1699: 17 | 118931+1, 398581+1
    rw [show (2:ℕ) ^ 1699 = (2 ^ 200) ^ 8 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g118931 : 118931 ∈ P := S2 118931 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 118931 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 118931 g118931 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1713) h  -- d = 1713: 19 | 398581+1, 797+1
    rw [show (2:ℕ) ^ 1713 = (2 ^ 200) ^ 8 * 2 ^ 113 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 113 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g274081 : 274081 ∈ P := S2 274081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 274081 (by norm_num))
    have g3187 : 3187 ∈ P := S1 3187 (by norm_num) (by norm_num) (hnz (by norm_num)) 274081 g274081 (by norm_num)
    have g797 : 797 ∈ P := S1 797 (by norm_num) (by norm_num) (hnz (by norm_num)) 3187 g3187 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 797 g797 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1721) h  -- d = 1721: 13 | 1117+1, 103+1
    rw [show (2:ℕ) ^ 1721 = (2 ^ 200) ^ 8 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 121 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2533313 : 2533313 ∈ P := S2 2533313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2533313 (by norm_num))
    have g60317 : 60317 ∈ P := S1 60317 (by norm_num) (by norm_num) (hnz (by norm_num)) 2533313 g2533313 (by norm_num)
    have g1117 : 1117 ∈ P := S1 1117 (by norm_num) (by norm_num) (hnz (by norm_num)) 60317 g60317 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1117 g1117 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1733) h  -- d = 1733: 17^2 | 3467+1
    rw [show (2:ℕ) ^ 1733 = (2 ^ 200) ^ 8 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3467 : 3467 ∈ P := S2 3467 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3467 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 3467 g3467 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1759) h  -- d = 1759: 17 | 398581+1, 2516543+1
    rw [show (2:ℕ) ^ 1759 = (2 ^ 200) ^ 8 * 2 ^ 159 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 159 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g15099257 : 15099257 ∈ P := S2 15099257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15099257 (by norm_num))
    have g2516543 : 2516543 ∈ P := S1 2516543 (by norm_num) (by norm_num) (hnz (by norm_num)) 15099257 g15099257 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 2516543 g2516543 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1765) h  -- d = 1765: 13^2 | 31771+1
    rw [show (2:ℕ) ^ 1765 = (2 ^ 200) ^ 8 * 2 ^ 165 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 165 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g31771 : 31771 ∈ P := S2 31771 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31771 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 31771 g31771 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1779) h  -- d = 1779: 19 | 39139+1, 398581+1
    rw [show (2:ℕ) ^ 1779 = (2 ^ 200) ^ 8 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 179 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39139 : 39139 ∈ P := S2 39139 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39139 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 39139 g39139 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1789) h  -- d = 1789: 7 | 42937+1, 318443+1
    rw [show (2:ℕ) ^ 1789 = (2 ^ 200) ^ 8 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 189 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g42937 : 42937 ∈ P := S2 42937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42937 (by norm_num))
    have g318443 : 318443 ∈ P := S2 318443 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 318443 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 42937 g42937 318443 g318443 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1797) h  -- d = 1797: 7 | 4493+1, 13+1
    rw [show (2:ℕ) ^ 1797 = (2 ^ 200) ^ 8 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 197 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17971 : 17971 ∈ P := S2 17971 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17971 (by norm_num))
    have g4493 : 4493 ∈ P := S1 4493 (by norm_num) (by norm_num) (hnz (by norm_num)) 17971 g17971 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4493 g4493 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1803) h  -- d = 1803: 17 | 398581+1, 1427+1
    rw [show (2:ℕ) ^ 1803 = (2 ^ 200) ^ 9 * 2 ^ 3 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 3 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g16573177 : 16573177 ∈ P := S2 16573177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16573177 (by norm_num))
    have g1427 : 1427 ∈ P := S1 1427 (by norm_num) (by norm_num) (hnz (by norm_num)) 16573177 g16573177 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 1427 g1427 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1823) h  -- d = 1823: 5 | 10939+1, 19+1
    rw [show (2:ℕ) ^ 1823 = (2 ^ 200) ^ 9 * 2 ^ 23 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 23 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10939 : 10939 ∈ P := S2 10939 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10939 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 10939 g10939 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1839) h  -- d = 1839: 7 | 14713+1, 13+1
    rw [show (2:ℕ) ^ 1839 = (2 ^ 200) ^ 9 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14713 : 14713 ∈ P := S2 14713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14713 (by norm_num))
    have g55171 : 55171 ∈ P := S2 55171 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55171 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 55171 g55171 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 14713 g14713 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1857) h  -- d = 1857: 5^2 | 14449+1
    rw [show (2:ℕ) ^ 1857 = (2 ^ 200) ^ 9 * 2 ^ 57 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 57 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2109553 : 2109553 ∈ P := S2 2109553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2109553 (by norm_num))
    have g14449 : 14449 ∈ P := S1 14449 (by norm_num) (by norm_num) (hnz (by norm_num)) 2109553 g2109553 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 14449 g14449 (by norm_num)

theorem mo1_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({1871, 1889, 1915, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2045, 2069, 2081, 2099, 2103, 2129, 2141, 2153, 2155, 2199, 2203, 2215, 2217, 2221} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1871) h  -- d = 1871: 17 | 398581+1, 29851+1
    rw [show (2:ℕ) ^ 1871 = (2 ^ 200) ^ 9 * 2 ^ 71 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 71 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1313443 : 1313443 ∈ P := S2 1313443 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1313443 (by norm_num))
    have g29851 : 29851 ∈ P := S1 29851 (by norm_num) (by norm_num) (hnz (by norm_num)) 1313443 g1313443 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 29851 g29851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1889) h  -- d = 1889: 5 | 3779+1, 19+1
    rw [show (2:ℕ) ^ 1889 = (2 ^ 200) ^ 9 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 89 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3779 : 3779 ∈ P := S2 3779 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3779 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3779 g3779 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1915) h  -- d = 1915: 13^2 | 11491+1
    rw [show (2:ℕ) ^ 1915 = (2 ^ 200) ^ 9 * 2 ^ 115 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 115 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11491 : 11491 ∈ P := S2 11491 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11491 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 11491 g11491 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1933) h  -- d = 1933: 17 | 398581+1, 101+1
    rw [show (2:ℕ) ^ 1933 = (2 ^ 200) ^ 9 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g278353 : 278353 ∈ P := S2 278353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 278353 (by norm_num))
    have g139177 : 139177 ∈ P := S1 139177 (by norm_num) (by norm_num) (hnz (by norm_num)) 278353 g278353 (by norm_num)
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 139177 g139177 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1949) h  -- d = 1949: 5 | 1251259+1, 19+1
    rw [show (2:ℕ) ^ 1949 = (2 ^ 200) ^ 9 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 149 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1251259 : 1251259 ∈ P := S2 1251259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1251259 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1251259 g1251259 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1973) h  -- d = 1973: 5^2 | 1235099+1
    rw [show (2:ℕ) ^ 1973 = (2 ^ 200) ^ 9 * 2 ^ 173 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 173 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1235099 : 1235099 ∈ P := S2 1235099 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1235099 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1235099 g1235099 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1979) h  -- d = 1979: 17 | 398581+1, 67+1
    rw [show (2:ℕ) ^ 1979 = (2 ^ 200) ^ 9 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 179 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g8802593 : 8802593 ∈ P := S2 8802593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8802593 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 8802593 g8802593 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1987) h  -- d = 1987: 17 | 398581+1, 271+1
    rw [show (2:ℕ) ^ 1987 = (2 ^ 200) ^ 9 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 187 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g11923 : 11923 ∈ P := S2 11923 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11923 (by norm_num))
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 11923 g11923 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 271 g271 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2017) h  -- d = 2017: 19 | 2936753+1, 398581+1
    rw [show (2:ℕ) ^ 2017 = (2 ^ 200) ^ 10 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 17 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2936753 : 2936753 ∈ P := S2 2936753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2936753 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2936753 g2936753 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2027) h  -- d = 2027: 13^2 | 3041+1
    rw [show (2:ℕ) ^ 2027 = (2 ^ 200) ^ 10 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 27 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12163 : 12163 ∈ P := S2 12163 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12163 (by norm_num))
    have g3041 : 3041 ∈ P := S1 3041 (by norm_num) (by norm_num) (hnz (by norm_num)) 12163 g12163 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3041 g3041 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2029) h  -- d = 2029: 17 | 398581+1, 67+1
    rw [show (2:ℕ) ^ 2029 = (2 ^ 200) ^ 10 * 2 ^ 29 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 29 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g3019153 : 3019153 ∈ P := S2 3019153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3019153 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 3019153 g3019153 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2045) h  -- d = 2045: 11 | 2^2045+1, 4091+1
    rw [show (2:ℕ) ^ 2045 = (2 ^ 200) ^ 10 * 2 ^ 45 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 45 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4091 : 4091 ∈ P := S2 4091 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4091 (by norm_num))
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 4091 g4091 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2069) h  -- d = 2069: 5 | 4139+1, 89+1
    rw [show (2:ℕ) ^ 2069 = (2 ^ 200) ^ 10 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4139 : 4139 ∈ P := S2 4139 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4139 (by norm_num))
    have g16553 : 16553 ∈ P := S2 16553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16553 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 16553 g16553 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4139 g4139 89 g89 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2081) h  -- d = 2081: 5^2 | 16649+1
    rw [show (2:ℕ) ^ 2081 = (2 ^ 200) ^ 10 * 2 ^ 81 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 81 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16649 : 16649 ∈ P := S2 16649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 16649 g16649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2099) h  -- d = 2099: 19 | 398581+1, 607+1
    rw [show (2:ℕ) ^ 2099 = (2 ^ 200) ^ 10 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g34675481 : 34675481 ∈ P := S2 34675481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34675481 (by norm_num))
    have g607 : 607 ∈ P := S1 607 (by norm_num) (by norm_num) (hnz (by norm_num)) 34675481 g34675481 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 607 g607 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2103) h  -- d = 2103: 7 | 214507+1, 41+1
    rw [show (2:ℕ) ^ 2103 = (2 ^ 200) ^ 10 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g214507 : 214507 ∈ P := S2 214507 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 214507 (by norm_num))
    have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 214507 g214507 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 214507 g214507 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2129) h  -- d = 2129: 17 | 17033+1, 398581+1
    rw [show (2:ℕ) ^ 2129 = (2 ^ 200) ^ 10 * 2 ^ 129 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 129 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17033 : 17033 ∈ P := S2 17033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17033 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 17033 g17033 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2141) h  -- d = 2141: 17 | 4283+1, 398581+1
    rw [show (2:ℕ) ^ 2141 = (2 ^ 200) ^ 10 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4283 : 4283 ∈ P := S2 4283 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4283 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 4283 g4283 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2153) h  -- d = 2153: 5^2 | 4340449+1
    rw [show (2:ℕ) ^ 2153 = (2 ^ 200) ^ 10 * 2 ^ 153 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 153 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4340449 : 4340449 ∈ P := S2 4340449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4340449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4340449 g4340449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2155) h  -- d = 2155: 5 | 4789+1, 19+1
    rw [show (2:ℕ) ^ 2155 = (2 ^ 200) ^ 10 * 2 ^ 155 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 155 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g86201 : 86201 ∈ P := S2 86201 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 86201 (by norm_num))
    have g4789 : 4789 ∈ P := S1 4789 (by norm_num) (by norm_num) (hnz (by norm_num)) 86201 g86201 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4789 g4789 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2199) h  -- d = 2199: 17 | 398581+1, 271+1
    rw [show (2:ℕ) ^ 2199 = (2 ^ 200) ^ 10 * 2 ^ 199 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 199 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1037929 : 1037929 ∈ P := S2 1037929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1037929 (by norm_num))
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 1037929 g1037929 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 271 g271 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2203) h  -- d = 2203: 5 | 13219+1, 19+1
    rw [show (2:ℕ) ^ 2203 = (2 ^ 200) ^ 11 * 2 ^ 3 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 3 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13219 : 13219 ∈ P := S2 13219 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13219 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 13219 g13219 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2215) h  -- d = 2215: 11 | 2^2215+1, 131+1
    rw [show (2:ℕ) ^ 2215 = (2 ^ 200) ^ 11 * 2 ^ 15 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 15 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g48731 : 48731 ∈ P := S2 48731 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48731 (by norm_num))
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 48731 g48731 (by norm_num)
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 131 g131 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2217) h  -- d = 2217: 5^2 | 2699+1
    rw [show (2:ℕ) ^ 2217 = (2 ^ 200) ^ 11 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 17 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g124153 : 124153 ∈ P := S2 124153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 124153 (by norm_num))
    have g2699 : 2699 ∈ P := S1 2699 (by norm_num) (by norm_num) (hnz (by norm_num)) 124153 g124153 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2699 g2699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2221) h  -- d = 2221: 5^2 | 1999+1
    rw [show (2:ℕ) ^ 2221 = (2 ^ 200) ^ 11 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39979 : 39979 ∈ P := S2 39979 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39979 (by norm_num))
    have g1999 : 1999 ∈ P := S1 1999 (by norm_num) (by norm_num) (hnz (by norm_num)) 39979 g39979 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1999 g1999 (by norm_num)

theorem mo1_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({2237, 2239, 2243, 2251, 2269, 2271, 2273, 2285, 2293, 2333, 2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399, 2435, 2441, 2447, 2455, 2471, 2477} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2237) h  -- d = 2237: 7 | 503+1, 13+1
    rw [show (2:ℕ) ^ 2237 = (2 ^ 200) ^ 11 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 37 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4670857 : 4670857 ∈ P := S2 4670857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4670857 (by norm_num))
    have g503 : 503 ∈ P := S1 503 (by norm_num) (by norm_num) (hnz (by norm_num)) 4670857 g4670857 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 503 g503 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2239) h  -- d = 2239: 17 | 107473+1, 398581+1
    rw [show (2:ℕ) ^ 2239 = (2 ^ 200) ^ 11 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g107473 : 107473 ∈ P := S2 107473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 107473 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 107473 g107473 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2243) h  -- d = 2243: 5^2 | 3445249+1
    rw [show (2:ℕ) ^ 2243 = (2 ^ 200) ^ 11 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 43 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6890497 : 6890497 ∈ P := S2 6890497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6890497 (by norm_num))
    have g3445249 : 3445249 ∈ P := S1 3445249 (by norm_num) (by norm_num) (hnz (by norm_num)) 6890497 g6890497 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3445249 g3445249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2251) h  -- d = 2251: 5 | 29+1, 19+1
    rw [show (2:ℕ) ^ 2251 = (2 ^ 200) ^ 11 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36017 : 36017 ∈ P := S2 36017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36017 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 36017 g36017 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2269) h  -- d = 2269: 19 | 398581+1, 1063+1
    rw [show (2:ℕ) ^ 2269 = (2 ^ 200) ^ 11 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g10659763 : 10659763 ∈ P := S2 10659763 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10659763 (by norm_num))
    have g1063 : 1063 ∈ P := S1 1063 (by norm_num) (by norm_num) (hnz (by norm_num)) 10659763 g10659763 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 1063 g1063 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2271) h  -- d = 2271: 5 | 18169+1, 79+1
    rw [show (2:ℕ) ^ 2271 = (2 ^ 200) ^ 11 * 2 ^ 71 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 71 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18169 : 18169 ∈ P := S2 18169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18169 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 18169 g18169 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 18169 g18169 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2273) h  -- d = 2273: 19 | 398581+1, 379+1
    rw [show (2:ℕ) ^ 2273 = (2 ^ 200) ^ 11 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 73 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g4547 : 4547 ∈ P := S2 4547 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4547 (by norm_num))
    have g379 : 379 ∈ P := S1 379 (by norm_num) (by norm_num) (hnz (by norm_num)) 4547 g4547 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 379 g379 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2285) h  -- d = 2285: 7 | 41131+1, 13+1
    rw [show (2:ℕ) ^ 2285 = (2 ^ 200) ^ 11 * 2 ^ 85 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 85 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g41131 : 41131 ∈ P := S2 41131 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41131 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 41131 g41131 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41131 g41131 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2293) h  -- d = 2293: 5 | 12625259+1, 19+1
    rw [show (2:ℕ) ^ 2293 = (2 ^ 200) ^ 11 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12625259 : 12625259 ∈ P := S2 12625259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12625259 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12625259 g12625259 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2333) h  -- d = 2333: 7^2 | 1287817+1
    rw [show (2:ℕ) ^ 2333 = (2 ^ 200) ^ 11 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1287817 : 1287817 ∈ P := S2 1287817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1287817 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1287817 g1287817 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2339) h  -- d = 2339: 5 | 3119+1, 19+1
    rw [show (2:ℕ) ^ 2339 = (2 ^ 200) ^ 11 * 2 ^ 139 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 139 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18713 : 18713 ∈ P := S2 18713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18713 (by norm_num))
    have g3119 : 3119 ∈ P := S1 3119 (by norm_num) (by norm_num) (hnz (by norm_num)) 18713 g18713 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3119 g3119 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2341) h  -- d = 2341: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 2341 = (2 ^ 200) ^ 11 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g224737 : 224737 ∈ P := S2 224737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 224737 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 224737 g224737 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2347) h  -- d = 2347: 7 | 14083+1, 503+1
    rw [show (2:ℕ) ^ 2347 = (2 ^ 200) ^ 11 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14083 : 14083 ∈ P := S2 14083 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14083 (by norm_num))
    have g503 : 503 ∈ P := S1 503 (by norm_num) (by norm_num) (hnz (by norm_num)) 14083 g14083 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 14083 g14083 503 g503 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2357) h  -- d = 2357: 5^2 | 23249449+1
    rw [show (2:ℕ) ^ 2357 = (2 ^ 200) ^ 11 * 2 ^ 157 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 157 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23249449 : 23249449 ∈ P := S2 23249449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23249449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 23249449 g23249449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2377) h  -- d = 2377: 5 | 11489+1, 19+1
    rw [show (2:ℕ) ^ 2377 = (2 ^ 200) ^ 11 * 2 ^ 177 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 177 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g137867 : 137867 ∈ P := S2 137867 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 137867 (by norm_num))
    have g11489 : 11489 ∈ P := S1 11489 (by norm_num) (by norm_num) (hnz (by norm_num)) 137867 g137867 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11489 g11489 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2381) h  -- d = 2381: 5 | 29+1, 19+1
    rw [show (2:ℕ) ^ 2381 = (2 ^ 200) ^ 11 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 181 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g228577 : 228577 ∈ P := S2 228577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 228577 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 228577 g228577 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2383) h  -- d = 2383: 5 | 19+1, 79+1
    rw [show (2:ℕ) ^ 2383 = (2 ^ 200) ^ 11 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 183 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g57193 : 57193 ∈ P := S2 57193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 57193 (by norm_num))
    have g28597 : 28597 ∈ P := S1 28597 (by norm_num) (by norm_num) (hnz (by norm_num)) 57193 g57193 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 28597 g28597 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2393) h  -- d = 2393: 19 | 4787+1, 398581+1
    rw [show (2:ℕ) ^ 2393 = (2 ^ 200) ^ 11 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4787 : 4787 ∈ P := S2 4787 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4787 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 4787 g4787 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2399) h  -- d = 2399: 5 | 3531329+1, 29+1
    rw [show (2:ℕ) ^ 2399 = (2 ^ 200) ^ 11 * 2 ^ 199 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 199 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3531329 : 3531329 ∈ P := S2 3531329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3531329 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 3531329 g3531329 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3531329 g3531329 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2435) h  -- d = 2435: 19 | 398581+1, 29221+1
    rw [show (2:ℕ) ^ 2435 = (2 ^ 200) ^ 12 * 2 ^ 35 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 35 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g58441 : 58441 ∈ P := S2 58441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 58441 (by norm_num))
    have g29221 : 29221 ∈ P := S1 29221 (by norm_num) (by norm_num) (hnz (by norm_num)) 58441 g58441 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 29221 g29221 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2441) h  -- d = 2441: 5 | 1191209+1, 59+1
    rw [show (2:ℕ) ^ 2441 = (2 ^ 200) ^ 12 * 2 ^ 41 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 41 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1191209 : 1191209 ∈ P := S2 1191209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1191209 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 1191209 g1191209 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1191209 g1191209 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2447) h  -- d = 2447: 17 | 398581+1, 3671+1
    rw [show (2:ℕ) ^ 2447 = (2 ^ 200) ^ 12 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 47 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g14683 : 14683 ∈ P := S2 14683 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14683 (by norm_num))
    have g3671 : 3671 ∈ P := S1 3671 (by norm_num) (by norm_num) (hnz (by norm_num)) 14683 g14683 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 3671 g3671 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2455) h  -- d = 2455: 5 | 29+1, 19+1
    rw [show (2:ℕ) ^ 2455 = (2 ^ 200) ^ 12 * 2 ^ 55 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 55 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14731 : 14731 ∈ P := S2 14731 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14731 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 14731 g14731 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2471) h  -- d = 2471: 43 | 2^2471+1, 12824491+1
    rw [show (2:ℕ) ^ 2471 = (2 ^ 200) ^ 12 * 2 ^ 71 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 71 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12824491 : 12824491 ∈ P := S2 12824491 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12824491 (by norm_num))
    exact S4 43 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43 (by norm_num)) 12824491 g12824491 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2477) h  -- d = 2477: 17 | 118897+1, 398581+1
    rw [show (2:ℕ) ^ 2477 = (2 ^ 200) ^ 12 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g118897 : 118897 ∈ P := S2 118897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 118897 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 118897 g118897 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)

theorem mo1_c7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({2503, 2517, 2543, 2549, 2551, 2571, 2579, 2589, 2593, 2605, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2721, 2735, 2741, 2753, 2767, 2819, 2837} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2503) h  -- d = 2503: 17^2 | 577+1
    rw [show (2:ℕ) ^ 2503 = (2 ^ 200) ^ 12 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33920657 : 33920657 ∈ P := S2 33920657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33920657 (by norm_num))
    have g1884481 : 1884481 ∈ P := S1 1884481 (by norm_num) (by norm_num) (hnz (by norm_num)) 33920657 g33920657 (by norm_num)
    have g577 : 577 ∈ P := S1 577 (by norm_num) (by norm_num) (hnz (by norm_num)) 1884481 g1884481 (by norm_num)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 577 g577 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2517) h  -- d = 2517: 5 | 3181489+1, 19+1
    rw [show (2:ℕ) ^ 2517 = (2 ^ 200) ^ 12 * 2 ^ 117 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 117 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3181489 : 3181489 ∈ P := S2 3181489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3181489 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3181489 g3181489 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2543) h  -- d = 2543: 5 | 1464769+1, 19+1
    rw [show (2:ℕ) ^ 2543 = (2 ^ 200) ^ 12 * 2 ^ 143 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 143 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1464769 : 1464769 ∈ P := S2 1464769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1464769 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1464769 g1464769 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2549) h  -- d = 2549: 5^2 | 5099+1
    rw [show (2:ℕ) ^ 2549 = (2 ^ 200) ^ 12 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 149 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5099 : 5099 ∈ P := S2 5099 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5099 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5099 g5099 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2551) h  -- d = 2551: 5 | 89+1, 19+1
    rw [show (2:ℕ) ^ 2551 = (2 ^ 200) ^ 12 * 2 ^ 151 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 151 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15307 : 15307 ∈ P := S2 15307 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15307 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 15307 g15307 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2571) h  -- d = 2571: 5^2 | 2749+1
    rw [show (2:ℕ) ^ 2571 = (2 ^ 200) ^ 12 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 171 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g714739 : 714739 ∈ P := S2 714739 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 714739 (by norm_num))
    have g2749 : 2749 ∈ P := S1 2749 (by norm_num) (by norm_num) (hnz (by norm_num)) 714739 g714739 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2749 g2749 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2579) h  -- d = 2579: 19 | 398581+1, 797+1
    rw [show (2:ℕ) ^ 2579 = (2 ^ 200) ^ 12 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 179 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g14891147 : 14891147 ∈ P := S2 14891147 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14891147 (by norm_num))
    have g797 : 797 ∈ P := S1 797 (by norm_num) (by norm_num) (hnz (by norm_num)) 14891147 g14891147 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 797 g797 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2589) h  -- d = 2589: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 2589 = (2 ^ 200) ^ 12 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 189 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g5179 : 5179 ∈ P := S2 5179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5179 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 5179 g5179 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2593) h  -- d = 2593: 5 | 1069+1, 19+1
    rw [show (2:ℕ) ^ 2593 = (2 ^ 200) ^ 12 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8821387 : 8821387 ∈ P := S2 8821387 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8821387 (by norm_num))
    have g1069 : 1069 ∈ P := S1 1069 (by norm_num) (by norm_num) (hnz (by norm_num)) 8821387 g8821387 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1069 g1069 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2605) h  -- d = 2605: 11 | 2^2605+1, 501203+1
    rw [show (2:ℕ) ^ 2605 = (2 ^ 200) ^ 13 * 2 ^ 5 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 5 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g501203 : 501203 ∈ P := S2 501203 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 501203 (by norm_num))
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 501203 g501203 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2609) h  -- d = 2609: 7^2 | 20873+1
    rw [show (2:ℕ) ^ 2609 = (2 ^ 200) ^ 13 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20873 : 20873 ∈ P := S2 20873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20873 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 20873 g20873 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2647) h  -- d = 2647: 5 | 8110409+1, 19+1
    rw [show (2:ℕ) ^ 2647 = (2 ^ 200) ^ 13 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 47 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8110409 : 8110409 ∈ P := S2 8110409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8110409 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8110409 g8110409 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2689) h  -- d = 2689: 7^2 | 523907+1
    rw [show (2:ℕ) ^ 2689 = (2 ^ 200) ^ 13 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 89 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6286883 : 6286883 ∈ P := S2 6286883 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6286883 (by norm_num))
    have g523907 : 523907 ∈ P := S1 523907 (by norm_num) (by norm_num) (hnz (by norm_num)) 6286883 g6286883 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 523907 g523907 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2693) h  -- d = 2693: 5^2 | 449+1
    rw [show (2:ℕ) ^ 2693 = (2 ^ 200) ^ 13 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5387 : 5387 ∈ P := S2 5387 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5387 (by norm_num))
    have g449 : 449 ∈ P := S1 449 (by norm_num) (by norm_num) (hnz (by norm_num)) 5387 g5387 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 449 g449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2699) h  -- d = 2699: 19 | 398581+1, 113+1
    rw [show (2:ℕ) ^ 2699 = (2 ^ 200) ^ 13 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g469627 : 469627 ∈ P := S2 469627 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 469627 (by norm_num))
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 469627 g469627 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 113 g113 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2707) h  -- d = 2707: 19^2 | 7219+1
    rw [show (2:ℕ) ^ 2707 = (2 ^ 200) ^ 13 * 2 ^ 107 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 107 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43313 : 43313 ∈ P := S2 43313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43313 (by norm_num))
    have g7219 : 7219 ∈ P := S1 7219 (by norm_num) (by norm_num) (hnz (by norm_num)) 43313 g43313 (by norm_num)
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 7219 g7219 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2711) h  -- d = 2711: 7^2 | 16267+1
    rw [show (2:ℕ) ^ 2711 = (2 ^ 200) ^ 13 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 111 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16267 : 16267 ∈ P := S2 16267 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16267 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 16267 g16267 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2719) h  -- d = 2719: 7^2 | 97+1
    rw [show (2:ℕ) ^ 2719 = (2 ^ 200) ^ 13 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 119 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g174017 : 174017 ∈ P := S2 174017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 174017 (by norm_num))
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 174017 g174017 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2721) h  -- d = 2721: 19 | 398581+1, 227+1
    rw [show (2:ℕ) ^ 2721 = (2 ^ 200) ^ 13 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 121 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g5443 : 5443 ∈ P := S2 5443 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5443 (by norm_num))
    have g1361 : 1361 ∈ P := S1 1361 (by norm_num) (by norm_num) (hnz (by norm_num)) 5443 g5443 (by norm_num)
    have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 1361 g1361 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 227 g227 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2735) h  -- d = 2735: 11 | 2^2735+1, 16411+1
    rw [show (2:ℕ) ^ 2735 = (2 ^ 200) ^ 13 * 2 ^ 135 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 135 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16411 : 16411 ∈ P := S2 16411 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16411 (by norm_num))
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 16411 g16411 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2741) h  -- d = 2741: 617 | 398581+1, 2467+1
    rw [show (2:ℕ) ^ 2741 = (2 ^ 200) ^ 13 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g49339 : 49339 ∈ P := S2 49339 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 49339 (by norm_num))
    have g2467 : 2467 ∈ P := S1 2467 (by norm_num) (by norm_num) (hnz (by norm_num)) 49339 g49339 (by norm_num)
    exact absurd (S3 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 2467 g2467 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2753) h  -- d = 2753: 17 | 5507+1, 398581+1
    rw [show (2:ℕ) ^ 2753 = (2 ^ 200) ^ 13 * 2 ^ 153 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 153 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5507 : 5507 ∈ P := S2 5507 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5507 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 5507 g5507 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2767) h  -- d = 2767: 5 | 19+1, 79+1
    rw [show (2:ℕ) ^ 2767 = (2 ^ 200) ^ 13 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g44273 : 44273 ∈ P := S2 44273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44273 (by norm_num))
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 44273 g44273 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2819) h  -- d = 2819: 5 | 2542739+1, 42379+1
    rw [show (2:ℕ) ^ 2819 = (2 ^ 200) ^ 14 * 2 ^ 19 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 19 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2542739 : 2542739 ∈ P := S2 2542739 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2542739 (by norm_num))
    have g42379 : 42379 ∈ P := S1 42379 (by norm_num) (by norm_num) (hnz (by norm_num)) 2542739 g2542739 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2542739 g2542739 42379 g42379 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2837) h  -- d = 2837: 17 | 2269601+1, 398581+1
    rw [show (2:ℕ) ^ 2837 = (2 ^ 200) ^ 14 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 37 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2269601 : 2269601 ∈ P := S2 2269601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2269601 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2269601 g2269601 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)

theorem mo1_c8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({2851, 2855, 2863, 2903, 2927, 2939, 2949, 2953, 2957, 2965, 2969, 2995, 3005, 3037, 3061, 3065, 3067, 3089, 3093, 3101, 3121, 3137, 3167, 3169, 3189} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2851) h  -- d = 2851: 7 | 17107+1, 13+1
    rw [show (2:ℕ) ^ 2851 = (2 ^ 200) ^ 14 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17107 : 17107 ∈ P := S2 17107 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17107 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 17107 g17107 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 17107 g17107 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2855) h  -- d = 2855: 5 | 19+1, 152029+1
    rw [show (2:ℕ) ^ 2855 = (2 ^ 200) ^ 14 * 2 ^ 55 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 55 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g3648691 : 3648691 ∈ P := S2 3648691 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3648691 (by norm_num))
    have g912173 : 912173 ∈ P := S1 912173 (by norm_num) (by norm_num) (hnz (by norm_num)) 3648691 g3648691 (by norm_num)
    have g152029 : 152029 ∈ P := S1 152029 (by norm_num) (by norm_num) (hnz (by norm_num)) 912173 g912173 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 152029 g152029 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2863) h  -- d = 2863: 11 | 43+1, 7535417+1
    rw [show (2:ℕ) ^ 2863 = (2 ^ 200) ^ 14 * 2 ^ 63 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 63 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43 : 43 ∈ P := S2 43 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43 (by norm_num))
    have g7535417 : 7535417 ∈ P := S2 7535417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7535417 (by norm_num))
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 7535417 g7535417 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2903) h  -- d = 2903: 5 | 17419+1, 365779+1
    rw [show (2:ℕ) ^ 2903 = (2 ^ 200) ^ 14 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17419 : 17419 ∈ P := S2 17419 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17419 (by norm_num))
    have g365779 : 365779 ∈ P := S2 365779 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 365779 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 17419 g17419 365779 g365779 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2927) h  -- d = 2927: 7 | 1301+1, 13+1
    rw [show (2:ℕ) ^ 2927 = (2 ^ 200) ^ 14 * 2 ^ 127 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 127 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23417 : 23417 ∈ P := S2 23417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23417 (by norm_num))
    have g1301 : 1301 ∈ P := S1 1301 (by norm_num) (by norm_num) (hnz (by norm_num)) 23417 g23417 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1301 g1301 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2939) h  -- d = 2939: 5^2 | 94049+1
    rw [show (2:ℕ) ^ 2939 = (2 ^ 200) ^ 14 * 2 ^ 139 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 139 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g94049 : 94049 ∈ P := S2 94049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 94049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 94049 g94049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2949) h  -- d = 2949: 5 | 19+1, 229+1
    rw [show (2:ℕ) ^ 2949 = (2 ^ 200) ^ 14 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 149 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g1368337 : 1368337 ∈ P := S2 1368337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1368337 (by norm_num))
    have g8243 : 8243 ∈ P := S1 8243 (by norm_num) (by norm_num) (hnz (by norm_num)) 1368337 g1368337 (by norm_num)
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 8243 g8243 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2953) h  -- d = 2953: 5 | 59+1, 117119+1
    rw [show (2:ℕ) ^ 2953 = (2 ^ 200) ^ 14 * 2 ^ 153 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 153 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13820041 : 13820041 ∈ P := S2 13820041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13820041 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 13820041 g13820041 (by norm_num)
    have g117119 : 117119 ∈ P := S1 117119 (by norm_num) (by norm_num) (hnz (by norm_num)) 13820041 g13820041 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 117119 g117119 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2957) h  -- d = 2957: 19 | 398581+1, 151+1
    rw [show (2:ℕ) ^ 2957 = (2 ^ 200) ^ 14 * 2 ^ 157 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 157 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g70969 : 70969 ∈ P := S2 70969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 70969 (by norm_num))
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 70969 g70969 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 151 g151 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2965) h  -- d = 2965: 11 | 2^2965+1, 1187+1
    rw [show (2:ℕ) ^ 2965 = (2 ^ 200) ^ 14 * 2 ^ 165 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 165 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1187 : 1187 ∈ P := S2 1187 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1187 (by norm_num))
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 1187 g1187 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2969) h  -- d = 2969: 5 | 5939+1, 19+1
    rw [show (2:ℕ) ^ 2969 = (2 ^ 200) ^ 14 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5939 : 5939 ∈ P := S2 5939 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5939 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5939 g5939 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2995) h  -- d = 2995: 11 | 2^2995+1, 43+1
    rw [show (2:ℕ) ^ 2995 = (2 ^ 200) ^ 14 * 2 ^ 195 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 195 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g137771 : 137771 ∈ P := S2 137771 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 137771 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 137771 g137771 (by norm_num)
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 43 g43 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3005) h  -- d = 3005: 7 | 167+1, 144241+1
    rw [show (2:ℕ) ^ 3005 = (2 ^ 200) ^ 15 * 2 ^ 5 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 5 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6011 : 6011 ∈ P := S2 6011 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6011 (by norm_num))
    have g167 : 167 ∈ P := S1 167 (by norm_num) (by norm_num) (hnz (by norm_num)) 6011 g6011 (by norm_num)
    have g288481 : 288481 ∈ P := S2 288481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 288481 (by norm_num))
    have g144241 : 144241 ∈ P := S1 144241 (by norm_num) (by norm_num) (hnz (by norm_num)) 288481 g288481 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 167 g167 144241 g144241 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3037) h  -- d = 3037: 7 | 48593+1, 2599673+1
    rw [show (2:ℕ) ^ 3037 = (2 ^ 200) ^ 15 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 37 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g48593 : 48593 ∈ P := S2 48593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48593 (by norm_num))
    have g2599673 : 2599673 ∈ P := S2 2599673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2599673 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 48593 g48593 2599673 g2599673 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3061) h  -- d = 3061: 5 | 9839+1, 19+1
    rw [show (2:ℕ) ^ 3061 = (2 ^ 200) ^ 15 * 2 ^ 61 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 61 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g275491 : 275491 ∈ P := S2 275491 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 275491 (by norm_num))
    have g9839 : 9839 ∈ P := S1 9839 (by norm_num) (by norm_num) (hnz (by norm_num)) 275491 g275491 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 9839 g9839 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3065) h  -- d = 3065: 5 | 29+1, 229+1
    rw [show (2:ℕ) ^ 3065 = (2 ^ 200) ^ 15 * 2 ^ 65 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 65 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g79691 : 79691 ∈ P := S2 79691 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 79691 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 79691 g79691 (by norm_num)
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 79691 g79691 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3067) h  -- d = 3067: 7 | 12781+1, 83+1
    rw [show (2:ℕ) ^ 3067 = (2 ^ 200) ^ 15 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 67 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21395393 : 21395393 ∈ P := S2 21395393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21395393 (by norm_num))
    have g12781 : 12781 ∈ P := S1 12781 (by norm_num) (by norm_num) (hnz (by norm_num)) 21395393 g21395393 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 12781 g12781 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 12781 g12781 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3089) h  -- d = 3089: 5^2 | 199+1
    rw [show (2:ℕ) ^ 3089 = (2 ^ 200) ^ 15 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 89 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2001673 : 2001673 ∈ P := S2 2001673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2001673 (by norm_num))
    have g397 : 397 ∈ P := S1 397 (by norm_num) (by norm_num) (hnz (by norm_num)) 2001673 g2001673 (by norm_num)
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 397 g397 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3093) h  -- d = 3093: 17 | 398581+1, 2447+1
    rw [show (2:ℕ) ^ 3093 = (2 ^ 200) ^ 15 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g773251 : 773251 ∈ P := S2 773251 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 773251 (by norm_num))
    have g2447 : 2447 ∈ P := S1 2447 (by norm_num) (by norm_num) (hnz (by norm_num)) 773251 g773251 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 2447 g2447 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3101) h  -- d = 3101: 11 | 43+1, 6203+1
    rw [show (2:ℕ) ^ 3101 = (2 ^ 200) ^ 15 * 2 ^ 101 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 101 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43 : 43 ∈ P := S2 43 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43 (by norm_num))
    have g6203 : 6203 ∈ P := S2 6203 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6203 (by norm_num))
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 6203 g6203 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3121) h  -- d = 3121: 53^2 | 56179+1
    rw [show (2:ℕ) ^ 3121 = (2 ^ 200) ^ 15 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 121 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g56179 : 56179 ∈ P := S2 56179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 56179 (by norm_num))
    exact S6 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 56179 g56179 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3137) h  -- d = 3137: 13^2 | 6421+1
    rw [show (2:ℕ) ^ 3137 = (2 ^ 200) ^ 15 * 2 ^ 137 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 137 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26582939 : 26582939 ∈ P := S2 26582939 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26582939 (by norm_num))
    have g6421 : 6421 ∈ P := S1 6421 (by norm_num) (by norm_num) (hnz (by norm_num)) 26582939 g26582939 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 6421 g6421 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3167) h  -- d = 3167: 5 | 1596169+1, 19+1
    rw [show (2:ℕ) ^ 3167 = (2 ^ 200) ^ 15 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1596169 : 1596169 ∈ P := S2 1596169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1596169 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1596169 g1596169 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3169) h  -- d = 3169: 5 | 5171809+1, 19+1
    rw [show (2:ℕ) ^ 3169 = (2 ^ 200) ^ 15 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5171809 : 5171809 ∈ P := S2 5171809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5171809 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5171809 g5171809 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3189) h  -- d = 3189: 5 | 6379+1, 29+1
    rw [show (2:ℕ) ^ 3189 = (2 ^ 200) ^ 15 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 189 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6379 : 6379 ∈ P := S2 6379 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6379 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 6379 g6379 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6379 g6379 29 g29 (by norm_num) (by norm_num)) (by norm_num)

theorem mo1_c9 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({3191, 3203, 3209, 3215, 3217, 3221, 3241, 3253, 3273, 3307, 3323, 3329, 3331, 3347, 3361, 3365, 3369, 3371, 3373, 3389} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3191) h  -- d = 3191: 17 | 3624977+1, 398581+1
    rw [show (2:ℕ) ^ 3191 = (2 ^ 200) ^ 15 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 191 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3624977 : 3624977 ∈ P := S2 3624977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3624977 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 3624977 g3624977 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3203) h  -- d = 3203: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 3203 = (2 ^ 200) ^ 16 * 2 ^ 3 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 3 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g44843 : 44843 ∈ P := S2 44843 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44843 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 44843 g44843 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3209) h  -- d = 3209: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 3209 = (2 ^ 200) ^ 16 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25673 : 25673 ∈ P := S2 25673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25673 (by norm_num))
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 25673 g25673 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3215) h  -- d = 3215: 19 | 398581+1, 151+1
    rw [show (2:ℕ) ^ 3215 = (2 ^ 200) ^ 16 * 2 ^ 15 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 15 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g154321 : 154321 ∈ P := S2 154321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 154321 (by norm_num))
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 154321 g154321 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 151 g151 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3217) h  -- d = 3217: 19 | 398581+1, 569+1
    rw [show (2:ℕ) ^ 3217 = (2 ^ 200) ^ 16 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 17 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g7489177 : 7489177 ∈ P := S2 7489177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7489177 (by norm_num))
    have g569 : 569 ∈ P := S1 569 (by norm_num) (by norm_num) (hnz (by norm_num)) 7489177 g7489177 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 569 g569 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3221) h  -- d = 3221: 7 | 1091+1, 13+1
    rw [show (2:ℕ) ^ 3221 = (2 ^ 200) ^ 16 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g135283 : 135283 ∈ P := S2 135283 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 135283 (by norm_num))
    have g1091 : 1091 ∈ P := S1 1091 (by norm_num) (by norm_num) (hnz (by norm_num)) 135283 g135283 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1091 g1091 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1091 g1091 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3241) h  -- d = 3241: 17 | 10377683+1, 398581+1
    rw [show (2:ℕ) ^ 3241 = (2 ^ 200) ^ 16 * 2 ^ 41 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 41 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10377683 : 10377683 ∈ P := S2 10377683 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10377683 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 10377683 g10377683 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3253) h  -- d = 3253: 5 | 7229+1, 117109+1
    rw [show (2:ℕ) ^ 3253 = (2 ^ 200) ^ 16 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 53 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g130121 : 130121 ∈ P := S2 130121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 130121 (by norm_num))
    have g7229 : 7229 ∈ P := S1 7229 (by norm_num) (by norm_num) (hnz (by norm_num)) 130121 g130121 (by norm_num)
    have g234217 : 234217 ∈ P := S2 234217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 234217 (by norm_num))
    have g117109 : 117109 ∈ P := S1 117109 (by norm_num) (by norm_num) (hnz (by norm_num)) 234217 g234217 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7229 g7229 117109 g117109 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3273) h  -- d = 3273: 7 | 1637+1, 13+1
    rw [show (2:ℕ) ^ 3273 = (2 ^ 200) ^ 16 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 73 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6547 : 6547 ∈ P := S2 6547 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6547 (by norm_num))
    have g1637 : 1637 ∈ P := S1 1637 (by norm_num) (by norm_num) (hnz (by norm_num)) 6547 g6547 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1637 g1637 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1637 g1637 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3307) h  -- d = 3307: 11^2 | 19843+1
    rw [show (2:ℕ) ^ 3307 = (2 ^ 200) ^ 16 * 2 ^ 107 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 107 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19843 : 19843 ∈ P := S2 19843 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19843 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 19843 g19843 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3323) h  -- d = 3323: 5 | 19+1, 139+1
    rw [show (2:ℕ) ^ 3323 = (2 ^ 200) ^ 16 * 2 ^ 123 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 123 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g46523 : 46523 ∈ P := S2 46523 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 46523 (by norm_num))
    have g3877 : 3877 ∈ P := S1 3877 (by norm_num) (by norm_num) (hnz (by norm_num)) 46523 g46523 (by norm_num)
    have g277 : 277 ∈ P := S1 277 (by norm_num) (by norm_num) (hnz (by norm_num)) 3877 g3877 (by norm_num)
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 277 g277 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 139 g139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3329) h  -- d = 3329: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 3329 = (2 ^ 200) ^ 16 * 2 ^ 129 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 129 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g6659 : 6659 ∈ P := S2 6659 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6659 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 6659 g6659 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3331) h  -- d = 3331: 5 | 20219+1, 19+1
    rw [show (2:ℕ) ^ 3331 = (2 ^ 200) ^ 16 * 2 ^ 131 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 131 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15609067 : 15609067 ∈ P := S2 15609067 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15609067 (by norm_num))
    have g20219 : 20219 ∈ P := S1 20219 (by norm_num) (by norm_num) (hnz (by norm_num)) 15609067 g15609067 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 20219 g20219 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3347) h  -- d = 3347: 5 | 4197139+1, 19+1
    rw [show (2:ℕ) ^ 3347 = (2 ^ 200) ^ 16 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4197139 : 4197139 ∈ P := S2 4197139 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4197139 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4197139 g4197139 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3361) h  -- d = 3361: 7 | 83+1, 13+1
    rw [show (2:ℕ) ^ 3361 = (2 ^ 200) ^ 16 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 161 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g53777 : 53777 ∈ P := S2 53777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 53777 (by norm_num))
    have g8963 : 8963 ∈ P := S1 8963 (by norm_num) (by norm_num) (hnz (by norm_num)) 53777 g53777 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 8963 g8963 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3365) h  -- d = 3365: 17 | 464371+1, 398581+1
    rw [show (2:ℕ) ^ 3365 = (2 ^ 200) ^ 16 * 2 ^ 165 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 165 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g464371 : 464371 ∈ P := S2 464371 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 464371 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 464371 g464371 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3369) h  -- d = 3369: 7^2 | 293+1
    rw [show (2:ℕ) ^ 3369 = (2 ^ 200) ^ 16 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26953 : 26953 ∈ P := S2 26953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26953 (by norm_num))
    have g13477 : 13477 ∈ P := S1 13477 (by norm_num) (by norm_num) (hnz (by norm_num)) 26953 g26953 (by norm_num)
    have g293 : 293 ∈ P := S1 293 (by norm_num) (by norm_num) (hnz (by norm_num)) 13477 g13477 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 293 g293 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3371) h  -- d = 3371: 29^2 | 809041+1
    rw [show (2:ℕ) ^ 3371 = (2 ^ 200) ^ 16 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 171 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1618081 : 1618081 ∈ P := S2 1618081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1618081 (by norm_num))
    have g809041 : 809041 ∈ P := S1 809041 (by norm_num) (by norm_num) (hnz (by norm_num)) 1618081 g1618081 (by norm_num)
    exact S6 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 809041 g809041 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3373) h  -- d = 3373: 7 | 181+1, 2059217+1
    rw [show (2:ℕ) ^ 3373 = (2 ^ 200) ^ 16 * 2 ^ 173 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 173 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g647617 : 647617 ∈ P := S2 647617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 647617 (by norm_num))
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 647617 g647617 (by norm_num)
    have g8236867 : 8236867 ∈ P := S2 8236867 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8236867 (by norm_num))
    have g2059217 : 2059217 ∈ P := S1 2059217 (by norm_num) (by norm_num) (hnz (by norm_num)) 8236867 g8236867 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 2059217 g2059217 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3389) h  -- d = 3389: 7^2 | 2365523+1
    rw [show (2:ℕ) ^ 3389 = (2 ^ 200) ^ 16 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 189 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2365523 : 2365523 ∈ P := S2 2365523 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2365523 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2365523 g2365523 (by norm_num)

theorem mo1_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ (({419, 421, 433, 439, 449, 461, 467, 479, 499, 509, 523, 541, 557, 569, 577, 587, 607, 617, 631, 641, 647, 653, 659, 661, 677} : Finset ℕ) ∪
      ({683, 719, 727, 743, 751, 769, 773, 787, 797, 807, 809, 821, 823, 853, 859, 877, 881, 883, 887, 911, 919, 929, 937, 941, 947} : Finset ℕ) ∪
      ({967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181, 1193, 1201, 1223, 1227, 1229, 1237, 1249, 1277} : Finset ℕ) ∪
      ({1279, 1283, 1289, 1293, 1307, 1319, 1327, 1329, 1345, 1361, 1367, 1399, 1409, 1427, 1439, 1451, 1461, 1481, 1483, 1487, 1493, 1499, 1509, 1511, 1523} : Finset ℕ) ∪
      ({1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1713, 1721, 1733, 1759, 1765, 1779, 1789, 1797, 1803, 1823, 1839, 1857} : Finset ℕ) ∪
      ({1871, 1889, 1915, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2045, 2069, 2081, 2099, 2103, 2129, 2141, 2153, 2155, 2199, 2203, 2215, 2217, 2221} : Finset ℕ) ∪
      ({2237, 2239, 2243, 2251, 2269, 2271, 2273, 2285, 2293, 2333, 2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399, 2435, 2441, 2447, 2455, 2471, 2477} : Finset ℕ) ∪
      ({2503, 2517, 2543, 2549, 2551, 2571, 2579, 2589, 2593, 2605, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2721, 2735, 2741, 2753, 2767, 2819, 2837} : Finset ℕ) ∪
      ({2851, 2855, 2863, 2903, 2927, 2939, 2949, 2953, 2957, 2965, 2969, 2995, 3005, 3037, 3061, 3065, 3067, 3089, 3093, 3101, 3121, 3137, 3167, 3169, 3189} : Finset ℕ) ∪
      ({3191, 3203, 3209, 3215, 3217, 3221, 3241, 3253, 3273, 3307, 3323, 3329, 3331, 3347, 3361, 3365, 3369, 3371, 3373, 3389} : Finset ℕ)),
      m % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact mo1_c0 hP h3P E d h
  · exact mo1_c1 hP h3P E d h
  · exact mo1_c2 hP h3P E d h
  · exact mo1_c3 hP h3P E d h
  · exact mo1_c4 hP h3P E d h
  · exact mo1_c5 hP h3P E d h
  · exact mo1_c6 hP h3P E d h
  · exact mo1_c7 hP h3P E d h
  · exact mo1_c8 hP h3P E d h
  · exact mo1_c9 hP h3P E d h

-- Section 2. The step.
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he b2 b3 hf b5 b6 => ?_⟩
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
  have t1 := mo1_sieve hP h3P E
  rw [ha] at t1
  have hsub : ∀ k ∈ ({419, 421, 433, 439, 449, 461, 467, 479, 499, 509, 523, 541, 557, 569, 577, 587, 607, 617, 631, 641, 647, 653, 659, 661, 677, 683, 719, 727, 743, 751, 769, 773, 787, 797, 807, 809, 821, 823, 853, 859} ∪
      {877, 881, 883, 887, 911, 919, 929, 937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181, 1193, 1201, 1223, 1227, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1293, 1307} ∪
      {1319, 1327, 1329, 1345, 1361, 1367, 1399, 1409, 1427, 1439, 1451, 1461, 1481, 1483, 1487, 1493, 1499, 1509, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1713, 1721, 1733, 1759, 1765, 1779, 1789} ∪
      {1797, 1803, 1823, 1839, 1857, 1871, 1889, 1915, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2045, 2069, 2081, 2099, 2103, 2129, 2141, 2153, 2155, 2199, 2203, 2215, 2217, 2221, 2237, 2239, 2243, 2251, 2269, 2271, 2273, 2285, 2293, 2333} ∪
      {2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399, 2435, 2441, 2447, 2455, 2471, 2477, 2503, 2517, 2543, 2549, 2551, 2571, 2579, 2589, 2593, 2605, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2721, 2735, 2741, 2753, 2767, 2819, 2837} ∪
      {2851, 2855, 2863, 2903, 2927, 2939, 2949, 2953, 2957, 2965, 2969, 2995, 3005, 3037, 3061, 3065, 3067, 3089, 3093, 3101, 3121, 3137, 3167, 3169, 3189, 3191, 3203, 3209, 3215, 3217, 3221, 3241, 3253, 3273, 3307, 3323, 3329, 3331, 3347, 3361} ∪
      {3365, 3369, 3371, 3373, 3389} : Finset ℕ),
      1 * k ∈ (({419, 421, 433, 439, 449, 461, 467, 479, 499, 509, 523, 541, 557, 569, 577, 587, 607, 617, 631, 641, 647, 653, 659, 661, 677} : Finset ℕ) ∪
      ({683, 719, 727, 743, 751, 769, 773, 787, 797, 807, 809, 821, 823, 853, 859, 877, 881, 883, 887, 911, 919, 929, 937, 941, 947} : Finset ℕ) ∪
      ({967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181, 1193, 1201, 1223, 1227, 1229, 1237, 1249, 1277} : Finset ℕ) ∪
      ({1279, 1283, 1289, 1293, 1307, 1319, 1327, 1329, 1345, 1361, 1367, 1399, 1409, 1427, 1439, 1451, 1461, 1481, 1483, 1487, 1493, 1499, 1509, 1511, 1523} : Finset ℕ) ∪
      ({1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1713, 1721, 1733, 1759, 1765, 1779, 1789, 1797, 1803, 1823, 1839, 1857} : Finset ℕ) ∪
      ({1871, 1889, 1915, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2045, 2069, 2081, 2099, 2103, 2129, 2141, 2153, 2155, 2199, 2203, 2215, 2217, 2221} : Finset ℕ) ∪
      ({2237, 2239, 2243, 2251, 2269, 2271, 2273, 2285, 2293, 2333, 2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399, 2435, 2441, 2447, 2455, 2471, 2477} : Finset ℕ) ∪
      ({2503, 2517, 2543, 2549, 2551, 2571, 2579, 2589, 2593, 2605, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2721, 2735, 2741, 2753, 2767, 2819, 2837} : Finset ℕ) ∪
      ({2851, 2855, 2863, 2903, 2927, 2939, 2949, 2953, 2957, 2965, 2969, 2995, 3005, 3037, 3061, 3065, 3067, 3089, 3093, 3101, 3121, 3137, 3167, 3169, 3189} : Finset ℕ) ∪
      ({3191, 3203, 3209, 3215, 3217, 3221, 3241, 3253, 3273, 3307, 3323, 3329, 3331, 3347, 3361, 3365, 3369, 3371, 3373, 3389} : Finset ℕ)) := by decide +kernel
  have hK : ∀ k ∈ ({419, 421, 433, 439, 449, 461, 467, 479, 499, 509, 523, 541, 557, 569, 577, 587, 607, 617, 631, 641, 647, 653, 659, 661, 677, 683, 719, 727, 743, 751, 769, 773, 787, 797, 807, 809, 821, 823, 853, 859} ∪
      {877, 881, 883, 887, 911, 919, 929, 937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181, 1193, 1201, 1223, 1227, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1293, 1307} ∪
      {1319, 1327, 1329, 1345, 1361, 1367, 1399, 1409, 1427, 1439, 1451, 1461, 1481, 1483, 1487, 1493, 1499, 1509, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1713, 1721, 1733, 1759, 1765, 1779, 1789} ∪
      {1797, 1803, 1823, 1839, 1857, 1871, 1889, 1915, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2045, 2069, 2081, 2099, 2103, 2129, 2141, 2153, 2155, 2199, 2203, 2215, 2217, 2221, 2237, 2239, 2243, 2251, 2269, 2271, 2273, 2285, 2293, 2333} ∪
      {2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399, 2435, 2441, 2447, 2455, 2471, 2477, 2503, 2517, 2543, 2549, 2551, 2571, 2579, 2589, 2593, 2605, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2721, 2735, 2741, 2753, 2767, 2819, 2837} ∪
      {2851, 2855, 2863, 2903, 2927, 2939, 2949, 2953, 2957, 2965, 2969, 2995, 3005, 3037, 3061, 3065, 3067, 3089, 3093, 3101, 3121, 3137, 3167, 3169, 3189, 3191, 3203, 3209, 3215, 3217, 3221, 3241, 3253, 3273, 3307, 3323, 3329, 3331, 3347, 3361} ∪
      {3365, 3369, 3371, 3373, 3389} : Finset ℕ),
      padicValNat 2 n % (2 * k) ≠ 1 * k := fun k hk => by
    have := t1 _ (hsub k hk)
    rwa [show 2 * (1 * k) = 2 * k by ring] at this
  by_cases hc : padicValNat 2 n % 802 = 401
  · exact (h1 n h hiff he b2 b3 hf hc hK b5 b6).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 hf hc hK b5 b6).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1
