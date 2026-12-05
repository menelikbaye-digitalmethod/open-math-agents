import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R2.H1.R1
-- Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R2
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 11, a = padicValNat 2 n is odd, a >= 262, and a avoids the classes excluded there)
-- by whether a = padicValNat 2 n is an odd multiple of 409 (the smallest class d = 1 mod 2 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^11 + 1) prod (p + 1) = 2^(a+1) 3^11 prod p over the simple primes p.
-- Since a = 1 mod 2, only classes d = 1 mod 2 matter. The new classes d = 1k beyond the parent's range
-- 400 are listed as k in the hypotheses below (a mod 2k <> 1k).
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   zf5c_sieve: a is no odd multiple of any of 194 new values d = 1 mod 2, 419 <= d <= 3923,
--   none of them an odd multiple of a class d <= 400 excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^11 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in a prime with two sources (127), a prime dividing both 2^d+1 and some p+1 (2), a square dividing some p+1 (58), a prime dividing both 3^11+1 and some p+1 (7).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the new classes give every k listed (checked by decide +kernel), then the case split.
--
-- H1 (OPEN): a mod 818 = 409.   H2 (OPEN): a mod 818 <> 409.
-- Both keep all parent conditions except the parent's list of k (classes 1k up to 991), which is dropped
-- to make room: those classes follow from the other conditions by the parent file's sieve (its sieve lemma),
-- so a proof of H1 or H2 can recover them with no hypothesis. The new classes below are disjoint from them.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2 hiding H1 H2 main

-- H1: a is bounded when a mod 818 = 409.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 →
    409 ≤ padicValNat 2 n →
    (∀ q, q.Prime → q ∣ padicValNat 2 n → 409 ≤ q) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 818 = 409 →
    (∀ k ∈ ({419, 421, 433, 449, 617, 631, 751, 853, 883, 911, 937, 977, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181, 1193, 1223, 1227, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1307, 1319, 1327, 1361, 1367} ∪
      {1399, 1427, 1439, 1451, 1481, 1483, 1487, 1493, 1499, 1509, 1511, 1523, 1559, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1721, 1733, 1759, 1789, 1823, 1839, 1857, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029} ∪
      {2045, 2069, 2081, 2099, 2103, 2129, 2141, 2153, 2203, 2217, 2221, 2237, 2239, 2243, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2381, 2383, 2393, 2399, 2441, 2447, 2477, 2503, 2543, 2549, 2579, 2589, 2609, 2647, 2689, 2693, 2699, 2707} ∪
      {2711, 2719, 2741, 2753, 2819, 2837, 2851, 2863, 2903, 2927, 2939, 2949, 2953, 2957, 3037, 3061, 3065, 3067, 3089, 3093, 3121, 3137, 3167, 3169, 3189, 3191, 3203, 3209, 3217, 3221, 3253, 3273, 3307, 3323, 3329, 3331, 3347, 3361, 3369, 3371} ∪
      {3373, 3389, 3413, 3449, 3457, 3489, 3491, 3505, 3511, 3521, 3533, 3547, 3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673, 3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923} : Finset ℕ),
      padicValNat 2 n % (2 * k) ≠ 1 * k) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 5) →
    ¬ 3 ∣ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n →
    ¬ 7 ∣ padicValNat 2 n →
    ¬ 11 ∣ padicValNat 2 n →
    ¬ 13 ∣ padicValNat 2 n →
    (∀ p ∈ ({5, 7, 11, 17, 19, 67, 83, 331, 661} : Finset ℕ), p ∣ n) →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 818 <> 409.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 →
    409 ≤ padicValNat 2 n →
    (∀ q, q.Prime → q ∣ padicValNat 2 n → 409 ≤ q) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 818 ≠ 409 →
    (∀ k ∈ ({419, 421, 433, 449, 617, 631, 751, 853, 883, 911, 937, 977, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181, 1193, 1223, 1227, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1307, 1319, 1327, 1361, 1367} ∪
      {1399, 1427, 1439, 1451, 1481, 1483, 1487, 1493, 1499, 1509, 1511, 1523, 1559, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1721, 1733, 1759, 1789, 1823, 1839, 1857, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029} ∪
      {2045, 2069, 2081, 2099, 2103, 2129, 2141, 2153, 2203, 2217, 2221, 2237, 2239, 2243, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2381, 2383, 2393, 2399, 2441, 2447, 2477, 2503, 2543, 2549, 2579, 2589, 2609, 2647, 2689, 2693, 2699, 2707} ∪
      {2711, 2719, 2741, 2753, 2819, 2837, 2851, 2863, 2903, 2927, 2939, 2949, 2953, 2957, 3037, 3061, 3065, 3067, 3089, 3093, 3121, 3137, 3167, 3169, 3189, 3191, 3203, 3209, 3217, 3221, 3253, 3273, 3307, 3323, 3329, 3331, 3347, 3361, 3369, 3371} ∪
      {3373, 3389, 3413, 3449, 3457, 3489, 3491, 3505, 3511, 3521, 3533, 3547, 3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673, 3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923} : Finset ℕ),
      padicValNat 2 n % (2 * k) ≠ 1 * k) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 5) →
    ¬ 3 ∣ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n →
    ¬ 7 ∣ padicValNat 2 n →
    ¬ 11 ∣ padicValNat 2 n →
    ¬ 13 ∣ padicValNat 2 n →
    (∀ p ∈ ({5, 7, 11, 17, 19, 67, 83, 331, 661} : Finset ℕ), p ∣ n) →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem zf5c_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({419, 421, 433, 449, 617, 631, 751, 853, 883, 911, 937, 977, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 419) h  -- d = 419: 7 | 41+1, 83+1
    rw [show (2:ℕ) ^ 419 = (2 ^ 200) ^ 2 * 2 ^ 19 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 19 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5867 : 5867 ∈ P := S2 5867 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5867 (by norm_num))
    have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 5867 g5867 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 421) h  -- d = 421: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 421 = (2 ^ 200) ^ 2 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4211 : 4211 ∈ P := S2 4211 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4211 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 4211 g4211 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 433) h  -- d = 433: 5 | 19979+1, 19+1
    rw [show (2:ℕ) ^ 433 = (2 ^ 200) ^ 2 * 2 ^ 33 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 33 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2837017 : 2837017 ∈ P := S2 2837017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2837017 (by norm_num))
    have g19979 : 19979 ∈ P := S1 19979 (by norm_num) (by norm_num) (hnz (by norm_num)) 2837017 g2837017 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 19979 g19979 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19979 g19979 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 449) h  -- d = 449: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 449 = (2 ^ 200) ^ 2 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 49 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4332851 : 4332851 ∈ P := S2 4332851 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4332851 (by norm_num))
    have g311 : 311 ∈ P := S1 311 (by norm_num) (by norm_num) (hnz (by norm_num)) 4332851 g4332851 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 311 g311 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 617) h  -- d = 617: 7 | 83+1, 13+1
    rw [show (2:ℕ) ^ 617 = (2 ^ 200) ^ 3 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 17 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    have g4937 : 4937 ∈ P := S2 4937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4937 (by norm_num))
    have g823 : 823 ∈ P := S1 823 (by norm_num) (by norm_num) (hnz (by norm_num)) 4937 g4937 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 823 g823 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 631) h  -- d = 631: 5 | 8309009+1, 2689+1
    rw [show (2:ℕ) ^ 631 = (2 ^ 200) ^ 3 * 2 ^ 31 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 31 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8309009 : 8309009 ∈ P := S2 8309009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8309009 (by norm_num))
    have g2689 : 2689 ∈ P := S1 2689 (by norm_num) (by norm_num) (hnz (by norm_num)) 8309009 g8309009 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8309009 g8309009 2689 g2689 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 751) h  -- d = 751: 11 | 274867+1, 6247+1
    rw [show (2:ℕ) ^ 751 = (2 ^ 200) ^ 3 * 2 ^ 151 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 151 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g274867 : 274867 ∈ P := S2 274867 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 274867 (by norm_num))
    have g6247 : 6247 ∈ P := S1 6247 (by norm_num) (by norm_num) (hnz (by norm_num)) 274867 g274867 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 274867 g274867 6247 g6247 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 853) h  -- d = 853: 17 | 67+1, 101+1
    rw [show (2:ℕ) ^ 853 = (2 ^ 200) ^ 4 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 53 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g2465171 : 2465171 ∈ P := S2 2465171 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2465171 (by norm_num))
    have g68477 : 68477 ∈ P := S1 68477 (by norm_num) (by norm_num) (hnz (by norm_num)) 2465171 g2465171 (by norm_num)
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 68477 g68477 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 883) h  -- d = 883: 7 | 294923+1, 10597+1
    rw [show (2:ℕ) ^ 883 = (2 ^ 200) ^ 4 * 2 ^ 83 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 83 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g294923 : 294923 ∈ P := S2 294923 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 294923 (by norm_num))
    have g21193 : 21193 ∈ P := S2 21193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21193 (by norm_num))
    have g10597 : 10597 ∈ P := S1 10597 (by norm_num) (by norm_num) (hnz (by norm_num)) 21193 g21193 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 294923 g294923 10597 g10597 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 911) h  -- d = 911: 7 | 83+1, 41+1
    rw [show (2:ℕ) ^ 911 = (2 ^ 200) ^ 4 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 111 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    have g830833 : 830833 ∈ P := S2 830833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 830833 (by norm_num))
    have g3271 : 3271 ∈ P := S1 3271 (by norm_num) (by norm_num) (hnz (by norm_num)) 830833 g830833 (by norm_num)
    have g409 : 409 ∈ P := S1 409 (by norm_num) (by norm_num) (hnz (by norm_num)) 3271 g3271 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 409 g409 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 937) h  -- d = 937: 5 | 20795779+1, 40172939+1
    rw [show (2:ℕ) ^ 937 = (2 ^ 200) ^ 4 * 2 ^ 137 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 137 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20795779 : 20795779 ∈ P := S2 20795779 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20795779 (by norm_num))
    have g40172939 : 40172939 ∈ P := S2 40172939 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40172939 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 20795779 g20795779 40172939 g40172939 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 977) h  -- d = 977: 7 | 83+1, 41+1
    rw [show (2:ℕ) ^ 977 = (2 ^ 200) ^ 4 * 2 ^ 177 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 177 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    have g7817 : 7817 ∈ P := S2 7817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7817 (by norm_num))
    have g1303 : 1303 ∈ P := S1 1303 (by norm_num) (by norm_num) (hnz (by norm_num)) 7817 g7817 (by norm_num)
    have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 1303 g1303 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 997) h  -- d = 997: 7 | 27557081+1, 853+1
    rw [show (2:ℕ) ^ 997 = (2 ^ 200) ^ 4 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 197 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27557081 : 27557081 ∈ P := S2 27557081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27557081 (by norm_num))
    have g614153 : 614153 ∈ P := S2 614153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 614153 (by norm_num))
    have g102359 : 102359 ∈ P := S1 102359 (by norm_num) (by norm_num) (hnz (by norm_num)) 614153 g614153 (by norm_num)
    have g853 : 853 ∈ P := S1 853 (by norm_num) (by norm_num) (hnz (by norm_num)) 102359 g102359 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 27557081 g27557081 853 g853 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1021) h  -- d = 1021: 5 | 18379+1, 919+1
    rw [show (2:ℕ) ^ 1021 = (2 ^ 200) ^ 5 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18379 : 18379 ∈ P := S2 18379 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18379 (by norm_num))
    have g919 : 919 ∈ P := S1 919 (by norm_num) (by norm_num) (hnz (by norm_num)) 18379 g18379 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 18379 g18379 919 g919 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1039) h  -- d = 1039: 83 | 829+1, 331+1
    rw [show (2:ℕ) ^ 1039 = (2 ^ 200) ^ 5 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g155851 : 155851 ∈ P := S2 155851 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 155851 (by norm_num))
    have g829 : 829 ∈ P := S1 829 (by norm_num) (by norm_num) (hnz (by norm_num)) 155851 g155851 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    exact absurd (S3 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 829 g829 331 g331 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1103) h  -- d = 1103: 17 | 67+1, 271+1
    rw [show (2:ℕ) ^ 1103 = (2 ^ 200) ^ 5 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g227219 : 227219 ∈ P := S2 227219 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 227219 (by norm_num))
    have g541 : 541 ∈ P := S1 541 (by norm_num) (by norm_num) (hnz (by norm_num)) 227219 g227219 (by norm_num)
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 541 g541 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 271 g271 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1151) h  -- d = 1151: 7 | 307+1, 13+1
    rw [show (2:ℕ) ^ 1151 = (2 ^ 200) ^ 5 * 2 ^ 151 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 151 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9209 : 9209 ∈ P := S2 9209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9209 (by norm_num))
    have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 9209 g9209 (by norm_num)
    have g264731 : 264731 ∈ P := S2 264731 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 264731 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 264731 g264731 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 307 g307 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1153) h  -- d = 1153: 17 | 67+1, 101+1
    rw [show (2:ℕ) ^ 1153 = (2 ^ 200) ^ 5 * 2 ^ 153 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 153 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g27673 : 27673 ∈ P := S2 27673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27673 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 27673 g27673 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1171) h  -- d = 1171: 19 | 25763+1, 113+1
    rw [show (2:ℕ) ^ 1171 = (2 ^ 200) ^ 5 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 171 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25763 : 25763 ∈ P := S2 25763 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25763 (by norm_num))
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 25763 g25763 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 25763 g25763 113 g113 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1181) h  -- d = 1181: 19 | 59051+1, 37+1
    rw [show (2:ℕ) ^ 1181 = (2 ^ 200) ^ 5 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 181 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g59051 : 59051 ∈ P := S2 59051 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 59051 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 59051 g59051 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 59051 g59051 37 g37 (by norm_num) (by norm_num)) (by norm_num)

theorem zf5c_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({1193, 1223, 1227, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1307, 1319, 1327, 1361, 1367, 1399, 1427, 1439, 1451, 1481, 1483, 1487, 1493, 1499, 1509} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1193) h  -- d = 1193: 7^2 | 4507+1
    rw [show (2:ℕ) ^ 1193 = (2 ^ 200) ^ 5 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g324497 : 324497 ∈ P := S2 324497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 324497 (by norm_num))
    have g54083 : 54083 ∈ P := S1 54083 (by norm_num) (by norm_num) (hnz (by norm_num)) 324497 g324497 (by norm_num)
    have g4507 : 4507 ∈ P := S1 4507 (by norm_num) (by norm_num) (hnz (by norm_num)) 54083 g54083 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4507 g4507 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1223) h  -- d = 1223: 5 | 594379+1, 19+1
    rw [show (2:ℕ) ^ 1223 = (2 ^ 200) ^ 6 * 2 ^ 23 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 23 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g594379 : 594379 ∈ P := S2 594379 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 594379 (by norm_num))
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 594379 g594379 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 594379 g594379 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1227) h  -- d = 1227: 5^2 | 2422099+1
    rw [show (2:ℕ) ^ 1227 = (2 ^ 200) ^ 6 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 27 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2422099 : 2422099 ∈ P := S2 2422099 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2422099 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2422099 g2422099 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1229) h  -- d = 1229: 7 | 41+1, 83+1
    rw [show (2:ℕ) ^ 1229 = (2 ^ 200) ^ 6 * 2 ^ 29 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 29 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2459 : 2459 ∈ P := S2 2459 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2459 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 2459 g2459 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1237) h  -- d = 1237: 5^2 | 3299+1
    rw [show (2:ℕ) ^ 1237 = (2 ^ 200) ^ 6 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 37 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19793 : 19793 ∈ P := S2 19793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19793 (by norm_num))
    have g3299 : 3299 ∈ P := S1 3299 (by norm_num) (by norm_num) (hnz (by norm_num)) 19793 g19793 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3299 g3299 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1249) h  -- d = 1249: 5 | 3539+1, 59+1
    rw [show (2:ℕ) ^ 1249 = (2 ^ 200) ^ 6 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 49 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g42467 : 42467 ∈ P := S2 42467 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42467 (by norm_num))
    have g3539 : 3539 ∈ P := S1 3539 (by norm_num) (by norm_num) (hnz (by norm_num)) 42467 g42467 (by norm_num)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 3539 g3539 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3539 g3539 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1277) h  -- d = 1277: 17 | 888793+1, 67+1
    rw [show (2:ℕ) ^ 1277 = (2 ^ 200) ^ 6 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g888793 : 888793 ∈ P := S2 888793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 888793 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 888793 g888793 67 g67 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1307) h  -- d = 1307: 7 | 10457+1, 83+1
    rw [show (2:ℕ) ^ 1307 = (2 ^ 200) ^ 6 * 2 ^ 107 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 107 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10457 : 10457 ∈ P := S2 10457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10457 (by norm_num))
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 10457 g10457 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 10457 g10457 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1319) h  -- d = 1319: 83 | 5571457+1, 331+1
    rw [show (2:ℕ) ^ 1319 = (2 ^ 200) ^ 6 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 119 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11142913 : 11142913 ∈ P := S2 11142913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11142913 (by norm_num))
    have g5571457 : 5571457 ∈ P := S1 5571457 (by norm_num) (by norm_num) (hnz (by norm_num)) 11142913 g11142913 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    exact absurd (S3 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 5571457 g5571457 331 g331 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1327) h  -- d = 1327: 7 | 181+1, 13+1
    rw [show (2:ℕ) ^ 1327 = (2 ^ 200) ^ 6 * 2 ^ 127 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 127 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7963 : 7963 ∈ P := S2 7963 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7963 (by norm_num))
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 7963 g7963 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1361) h  -- d = 1361: 11^2 | 10889+1
    rw [show (2:ℕ) ^ 1361 = (2 ^ 200) ^ 6 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 161 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10889 : 10889 ∈ P := S2 10889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10889 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 10889 g10889 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1367) h  -- d = 1367: 5 | 688969+1, 29+1
    rw [show (2:ℕ) ^ 1367 = (2 ^ 200) ^ 6 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g688969 : 688969 ∈ P := S2 688969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 688969 (by norm_num))
    have g68897 : 68897 ∈ P := S1 68897 (by norm_num) (by norm_num) (hnz (by norm_num)) 688969 g688969 (by norm_num)
    have g11483 : 11483 ∈ P := S1 11483 (by norm_num) (by norm_num) (hnz (by norm_num)) 68897 g68897 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 11483 g11483 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 688969 g688969 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1399) h  -- d = 1399: 7 | 13+1, 41+1
    rw [show (2:ℕ) ^ 1399 = (2 ^ 200) ^ 6 * 2 ^ 199 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 199 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33577 : 33577 ∈ P := S2 33577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33577 (by norm_num))
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 33577 g33577 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 33577 g33577 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1451) h  -- d = 1451: 7 | 8707+1, 13+1
    rw [show (2:ℕ) ^ 1451 = (2 ^ 200) ^ 7 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8707 : 8707 ∈ P := S2 8707 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8707 (by norm_num))
    have g311 : 311 ∈ P := S1 311 (by norm_num) (by norm_num) (hnz (by norm_num)) 8707 g8707 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 311 g311 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 8707 g8707 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1481) h  -- d = 1481: 5 | 145139+1, 19+1
    rw [show (2:ℕ) ^ 1481 = (2 ^ 200) ^ 7 * 2 ^ 81 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 81 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g145139 : 145139 ∈ P := S2 145139 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 145139 (by norm_num))
    have g2963 : 2963 ∈ P := S2 2963 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2963 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2963 g2963 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 145139 g145139 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1483) h  -- d = 1483: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 1483 = (2 ^ 200) ^ 7 * 2 ^ 83 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 83 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g31994243 : 31994243 ∈ P := S2 31994243 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31994243 (by norm_num))
    have g296243 : 296243 ∈ P := S1 296243 (by norm_num) (by norm_num) (hnz (by norm_num)) 31994243 g31994243 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 296243 g296243 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1487) h  -- d = 1487: 17 | 5112307+1, 67+1
    rw [show (2:ℕ) ^ 1487 = (2 ^ 200) ^ 7 * 2 ^ 87 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 87 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5112307 : 5112307 ∈ P := S2 5112307 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5112307 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 5112307 g5112307 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1493) h  -- d = 1493: 5^2 | 391249+1
    rw [show (2:ℕ) ^ 1493 = (2 ^ 200) ^ 7 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14084963 : 14084963 ∈ P := S2 14084963 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14084963 (by norm_num))
    have g391249 : 391249 ∈ P := S1 391249 (by norm_num) (by norm_num) (hnz (by norm_num)) 14084963 g14084963 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 391249 g391249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1499) h  -- d = 1499: 17 | 67+1, 2447+1
    rw [show (2:ℕ) ^ 1499 = (2 ^ 200) ^ 7 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g2143571 : 2143571 ∈ P := S2 2143571 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2143571 (by norm_num))
    have g2447 : 2447 ∈ P := S1 2447 (by norm_num) (by norm_num) (hnz (by norm_num)) 2143571 g2143571 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 2447 g2447 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1509) h  -- d = 1509: 7^2 | 20127043+1
    rw [show (2:ℕ) ^ 1509 = (2 ^ 200) ^ 7 * 2 ^ 109 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 109 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20127043 : 20127043 ∈ P := S2 20127043 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20127043 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 20127043 g20127043 (by norm_num)

theorem zf5c_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({1511, 1523, 1559, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1721, 1733, 1759, 1789, 1823, 1839, 1857, 1871, 1889, 1933, 1949, 1973} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1511) h  -- d = 1511: 7 | 2267+1, 83+1
    rw [show (2:ℕ) ^ 1511 = (2 ^ 200) ^ 7 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 111 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9067 : 9067 ∈ P := S2 9067 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9067 (by norm_num))
    have g2267 : 2267 ∈ P := S1 2267 (by norm_num) (by norm_num) (hnz (by norm_num)) 9067 g9067 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2267 g2267 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1523) h  -- d = 1523: 7 | 1777+1, 83+1
    rw [show (2:ℕ) ^ 1523 = (2 ^ 200) ^ 7 * 2 ^ 123 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 123 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21323 : 21323 ∈ P := S2 21323 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21323 (by norm_num))
    have g1777 : 1777 ∈ P := S1 1777 (by norm_num) (by norm_num) (hnz (by norm_num)) 21323 g21323 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1777 g1777 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1559) h  -- d = 1559: 7 | 12473+1, 83+1
    rw [show (2:ℕ) ^ 1559 = (2 ^ 200) ^ 7 * 2 ^ 159 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 159 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12473 : 12473 ∈ P := S2 12473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12473 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 12473 g12473 83 g83 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1579) h  -- d = 1579: 7^2 | 97+1
    rw [show (2:ℕ) ^ 1579 = (2 ^ 200) ^ 7 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 179 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g34739 : 34739 ∈ P := S2 34739 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34739 (by norm_num))
    have g193 : 193 ∈ P := S1 193 (by norm_num) (by norm_num) (hnz (by norm_num)) 34739 g34739 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 193 g193 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1667) h  -- d = 1667: 7 | 6064547+1, 83+1
    rw [show (2:ℕ) ^ 1667 = (2 ^ 200) ^ 8 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 67 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6064547 : 6064547 ∈ P := S2 6064547 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6064547 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 6064547 g6064547 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1669) h  -- d = 1669: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 1669 = (2 ^ 200) ^ 8 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16691 : 16691 ∈ P := S2 16691 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16691 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 16691 g16691 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1699) h  -- d = 1699: 17 | 118931+1, 67+1
    rw [show (2:ℕ) ^ 1699 = (2 ^ 200) ^ 8 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g118931 : 118931 ∈ P := S2 118931 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 118931 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 118931 g118931 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1721) h  -- d = 1721: 7 | 2533313+1, 83+1
    rw [show (2:ℕ) ^ 1721 = (2 ^ 200) ^ 8 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 121 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2533313 : 2533313 ∈ P := S2 2533313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2533313 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2533313 g2533313 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1733) h  -- d = 1733: 17^2 | 3467+1
    rw [show (2:ℕ) ^ 1733 = (2 ^ 200) ^ 8 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3467 : 3467 ∈ P := S2 3467 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3467 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 3467 g3467 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1759) h  -- d = 1759: 17 | 67+1, 2516543+1
    rw [show (2:ℕ) ^ 1759 = (2 ^ 200) ^ 8 * 2 ^ 159 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 159 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g15099257 : 15099257 ∈ P := S2 15099257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15099257 (by norm_num))
    have g2516543 : 2516543 ∈ P := S1 2516543 (by norm_num) (by norm_num) (hnz (by norm_num)) 15099257 g15099257 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 2516543 g2516543 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1789) h  -- d = 1789: 7 | 42937+1, 318443+1
    rw [show (2:ℕ) ^ 1789 = (2 ^ 200) ^ 8 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 189 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g42937 : 42937 ∈ P := S2 42937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42937 (by norm_num))
    have g318443 : 318443 ∈ P := S2 318443 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 318443 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 42937 g42937 318443 g318443 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1823) h  -- d = 1823: 7 | 167+1, 83+1
    rw [show (2:ℕ) ^ 1823 = (2 ^ 200) ^ 9 * 2 ^ 23 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 23 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43753 : 43753 ∈ P := S2 43753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43753 (by norm_num))
    have g167 : 167 ∈ P := S1 167 (by norm_num) (by norm_num) (hnz (by norm_num)) 43753 g43753 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 167 g167 83 g83 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1871) h  -- d = 1871: 17 | 67+1, 29851+1
    rw [show (2:ℕ) ^ 1871 = (2 ^ 200) ^ 9 * 2 ^ 71 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 71 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1313443 : 1313443 ∈ P := S2 1313443 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1313443 (by norm_num))
    have g29851 : 29851 ∈ P := S1 29851 (by norm_num) (by norm_num) (hnz (by norm_num)) 1313443 g1313443 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 29851 g29851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1889) h  -- d = 1889: 7 | 3779+1, 83+1
    rw [show (2:ℕ) ^ 1889 = (2 ^ 200) ^ 9 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 89 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3779 : 3779 ∈ P := S2 3779 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3779 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3779 g3779 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1933) h  -- d = 1933: 17 | 67+1, 101+1
    rw [show (2:ℕ) ^ 1933 = (2 ^ 200) ^ 9 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g278353 : 278353 ∈ P := S2 278353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 278353 (by norm_num))
    have g139177 : 139177 ∈ P := S1 139177 (by norm_num) (by norm_num) (hnz (by norm_num)) 278353 g278353 (by norm_num)
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 139177 g139177 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1949) h  -- d = 1949: 5 | 1251259+1, 79+1
    rw [show (2:ℕ) ^ 1949 = (2 ^ 200) ^ 9 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 149 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1251259 : 1251259 ∈ P := S2 1251259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1251259 (by norm_num))
    have g62563 : 62563 ∈ P := S1 62563 (by norm_num) (by norm_num) (hnz (by norm_num)) 1251259 g1251259 (by norm_num)
    have g15641 : 15641 ∈ P := S1 15641 (by norm_num) (by norm_num) (hnz (by norm_num)) 62563 g62563 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 15641 g15641 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1251259 g1251259 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1973) h  -- d = 1973: 67 | 3^11+1, 378817+1
    rw [show (2:ℕ) ^ 1973 = (2 ^ 200) ^ 9 * 2 ^ 173 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 173 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g378817 : 378817 ∈ P := S2 378817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 378817 (by norm_num))
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 378817 g378817 (by norm_num)

theorem zf5c_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({1979, 1987, 2017, 2027, 2029, 2045, 2069, 2081, 2099, 2103, 2129, 2141, 2153, 2203, 2217, 2221, 2237, 2239, 2243, 2269, 2273, 2293, 2333, 2339, 2341} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1979) h  -- d = 1979: 67 | 3^11+1, 8802593+1
    rw [show (2:ℕ) ^ 1979 = (2 ^ 200) ^ 9 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 179 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8802593 : 8802593 ∈ P := S2 8802593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8802593 (by norm_num))
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 8802593 g8802593 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1987) h  -- d = 1987: 17 | 67+1, 271+1
    rw [show (2:ℕ) ^ 1987 = (2 ^ 200) ^ 9 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 187 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g11923 : 11923 ∈ P := S2 11923 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11923 (by norm_num))
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 11923 g11923 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 271 g271 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2017) h  -- d = 2017: 7 | 17785907+1, 433+1
    rw [show (2:ℕ) ^ 2017 = (2 ^ 200) ^ 10 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 17 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17785907 : 17785907 ∈ P := S2 17785907 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17785907 (by norm_num))
    have g433 : 433 ∈ P := S1 433 (by norm_num) (by norm_num) (hnz (by norm_num)) 17785907 g17785907 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 17785907 g17785907 433 g433 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2027) h  -- d = 2027: 13^2 | 3041+1
    rw [show (2:ℕ) ^ 2027 = (2 ^ 200) ^ 10 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 27 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12163 : 12163 ∈ P := S2 12163 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12163 (by norm_num))
    have g3041 : 3041 ∈ P := S1 3041 (by norm_num) (by norm_num) (hnz (by norm_num)) 12163 g12163 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3041 g3041 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2029) h  -- d = 2029: 67 | 3^11+1, 3019153+1
    rw [show (2:ℕ) ^ 2029 = (2 ^ 200) ^ 10 * 2 ^ 29 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 29 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3019153 : 3019153 ∈ P := S2 3019153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3019153 (by norm_num))
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 3019153 g3019153 (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2099) h  -- d = 2099: 23^2 | 9521+1
    rw [show (2:ℕ) ^ 2099 = (2 ^ 200) ^ 10 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g34675481 : 34675481 ∈ P := S2 34675481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34675481 (by norm_num))
    have g9521 : 9521 ∈ P := S1 9521 (by norm_num) (by norm_num) (hnz (by norm_num)) 34675481 g34675481 (by norm_num)
    exact S6 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 9521 g9521 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2103) h  -- d = 2103: 7 | 214507+1, 41+1
    rw [show (2:ℕ) ^ 2103 = (2 ^ 200) ^ 10 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g214507 : 214507 ∈ P := S2 214507 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 214507 (by norm_num))
    have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 214507 g214507 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 214507 g214507 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2129) h  -- d = 2129: 17 | 17033+1, 67+1
    rw [show (2:ℕ) ^ 2129 = (2 ^ 200) ^ 10 * 2 ^ 129 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 129 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17033 : 17033 ∈ P := S2 17033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17033 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 17033 g17033 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2141) h  -- d = 2141: 17 | 4283+1, 67+1
    rw [show (2:ℕ) ^ 2141 = (2 ^ 200) ^ 10 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4283 : 4283 ∈ P := S2 4283 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4283 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 4283 g4283 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2153) h  -- d = 2153: 5^2 | 4340449+1
    rw [show (2:ℕ) ^ 2153 = (2 ^ 200) ^ 10 * 2 ^ 153 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 153 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4340449 : 4340449 ∈ P := S2 4340449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4340449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4340449 g4340449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2203) h  -- d = 2203: 661 | 3^11+1, 13219+1
    rw [show (2:ℕ) ^ 2203 = (2 ^ 200) ^ 11 * 2 ^ 3 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 3 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13219 : 13219 ∈ P := S2 13219 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13219 (by norm_num))
    exact S8 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 13219 g13219 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2217) h  -- d = 2217: 67 | 3^11+1, 12526051+1
    rw [show (2:ℕ) ^ 2217 = (2 ^ 200) ^ 11 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 17 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12526051 : 12526051 ∈ P := S2 12526051 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12526051 (by norm_num))
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 12526051 g12526051 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2221) h  -- d = 2221: 5^2 | 1999+1
    rw [show (2:ℕ) ^ 2221 = (2 ^ 200) ^ 11 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39979 : 39979 ∈ P := S2 39979 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39979 (by norm_num))
    have g1999 : 1999 ∈ P := S1 1999 (by norm_num) (by norm_num) (hnz (by norm_num)) 39979 g39979 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1999 g1999 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2237) h  -- d = 2237: 7 | 503+1, 83+1
    rw [show (2:ℕ) ^ 2237 = (2 ^ 200) ^ 11 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 37 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4670857 : 4670857 ∈ P := S2 4670857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4670857 (by norm_num))
    have g503 : 503 ∈ P := S1 503 (by norm_num) (by norm_num) (hnz (by norm_num)) 4670857 g4670857 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 503 g503 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2239) h  -- d = 2239: 17 | 107473+1, 67+1
    rw [show (2:ℕ) ^ 2239 = (2 ^ 200) ^ 11 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g107473 : 107473 ∈ P := S2 107473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 107473 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 107473 g107473 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2243) h  -- d = 2243: 5^2 | 3445249+1
    rw [show (2:ℕ) ^ 2243 = (2 ^ 200) ^ 11 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 43 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6890497 : 6890497 ∈ P := S2 6890497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6890497 (by norm_num))
    have g3445249 : 3445249 ∈ P := S1 3445249 (by norm_num) (by norm_num) (hnz (by norm_num)) 6890497 g6890497 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3445249 g3445249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2269) h  -- d = 2269: 5 | 109+1, 19+1
    rw [show (2:ℕ) ^ 2269 = (2 ^ 200) ^ 11 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10659763 : 10659763 ∈ P := S2 10659763 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10659763 (by norm_num))
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 10659763 g10659763 (by norm_num)
    have g1063 : 1063 ∈ P := S1 1063 (by norm_num) (by norm_num) (hnz (by norm_num)) 10659763 g10659763 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1063 g1063 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 109 g109 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2273) h  -- d = 2273: 5 | 379+1, 19+1
    rw [show (2:ℕ) ^ 2273 = (2 ^ 200) ^ 11 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 73 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4547 : 4547 ∈ P := S2 4547 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4547 (by norm_num))
    have g379 : 379 ∈ P := S1 379 (by norm_num) (by norm_num) (hnz (by norm_num)) 4547 g4547 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 379 g379 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 379 g379 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2293) h  -- d = 2293: 5 | 12625259+1, 29+1
    rw [show (2:ℕ) ^ 2293 = (2 ^ 200) ^ 11 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12625259 : 12625259 ∈ P := S2 12625259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12625259 (by norm_num))
    have g210421 : 210421 ∈ P := S1 210421 (by norm_num) (by norm_num) (hnz (by norm_num)) 12625259 g12625259 (by norm_num)
    have g105211 : 105211 ∈ P := S1 105211 (by norm_num) (by norm_num) (hnz (by norm_num)) 210421 g210421 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 105211 g105211 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12625259 g12625259 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2333) h  -- d = 2333: 7^2 | 1287817+1
    rw [show (2:ℕ) ^ 2333 = (2 ^ 200) ^ 11 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1287817 : 1287817 ∈ P := S2 1287817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1287817 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1287817 g1287817 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2339) h  -- d = 2339: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 2339 = (2 ^ 200) ^ 11 * 2 ^ 139 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 139 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18713 : 18713 ∈ P := S2 18713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18713 (by norm_num))
    have g3119 : 3119 ∈ P := S1 3119 (by norm_num) (by norm_num) (hnz (by norm_num)) 18713 g18713 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3119 g3119 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2341) h  -- d = 2341: 7^2 | 3037+1
    rw [show (2:ℕ) ^ 2341 = (2 ^ 200) ^ 11 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g224737 : 224737 ∈ P := S2 224737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 224737 (by norm_num))
    have g3037 : 3037 ∈ P := S1 3037 (by norm_num) (by norm_num) (hnz (by norm_num)) 224737 g224737 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3037 g3037 (by norm_num)

theorem zf5c_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({2347, 2357, 2381, 2383, 2393, 2399, 2441, 2447, 2477, 2503, 2543, 2549, 2579, 2589, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2819} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2381) h  -- d = 2381: 7 | 228577+1, 83+1
    rw [show (2:ℕ) ^ 2381 = (2 ^ 200) ^ 11 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 181 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g228577 : 228577 ∈ P := S2 228577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 228577 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 228577 g228577 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2383) h  -- d = 2383: 7 | 181+1, 83+1
    rw [show (2:ℕ) ^ 2383 = (2 ^ 200) ^ 11 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 183 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g57193 : 57193 ∈ P := S2 57193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 57193 (by norm_num))
    have g28597 : 28597 ∈ P := S1 28597 (by norm_num) (by norm_num) (hnz (by norm_num)) 57193 g57193 (by norm_num)
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 28597 g28597 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2393) h  -- d = 2393: 7 | 4787+1, 83+1
    rw [show (2:ℕ) ^ 2393 = (2 ^ 200) ^ 11 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4787 : 4787 ∈ P := S2 4787 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4787 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4787 g4787 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2399) h  -- d = 2399: 5 | 3531329+1, 29+1
    rw [show (2:ℕ) ^ 2399 = (2 ^ 200) ^ 11 * 2 ^ 199 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 199 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3531329 : 3531329 ∈ P := S2 3531329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3531329 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 3531329 g3531329 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3531329 g3531329 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2441) h  -- d = 2441: 5 | 1191209+1, 59+1
    rw [show (2:ℕ) ^ 2441 = (2 ^ 200) ^ 12 * 2 ^ 41 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 41 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1191209 : 1191209 ∈ P := S2 1191209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1191209 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 1191209 g1191209 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1191209 g1191209 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2447) h  -- d = 2447: 17 | 67+1, 3671+1
    rw [show (2:ℕ) ^ 2447 = (2 ^ 200) ^ 12 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 47 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g14683 : 14683 ∈ P := S2 14683 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14683 (by norm_num))
    have g3671 : 3671 ∈ P := S1 3671 (by norm_num) (by norm_num) (hnz (by norm_num)) 14683 g14683 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 3671 g3671 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2477) h  -- d = 2477: 17 | 118897+1, 67+1
    rw [show (2:ℕ) ^ 2477 = (2 ^ 200) ^ 12 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g118897 : 118897 ∈ P := S2 118897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 118897 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 118897 g118897 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2503) h  -- d = 2503: 17^2 | 577+1
    rw [show (2:ℕ) ^ 2503 = (2 ^ 200) ^ 12 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33920657 : 33920657 ∈ P := S2 33920657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33920657 (by norm_num))
    have g1884481 : 1884481 ∈ P := S1 1884481 (by norm_num) (by norm_num) (hnz (by norm_num)) 33920657 g33920657 (by norm_num)
    have g577 : 577 ∈ P := S1 577 (by norm_num) (by norm_num) (hnz (by norm_num)) 1884481 g1884481 (by norm_num)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 577 g577 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2543) h  -- d = 2543: 7 | 83+1, 13+1
    rw [show (2:ℕ) ^ 2543 = (2 ^ 200) ^ 12 * 2 ^ 143 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 143 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    have g1464769 : 1464769 ∈ P := S2 1464769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1464769 (by norm_num))
    have g146477 : 146477 ∈ P := S1 146477 (by norm_num) (by norm_num) (hnz (by norm_num)) 1464769 g1464769 (by norm_num)
    have g24413 : 24413 ∈ P := S1 24413 (by norm_num) (by norm_num) (hnz (by norm_num)) 146477 g146477 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 24413 g24413 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2549) h  -- d = 2549: 5^2 | 5099+1
    rw [show (2:ℕ) ^ 2549 = (2 ^ 200) ^ 12 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 149 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5099 : 5099 ∈ P := S2 5099 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5099 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5099 g5099 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2579) h  -- d = 2579: 5 | 29+1, 19+1
    rw [show (2:ℕ) ^ 2579 = (2 ^ 200) ^ 12 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 179 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14891147 : 14891147 ∈ P := S2 14891147 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14891147 (by norm_num))
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 14891147 g14891147 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    have g797 : 797 ∈ P := S1 797 (by norm_num) (by norm_num) (hnz (by norm_num)) 14891147 g14891147 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 797 g797 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2589) h  -- d = 2589: 5 | 5179+1, 19+1
    rw [show (2:ℕ) ^ 2589 = (2 ^ 200) ^ 12 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 189 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5179 : 5179 ∈ P := S2 5179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5179 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 5179 g5179 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5179 g5179 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2609) h  -- d = 2609: 7^2 | 20873+1
    rw [show (2:ℕ) ^ 2609 = (2 ^ 200) ^ 13 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20873 : 20873 ∈ P := S2 20873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20873 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 20873 g20873 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2647) h  -- d = 2647: 5 | 8110409+1, 439+1
    rw [show (2:ℕ) ^ 2647 = (2 ^ 200) ^ 13 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 47 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8110409 : 8110409 ∈ P := S2 8110409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8110409 (by norm_num))
    have g3511 : 3511 ∈ P := S1 3511 (by norm_num) (by norm_num) (hnz (by norm_num)) 8110409 g8110409 (by norm_num)
    have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 3511 g3511 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8110409 g8110409 439 g439 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2699) h  -- d = 2699: 5 | 1039+1, 19+1
    rw [show (2:ℕ) ^ 2699 = (2 ^ 200) ^ 13 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g469627 : 469627 ∈ P := S2 469627 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 469627 (by norm_num))
    have g1039 : 1039 ∈ P := S1 1039 (by norm_num) (by norm_num) (hnz (by norm_num)) 469627 g469627 (by norm_num)
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 469627 g469627 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1039 g1039 19 g19 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2741) h  -- d = 2741: 5 | 49339+1, 229+1
    rw [show (2:ℕ) ^ 2741 = (2 ^ 200) ^ 13 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g49339 : 49339 ∈ P := S2 49339 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 49339 (by norm_num))
    have g5483 : 5483 ∈ P := S2 5483 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5483 (by norm_num))
    have g457 : 457 ∈ P := S1 457 (by norm_num) (by norm_num) (hnz (by norm_num)) 5483 g5483 (by norm_num)
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 457 g457 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 49339 g49339 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2753) h  -- d = 2753: 17 | 5507+1, 67+1
    rw [show (2:ℕ) ^ 2753 = (2 ^ 200) ^ 13 * 2 ^ 153 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 153 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5507 : 5507 ∈ P := S2 5507 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5507 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 5507 g5507 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2819) h  -- d = 2819: 5 | 2542739+1, 42379+1
    rw [show (2:ℕ) ^ 2819 = (2 ^ 200) ^ 14 * 2 ^ 19 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 19 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2542739 : 2542739 ∈ P := S2 2542739 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2542739 (by norm_num))
    have g42379 : 42379 ∈ P := S1 42379 (by norm_num) (by norm_num) (hnz (by norm_num)) 2542739 g2542739 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2542739 g2542739 42379 g42379 (by norm_num) (by norm_num)) (by norm_num)

theorem zf5c_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({2837, 2851, 2863, 2903, 2927, 2939, 2949, 2953, 2957, 3037, 3061, 3065, 3067, 3089, 3093, 3121, 3137, 3167, 3169, 3189, 3191, 3203, 3209, 3217, 3221} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2837) h  -- d = 2837: 17 | 2269601+1, 67+1
    rw [show (2:ℕ) ^ 2837 = (2 ^ 200) ^ 14 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 37 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2269601 : 2269601 ∈ P := S2 2269601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2269601 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2269601 g2269601 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2851) h  -- d = 2851: 7 | 17107+1, 13+1
    rw [show (2:ℕ) ^ 2851 = (2 ^ 200) ^ 14 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17107 : 17107 ∈ P := S2 17107 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17107 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 17107 g17107 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 17107 g17107 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2863) h  -- d = 2863: 11 | 43+1, 7535417+1
    rw [show (2:ℕ) ^ 2863 = (2 ^ 200) ^ 14 * 2 ^ 63 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 63 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43 : 43 ∈ P := S2 43 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43 (by norm_num))
    have g7535417 : 7535417 ∈ P := S2 7535417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7535417 (by norm_num))
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 7535417 g7535417 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2903) h  -- d = 2903: 67 | 3^11+1, 17419+1
    rw [show (2:ℕ) ^ 2903 = (2 ^ 200) ^ 14 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17419 : 17419 ∈ P := S2 17419 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17419 (by norm_num))
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 17419 g17419 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2927) h  -- d = 2927: 7 | 1301+1, 83+1
    rw [show (2:ℕ) ^ 2927 = (2 ^ 200) ^ 14 * 2 ^ 127 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 127 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23417 : 23417 ∈ P := S2 23417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23417 (by norm_num))
    have g1301 : 1301 ∈ P := S1 1301 (by norm_num) (by norm_num) (hnz (by norm_num)) 23417 g23417 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1301 g1301 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2939) h  -- d = 2939: 5^2 | 94049+1
    rw [show (2:ℕ) ^ 2939 = (2 ^ 200) ^ 14 * 2 ^ 139 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 139 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g94049 : 94049 ∈ P := S2 94049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 94049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 94049 g94049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2949) h  -- d = 2949: 83 | 1368337+1, 331+1
    rw [show (2:ℕ) ^ 2949 = (2 ^ 200) ^ 14 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 149 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1368337 : 1368337 ∈ P := S2 1368337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1368337 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    exact absurd (S3 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 1368337 g1368337 331 g331 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2953) h  -- d = 2953: 5 | 59+1, 117119+1
    rw [show (2:ℕ) ^ 2953 = (2 ^ 200) ^ 14 * 2 ^ 153 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 153 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13820041 : 13820041 ∈ P := S2 13820041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13820041 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 13820041 g13820041 (by norm_num)
    have g117119 : 117119 ∈ P := S1 117119 (by norm_num) (by norm_num) (hnz (by norm_num)) 13820041 g13820041 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 117119 g117119 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2957) h  -- d = 2957: 5 | 70969+1, 19+1
    rw [show (2:ℕ) ^ 2957 = (2 ^ 200) ^ 14 * 2 ^ 157 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 157 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g70969 : 70969 ∈ P := S2 70969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 70969 (by norm_num))
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 70969 g70969 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 151 g151 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 70969 g70969 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3037) h  -- d = 3037: 7 | 48593+1, 2599673+1
    rw [show (2:ℕ) ^ 3037 = (2 ^ 200) ^ 15 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 37 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g48593 : 48593 ∈ P := S2 48593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48593 (by norm_num))
    have g2599673 : 2599673 ∈ P := S2 2599673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2599673 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 48593 g48593 2599673 g2599673 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3061) h  -- d = 3061: 7 | 275491+1, 41+1
    rw [show (2:ℕ) ^ 3061 = (2 ^ 200) ^ 15 * 2 ^ 61 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 61 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g275491 : 275491 ∈ P := S2 275491 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 275491 (by norm_num))
    have g9839 : 9839 ∈ P := S1 9839 (by norm_num) (by norm_num) (hnz (by norm_num)) 275491 g275491 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 9839 g9839 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 275491 g275491 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3065) h  -- d = 3065: 5 | 29+1, 229+1
    rw [show (2:ℕ) ^ 3065 = (2 ^ 200) ^ 15 * 2 ^ 65 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 65 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g79691 : 79691 ∈ P := S2 79691 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 79691 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 79691 g79691 (by norm_num)
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 79691 g79691 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3067) h  -- d = 3067: 83 | 12781+1, 331+1
    rw [show (2:ℕ) ^ 3067 = (2 ^ 200) ^ 15 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 67 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21395393 : 21395393 ∈ P := S2 21395393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21395393 (by norm_num))
    have g12781 : 12781 ∈ P := S1 12781 (by norm_num) (by norm_num) (hnz (by norm_num)) 21395393 g21395393 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    exact absurd (S3 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 12781 g12781 331 g331 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3089) h  -- d = 3089: 5^2 | 199+1
    rw [show (2:ℕ) ^ 3089 = (2 ^ 200) ^ 15 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 89 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2001673 : 2001673 ∈ P := S2 2001673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2001673 (by norm_num))
    have g397 : 397 ∈ P := S1 397 (by norm_num) (by norm_num) (hnz (by norm_num)) 2001673 g2001673 (by norm_num)
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 397 g397 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3093) h  -- d = 3093: 17 | 67+1, 2447+1
    rw [show (2:ℕ) ^ 3093 = (2 ^ 200) ^ 15 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g773251 : 773251 ∈ P := S2 773251 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 773251 (by norm_num))
    have g2447 : 2447 ∈ P := S1 2447 (by norm_num) (by norm_num) (hnz (by norm_num)) 773251 g773251 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 2447 g2447 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3167) h  -- d = 3167: 5 | 1596169+1, 719+1
    rw [show (2:ℕ) ^ 3167 = (2 ^ 200) ^ 15 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1596169 : 1596169 ∈ P := S2 1596169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1596169 (by norm_num))
    have g159617 : 159617 ∈ P := S1 159617 (by norm_num) (by norm_num) (hnz (by norm_num)) 1596169 g1596169 (by norm_num)
    have g719 : 719 ∈ P := S1 719 (by norm_num) (by norm_num) (hnz (by norm_num)) 159617 g159617 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1596169 g1596169 719 g719 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3169) h  -- d = 3169: 7 | 5171809+1, 83+1
    rw [show (2:ℕ) ^ 3169 = (2 ^ 200) ^ 15 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5171809 : 5171809 ∈ P := S2 5171809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5171809 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 5171809 g5171809 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3189) h  -- d = 3189: 5 | 6379+1, 29+1
    rw [show (2:ℕ) ^ 3189 = (2 ^ 200) ^ 15 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 189 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6379 : 6379 ∈ P := S2 6379 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6379 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 6379 g6379 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6379 g6379 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3191) h  -- d = 3191: 17 | 3624977+1, 67+1
    rw [show (2:ℕ) ^ 3191 = (2 ^ 200) ^ 15 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 191 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3624977 : 3624977 ∈ P := S2 3624977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3624977 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 3624977 g3624977 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3203) h  -- d = 3203: 17 | 67+1, 101+1
    rw [show (2:ℕ) ^ 3203 = (2 ^ 200) ^ 16 * 2 ^ 3 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 3 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g44843 : 44843 ∈ P := S2 44843 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44843 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 44843 g44843 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3209) h  -- d = 3209: 7 | 132817+1, 13+1
    rw [show (2:ℕ) ^ 3209 = (2 ^ 200) ^ 16 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4781411 : 4781411 ∈ P := S2 4781411 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4781411 (by norm_num))
    have g132817 : 132817 ∈ P := S1 132817 (by norm_num) (by norm_num) (hnz (by norm_num)) 4781411 g4781411 (by norm_num)
    have g25673 : 25673 ∈ P := S2 25673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25673 (by norm_num))
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 25673 g25673 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 132817 g132817 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3217) h  -- d = 3217: 5 | 569+1, 19+1
    rw [show (2:ℕ) ^ 3217 = (2 ^ 200) ^ 16 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 17 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7489177 : 7489177 ∈ P := S2 7489177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7489177 (by norm_num))
    have g569 : 569 ∈ P := S1 569 (by norm_num) (by norm_num) (hnz (by norm_num)) 7489177 g7489177 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 569 g569 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 569 g569 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3221) h  -- d = 3221: 7 | 1091+1, 13+1
    rw [show (2:ℕ) ^ 3221 = (2 ^ 200) ^ 16 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g135283 : 135283 ∈ P := S2 135283 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 135283 (by norm_num))
    have g1091 : 1091 ∈ P := S1 1091 (by norm_num) (by norm_num) (hnz (by norm_num)) 135283 g135283 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1091 g1091 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1091 g1091 13 g13 (by norm_num) (by norm_num)) (by norm_num)

theorem zf5c_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({3253, 3273, 3307, 3323, 3329, 3331, 3347, 3361, 3369, 3371, 3373, 3389, 3413, 3449, 3457, 3489, 3491, 3505, 3511, 3521, 3533, 3547, 3581, 3583, 3593} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3323) h  -- d = 3323: 7 | 3877+1, 83+1
    rw [show (2:ℕ) ^ 3323 = (2 ^ 200) ^ 16 * 2 ^ 123 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 123 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g46523 : 46523 ∈ P := S2 46523 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 46523 (by norm_num))
    have g3877 : 3877 ∈ P := S1 3877 (by norm_num) (by norm_num) (hnz (by norm_num)) 46523 g46523 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3877 g3877 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3329) h  -- d = 3329: 5 | 6659+1, 19+1
    rw [show (2:ℕ) ^ 3329 = (2 ^ 200) ^ 16 * 2 ^ 129 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 129 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6659 : 6659 ∈ P := S2 6659 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6659 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 6659 g6659 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6659 g6659 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3331) h  -- d = 3331: 7^2 | 97+1
    rw [show (2:ℕ) ^ 3331 = (2 ^ 200) ^ 16 * 2 ^ 131 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 131 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15609067 : 15609067 ∈ P := S2 15609067 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15609067 (by norm_num))
    have g193 : 193 ∈ P := S1 193 (by norm_num) (by norm_num) (hnz (by norm_num)) 15609067 g15609067 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 193 g193 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3347) h  -- d = 3347: 5 | 4197139+1, 9539+1
    rw [show (2:ℕ) ^ 3347 = (2 ^ 200) ^ 16 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4197139 : 4197139 ∈ P := S2 4197139 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4197139 (by norm_num))
    have g209857 : 209857 ∈ P := S1 209857 (by norm_num) (by norm_num) (hnz (by norm_num)) 4197139 g4197139 (by norm_num)
    have g9539 : 9539 ∈ P := S1 9539 (by norm_num) (by norm_num) (hnz (by norm_num)) 209857 g209857 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4197139 g4197139 9539 g9539 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3361) h  -- d = 3361: 83 | 8963+1, 331+1
    rw [show (2:ℕ) ^ 3361 = (2 ^ 200) ^ 16 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 161 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g53777 : 53777 ∈ P := S2 53777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 53777 (by norm_num))
    have g8963 : 8963 ∈ P := S1 8963 (by norm_num) (by norm_num) (hnz (by norm_num)) 53777 g53777 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    exact absurd (S3 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 8963 g8963 331 g331 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3413) h  -- d = 3413: 5 | 569+1, 19+1
    rw [show (2:ℕ) ^ 3413 = (2 ^ 200) ^ 17 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 13 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6827 : 6827 ∈ P := S2 6827 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6827 (by norm_num))
    have g569 : 569 ∈ P := S1 569 (by norm_num) (by norm_num) (hnz (by norm_num)) 6827 g6827 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 569 g569 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 569 g569 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3449) h  -- d = 3449: 5^2 | 6899+1
    rw [show (2:ℕ) ^ 3449 = (2 ^ 200) ^ 17 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 49 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6899 : 6899 ∈ P := S2 6899 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6899 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6899 g6899 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3457) h  -- d = 3457: 7 | 55313+1, 83+1
    rw [show (2:ℕ) ^ 3457 = (2 ^ 200) ^ 17 * 2 ^ 57 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 57 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g55313 : 55313 ∈ P := S2 55313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55313 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 55313 g55313 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3489) h  -- d = 3489: 7^2 | 307033+1
    rw [show (2:ℕ) ^ 3489 = (2 ^ 200) ^ 17 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 89 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g307033 : 307033 ∈ P := S2 307033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 307033 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 307033 g307033 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3491) h  -- d = 3491: 7^2 | 97+1
    rw [show (2:ℕ) ^ 3491 = (2 ^ 200) ^ 17 * 2 ^ 91 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 91 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20947 : 20947 ∈ P := S2 20947 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20947 (by norm_num))
    have g5237 : 5237 ∈ P := S1 5237 (by norm_num) (by norm_num) (hnz (by norm_num)) 20947 g20947 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 5237 g5237 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3505) h  -- d = 3505: 11 | 2^3505+1, 1717451+1
    rw [show (2:ℕ) ^ 3505 = (2 ^ 200) ^ 17 * 2 ^ 105 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 105 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1717451 : 1717451 ∈ P := S2 1717451 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1717451 (by norm_num))
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 1717451 g1717451 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3511) h  -- d = 3511: 17 | 1537819+1, 67+1
    rw [show (2:ℕ) ^ 3511 = (2 ^ 200) ^ 17 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 111 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1537819 : 1537819 ∈ P := S2 1537819 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1537819 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1537819 g1537819 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3521) h  -- d = 3521: 7^2 | 587+1
    rw [show (2:ℕ) ^ 3521 = (2 ^ 200) ^ 17 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 121 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7043 : 7043 ∈ P := S2 7043 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7043 (by norm_num))
    have g587 : 587 ∈ P := S1 587 (by norm_num) (by norm_num) (hnz (by norm_num)) 7043 g7043 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 587 g587 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3533) h  -- d = 3533: 17 | 67+1, 42397+1
    rw [show (2:ℕ) ^ 3533 = (2 ^ 200) ^ 17 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g84793 : 84793 ∈ P := S2 84793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 84793 (by norm_num))
    have g42397 : 42397 ∈ P := S1 42397 (by norm_num) (by norm_num) (hnz (by norm_num)) 84793 g84793 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 42397 g42397 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3547) h  -- d = 3547: 17 | 21283+1, 67+1
    rw [show (2:ℕ) ^ 3547 = (2 ^ 200) ^ 17 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21283 : 21283 ∈ P := S2 21283 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21283 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 21283 g21283 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3581) h  -- d = 3581: 5 | 89+1, 29+1
    rw [show (2:ℕ) ^ 3581 = (2 ^ 200) ^ 17 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 181 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23462713 : 23462713 ∈ P := S2 23462713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23462713 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 23462713 g23462713 (by norm_num)
    have g521 : 521 ∈ P := S1 521 (by norm_num) (by norm_num) (hnz (by norm_num)) 23462713 g23462713 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 521 g521 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3583) h  -- d = 3583: 5^2 | 21499+1
    rw [show (2:ℕ) ^ 3583 = (2 ^ 200) ^ 17 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 183 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21499 : 21499 ∈ P := S2 21499 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21499 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 21499 g21499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3593) h  -- d = 3593: 5^2 | 599+1
    rw [show (2:ℕ) ^ 3593 = (2 ^ 200) ^ 17 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7187 : 7187 ∈ P := S2 7187 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7187 (by norm_num))
    have g599 : 599 ∈ P := S1 599 (by norm_num) (by norm_num) (hnz (by norm_num)) 7187 g7187 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 599 g599 (by norm_num)

theorem zf5c_c7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({3631, 3643, 3659, 3671, 3673, 3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3631) h  -- d = 3631: 7 | 13+1, 419+1
    rw [show (2:ℕ) ^ 3631 = (2 ^ 200) ^ 18 * 2 ^ 31 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 31 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21787 : 21787 ∈ P := S2 21787 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21787 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 21787 g21787 (by norm_num)
    have g419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 21787 g21787 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 419 g419 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3643) h  -- d = 3643: 5 | 21859+1, 929+1
    rw [show (2:ℕ) ^ 3643 = (2 ^ 200) ^ 18 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 43 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g87433 : 87433 ∈ P := S2 87433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 87433 (by norm_num))
    have g43717 : 43717 ∈ P := S1 43717 (by norm_num) (by norm_num) (hnz (by norm_num)) 87433 g87433 (by norm_num)
    have g21859 : 21859 ∈ P := S1 21859 (by norm_num) (by norm_num) (hnz (by norm_num)) 43717 g43717 (by norm_num)
    have g4080161 : 4080161 ∈ P := S2 4080161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4080161 (by norm_num))
    have g680027 : 680027 ∈ P := S1 680027 (by norm_num) (by norm_num) (hnz (by norm_num)) 4080161 g4080161 (by norm_num)
    have g929 : 929 ∈ P := S1 929 (by norm_num) (by norm_num) (hnz (by norm_num)) 680027 g680027 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 21859 g21859 929 g929 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3659) h  -- d = 3659: 5 | 19+1, 79+1
    rw [show (2:ℕ) ^ 3659 = (2 ^ 200) ^ 18 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 59 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3183331 : 3183331 ∈ P := S2 3183331 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3183331 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 3183331 g3183331 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 3183331 g3183331 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3671) h  -- d = 3671: 17 | 67+1, 5507+1
    rw [show (2:ℕ) ^ 3671 = (2 ^ 200) ^ 18 * 2 ^ 71 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 71 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g22027 : 22027 ∈ P := S2 22027 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22027 (by norm_num))
    have g5507 : 5507 ∈ P := S1 5507 (by norm_num) (by norm_num) (hnz (by norm_num)) 22027 g22027 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 5507 g5507 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3673) h  -- d = 3673: 5 | 19+1, 829+1
    rw [show (2:ℕ) ^ 3673 = (2 ^ 200) ^ 18 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 73 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g440761 : 440761 ∈ P := S2 440761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 440761 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 440761 g440761 (by norm_num)
    have g1657 : 1657 ∈ P := S1 1657 (by norm_num) (by norm_num) (hnz (by norm_num)) 440761 g440761 (by norm_num)
    have g829 : 829 ∈ P := S1 829 (by norm_num) (by norm_num) (hnz (by norm_num)) 1657 g1657 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 829 g829 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3691) h  -- d = 3691: 7^2 | 22147+1
    rw [show (2:ℕ) ^ 3691 = (2 ^ 200) ^ 18 * 2 ^ 91 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 91 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22147 : 22147 ∈ P := S2 22147 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22147 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 22147 g22147 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3709) h  -- d = 3709: 7^2 | 3538387+1
    rw [show (2:ℕ) ^ 3709 = (2 ^ 200) ^ 18 * 2 ^ 109 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 109 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3538387 : 3538387 ∈ P := S2 3538387 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3538387 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3538387 g3538387 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3727) h  -- d = 3727: 7 | 797579+1, 83+1
    rw [show (2:ℕ) ^ 3727 = (2 ^ 200) ^ 18 * 2 ^ 127 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 127 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g797579 : 797579 ∈ P := S2 797579 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 797579 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 797579 g797579 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3761) h  -- d = 3761: 17 | 30089+1, 67+1
    rw [show (2:ℕ) ^ 3761 = (2 ^ 200) ^ 18 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 161 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30089 : 30089 ∈ P := S2 30089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30089 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 30089 g30089 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3769) h  -- d = 3769: 5^2 | 349+1
    rw [show (2:ℕ) ^ 3769 = (2 ^ 200) ^ 18 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g37691 : 37691 ∈ P := S2 37691 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37691 (by norm_num))
    have g349 : 349 ∈ P := S1 349 (by norm_num) (by norm_num) (hnz (by norm_num)) 37691 g37691 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 349 g349 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3803) h  -- d = 3803: 5^2 | 16794049+1
    rw [show (2:ℕ) ^ 3803 = (2 ^ 200) ^ 19 * 2 ^ 3 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 3 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16794049 : 16794049 ∈ P := S2 16794049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16794049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 16794049 g16794049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3821) h  -- d = 3821: 7^2 | 7643+1
    rw [show (2:ℕ) ^ 3821 = (2 ^ 200) ^ 19 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7643 : 7643 ∈ P := S2 7643 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7643 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 7643 g7643 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3863) h  -- d = 3863: 5 | 25055419+1, 29+1
    rw [show (2:ℕ) ^ 3863 = (2 ^ 200) ^ 19 * 2 ^ 63 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 63 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25055419 : 25055419 ∈ P := S2 25055419 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25055419 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 25055419 g25055419 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 25055419 g25055419 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3877) h  -- d = 3877: 5 | 22308259+1, 239+1
    rw [show (2:ℕ) ^ 3877 = (2 ^ 200) ^ 19 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22308259 : 22308259 ∈ P := S2 22308259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22308259 (by norm_num))
    have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 22308259 g22308259 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 22308259 g22308259 239 g239 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3881) h  -- d = 3881: 5^2 | 499+1
    rw [show (2:ℕ) ^ 3881 = (2 ^ 200) ^ 19 * 2 ^ 81 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 81 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g69859 : 69859 ∈ P := S2 69859 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 69859 (by norm_num))
    have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 69859 g69859 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3903) h  -- d = 3903: 5^2 | 35970049+1
    rw [show (2:ℕ) ^ 3903 = (2 ^ 200) ^ 19 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35970049 : 35970049 ∈ P := S2 35970049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35970049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 35970049 g35970049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3917) h  -- d = 3917: 67 | 3^11+1, 1741+1
    rw [show (2:ℕ) ^ 3917 = (2 ^ 200) ^ 19 * 2 ^ 117 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 117 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g31337 : 31337 ∈ P := S2 31337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31337 (by norm_num))
    have g1741 : 1741 ∈ P := S1 1741 (by norm_num) (by norm_num) (hnz (by norm_num)) 31337 g31337 (by norm_num)
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 1741 g1741 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3919) h  -- d = 3919: 5 | 30967939+1, 29+1
    rw [show (2:ℕ) ^ 3919 = (2 ^ 200) ^ 19 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 119 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30967939 : 30967939 ∈ P := S2 30967939 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30967939 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 30967939 g30967939 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 30967939 g30967939 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3923) h  -- d = 3923: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 3923 = (2 ^ 200) ^ 19 * 2 ^ 123 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 123 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10953017 : 10953017 ∈ P := S2 10953017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10953017 (by norm_num))
    have g467 : 467 ∈ P := S1 467 (by norm_num) (by norm_num) (hnz (by norm_num)) 10953017 g10953017 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 467 g467 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem zf5c_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ (({419, 421, 433, 449, 617, 631, 751, 853, 883, 911, 937, 977, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181} : Finset ℕ) ∪
      ({1193, 1223, 1227, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1307, 1319, 1327, 1361, 1367, 1399, 1427, 1439, 1451, 1481, 1483, 1487, 1493, 1499, 1509} : Finset ℕ) ∪
      ({1511, 1523, 1559, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1721, 1733, 1759, 1789, 1823, 1839, 1857, 1871, 1889, 1933, 1949, 1973} : Finset ℕ) ∪
      ({1979, 1987, 2017, 2027, 2029, 2045, 2069, 2081, 2099, 2103, 2129, 2141, 2153, 2203, 2217, 2221, 2237, 2239, 2243, 2269, 2273, 2293, 2333, 2339, 2341} : Finset ℕ) ∪
      ({2347, 2357, 2381, 2383, 2393, 2399, 2441, 2447, 2477, 2503, 2543, 2549, 2579, 2589, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2819} : Finset ℕ) ∪
      ({2837, 2851, 2863, 2903, 2927, 2939, 2949, 2953, 2957, 3037, 3061, 3065, 3067, 3089, 3093, 3121, 3137, 3167, 3169, 3189, 3191, 3203, 3209, 3217, 3221} : Finset ℕ) ∪
      ({3253, 3273, 3307, 3323, 3329, 3331, 3347, 3361, 3369, 3371, 3373, 3389, 3413, 3449, 3457, 3489, 3491, 3505, 3511, 3521, 3533, 3547, 3581, 3583, 3593} : Finset ℕ) ∪
      ({3631, 3643, 3659, 3671, 3673, 3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923} : Finset ℕ)),
      m % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact zf5c_c0 hP h3P E d h
  · exact zf5c_c1 hP h3P E d h
  · exact zf5c_c2 hP h3P E d h
  · exact zf5c_c3 hP h3P E d h
  · exact zf5c_c4 hP h3P E d h
  · exact zf5c_c5 hP h3P E d h
  · exact zf5c_c6 hP h3P E d h
  · exact zf5c_c7 hP h3P E d h

-- Section 2. The step.
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he b2 b3 b4 hf b6 _ b8 b9 b10 b11 b12 b13 => ?_⟩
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
  have t1 := zf5c_sieve hP h3P E
  rw [ha] at t1
  have hsub : ∀ k ∈ ({419, 421, 433, 449, 617, 631, 751, 853, 883, 911, 937, 977, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181, 1193, 1223, 1227, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1307, 1319, 1327, 1361, 1367} ∪
      {1399, 1427, 1439, 1451, 1481, 1483, 1487, 1493, 1499, 1509, 1511, 1523, 1559, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1721, 1733, 1759, 1789, 1823, 1839, 1857, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029} ∪
      {2045, 2069, 2081, 2099, 2103, 2129, 2141, 2153, 2203, 2217, 2221, 2237, 2239, 2243, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2381, 2383, 2393, 2399, 2441, 2447, 2477, 2503, 2543, 2549, 2579, 2589, 2609, 2647, 2689, 2693, 2699, 2707} ∪
      {2711, 2719, 2741, 2753, 2819, 2837, 2851, 2863, 2903, 2927, 2939, 2949, 2953, 2957, 3037, 3061, 3065, 3067, 3089, 3093, 3121, 3137, 3167, 3169, 3189, 3191, 3203, 3209, 3217, 3221, 3253, 3273, 3307, 3323, 3329, 3331, 3347, 3361, 3369, 3371} ∪
      {3373, 3389, 3413, 3449, 3457, 3489, 3491, 3505, 3511, 3521, 3533, 3547, 3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673, 3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923} : Finset ℕ),
      1 * k ∈ (({419, 421, 433, 449, 617, 631, 751, 853, 883, 911, 937, 977, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181} : Finset ℕ) ∪
      ({1193, 1223, 1227, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1307, 1319, 1327, 1361, 1367, 1399, 1427, 1439, 1451, 1481, 1483, 1487, 1493, 1499, 1509} : Finset ℕ) ∪
      ({1511, 1523, 1559, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1721, 1733, 1759, 1789, 1823, 1839, 1857, 1871, 1889, 1933, 1949, 1973} : Finset ℕ) ∪
      ({1979, 1987, 2017, 2027, 2029, 2045, 2069, 2081, 2099, 2103, 2129, 2141, 2153, 2203, 2217, 2221, 2237, 2239, 2243, 2269, 2273, 2293, 2333, 2339, 2341} : Finset ℕ) ∪
      ({2347, 2357, 2381, 2383, 2393, 2399, 2441, 2447, 2477, 2503, 2543, 2549, 2579, 2589, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2819} : Finset ℕ) ∪
      ({2837, 2851, 2863, 2903, 2927, 2939, 2949, 2953, 2957, 3037, 3061, 3065, 3067, 3089, 3093, 3121, 3137, 3167, 3169, 3189, 3191, 3203, 3209, 3217, 3221} : Finset ℕ) ∪
      ({3253, 3273, 3307, 3323, 3329, 3331, 3347, 3361, 3369, 3371, 3373, 3389, 3413, 3449, 3457, 3489, 3491, 3505, 3511, 3521, 3533, 3547, 3581, 3583, 3593} : Finset ℕ) ∪
      ({3631, 3643, 3659, 3671, 3673, 3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923} : Finset ℕ)) := by decide +kernel
  have hK : ∀ k ∈ ({419, 421, 433, 449, 617, 631, 751, 853, 883, 911, 937, 977, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181, 1193, 1223, 1227, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1307, 1319, 1327, 1361, 1367} ∪
      {1399, 1427, 1439, 1451, 1481, 1483, 1487, 1493, 1499, 1509, 1511, 1523, 1559, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1721, 1733, 1759, 1789, 1823, 1839, 1857, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029} ∪
      {2045, 2069, 2081, 2099, 2103, 2129, 2141, 2153, 2203, 2217, 2221, 2237, 2239, 2243, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2381, 2383, 2393, 2399, 2441, 2447, 2477, 2503, 2543, 2549, 2579, 2589, 2609, 2647, 2689, 2693, 2699, 2707} ∪
      {2711, 2719, 2741, 2753, 2819, 2837, 2851, 2863, 2903, 2927, 2939, 2949, 2953, 2957, 3037, 3061, 3065, 3067, 3089, 3093, 3121, 3137, 3167, 3169, 3189, 3191, 3203, 3209, 3217, 3221, 3253, 3273, 3307, 3323, 3329, 3331, 3347, 3361, 3369, 3371} ∪
      {3373, 3389, 3413, 3449, 3457, 3489, 3491, 3505, 3511, 3521, 3533, 3547, 3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673, 3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923} : Finset ℕ),
      padicValNat 2 n % (2 * k) ≠ 1 * k := fun k hk => by
    have := t1 _ (hsub k hk)
    rwa [show 2 * (1 * k) = 2 * k by ring] at this
  by_cases hc : padicValNat 2 n % 818 = 409
  · exact (h1 n h hiff he b2 b3 b4 hf hc hK b6 b8 b9 b10 b11 b12 b13).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 b4 hf hc hK b6 b8 b9 b10 b11 b12 b13).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1
