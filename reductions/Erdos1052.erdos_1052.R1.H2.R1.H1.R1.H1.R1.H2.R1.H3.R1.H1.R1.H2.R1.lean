import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 19, a = padicValNat 2 n is odd, a >= 262, a is no odd multiple of any d <= 400 outside {1, 3, 4, 269, 292, 347, 353, 383}, at most 13 primes = 2 mod 3 divide a, 3 does not divide a, and the parent's list of excluded values holds)
-- by whether 269 divides a = padicValNat 2 n (the smallest prime still allowed to divide a), with new excluded
-- values proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- For odd a and odd d this says d divides a. Balance equation:
-- (2^a + 1)(3^19 + 1) prod (p + 1) = 2^(a+1) 3^19 prod p over the simple primes p.
-- The parent's list of excluded values is kept and extended (one list, in increasing order).
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   x55_sieve: a is no odd multiple of any of 58 new values d, 419 <= d <= 2593.
--   Each case: primes q of 2^d + 1 (and of 3^19 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in a prime with two sources (58).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the new form of the conditions, then the case split.
--
-- H1 (OPEN): a mod 538 = 269 (269 divides a).   H2 (OPEN): a mod 538 <> 269.
-- Both keep all parent conditions (the parent's list is implied) and add the new values.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1 hiding H1 H2 main

-- H1: a is bounded when 269 divides a.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 13) →
    padicValNat 2 n % 3 ≠ 0 →
    padicValNat 2 n % 538 = 269 →
    (∀ d ∈ ([419, 421, 433, 439, 443, 449, 461, 467, 479, 499, 509, 521, 523, 541, 557, 569, 577, 587, 593, 607, 617, 631,
      641, 647, 653, 659, 661, 677, 683, 709, 719, 727, 743, 751, 769, 773, 787, 797, 809, 821, 823, 853, 859, 877,
      881, 883, 887, 911, 919, 929, 937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103,
      1151, 1153, 1171, 1181, 1193, 1201, 1223, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1291, 1307, 1319, 1327, 1361, 1367, 1399, 1409,
      1427, 1439, 1451, 1481, 1483, 1487, 1493, 1499, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669,
      1699, 1721, 1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141, 2153,
      2203, 2221, 2237, 2239, 2243, 2251, 2269, 2273, 2281, 2293, 2333, 2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399, 2441, 2447,
      2477, 2503, 2543, 2549, 2551, 2579, 2593, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2819, 2851, 2903, 2939, 2953,
      2957, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3209, 3217, 3221, 3253, 3307, 3323, 3329, 3331, 3347, 3371, 3373, 3389, 3413, 3449,
      3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3691, 3709, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3919, 3923, 3929, 3947,
      3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4157, 4177, 4259, 4327] : List ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n ≤ A

-- H2: a is bounded when 269 does not divide a.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 13) →
    padicValNat 2 n % 3 ≠ 0 →
    padicValNat 2 n % 538 ≠ 269 →
    (∀ d ∈ ([419, 421, 433, 439, 443, 449, 461, 467, 479, 499, 509, 521, 523, 541, 557, 569, 577, 587, 593, 607, 617, 631,
      641, 647, 653, 659, 661, 677, 683, 709, 719, 727, 743, 751, 769, 773, 787, 797, 809, 821, 823, 853, 859, 877,
      881, 883, 887, 911, 919, 929, 937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103,
      1151, 1153, 1171, 1181, 1193, 1201, 1223, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1291, 1307, 1319, 1327, 1361, 1367, 1399, 1409,
      1427, 1439, 1451, 1481, 1483, 1487, 1493, 1499, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669,
      1699, 1721, 1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141, 2153,
      2203, 2221, 2237, 2239, 2243, 2251, 2269, 2273, 2281, 2293, 2333, 2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399, 2441, 2447,
      2477, 2503, 2543, 2549, 2551, 2579, 2593, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2819, 2851, 2903, 2939, 2953,
      2957, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3209, 3217, 3221, 3253, 3307, 3323, 3329, 3331, 3347, 3371, 3373, 3389, 3413, 3449,
      3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3691, 3709, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3919, 3923, 3929, 3947,
      3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4157, 4177, 4259, 4327] : List ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem x55_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ([419, 421, 443, 449, 509, 521, 523, 541, 569, 577, 593, 607, 617, 653, 709, 719, 769, 773, 797, 853, 877, 911,
      947, 967, 1039] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 419) h  -- d = 419: 7 | 41+1, 13+1
    rw [show (2:ℕ) ^ 419 = (2 ^ 200) ^ 2 * 2 ^ 19 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 19 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5867 : 5867 ∈ P := S2 5867 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5867 (by norm_num))
    have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 5867 g5867 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 421) h  -- d = 421: 13 | 4211+1, 389+1
    rw [show (2:ℕ) ^ 421 = (2 ^ 200) ^ 2 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4211 : 4211 ∈ P := S2 4211 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4211 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 4211 g4211 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 443) h  -- d = 443: 31 | 48731+1, 2851+1
    rw [show (2:ℕ) ^ 443 = (2 ^ 200) ^ 2 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 43 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g48731 : 48731 ∈ P := S2 48731 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48731 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 48731 g48731 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 449) h  -- d = 449: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 449 = (2 ^ 200) ^ 2 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 49 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4332851 : 4332851 ∈ P := S2 4332851 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4332851 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 4332851 g4332851 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 509) h  -- d = 509: 5 | 1019+1, 389+1
    rw [show (2:ℕ) ^ 509 = (2 ^ 200) ^ 2 * 2 ^ 109 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 109 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1019 : 1019 ∈ P := S2 1019 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1019 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1019 g1019 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 521) h  -- d = 521: 11 | 501203+1, 131+1
    rw [show (2:ℕ) ^ 521 = (2 ^ 200) ^ 2 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 121 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g501203 : 501203 ∈ P := S2 501203 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 501203 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 501203 g501203 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 523) h  -- d = 523: 11 | 36667531+1, 131+1
    rw [show (2:ℕ) ^ 523 = (2 ^ 200) ^ 2 * 2 ^ 123 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 123 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36667531 : 36667531 ∈ P := S2 36667531 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36667531 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 36667531 g36667531 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 541) h  -- d = 541: 23 | 2851+1, 229+1
    rw [show (2:ℕ) ^ 541 = (2 ^ 200) ^ 2 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g86561 : 86561 ∈ P := S2 86561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 86561 (by norm_num))
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 86561 g86561 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 569) h  -- d = 569: 11 | 197+1, 131+1
    rw [show (2:ℕ) ^ 569 = (2 ^ 200) ^ 2 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10243 : 10243 ∈ P := S2 10243 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10243 (by norm_num))
    have g197 : 197 ∈ P := S1 197 (by norm_num) (by norm_num) (hnz (by norm_num)) 10243 g10243 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 197 g197 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 577) h  -- d = 577: 5 | 19+1, 389+1
    rw [show (2:ℕ) ^ 577 = (2 ^ 200) ^ 2 * 2 ^ 177 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 177 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g75011 : 75011 ∈ P := S2 75011 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 75011 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 75011 g75011 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 593) h  -- d = 593: 11 | 1187+1, 131+1
    rw [show (2:ℕ) ^ 593 = (2 ^ 200) ^ 2 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1187 : 1187 ∈ P := S2 1187 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1187 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1187 g1187 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 607) h  -- d = 607: 5 | 389+1, 229+1
    rw [show (2:ℕ) ^ 607 = (2 ^ 200) ^ 3 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 7 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g115331 : 115331 ∈ P := S2 115331 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 115331 (by norm_num))
    have g1373 : 1373 ∈ P := S1 1373 (by norm_num) (by norm_num) (hnz (by norm_num)) 115331 g115331 (by norm_num)
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 1373 g1373 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 617) h  -- d = 617: 13 | 389+1, 103+1
    rw [show (2:ℕ) ^ 617 = (2 ^ 200) ^ 3 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 17 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g4937 : 4937 ∈ P := S2 4937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4937 (by norm_num))
    have g823 : 823 ∈ P := S1 823 (by norm_num) (by norm_num) (hnz (by norm_num)) 4937 g4937 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 823 g823 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 653) h  -- d = 653: 11 | 109+1, 131+1
    rw [show (2:ℕ) ^ 653 = (2 ^ 200) ^ 3 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 53 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1307 : 1307 ∈ P := S2 1307 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1307 (by norm_num))
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 1307 g1307 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 109 g109 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 709) h  -- d = 709: 11 | 263+1, 131+1
    rw [show (2:ℕ) ^ 709 = (2 ^ 200) ^ 3 * 2 ^ 109 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 109 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g340321 : 340321 ∈ P := S2 340321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 340321 (by norm_num))
    have g263 : 263 ∈ P := S1 263 (by norm_num) (by norm_num) (hnz (by norm_num)) 340321 g340321 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 263 g263 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 719) h  -- d = 719: 5 | 389+1, 8629+1
    rw [show (2:ℕ) ^ 719 = (2 ^ 200) ^ 3 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 119 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g34513 : 34513 ∈ P := S2 34513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34513 (by norm_num))
    have g17257 : 17257 ∈ P := S1 17257 (by norm_num) (by norm_num) (hnz (by norm_num)) 34513 g34513 (by norm_num)
    have g8629 : 8629 ∈ P := S1 8629 (by norm_num) (by norm_num) (hnz (by norm_num)) 17257 g17257 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 8629 g8629 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 769) h  -- d = 769: 11 | 18457+1, 131+1
    rw [show (2:ℕ) ^ 769 = (2 ^ 200) ^ 3 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36913 : 36913 ∈ P := S2 36913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36913 (by norm_num))
    have g18457 : 18457 ∈ P := S1 18457 (by norm_num) (by norm_num) (hnz (by norm_num)) 36913 g36913 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 18457 g18457 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 773) h  -- d = 773: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 773 = (2 ^ 200) ^ 3 * 2 ^ 173 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 173 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g533371 : 533371 ∈ P := S2 533371 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 533371 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 533371 g533371 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 797) h  -- d = 797: 11 | 16829+1, 131+1
    rw [show (2:ℕ) ^ 797 = (2 ^ 200) ^ 3 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 197 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g875107 : 875107 ∈ P := S2 875107 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 875107 (by norm_num))
    have g16829 : 16829 ∈ P := S1 16829 (by norm_num) (by norm_num) (hnz (by norm_num)) 875107 g875107 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 16829 g16829 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 853) h  -- d = 853: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 853 = (2 ^ 200) ^ 4 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 53 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g2465171 : 2465171 ∈ P := S2 2465171 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2465171 (by norm_num))
    have g68477 : 68477 ∈ P := S1 68477 (by norm_num) (by norm_num) (hnz (by norm_num)) 2465171 g2465171 (by norm_num)
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 68477 g68477 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 877) h  -- d = 877: 5 | 29819+1, 389+1
    rw [show (2:ℕ) ^ 877 = (2 ^ 200) ^ 4 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g29819 : 29819 ∈ P := S2 29819 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29819 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29819 g29819 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 911) h  -- d = 911: 5 | 389+1, 409+1
    rw [show (2:ℕ) ^ 911 = (2 ^ 200) ^ 4 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 111 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g830833 : 830833 ∈ P := S2 830833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 830833 (by norm_num))
    have g3271 : 3271 ∈ P := S1 3271 (by norm_num) (by norm_num) (hnz (by norm_num)) 830833 g830833 (by norm_num)
    have g409 : 409 ∈ P := S1 409 (by norm_num) (by norm_num) (hnz (by norm_num)) 3271 g3271 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 409 g409 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 947) h  -- d = 947: 5 | 13259+1, 389+1
    rw [show (2:ℕ) ^ 947 = (2 ^ 200) ^ 4 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13259 : 13259 ∈ P := S2 13259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13259 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 13259 g13259 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 967) h  -- d = 967: 23 | 2851+1, 4691+1
    rw [show (2:ℕ) ^ 967 = (2 ^ 200) ^ 4 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g440953 : 440953 ∈ P := S2 440953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 440953 (by norm_num))
    have g4691 : 4691 ∈ P := S1 4691 (by norm_num) (by norm_num) (hnz (by norm_num)) 440953 g440953 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 4691 g4691 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1039) h  -- d = 1039: 5 | 829+1, 389+1
    rw [show (2:ℕ) ^ 1039 = (2 ^ 200) ^ 5 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g155851 : 155851 ∈ P := S2 155851 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 155851 (by norm_num))
    have g829 : 829 ∈ P := S1 829 (by norm_num) (by norm_num) (hnz (by norm_num)) 155851 g155851 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 829 g829 389 g389 (by norm_num) (by norm_num)) (by norm_num)

theorem x55_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ([1103, 1153, 1201, 1229, 1291, 1409, 1483, 1511, 1523, 1531, 1559, 1601, 1667, 1669, 1699, 1759, 1823, 1889, 1933, 1979, 1987, 2129,
      2141, 2203, 2237] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1103) h  -- d = 1103: 5 | 227219+1, 389+1
    rw [show (2:ℕ) ^ 1103 = (2 ^ 200) ^ 5 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g227219 : 227219 ∈ P := S2 227219 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 227219 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 227219 g227219 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1153) h  -- d = 1153: 23 | 2851+1, 137+1
    rw [show (2:ℕ) ^ 1153 = (2 ^ 200) ^ 5 * 2 ^ 153 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 153 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g27673 : 27673 ∈ P := S2 27673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27673 (by norm_num))
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 27673 g27673 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1201) h  -- d = 1201: 11 | 131+1, 80167+1
    rw [show (2:ℕ) ^ 1201 = (2 ^ 200) ^ 6 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 1 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g1924003 : 1924003 ∈ P := S2 1924003 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1924003 (by norm_num))
    have g481001 : 481001 ∈ P := S1 481001 (by norm_num) (by norm_num) (hnz (by norm_num)) 1924003 g1924003 (by norm_num)
    have g80167 : 80167 ∈ P := S1 80167 (by norm_num) (by norm_num) (hnz (by norm_num)) 481001 g481001 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 80167 g80167 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1229) h  -- d = 1229: 5 | 2459+1, 389+1
    rw [show (2:ℕ) ^ 1229 = (2 ^ 200) ^ 6 * 2 ^ 29 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 29 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2459 : 2459 ∈ P := S2 2459 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2459 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2459 g2459 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1291) h  -- d = 1291: 11 | 263+1, 131+1
    rw [show (2:ℕ) ^ 1291 = (2 ^ 200) ^ 6 * 2 ^ 91 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 91 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28403 : 28403 ∈ P := S2 28403 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28403 (by norm_num))
    have g263 : 263 ∈ P := S1 263 (by norm_num) (by norm_num) (hnz (by norm_num)) 28403 g28403 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 263 g263 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1409) h  -- d = 1409: 5 | 2819+1, 389+1
    rw [show (2:ℕ) ^ 1409 = (2 ^ 200) ^ 7 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2819 : 2819 ∈ P := S2 2819 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2819 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2819 g2819 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1483) h  -- d = 1483: 13 | 296243+1, 389+1
    rw [show (2:ℕ) ^ 1483 = (2 ^ 200) ^ 7 * 2 ^ 83 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 83 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g31994243 : 31994243 ∈ P := S2 31994243 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31994243 (by norm_num))
    have g296243 : 296243 ∈ P := S1 296243 (by norm_num) (by norm_num) (hnz (by norm_num)) 31994243 g31994243 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 296243 g296243 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1511) h  -- d = 1511: 7 | 2267+1, 13+1
    rw [show (2:ℕ) ^ 1511 = (2 ^ 200) ^ 7 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 111 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9067 : 9067 ∈ P := S2 9067 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9067 (by norm_num))
    have g2267 : 2267 ∈ P := S1 2267 (by norm_num) (by norm_num) (hnz (by norm_num)) 9067 g9067 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2267 g2267 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1523) h  -- d = 1523: 7 | 1777+1, 13+1
    rw [show (2:ℕ) ^ 1523 = (2 ^ 200) ^ 7 * 2 ^ 123 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 123 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21323 : 21323 ∈ P := S2 21323 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21323 (by norm_num))
    have g1777 : 1777 ∈ P := S1 1777 (by norm_num) (by norm_num) (hnz (by norm_num)) 21323 g21323 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1777 g1777 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1531) h  -- d = 1531: 31 | 24260227+1, 2851+1
    rw [show (2:ℕ) ^ 1531 = (2 ^ 200) ^ 7 * 2 ^ 131 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 131 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24260227 : 24260227 ∈ P := S2 24260227 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24260227 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 24260227 g24260227 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1559) h  -- d = 1559: 11 | 12473+1, 131+1
    rw [show (2:ℕ) ^ 1559 = (2 ^ 200) ^ 7 * 2 ^ 159 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 159 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12473 : 12473 ∈ P := S2 12473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12473 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 12473 g12473 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1601) h  -- d = 1601: 5 | 89+1, 389+1
    rw [show (2:ℕ) ^ 1601 = (2 ^ 200) ^ 8 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 1 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3203 : 3203 ∈ P := S2 3203 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3203 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 3203 g3203 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1667) h  -- d = 1667: 23 | 6064547+1, 2851+1
    rw [show (2:ℕ) ^ 1667 = (2 ^ 200) ^ 8 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 67 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6064547 : 6064547 ∈ P := S2 6064547 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6064547 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 6064547 g6064547 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1669) h  -- d = 1669: 13 | 16691+1, 389+1
    rw [show (2:ℕ) ^ 1669 = (2 ^ 200) ^ 8 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16691 : 16691 ∈ P := S2 16691 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16691 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 16691 g16691 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1699) h  -- d = 1699: 11 | 118931+1, 131+1
    rw [show (2:ℕ) ^ 1699 = (2 ^ 200) ^ 8 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g118931 : 118931 ∈ P := S2 118931 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 118931 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 118931 g118931 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1759) h  -- d = 1759: 11 | 131+1, 43+1
    rw [show (2:ℕ) ^ 1759 = (2 ^ 200) ^ 8 * 2 ^ 159 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 159 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g15099257 : 15099257 ∈ P := S2 15099257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15099257 (by norm_num))
    have g2516543 : 2516543 ∈ P := S1 2516543 (by norm_num) (by norm_num) (hnz (by norm_num)) 15099257 g15099257 (by norm_num)
    have g257 : 257 ∈ P := S1 257 (by norm_num) (by norm_num) (hnz (by norm_num)) 2516543 g2516543 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1823) h  -- d = 1823: 131 | 43753+1, 101917+1
    rw [show (2:ℕ) ^ 1823 = (2 ^ 200) ^ 9 * 2 ^ 23 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 23 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43753 : 43753 ∈ P := S2 43753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43753 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 43753 g43753 101917 g101917 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1889) h  -- d = 1889: 5 | 3779+1, 389+1
    rw [show (2:ℕ) ^ 1889 = (2 ^ 200) ^ 9 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 89 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3779 : 3779 ∈ P := S2 3779 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3779 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3779 g3779 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1933) h  -- d = 1933: 13 | 139177+1, 389+1
    rw [show (2:ℕ) ^ 1933 = (2 ^ 200) ^ 9 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g278353 : 278353 ∈ P := S2 278353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 278353 (by norm_num))
    have g139177 : 139177 ∈ P := S1 139177 (by norm_num) (by norm_num) (hnz (by norm_num)) 278353 g278353 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 139177 g139177 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1979) h  -- d = 1979: 5 | 389+1, 29+1
    rw [show (2:ℕ) ^ 1979 = (2 ^ 200) ^ 9 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 179 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g8802593 : 8802593 ∈ P := S2 8802593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8802593 (by norm_num))
    have g811 : 811 ∈ P := S1 811 (by norm_num) (by norm_num) (hnz (by norm_num)) 8802593 g8802593 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 811 g811 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1987) h  -- d = 1987: 11 | 11923+1, 131+1
    rw [show (2:ℕ) ^ 1987 = (2 ^ 200) ^ 9 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 187 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11923 : 11923 ∈ P := S2 11923 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11923 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 11923 g11923 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2129) h  -- d = 2129: 5 | 4259+1, 389+1
    rw [show (2:ℕ) ^ 2129 = (2 ^ 200) ^ 10 * 2 ^ 129 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 129 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4259 : 4259 ∈ P := S2 4259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4259 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4259 g4259 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2141) h  -- d = 2141: 7 | 4283+1, 13+1
    rw [show (2:ℕ) ^ 2141 = (2 ^ 200) ^ 10 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4283 : 4283 ∈ P := S2 4283 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4283 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4283 g4283 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2203) h  -- d = 2203: 5 | 13219+1, 389+1
    rw [show (2:ℕ) ^ 2203 = (2 ^ 200) ^ 11 * 2 ^ 3 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 3 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13219 : 13219 ∈ P := S2 13219 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13219 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 13219 g13219 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2237) h  -- d = 2237: 11 | 131+1, 43+1
    rw [show (2:ℕ) ^ 2237 = (2 ^ 200) ^ 11 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 37 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g4670857 : 4670857 ∈ P := S2 4670857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4670857 (by norm_num))
    have g4643 : 4643 ∈ P := S1 4643 (by norm_num) (by norm_num) (hnz (by norm_num)) 4670857 g4670857 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 4643 g4643 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 43 g43 (by norm_num) (by norm_num)) (by norm_num)

theorem x55_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ([2251, 2281, 2339, 2377, 2381, 2393, 2551, 2593] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2251) h  -- d = 2251: 23 | 36017+1, 2851+1
    rw [show (2:ℕ) ^ 2251 = (2 ^ 200) ^ 11 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36017 : 36017 ∈ P := S2 36017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36017 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 36017 g36017 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2281) h  -- d = 2281: 31 | 2851+1, 557+1
    rw [show (2:ℕ) ^ 2281 = (2 ^ 200) ^ 11 * 2 ^ 81 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 81 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g95803 : 95803 ∈ P := S2 95803 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 95803 (by norm_num))
    have g557 : 557 ∈ P := S1 557 (by norm_num) (by norm_num) (hnz (by norm_num)) 95803 g95803 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 557 g557 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2339) h  -- d = 2339: 5 | 3119+1, 389+1
    rw [show (2:ℕ) ^ 2339 = (2 ^ 200) ^ 11 * 2 ^ 139 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 139 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18713 : 18713 ∈ P := S2 18713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18713 (by norm_num))
    have g3119 : 3119 ∈ P := S1 3119 (by norm_num) (by norm_num) (hnz (by norm_num)) 18713 g18713 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3119 g3119 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2377) h  -- d = 2377: 5 | 11489+1, 389+1
    rw [show (2:ℕ) ^ 2377 = (2 ^ 200) ^ 11 * 2 ^ 177 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 177 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g137867 : 137867 ∈ P := S2 137867 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 137867 (by norm_num))
    have g11489 : 11489 ∈ P := S1 11489 (by norm_num) (by norm_num) (hnz (by norm_num)) 137867 g137867 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11489 g11489 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2381) h  -- d = 2381: 5 | 29+1, 389+1
    rw [show (2:ℕ) ^ 2381 = (2 ^ 200) ^ 11 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 181 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g228577 : 228577 ∈ P := S2 228577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 228577 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 228577 g228577 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2393) h  -- d = 2393: 5 | 19+1, 389+1
    rw [show (2:ℕ) ^ 2393 = (2 ^ 200) ^ 11 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4787 : 4787 ∈ P := S2 4787 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4787 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 4787 g4787 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2551) h  -- d = 2551: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 2551 = (2 ^ 200) ^ 12 * 2 ^ 151 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 151 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15307 : 15307 ∈ P := S2 15307 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15307 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 15307 g15307 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2593) h  -- d = 2593: 5 | 1069+1, 389+1
    rw [show (2:ℕ) ^ 2593 = (2 ^ 200) ^ 12 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8821387 : 8821387 ∈ P := S2 8821387 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8821387 (by norm_num))
    have g1069 : 1069 ∈ P := S1 1069 (by norm_num) (by norm_num) (hnz (by norm_num)) 8821387 g8821387 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1069 g1069 389 g389 (by norm_num) (by norm_num)) (by norm_num)

theorem x55_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ (([419, 421, 443, 449, 509, 521, 523, 541, 569, 577, 593, 607, 617, 653, 709, 719, 769, 773, 797, 853, 877, 911,
      947, 967, 1039] : List ℕ) ++
  ([1103, 1153, 1201, 1229, 1291, 1409, 1483, 1511, 1523, 1531, 1559, 1601, 1667, 1669, 1699, 1759, 1823, 1889, 1933, 1979, 1987, 2129,
      2141, 2203, 2237] : List ℕ) ++
  ([2251, 2281, 2339, 2377, 2381, 2393, 2551, 2593] : List ℕ)), m % (2 * d) ≠ d := by
  intro d hd
  simp only [List.mem_append] at hd
  rcases hd with (h | h) | h
  · exact x55_c0 hP h3P E d h
  · exact x55_c1 hP h3P E d h
  · exact x55_c2 hP h3P E d h

-- Section 2. Helper lemmas.
-- For odd a: d divides a exactly when a is an odd multiple of d.
theorem x55_od {a d : ℕ} (hd : d ∣ a) (ha : a % 2 = 1) : a % (2 * d) = d := by
  obtain ⟨e, rfl⟩ := hd
  have hde := Nat.odd_mul.mp (Nat.odd_iff.mpr ha)
  have h1 : d % 2 = 1 := Nat.odd_iff.mp hde.1
  have h2 : e % 2 = 1 := Nat.odd_iff.mp hde.2
  obtain ⟨s, rfl⟩ : ∃ s, e = 2 * s + 1 := ⟨e / 2, by omega⟩
  rw [show d * (2 * s + 1) = d + 2 * d * s by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

-- Section 3. The step.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he hodd b3 hb b5 b6 hf => ?_⟩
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
  have t1 := x55_sieve hP h3P E
  rw [ha] at t1
  have hPP : ∀ d ∈ ([433, 439, 461, 467, 479, 499, 557, 587, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 809, 821, 823,
      859, 881, 883, 887, 919, 929, 937, 941, 971, 977, 991, 997, 1009, 1013, 1021, 1049, 1093, 1097, 1151, 1171, 1181, 1193,
      1223, 1237, 1249, 1277, 1279, 1283, 1289, 1307, 1319, 1327, 1361, 1367, 1399, 1427, 1439, 1451, 1481, 1487, 1493, 1499, 1567, 1571,
      1579, 1609, 1613, 1621, 1627, 1721, 1733, 1789, 1871, 1949, 1973, 2017, 2027, 2029, 2069, 2081, 2099, 2153, 2221, 2239, 2243, 2269,
      2273, 2293, 2333, 2341, 2347, 2357, 2383, 2399, 2441, 2447, 2477, 2503, 2543, 2549, 2579, 2609, 2647, 2689, 2693, 2699, 2707, 2711,
      2719, 2741, 2753, 2819, 2851, 2903, 2939, 2953, 2957, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3209, 3217, 3221, 3253, 3307, 3323,
      3329, 3331, 3347, 3371, 3373, 3389, 3413, 3449, 3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3691, 3709, 3761, 3769, 3803,
      3821, 3863, 3877, 3881, 3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4157, 4177, 4259,
      4327] : List ℕ), d ∈ (({433, 439, 461, 467, 479, 499, 557, 587, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 809, 821, 823, 859, 881, 883} : Finset ℕ) ∪
      ({887, 919, 929, 937, 941, 971, 977, 991, 997, 1009, 1013, 1021, 1049, 1093, 1097, 1151, 1171, 1181, 1193, 1223, 1237, 1249, 1277, 1279, 1283} : Finset ℕ) ∪
      ({1289, 1307, 1319, 1327, 1361, 1367, 1399, 1427, 1439, 1451, 1481, 1487, 1493, 1499, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1721, 1733, 1789, 1871} : Finset ℕ) ∪
      ({1949, 1973, 2017, 2027, 2029, 2069, 2081, 2099, 2153, 2221, 2239, 2243, 2269, 2273, 2293, 2333, 2341, 2347, 2357, 2383, 2399, 2441, 2447, 2477, 2503} : Finset ℕ) ∪
      ({2543, 2549, 2579, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2819, 2851, 2903, 2939, 2953, 2957, 3037, 3061, 3067, 3089, 3121, 3137} : Finset ℕ) ∪
      ({3167, 3209, 3217, 3221, 3253, 3307, 3323, 3329, 3331, 3347, 3371, 3373, 3389, 3413, 3449, 3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3691} : Finset ℕ) ∪
      ({3709, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4157, 4177} : Finset ℕ) ∪
      ({4259, 4327} : Finset ℕ)) := by decide +kernel
  have hD : ∀ d ∈ (([433, 439, 461, 467, 479, 499, 557, 587, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 809, 821, 823,
      859, 881, 883, 887, 919, 929, 937, 941, 971, 977, 991, 997, 1009, 1013, 1021, 1049, 1093, 1097, 1151, 1171, 1181, 1193,
      1223, 1237, 1249, 1277, 1279, 1283, 1289, 1307, 1319, 1327, 1361, 1367, 1399, 1427, 1439, 1451, 1481, 1487, 1493, 1499, 1567, 1571,
      1579, 1609, 1613, 1621, 1627, 1721, 1733, 1789, 1871, 1949, 1973, 2017, 2027, 2029, 2069, 2081, 2099, 2153, 2221, 2239, 2243, 2269,
      2273, 2293, 2333, 2341, 2347, 2357, 2383, 2399, 2441, 2447, 2477, 2503, 2543, 2549, 2579, 2609, 2647, 2689, 2693, 2699, 2707, 2711,
      2719, 2741, 2753, 2819, 2851, 2903, 2939, 2953, 2957, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3209, 3217, 3221, 3253, 3307, 3323,
      3329, 3331, 3347, 3371, 3373, 3389, 3413, 3449, 3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3691, 3709, 3761, 3769, 3803,
      3821, 3863, 3877, 3881, 3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4157, 4177, 4259,
      4327] : List ℕ) ++
      (([419, 421, 443, 449, 509, 521, 523, 541, 569, 577, 593, 607, 617, 653, 709, 719, 769, 773, 797, 853, 877, 911,
      947, 967, 1039] : List ℕ) ++
  ([1103, 1153, 1201, 1229, 1291, 1409, 1483, 1511, 1523, 1531, 1559, 1601, 1667, 1669, 1699, 1759, 1823, 1889, 1933, 1979, 1987, 2129,
      2141, 2203, 2237] : List ℕ) ++
  ([2251, 2281, 2339, 2377, 2381, 2393, 2551, 2593] : List ℕ))), padicValNat 2 n % (2 * d) ≠ d := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hf d (hPP d hd)
    · exact t1 d hd
  have hsp : ∀ d ∈ ([419, 421, 433, 439, 443, 449, 461, 467, 479, 499, 509, 521, 523, 541, 557, 569, 577, 587, 593, 607, 617, 631,
      641, 647, 653, 659, 661, 677, 683, 709, 719, 727, 743, 751, 769, 773, 787, 797, 809, 821, 823, 853, 859, 877,
      881, 883, 887, 911, 919, 929, 937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103,
      1151, 1153, 1171, 1181, 1193, 1201, 1223, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1291, 1307, 1319, 1327, 1361, 1367, 1399, 1409,
      1427, 1439, 1451, 1481, 1483, 1487, 1493, 1499, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669,
      1699, 1721, 1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141, 2153,
      2203, 2221, 2237, 2239, 2243, 2251, 2269, 2273, 2281, 2293, 2333, 2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399, 2441, 2447,
      2477, 2503, 2543, 2549, 2551, 2579, 2593, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2819, 2851, 2903, 2939, 2953,
      2957, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3209, 3217, 3221, 3253, 3307, 3323, 3329, 3331, 3347, 3371, 3373, 3389, 3413, 3449,
      3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3691, 3709, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3919, 3923, 3929, 3947,
      3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4157, 4177, 4259, 4327] : List ℕ), d ∈ (([433, 439, 461, 467, 479, 499, 557, 587, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 809, 821, 823,
      859, 881, 883, 887, 919, 929, 937, 941, 971, 977, 991, 997, 1009, 1013, 1021, 1049, 1093, 1097, 1151, 1171, 1181, 1193,
      1223, 1237, 1249, 1277, 1279, 1283, 1289, 1307, 1319, 1327, 1361, 1367, 1399, 1427, 1439, 1451, 1481, 1487, 1493, 1499, 1567, 1571,
      1579, 1609, 1613, 1621, 1627, 1721, 1733, 1789, 1871, 1949, 1973, 2017, 2027, 2029, 2069, 2081, 2099, 2153, 2221, 2239, 2243, 2269,
      2273, 2293, 2333, 2341, 2347, 2357, 2383, 2399, 2441, 2447, 2477, 2503, 2543, 2549, 2579, 2609, 2647, 2689, 2693, 2699, 2707, 2711,
      2719, 2741, 2753, 2819, 2851, 2903, 2939, 2953, 2957, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3209, 3217, 3221, 3253, 3307, 3323,
      3329, 3331, 3347, 3371, 3373, 3389, 3413, 3449, 3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3691, 3709, 3761, 3769, 3803,
      3821, 3863, 3877, 3881, 3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4157, 4177, 4259,
      4327] : List ℕ) ++
      (([419, 421, 443, 449, 509, 521, 523, 541, 569, 577, 593, 607, 617, 653, 709, 719, 769, 773, 797, 853, 877, 911,
      947, 967, 1039] : List ℕ) ++
  ([1103, 1153, 1201, 1229, 1291, 1409, 1483, 1511, 1523, 1531, 1559, 1601, 1667, 1669, 1699, 1759, 1823, 1889, 1933, 1979, 1987, 2129,
      2141, 2203, 2237] : List ℕ) ++
  ([2251, 2281, 2339, 2377, 2381, 2393, 2551, 2593] : List ℕ))) := by decide +kernel
  have hK : ∀ d ∈ ([419, 421, 433, 439, 443, 449, 461, 467, 479, 499, 509, 521, 523, 541, 557, 569, 577, 587, 593, 607, 617, 631,
      641, 647, 653, 659, 661, 677, 683, 709, 719, 727, 743, 751, 769, 773, 787, 797, 809, 821, 823, 853, 859, 877,
      881, 883, 887, 911, 919, 929, 937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103,
      1151, 1153, 1171, 1181, 1193, 1201, 1223, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1291, 1307, 1319, 1327, 1361, 1367, 1399, 1409,
      1427, 1439, 1451, 1481, 1483, 1487, 1493, 1499, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669,
      1699, 1721, 1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141, 2153,
      2203, 2221, 2237, 2239, 2243, 2251, 2269, 2273, 2281, 2293, 2333, 2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399, 2441, 2447,
      2477, 2503, 2543, 2549, 2551, 2579, 2593, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2819, 2851, 2903, 2939, 2953,
      2957, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3209, 3217, 3221, 3253, 3307, 3323, 3329, 3331, 3347, 3371, 3373, 3389, 3413, 3449,
      3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3691, 3709, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3919, 3923, 3929, 3947,
      3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4157, 4177, 4259, 4327] : List ℕ), padicValNat 2 n % (2 * d) ≠ d :=
    fun d hd => hD d (hsp d hd)
  by_cases hc : padicValNat 2 n % 538 = 269
  · exact (h1 n h hiff he hodd b3 hb b5 b6 hc hK).trans (le_max_left _ _)
  · exact (h2 n h hiff he hodd b3 hb b5 b6 hc hK).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
