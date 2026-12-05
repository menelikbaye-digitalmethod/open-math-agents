import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1
-- (3 is the only repeated odd prime of n, its exponent is 13, a = padicValNat 2 n >= 262 is odd and prime to 3, 5, 7, every prime factor of a is at least 401 or one of 269, 353, 383, and no prime of the parent's list 419..683 divides a)
-- after extending its prime sieve on a = padicValNat 2 n from 683 to 3673. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: P = the simple odd primes of n, balance equation
--   (2^a + 1)(1 + 3^13) prod_P (p + 1) = 2^(a+1) 3^13 prod_P p.
-- As a is odd, a prime q dividing a makes a an odd multiple of q, so 2^q + 1 divides 2^a + 1.
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   w8_sieve: no prime q among 188 new primes, 719 <= q <= 3673, divides a: the primes of 2^q + 1 below
--   4.3 * 10^7 (divisibility checked by reduce_mod_char) and of 1 + 3^13 other than 2 are simple primes of n, odd
--   primes other than 3 of p + 1 for a simple p are simple again, and each chain ends in
--   a prime with two sources (142), a square dividing some p+1 (46).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   w8_v*: kernel computations that every prime q in [401, 3673] is in the survivor list S below, in the parent's
--   list, or among the new primes (trial division rules out composite q).
--   main: the parent's list and the new sieve give the survivor form; then the case split.
--
-- S = the 218 primes in [401, 3673] with no chain closing (and not in the parent's list).
-- H1 (OPEN): the parent conditions with the sieve in survivor form up to 3673, and some prime q in [401, 3673]
--   (necessarily in S) divides a.
-- H2 (OPEN): the parent conditions, and no prime in [401, 3673] divides a.
-- Both keep all parent conditions (the parent's prime list is implied). No known unitary perfect number satisfies them.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 main

-- H1: a prime of S up to 3673 divides a.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    ¬ 3 ∣ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n →
    ¬ 7 ∣ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ q, q.Prime → q ∣ padicValNat 2 n → 401 ≤ q ∨ q = 269 ∨ q = 353 ∨ q = 383) →
    (∀ q, q.Prime → 401 ≤ q → q ≤ 3673 → q ∉ ([401, 409, 431, 457, 463, 487, 491, 503, 521, 547, 563, 571, 593, 601, 613, 619, 643, 691, 701, 709, 733, 739, 757, 761, 811, 827, 829, 839, 857, 863, 907, 953, 983, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1109, 1117, 1123, 1129, 1163, 1187, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1423, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1543, 1549, 1553, 1583, 1597, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2557, 2591, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613, 3617, 3623, 3637] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q, q.Prime ∧ 401 ≤ q ∧ q ≤ 3673 ∧ q ∣ padicValNat 2 n) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 8) →
    padicValNat 2 n ≤ A

-- H2: no prime in [401, 3673] divides a.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    ¬ 3 ∣ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n →
    ¬ 7 ∣ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ q, q.Prime → q ∣ padicValNat 2 n → 401 ≤ q ∨ q = 269 ∨ q = 353 ∨ q = 383) →
    (∀ q, q.Prime → 401 ≤ q → q ≤ 3673 → ¬ q ∣ padicValNat 2 n) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 8) →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem w8_bud_cons {m j i q : ℕ} {P S : Finset ℕ}
    (h : S ⊆ P ∧ 3 ^ j ∣ (2 ^ m + 1) * ∏ p ∈ S, (p + 1)) (hq : q ∈ P) (hqS : q ∉ S)
    (h3 : 3 ^ i ∣ q + 1) :
    insert q S ⊆ P ∧ 3 ^ (j + i) ∣ (2 ^ m + 1) * ∏ p ∈ insert q S, (p + 1) := by
  refine ⟨Finset.insert_subset hq h.1, ?_⟩
  rw [Finset.prod_insert hqS, pow_add]
  have e1 : (2 ^ m + 1) * ((q + 1) * ∏ p ∈ S, (p + 1)) =
      ((2 ^ m + 1) * ∏ p ∈ S, (p + 1)) * (q + 1) := by ring
  rw [e1]
  exact mul_dvd_mul h.2 h3

theorem w8_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ([719, 727, 743, 751, 769, 773, 787, 797, 809, 821, 823, 853, 859, 877, 881, 883, 887, 911, 919, 929] : List ℕ), m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 719: S3 5 [19, 8629]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have q34513 : 34513 ∣ 2 ^ 719 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g34513 : 34513 ∈ P := S2 34513 (by norm_num) (by norm_num) (hnz (by norm_num)) (q34513.trans hd)
    have g17257 : 17257 ∈ P := S1 17257 (by norm_num) (by norm_num) (hnz (by norm_num)) 34513 g34513 (by norm_num)
    have g8629 : 8629 ∈ P := S1 8629 (by norm_num) (by norm_num) (hnz (by norm_num)) 17257 g17257 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 8629 g8629 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 727: S3 5 [19, 139]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have q11633 : 11633 ∣ 2 ^ 727 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g11633 : 11633 ∈ P := S2 11633 (by norm_num) (by norm_num) (hnz (by norm_num)) (q11633.trans hd)
    have g277 : 277 ∈ P := S1 277 (by norm_num) (by norm_num) (hnz (by norm_num)) 11633 g11633 (by norm_num)
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 277 g277 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 139 g139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 743: S3 5 [4343579, 59]
    have q4343579 : 4343579 ∣ 2 ^ 743 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g4343579 : 4343579 ∈ P := S2 4343579 (by norm_num) (by norm_num) (hnz (by norm_num)) (q4343579.trans hd)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 4343579 g4343579 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4343579 g4343579 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 751: S3 11 [274867, 6247]
    have q274867 : 274867 ∣ 2 ^ 751 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g274867 : 274867 ∈ P := S2 274867 (by norm_num) (by norm_num) (hnz (by norm_num)) (q274867.trans hd)
    have g6247 : 6247 ∈ P := S1 6247 (by norm_num) (by norm_num) (hnz (by norm_num)) 274867 g274867 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 274867 g274867 6247 g6247 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 769: S3 5 [19, 839]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have q36913 : 36913 ∣ 2 ^ 769 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g36913 : 36913 ∈ P := S2 36913 (by norm_num) (by norm_num) (hnz (by norm_num)) (q36913.trans hd)
    have g18457 : 18457 ∈ P := S1 18457 (by norm_num) (by norm_num) (hnz (by norm_num)) 36913 g36913 (by norm_num)
    have g839 : 839 ∈ P := S1 839 (by norm_num) (by norm_num) (hnz (by norm_num)) 18457 g18457 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 839 g839 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 773: S3 19 [398581, 37]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q533371 : 533371 ∣ 2 ^ 773 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g533371 : 533371 ∈ P := S2 533371 (by norm_num) (by norm_num) (hnz (by norm_num)) (q533371.trans hd)
    have g443 : 443 ∈ P := S1 443 (by norm_num) (by norm_num) (hnz (by norm_num)) 533371 g533371 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 443 g443 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 787: S3 5 [78569, 19]
    have q942827 : 942827 ∣ 2 ^ 787 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g942827 : 942827 ∈ P := S2 942827 (by norm_num) (by norm_num) (hnz (by norm_num)) (q942827.trans hd)
    have g78569 : 78569 ∈ P := S1 78569 (by norm_num) (by norm_num) (hnz (by norm_num)) 942827 g942827 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 78569 g78569 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 797: S3 17 [398581, 16829]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q875107 : 875107 ∣ 2 ^ 797 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g875107 : 875107 ∈ P := S2 875107 (by norm_num) (by norm_num) (hnz (by norm_num)) (q875107.trans hd)
    have g16829 : 16829 ∈ P := S1 16829 (by norm_num) (by norm_num) (hnz (by norm_num)) 875107 g875107 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 16829 g16829 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 809: S3 11 [14563, 601897]
    have q14563 : 14563 ∣ 2 ^ 809 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g14563 : 14563 ∈ P := S2 14563 (by norm_num) (by norm_num) (hnz (by norm_num)) (q14563.trans hd)
    have q601897 : 601897 ∣ 2 ^ 809 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g601897 : 601897 ∈ P := S2 601897 (by norm_num) (by norm_num) (hnz (by norm_num)) (q601897.trans hd)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 14563 g14563 601897 g601897 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 821: S3 5 [6569, 19]
    have q6569 : 6569 ∣ 2 ^ 821 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g6569 : 6569 ∈ P := S2 6569 (by norm_num) (by norm_num) (hnz (by norm_num)) (q6569.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6569 g6569 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 823: S3 17 [398581, 11287]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q316033 : 316033 ∣ 2 ^ 823 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g316033 : 316033 ∈ P := S2 316033 (by norm_num) (by norm_num) (hnz (by norm_num)) (q316033.trans hd)
    have g158017 : 158017 ∈ P := S1 158017 (by norm_num) (by norm_num) (hnz (by norm_num)) 316033 g316033 (by norm_num)
    have g11287 : 11287 ∈ P := S1 11287 (by norm_num) (by norm_num) (hnz (by norm_num)) 158017 g158017 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 11287 g11287 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 853: S3 17 [398581, 101]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q2465171 : 2465171 ∣ 2 ^ 853 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2465171 : 2465171 ∈ P := S2 2465171 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2465171.trans hd)
    have g68477 : 68477 ∈ P := S1 68477 (by norm_num) (by norm_num) (hnz (by norm_num)) 2465171 g2465171 (by norm_num)
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 68477 g68477 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 859: S6 5 [499]
    have q4045891 : 4045891 ∣ 2 ^ 859 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g4045891 : 4045891 ∈ P := S2 4045891 (by norm_num) (by norm_num) (hnz (by norm_num)) (q4045891.trans hd)
    have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 4045891 g4045891 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 877: S3 5 [29819, 19]
    have q29819 : 29819 ∣ 2 ^ 877 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g29819 : 29819 ∈ P := S2 29819 (by norm_num) (by norm_num) (hnz (by norm_num)) (q29819.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29819 g29819 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 881: S6 5 [42295049]
    have q42295049 : 42295049 ∣ 2 ^ 881 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g42295049 : 42295049 ∈ P := S2 42295049 (by norm_num) (by norm_num) (hnz (by norm_num)) (q42295049.trans hd)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 42295049 g42295049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 883: S3 7 [294923, 10597]
    have q294923 : 294923 ∣ 2 ^ 883 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g294923 : 294923 ∈ P := S2 294923 (by norm_num) (by norm_num) (hnz (by norm_num)) (q294923.trans hd)
    have q21193 : 21193 ∣ 2 ^ 883 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g21193 : 21193 ∈ P := S2 21193 (by norm_num) (by norm_num) (hnz (by norm_num)) (q21193.trans hd)
    have g10597 : 10597 ∈ P := S1 10597 (by norm_num) (by norm_num) (hnz (by norm_num)) 21193 g21193 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 294923 g294923 10597 g10597 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 887: S6 11 [5323]
    have q5323 : 5323 ∣ 2 ^ 887 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g5323 : 5323 ∈ P := S2 5323 (by norm_num) (by norm_num) (hnz (by norm_num)) (q5323.trans hd)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 5323 g5323 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 911: S3 5 [19, 409]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have q830833 : 830833 ∣ 2 ^ 911 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g830833 : 830833 ∈ P := S2 830833 (by norm_num) (by norm_num) (hnz (by norm_num)) (q830833.trans hd)
    have g3271 : 3271 ∈ P := S1 3271 (by norm_num) (by norm_num) (hnz (by norm_num)) 830833 g830833 (by norm_num)
    have g409 : 409 ∈ P := S1 409 (by norm_num) (by norm_num) (hnz (by norm_num)) 3271 g3271 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 409 g409 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 919: S6 5 [118799]
    have q14968673 : 14968673 ∣ 2 ^ 919 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g14968673 : 14968673 ∈ P := S2 14968673 (by norm_num) (by norm_num) (hnz (by norm_num)) (q14968673.trans hd)
    have g118799 : 118799 ∈ P := S1 118799 (by norm_num) (by norm_num) (hnz (by norm_num)) 14968673 g14968673 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 118799 g118799 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 929: S3 19 [8243947, 398581]
    have q8243947 : 8243947 ∣ 2 ^ 929 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g8243947 : 8243947 ∈ P := S2 8243947 (by norm_num) (by norm_num) (hnz (by norm_num)) (q8243947.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 8243947 g8243947 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)

theorem w8_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ([937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181] : List ℕ), m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 937: S3 5 [20795779, 40172939]
    have q20795779 : 20795779 ∣ 2 ^ 937 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g20795779 : 20795779 ∈ P := S2 20795779 (by norm_num) (by norm_num) (hnz (by norm_num)) (q20795779.trans hd)
    have q40172939 : 40172939 ∣ 2 ^ 937 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g40172939 : 40172939 ∈ P := S2 40172939 (by norm_num) (by norm_num) (hnz (by norm_num)) (q40172939.trans hd)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 20795779 g20795779 40172939 g40172939 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 941: S3 5 [1738969, 19]
    have q1738969 : 1738969 ∣ 2 ^ 941 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g1738969 : 1738969 ∈ P := S2 1738969 (by norm_num) (by norm_num) (hnz (by norm_num)) (q1738969.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1738969 g1738969 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 947: S3 17 [13259, 398581]
    have q13259 : 13259 ∣ 2 ^ 947 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g13259 : 13259 ∈ P := S2 13259 (by norm_num) (by norm_num) (hnz (by norm_num)) (q13259.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 13259 g13259 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 967: S3 17 [398581, 4691]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q440953 : 440953 ∣ 2 ^ 967 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g440953 : 440953 ∈ P := S2 440953 (by norm_num) (by norm_num) (hnz (by norm_num)) (q440953.trans hd)
    have g4691 : 4691 ∈ P := S1 4691 (by norm_num) (by norm_num) (hnz (by norm_num)) 440953 g440953 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 4691 g4691 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 971: S3 19 [398581, 123803]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q495211 : 495211 ∣ 2 ^ 971 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g495211 : 495211 ∈ P := S2 495211 (by norm_num) (by norm_num) (hnz (by norm_num)) (q495211.trans hd)
    have g123803 : 123803 ∈ P := S1 123803 (by norm_num) (by norm_num) (hnz (by norm_num)) 495211 g495211 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 123803 g123803 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 977: S3 13 [41443, 103]
    have q7128193 : 7128193 ∣ 2 ^ 977 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g7128193 : 7128193 ∈ P := S2 7128193 (by norm_num) (by norm_num) (hnz (by norm_num)) (q7128193.trans hd)
    have g3564097 : 3564097 ∈ P := S1 3564097 (by norm_num) (by norm_num) (hnz (by norm_num)) 7128193 g7128193 (by norm_num)
    have g41443 : 41443 ∈ P := S1 41443 (by norm_num) (by norm_num) (hnz (by norm_num)) 3564097 g3564097 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 41443 g41443 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 991: S3 5 [3060209, 1229]
    have q3060209 : 3060209 ∣ 2 ^ 991 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g3060209 : 3060209 ∈ P := S2 3060209 (by norm_num) (by norm_num) (hnz (by norm_num)) (q3060209.trans hd)
    have g1229 : 1229 ∈ P := S1 1229 (by norm_num) (by norm_num) (hnz (by norm_num)) 3060209 g3060209 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3060209 g3060209 1229 g1229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 997: S3 19 [398581, 37]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q27557081 : 27557081 ∣ 2 ^ 997 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g27557081 : 27557081 ∈ P := S2 27557081 (by norm_num) (by norm_num) (hnz (by norm_num)) (q27557081.trans hd)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 27557081 g27557081 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1009: S3 11 [962587, 131]
    have q962587 : 962587 ∣ 2 ^ 1009 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g962587 : 962587 ∈ P := S2 962587 (by norm_num) (by norm_num) (hnz (by norm_num)) (q962587.trans hd)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 962587 g962587 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 962587 g962587 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1013: S6 13 [2027]
    have q2027 : 2027 ∣ 2 ^ 1013 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2027 : 2027 ∈ P := S2 2027 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2027.trans hd)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2027 g2027 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1021: S3 19 [398581, 37]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q10211 : 10211 ∣ 2 ^ 1021 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g10211 : 10211 ∈ P := S2 10211 (by norm_num) (by norm_num) (hnz (by norm_num)) (q10211.trans hd)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 10211 g10211 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1039: S3 5 [829, 19]
    have q155851 : 155851 ∣ 2 ^ 1039 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g155851 : 155851 ∈ P := S2 155851 (by norm_num) (by norm_num) (hnz (by norm_num)) (q155851.trans hd)
    have g829 : 829 ∈ P := S1 829 (by norm_num) (by norm_num) (hnz (by norm_num)) 155851 g155851 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 829 g829 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1049: S6 5 [2099]
    have q2099 : 2099 ∣ 2 ^ 1049 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2099 : 2099 ∈ P := S2 2099 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2099.trans hd)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2099 g2099 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1093: S3 11 [306041, 43]
    have q306041 : 306041 ∣ 2 ^ 1093 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g306041 : 306041 ∈ P := S2 306041 (by norm_num) (by norm_num) (hnz (by norm_num)) (q306041.trans hd)
    have g4637 : 4637 ∈ P := S1 4637 (by norm_num) (by norm_num) (hnz (by norm_num)) 306041 g306041 (by norm_num)
    have g773 : 773 ∈ P := S1 773 (by norm_num) (by norm_num) (hnz (by norm_num)) 4637 g4637 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 773 g773 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 306041 g306041 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1097: S6 13 [1237417]
    have q1237417 : 1237417 ∣ 2 ^ 1097 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g1237417 : 1237417 ∈ P := S2 1237417 (by norm_num) (by norm_num) (hnz (by norm_num)) (q1237417.trans hd)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1237417 g1237417 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1103: S3 5 [227219, 19]
    have q227219 : 227219 ∣ 2 ^ 1103 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g227219 : 227219 ∈ P := S2 227219 (by norm_num) (by norm_num) (hnz (by norm_num)) (q227219.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 227219 g227219 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1151: S3 7 [307, 13]
    have q9209 : 9209 ∣ 2 ^ 1151 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g9209 : 9209 ∈ P := S2 9209 (by norm_num) (by norm_num) (hnz (by norm_num)) (q9209.trans hd)
    have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 9209 g9209 (by norm_num)
    have q264731 : 264731 ∣ 2 ^ 1151 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g264731 : 264731 ∈ P := S2 264731 (by norm_num) (by norm_num) (hnz (by norm_num)) (q264731.trans hd)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 264731 g264731 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 307 g307 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1153: S3 17 [398581, 101]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q27673 : 27673 ∣ 2 ^ 1153 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g27673 : 27673 ∈ P := S2 27673 (by norm_num) (by norm_num) (hnz (by norm_num)) (q27673.trans hd)
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 27673 g27673 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1171: S3 19 [25763, 398581]
    have q25763 : 25763 ∣ 2 ^ 1171 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g25763 : 25763 ∈ P := S2 25763 (by norm_num) (by norm_num) (hnz (by norm_num)) (q25763.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 25763 g25763 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1181: S3 19 [59051, 398581]
    have q59051 : 59051 ∣ 2 ^ 1181 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g59051 : 59051 ∈ P := S2 59051 (by norm_num) (by norm_num) (hnz (by norm_num)) (q59051.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 59051 g59051 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)

theorem w8_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ([1193, 1201, 1223, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1307, 1319, 1327, 1361, 1367, 1399, 1409, 1427, 1439, 1451] : List ℕ), m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1193: S6 7 [4507]
    have q324497 : 324497 ∣ 2 ^ 1193 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g324497 : 324497 ∈ P := S2 324497 (by norm_num) (by norm_num) (hnz (by norm_num)) (q324497.trans hd)
    have g54083 : 54083 ∈ P := S1 54083 (by norm_num) (by norm_num) (hnz (by norm_num)) 324497 g324497 (by norm_num)
    have g4507 : 4507 ∈ P := S1 4507 (by norm_num) (by norm_num) (hnz (by norm_num)) 54083 g54083 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4507 g4507 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1201: S3 19 [398581, 911]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q1924003 : 1924003 ∣ 2 ^ 1201 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g1924003 : 1924003 ∈ P := S2 1924003 (by norm_num) (by norm_num) (hnz (by norm_num)) (q1924003.trans hd)
    have g481001 : 481001 ∈ P := S1 481001 (by norm_num) (by norm_num) (hnz (by norm_num)) 1924003 g1924003 (by norm_num)
    have g80167 : 80167 ∈ P := S1 80167 (by norm_num) (by norm_num) (hnz (by norm_num)) 481001 g481001 (by norm_num)
    have g911 : 911 ∈ P := S1 911 (by norm_num) (by norm_num) (hnz (by norm_num)) 80167 g80167 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 911 g911 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1223: S3 19 [398581, 113]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q594379 : 594379 ∣ 2 ^ 1223 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g594379 : 594379 ∈ P := S2 594379 (by norm_num) (by norm_num) (hnz (by norm_num)) (q594379.trans hd)
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 594379 g594379 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 113 g113 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1229: S3 5 [2459, 19]
    have q2459 : 2459 ∣ 2 ^ 1229 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2459 : 2459 ∈ P := S2 2459 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2459.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2459 g2459 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1237: S6 5 [3299]
    have q19793 : 19793 ∣ 2 ^ 1237 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g19793 : 19793 ∈ P := S2 19793 (by norm_num) (by norm_num) (hnz (by norm_num)) (q19793.trans hd)
    have g3299 : 3299 ∈ P := S1 3299 (by norm_num) (by norm_num) (hnz (by norm_num)) 19793 g19793 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3299 g3299 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1249: S3 5 [3539, 19]
    have q42467 : 42467 ∣ 2 ^ 1249 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g42467 : 42467 ∈ P := S2 42467 (by norm_num) (by norm_num) (hnz (by norm_num)) (q42467.trans hd)
    have g3539 : 3539 ∈ P := S1 3539 (by norm_num) (by norm_num) (hnz (by norm_num)) 42467 g42467 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3539 g3539 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1277: S3 17 [888793, 398581]
    have q888793 : 888793 ∣ 2 ^ 1277 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g888793 : 888793 ∈ P := S2 888793 (by norm_num) (by norm_num) (hnz (by norm_num)) (q888793.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 888793 g888793 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1279: S6 7 [3107971]
    have q3107971 : 3107971 ∣ 2 ^ 1279 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g3107971 : 3107971 ∈ P := S2 3107971 (by norm_num) (by norm_num) (hnz (by norm_num)) (q3107971.trans hd)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3107971 g3107971 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1283: S6 5 [7699]
    have q7699 : 7699 ∣ 2 ^ 1283 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g7699 : 7699 ∈ P := S2 7699 (by norm_num) (by norm_num) (hnz (by norm_num)) (q7699.trans hd)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7699 g7699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1289: S6 5 [499]
    have q30937 : 30937 ∣ 2 ^ 1289 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g30937 : 30937 ∈ P := S2 30937 (by norm_num) (by norm_num) (hnz (by norm_num)) (q30937.trans hd)
    have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 30937 g30937 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1307: S3 7 [10457, 83]
    have q10457 : 10457 ∣ 2 ^ 1307 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g10457 : 10457 ∈ P := S2 10457 (by norm_num) (by norm_num) (hnz (by norm_num)) (q10457.trans hd)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 10457 g10457 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 10457 g10457 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1319: S3 7 [83, 13]
    have q11142913 : 11142913 ∣ 2 ^ 1319 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g11142913 : 11142913 ∈ P := S2 11142913 (by norm_num) (by norm_num) (hnz (by norm_num)) (q11142913.trans hd)
    have g5571457 : 5571457 ∈ P := S1 5571457 (by norm_num) (by norm_num) (hnz (by norm_num)) 11142913 g11142913 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 5571457 g5571457 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1327: S3 7 [181, 13]
    have q7963 : 7963 ∣ 2 ^ 1327 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g7963 : 7963 ∈ P := S2 7963 (by norm_num) (by norm_num) (hnz (by norm_num)) (q7963.trans hd)
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 7963 g7963 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1361: S6 11 [10889]
    have q10889 : 10889 ∣ 2 ^ 1361 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g10889 : 10889 ∈ P := S2 10889 (by norm_num) (by norm_num) (hnz (by norm_num)) (q10889.trans hd)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 10889 g10889 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1367: S3 5 [688969, 19]
    have q688969 : 688969 ∣ 2 ^ 1367 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g688969 : 688969 ∈ P := S2 688969 (by norm_num) (by norm_num) (hnz (by norm_num)) (q688969.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 688969 g688969 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1399: S3 103 [33577, 617]
    have q33577 : 33577 ∣ 2 ^ 1399 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g33577 : 33577 ∈ P := S2 33577 (by norm_num) (by norm_num) (hnz (by norm_num)) (q33577.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 33577 g33577 617 g617 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1409: S3 5 [2819, 19]
    have q2819 : 2819 ∣ 2 ^ 1409 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2819 : 2819 ∈ P := S2 2819 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2819.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2819 g2819 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1427: S3 13 [693523, 5628089]
    have q693523 : 693523 ∣ 2 ^ 1427 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g693523 : 693523 ∈ P := S2 693523 (by norm_num) (by norm_num) (hnz (by norm_num)) (q693523.trans hd)
    have q5628089 : 5628089 ∣ 2 ^ 1427 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g5628089 : 5628089 ∈ P := S2 5628089 (by norm_num) (by norm_num) (hnz (by norm_num)) (q5628089.trans hd)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 693523 g693523 5628089 g5628089 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1439: S6 13 [5640881]
    have q5640881 : 5640881 ∣ 2 ^ 1439 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g5640881 : 5640881 ∈ P := S2 5640881 (by norm_num) (by norm_num) (hnz (by norm_num)) (q5640881.trans hd)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 5640881 g5640881 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1451: S3 5 [89, 19]
    have q14626081 : 14626081 ∣ 2 ^ 1451 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g14626081 : 14626081 ∈ P := S2 14626081 (by norm_num) (by norm_num) (hnz (by norm_num)) (q14626081.trans hd)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 14626081 g14626081 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem w8_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ([1481, 1483, 1487, 1493, 1499, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699] : List ℕ), m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1481: S3 19 [2963, 398581]
    have q2963 : 2963 ∣ 2 ^ 1481 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2963 : 2963 ∈ P := S2 2963 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2963.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2963 g2963 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1483: S3 13 [296243, 103]
    have q31994243 : 31994243 ∣ 2 ^ 1483 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g31994243 : 31994243 ∈ P := S2 31994243 (by norm_num) (by norm_num) (hnz (by norm_num)) (q31994243.trans hd)
    have g296243 : 296243 ∈ P := S1 296243 (by norm_num) (by norm_num) (hnz (by norm_num)) 31994243 g31994243 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 296243 g296243 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1487: S3 17 [5112307, 398581]
    have q5112307 : 5112307 ∣ 2 ^ 1487 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g5112307 : 5112307 ∈ P := S2 5112307 (by norm_num) (by norm_num) (hnz (by norm_num)) (q5112307.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 5112307 g5112307 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1493: S6 5 [391249]
    have q14084963 : 14084963 ∣ 2 ^ 1493 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g14084963 : 14084963 ∈ P := S2 14084963 (by norm_num) (by norm_num) (hnz (by norm_num)) (q14084963.trans hd)
    have g391249 : 391249 ∈ P := S1 391249 (by norm_num) (by norm_num) (hnz (by norm_num)) 14084963 g14084963 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 391249 g391249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1499: S3 17 [398581, 2447]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q2143571 : 2143571 ∣ 2 ^ 1499 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2143571 : 2143571 ∈ P := S2 2143571 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2143571.trans hd)
    have g2447 : 2447 ∈ P := S1 2447 (by norm_num) (by norm_num) (hnz (by norm_num)) 2143571 g2143571 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 2447 g2447 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1511: S3 7 [2267, 13]
    have q9067 : 9067 ∣ 2 ^ 1511 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g9067 : 9067 ∈ P := S2 9067 (by norm_num) (by norm_num) (hnz (by norm_num)) (q9067.trans hd)
    have g2267 : 2267 ∈ P := S1 2267 (by norm_num) (by norm_num) (hnz (by norm_num)) 9067 g9067 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2267 g2267 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1523: S3 7 [1777, 13]
    have q21323 : 21323 ∣ 2 ^ 1523 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g21323 : 21323 ∈ P := S2 21323 (by norm_num) (by norm_num) (hnz (by norm_num)) (q21323.trans hd)
    have g1777 : 1777 ∈ P := S1 1777 (by norm_num) (by norm_num) (hnz (by norm_num)) 21323 g21323 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1777 g1777 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1531: S3 5 [179, 19]
    have q24260227 : 24260227 ∣ 2 ^ 1531 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g24260227 : 24260227 ∈ P := S2 24260227 (by norm_num) (by norm_num) (hnz (by norm_num)) (q24260227.trans hd)
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 24260227 g24260227 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 179 g179 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1559: S3 7 [12473, 13]
    have q12473 : 12473 ∣ 2 ^ 1559 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g12473 : 12473 ∈ P := S2 12473 (by norm_num) (by norm_num) (hnz (by norm_num)) (q12473.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 12473 g12473 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1567: S6 7 [2351]
    have q9403 : 9403 ∣ 2 ^ 1567 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g9403 : 9403 ∈ P := S2 9403 (by norm_num) (by norm_num) (hnz (by norm_num)) (q9403.trans hd)
    have g2351 : 2351 ∈ P := S1 2351 (by norm_num) (by norm_num) (hnz (by norm_num)) 9403 g9403 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2351 g2351 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1571: S3 5 [12569, 419]
    have q12569 : 12569 ∣ 2 ^ 1571 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g12569 : 12569 ∈ P := S2 12569 (by norm_num) (by norm_num) (hnz (by norm_num)) (q12569.trans hd)
    have g419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 12569 g12569 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12569 g12569 419 g419 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1579: S3 5 [34739, 19]
    have q34739 : 34739 ∣ 2 ^ 1579 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g34739 : 34739 ∈ P := S2 34739 (by norm_num) (by norm_num) (hnz (by norm_num)) (q34739.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 34739 g34739 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1601: S3 5 [89, 19]
    have q3203 : 3203 ∣ 2 ^ 1601 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g3203 : 3203 ∈ P := S2 3203 (by norm_num) (by norm_num) (hnz (by norm_num)) (q3203.trans hd)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 3203 g3203 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1609: S6 5 [149]
    have q16091 : 16091 ∣ 2 ^ 1609 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g16091 : 16091 ∈ P := S2 16091 (by norm_num) (by norm_num) (hnz (by norm_num)) (q16091.trans hd)
    have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 16091 g16091 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1613: S6 5 [3138899]
    have q3138899 : 3138899 ∣ 2 ^ 1613 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g3138899 : 3138899 ∈ P := S2 3138899 (by norm_num) (by norm_num) (hnz (by norm_num)) (q3138899.trans hd)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3138899 g3138899 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1621: S3 5 [29179, 2995609]
    have q29179 : 29179 ∣ 2 ^ 1621 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g29179 : 29179 ∈ P := S2 29179 (by norm_num) (by norm_num) (hnz (by norm_num)) (q29179.trans hd)
    have q2995609 : 2995609 ∣ 2 ^ 1621 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2995609 : 2995609 ∈ P := S2 2995609 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2995609.trans hd)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29179 g29179 2995609 g2995609 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1627: S3 5 [5375609, 59729]
    have q5375609 : 5375609 ∣ 2 ^ 1627 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g5375609 : 5375609 ∈ P := S2 5375609 (by norm_num) (by norm_num) (hnz (by norm_num)) (q5375609.trans hd)
    have g59729 : 59729 ∈ P := S1 59729 (by norm_num) (by norm_num) (hnz (by norm_num)) 5375609 g5375609 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5375609 g5375609 59729 g59729 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1667: S3 19 [398581, 37]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q6064547 : 6064547 ∣ 2 ^ 1667 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g6064547 : 6064547 ∈ P := S2 6064547 (by norm_num) (by norm_num) (hnz (by norm_num)) (q6064547.trans hd)
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 6064547 g6064547 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1669: S3 13 [16691, 103]
    have q16691 : 16691 ∣ 2 ^ 1669 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g16691 : 16691 ∈ P := S2 16691 (by norm_num) (by norm_num) (hnz (by norm_num)) (q16691.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 16691 g16691 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1699: S3 17 [118931, 398581]
    have q118931 : 118931 ∣ 2 ^ 1699 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g118931 : 118931 ∈ P := S2 118931 (by norm_num) (by norm_num) (hnz (by norm_num)) (q118931.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 118931 g118931 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)

theorem w8_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ([1721, 1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141] : List ℕ), m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1721: S3 13 [1117, 103]
    have q2533313 : 2533313 ∣ 2 ^ 1721 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2533313 : 2533313 ∈ P := S2 2533313 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2533313.trans hd)
    have g60317 : 60317 ∈ P := S1 60317 (by norm_num) (by norm_num) (hnz (by norm_num)) 2533313 g2533313 (by norm_num)
    have g1117 : 1117 ∈ P := S1 1117 (by norm_num) (by norm_num) (hnz (by norm_num)) 60317 g60317 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1117 g1117 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1733: S6 17 [3467]
    have q3467 : 3467 ∣ 2 ^ 1733 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g3467 : 3467 ∈ P := S2 3467 (by norm_num) (by norm_num) (hnz (by norm_num)) (q3467.trans hd)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 3467 g3467 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1759: S3 17 [398581, 2516543]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q15099257 : 15099257 ∣ 2 ^ 1759 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g15099257 : 15099257 ∈ P := S2 15099257 (by norm_num) (by norm_num) (hnz (by norm_num)) (q15099257.trans hd)
    have g2516543 : 2516543 ∈ P := S1 2516543 (by norm_num) (by norm_num) (hnz (by norm_num)) 15099257 g15099257 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 2516543 g2516543 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1789: S3 7 [42937, 318443]
    have q42937 : 42937 ∣ 2 ^ 1789 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g42937 : 42937 ∈ P := S2 42937 (by norm_num) (by norm_num) (hnz (by norm_num)) (q42937.trans hd)
    have q318443 : 318443 ∣ 2 ^ 1789 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g318443 : 318443 ∈ P := S2 318443 (by norm_num) (by norm_num) (hnz (by norm_num)) (q318443.trans hd)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 42937 g42937 318443 g318443 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1823: S3 5 [10939, 19]
    have q10939 : 10939 ∣ 2 ^ 1823 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g10939 : 10939 ∈ P := S2 10939 (by norm_num) (by norm_num) (hnz (by norm_num)) (q10939.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 10939 g10939 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1871: S3 17 [398581, 29851]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q1313443 : 1313443 ∣ 2 ^ 1871 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g1313443 : 1313443 ∈ P := S2 1313443 (by norm_num) (by norm_num) (hnz (by norm_num)) (q1313443.trans hd)
    have g29851 : 29851 ∈ P := S1 29851 (by norm_num) (by norm_num) (hnz (by norm_num)) 1313443 g1313443 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 29851 g29851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1889: S3 5 [3779, 19]
    have q3779 : 3779 ∣ 2 ^ 1889 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g3779 : 3779 ∈ P := S2 3779 (by norm_num) (by norm_num) (hnz (by norm_num)) (q3779.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3779 g3779 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1933: S3 17 [398581, 101]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q278353 : 278353 ∣ 2 ^ 1933 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g278353 : 278353 ∈ P := S2 278353 (by norm_num) (by norm_num) (hnz (by norm_num)) (q278353.trans hd)
    have g139177 : 139177 ∈ P := S1 139177 (by norm_num) (by norm_num) (hnz (by norm_num)) 278353 g278353 (by norm_num)
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 139177 g139177 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1949: S3 5 [1251259, 19]
    have q1251259 : 1251259 ∣ 2 ^ 1949 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g1251259 : 1251259 ∈ P := S2 1251259 (by norm_num) (by norm_num) (hnz (by norm_num)) (q1251259.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1251259 g1251259 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1973: S6 5 [1235099]
    have q1235099 : 1235099 ∣ 2 ^ 1973 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g1235099 : 1235099 ∈ P := S2 1235099 (by norm_num) (by norm_num) (hnz (by norm_num)) (q1235099.trans hd)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1235099 g1235099 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1979: S3 17 [398581, 67]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q8802593 : 8802593 ∣ 2 ^ 1979 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g8802593 : 8802593 ∈ P := S2 8802593 (by norm_num) (by norm_num) (hnz (by norm_num)) (q8802593.trans hd)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 8802593 g8802593 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1987: S3 17 [398581, 271]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q11923 : 11923 ∣ 2 ^ 1987 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g11923 : 11923 ∈ P := S2 11923 (by norm_num) (by norm_num) (hnz (by norm_num)) (q11923.trans hd)
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 11923 g11923 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 271 g271 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2017: S3 19 [2936753, 398581]
    have q2936753 : 2936753 ∣ 2 ^ 2017 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2936753 : 2936753 ∈ P := S2 2936753 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2936753.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2936753 g2936753 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2027: S6 13 [3041]
    have q12163 : 12163 ∣ 2 ^ 2027 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g12163 : 12163 ∈ P := S2 12163 (by norm_num) (by norm_num) (hnz (by norm_num)) (q12163.trans hd)
    have g3041 : 3041 ∈ P := S1 3041 (by norm_num) (by norm_num) (hnz (by norm_num)) 12163 g12163 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3041 g3041 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2029: S3 17 [398581, 67]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q3019153 : 3019153 ∣ 2 ^ 2029 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g3019153 : 3019153 ∈ P := S2 3019153 (by norm_num) (by norm_num) (hnz (by norm_num)) (q3019153.trans hd)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 3019153 g3019153 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2069: S3 5 [4139, 89]
    have q4139 : 4139 ∣ 2 ^ 2069 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g4139 : 4139 ∈ P := S2 4139 (by norm_num) (by norm_num) (hnz (by norm_num)) (q4139.trans hd)
    have q16553 : 16553 ∣ 2 ^ 2069 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g16553 : 16553 ∈ P := S2 16553 (by norm_num) (by norm_num) (hnz (by norm_num)) (q16553.trans hd)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 16553 g16553 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4139 g4139 89 g89 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2081: S6 5 [16649]
    have q16649 : 16649 ∣ 2 ^ 2081 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g16649 : 16649 ∈ P := S2 16649 (by norm_num) (by norm_num) (hnz (by norm_num)) (q16649.trans hd)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 16649 g16649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2099: S3 19 [398581, 607]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q34675481 : 34675481 ∣ 2 ^ 2099 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g34675481 : 34675481 ∈ P := S2 34675481 (by norm_num) (by norm_num) (hnz (by norm_num)) (q34675481.trans hd)
    have g607 : 607 ∈ P := S1 607 (by norm_num) (by norm_num) (hnz (by norm_num)) 34675481 g34675481 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 607 g607 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2129: S3 17 [17033, 398581]
    have q17033 : 17033 ∣ 2 ^ 2129 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g17033 : 17033 ∈ P := S2 17033 (by norm_num) (by norm_num) (hnz (by norm_num)) (q17033.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 17033 g17033 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2141: S3 17 [4283, 398581]
    have q4283 : 4283 ∣ 2 ^ 2141 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g4283 : 4283 ∈ P := S2 4283 (by norm_num) (by norm_num) (hnz (by norm_num)) (q4283.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 4283 g4283 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)

theorem w8_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ([2153, 2203, 2221, 2237, 2239, 2243, 2251, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399] : List ℕ), m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2153: S6 5 [4340449]
    have q4340449 : 4340449 ∣ 2 ^ 2153 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g4340449 : 4340449 ∈ P := S2 4340449 (by norm_num) (by norm_num) (hnz (by norm_num)) (q4340449.trans hd)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4340449 g4340449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2203: S3 5 [13219, 19]
    have q13219 : 13219 ∣ 2 ^ 2203 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g13219 : 13219 ∈ P := S2 13219 (by norm_num) (by norm_num) (hnz (by norm_num)) (q13219.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 13219 g13219 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2221: S6 5 [1999]
    have q39979 : 39979 ∣ 2 ^ 2221 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g39979 : 39979 ∈ P := S2 39979 (by norm_num) (by norm_num) (hnz (by norm_num)) (q39979.trans hd)
    have g1999 : 1999 ∈ P := S1 1999 (by norm_num) (by norm_num) (hnz (by norm_num)) 39979 g39979 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1999 g1999 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2237: S3 7 [503, 13]
    have q4670857 : 4670857 ∣ 2 ^ 2237 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g4670857 : 4670857 ∈ P := S2 4670857 (by norm_num) (by norm_num) (hnz (by norm_num)) (q4670857.trans hd)
    have g503 : 503 ∈ P := S1 503 (by norm_num) (by norm_num) (hnz (by norm_num)) 4670857 g4670857 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 503 g503 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2239: S3 17 [107473, 398581]
    have q107473 : 107473 ∣ 2 ^ 2239 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g107473 : 107473 ∈ P := S2 107473 (by norm_num) (by norm_num) (hnz (by norm_num)) (q107473.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 107473 g107473 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2243: S6 5 [3445249]
    have q6890497 : 6890497 ∣ 2 ^ 2243 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g6890497 : 6890497 ∈ P := S2 6890497 (by norm_num) (by norm_num) (hnz (by norm_num)) (q6890497.trans hd)
    have g3445249 : 3445249 ∈ P := S1 3445249 (by norm_num) (by norm_num) (hnz (by norm_num)) 6890497 g6890497 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3445249 g3445249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2251: S3 5 [29, 19]
    have q36017 : 36017 ∣ 2 ^ 2251 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g36017 : 36017 ∈ P := S2 36017 (by norm_num) (by norm_num) (hnz (by norm_num)) (q36017.trans hd)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 36017 g36017 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2269: S3 19 [398581, 1063]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q10659763 : 10659763 ∣ 2 ^ 2269 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g10659763 : 10659763 ∈ P := S2 10659763 (by norm_num) (by norm_num) (hnz (by norm_num)) (q10659763.trans hd)
    have g1063 : 1063 ∈ P := S1 1063 (by norm_num) (by norm_num) (hnz (by norm_num)) 10659763 g10659763 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 1063 g1063 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2273: S3 19 [398581, 379]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q4547 : 4547 ∣ 2 ^ 2273 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g4547 : 4547 ∈ P := S2 4547 (by norm_num) (by norm_num) (hnz (by norm_num)) (q4547.trans hd)
    have g379 : 379 ∈ P := S1 379 (by norm_num) (by norm_num) (hnz (by norm_num)) 4547 g4547 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 379 g379 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2293: S3 5 [12625259, 19]
    have q12625259 : 12625259 ∣ 2 ^ 2293 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g12625259 : 12625259 ∈ P := S2 12625259 (by norm_num) (by norm_num) (hnz (by norm_num)) (q12625259.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12625259 g12625259 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2333: S6 7 [1287817]
    have q1287817 : 1287817 ∣ 2 ^ 2333 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g1287817 : 1287817 ∈ P := S2 1287817 (by norm_num) (by norm_num) (hnz (by norm_num)) (q1287817.trans hd)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1287817 g1287817 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2339: S3 5 [3119, 19]
    have q18713 : 18713 ∣ 2 ^ 2339 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g18713 : 18713 ∈ P := S2 18713 (by norm_num) (by norm_num) (hnz (by norm_num)) (q18713.trans hd)
    have g3119 : 3119 ∈ P := S1 3119 (by norm_num) (by norm_num) (hnz (by norm_num)) 18713 g18713 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3119 g3119 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2341: S3 19 [398581, 37]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q224737 : 224737 ∣ 2 ^ 2341 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g224737 : 224737 ∈ P := S2 224737 (by norm_num) (by norm_num) (hnz (by norm_num)) (q224737.trans hd)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 224737 g224737 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2347: S3 7 [14083, 503]
    have q14083 : 14083 ∣ 2 ^ 2347 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g14083 : 14083 ∈ P := S2 14083 (by norm_num) (by norm_num) (hnz (by norm_num)) (q14083.trans hd)
    have g503 : 503 ∈ P := S1 503 (by norm_num) (by norm_num) (hnz (by norm_num)) 14083 g14083 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 14083 g14083 503 g503 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2357: S6 5 [23249449]
    have q23249449 : 23249449 ∣ 2 ^ 2357 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g23249449 : 23249449 ∈ P := S2 23249449 (by norm_num) (by norm_num) (hnz (by norm_num)) (q23249449.trans hd)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 23249449 g23249449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2377: S3 5 [11489, 19]
    have q137867 : 137867 ∣ 2 ^ 2377 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g137867 : 137867 ∈ P := S2 137867 (by norm_num) (by norm_num) (hnz (by norm_num)) (q137867.trans hd)
    have g11489 : 11489 ∈ P := S1 11489 (by norm_num) (by norm_num) (hnz (by norm_num)) 137867 g137867 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11489 g11489 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2381: S3 5 [29, 19]
    have q228577 : 228577 ∣ 2 ^ 2381 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g228577 : 228577 ∈ P := S2 228577 (by norm_num) (by norm_num) (hnz (by norm_num)) (q228577.trans hd)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 228577 g228577 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2383: S3 5 [19, 79]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have q57193 : 57193 ∣ 2 ^ 2383 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g57193 : 57193 ∈ P := S2 57193 (by norm_num) (by norm_num) (hnz (by norm_num)) (q57193.trans hd)
    have g28597 : 28597 ∈ P := S1 28597 (by norm_num) (by norm_num) (hnz (by norm_num)) 57193 g57193 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 28597 g28597 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2393: S3 19 [4787, 398581]
    have q4787 : 4787 ∣ 2 ^ 2393 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g4787 : 4787 ∈ P := S2 4787 (by norm_num) (by norm_num) (hnz (by norm_num)) (q4787.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 4787 g4787 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2399: S3 5 [3531329, 29]
    have q3531329 : 3531329 ∣ 2 ^ 2399 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g3531329 : 3531329 ∈ P := S2 3531329 (by norm_num) (by norm_num) (hnz (by norm_num)) (q3531329.trans hd)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 3531329 g3531329 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3531329 g3531329 29 g29 (by norm_num) (by norm_num)) (by norm_num)

theorem w8_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ([2441, 2447, 2477, 2503, 2543, 2549, 2551, 2579, 2593, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2767] : List ℕ), m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2441: S3 5 [1191209, 59]
    have q1191209 : 1191209 ∣ 2 ^ 2441 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g1191209 : 1191209 ∈ P := S2 1191209 (by norm_num) (by norm_num) (hnz (by norm_num)) (q1191209.trans hd)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 1191209 g1191209 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1191209 g1191209 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2447: S3 17 [398581, 3671]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q14683 : 14683 ∣ 2 ^ 2447 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g14683 : 14683 ∈ P := S2 14683 (by norm_num) (by norm_num) (hnz (by norm_num)) (q14683.trans hd)
    have g3671 : 3671 ∈ P := S1 3671 (by norm_num) (by norm_num) (hnz (by norm_num)) 14683 g14683 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 3671 g3671 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2477: S3 17 [118897, 398581]
    have q118897 : 118897 ∣ 2 ^ 2477 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g118897 : 118897 ∈ P := S2 118897 (by norm_num) (by norm_num) (hnz (by norm_num)) (q118897.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 118897 g118897 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2503: S6 17 [577]
    have q33920657 : 33920657 ∣ 2 ^ 2503 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g33920657 : 33920657 ∈ P := S2 33920657 (by norm_num) (by norm_num) (hnz (by norm_num)) (q33920657.trans hd)
    have g1884481 : 1884481 ∈ P := S1 1884481 (by norm_num) (by norm_num) (hnz (by norm_num)) 33920657 g33920657 (by norm_num)
    have g577 : 577 ∈ P := S1 577 (by norm_num) (by norm_num) (hnz (by norm_num)) 1884481 g1884481 (by norm_num)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 577 g577 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2543: S3 5 [1464769, 19]
    have q1464769 : 1464769 ∣ 2 ^ 2543 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g1464769 : 1464769 ∈ P := S2 1464769 (by norm_num) (by norm_num) (hnz (by norm_num)) (q1464769.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1464769 g1464769 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2549: S6 5 [5099]
    have q5099 : 5099 ∣ 2 ^ 2549 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g5099 : 5099 ∈ P := S2 5099 (by norm_num) (by norm_num) (hnz (by norm_num)) (q5099.trans hd)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5099 g5099 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2551: S3 5 [89, 19]
    have q15307 : 15307 ∣ 2 ^ 2551 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g15307 : 15307 ∈ P := S2 15307 (by norm_num) (by norm_num) (hnz (by norm_num)) (q15307.trans hd)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 15307 g15307 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2579: S3 19 [398581, 797]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q14891147 : 14891147 ∣ 2 ^ 2579 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g14891147 : 14891147 ∈ P := S2 14891147 (by norm_num) (by norm_num) (hnz (by norm_num)) (q14891147.trans hd)
    have g797 : 797 ∈ P := S1 797 (by norm_num) (by norm_num) (hnz (by norm_num)) 14891147 g14891147 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 797 g797 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2593: S3 5 [1069, 19]
    have q8821387 : 8821387 ∣ 2 ^ 2593 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g8821387 : 8821387 ∈ P := S2 8821387 (by norm_num) (by norm_num) (hnz (by norm_num)) (q8821387.trans hd)
    have g1069 : 1069 ∈ P := S1 1069 (by norm_num) (by norm_num) (hnz (by norm_num)) 8821387 g8821387 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1069 g1069 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2609: S6 7 [20873]
    have q20873 : 20873 ∣ 2 ^ 2609 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g20873 : 20873 ∈ P := S2 20873 (by norm_num) (by norm_num) (hnz (by norm_num)) (q20873.trans hd)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 20873 g20873 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2647: S3 5 [8110409, 19]
    have q8110409 : 8110409 ∣ 2 ^ 2647 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g8110409 : 8110409 ∈ P := S2 8110409 (by norm_num) (by norm_num) (hnz (by norm_num)) (q8110409.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8110409 g8110409 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2689: S6 7 [523907]
    have q6286883 : 6286883 ∣ 2 ^ 2689 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g6286883 : 6286883 ∈ P := S2 6286883 (by norm_num) (by norm_num) (hnz (by norm_num)) (q6286883.trans hd)
    have g523907 : 523907 ∈ P := S1 523907 (by norm_num) (by norm_num) (hnz (by norm_num)) 6286883 g6286883 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 523907 g523907 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2693: S6 5 [449]
    have q5387 : 5387 ∣ 2 ^ 2693 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g5387 : 5387 ∈ P := S2 5387 (by norm_num) (by norm_num) (hnz (by norm_num)) (q5387.trans hd)
    have g449 : 449 ∈ P := S1 449 (by norm_num) (by norm_num) (hnz (by norm_num)) 5387 g5387 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 449 g449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2699: S3 19 [398581, 113]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q469627 : 469627 ∣ 2 ^ 2699 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g469627 : 469627 ∈ P := S2 469627 (by norm_num) (by norm_num) (hnz (by norm_num)) (q469627.trans hd)
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 469627 g469627 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 113 g113 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2707: S6 19 [7219]
    have q43313 : 43313 ∣ 2 ^ 2707 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g43313 : 43313 ∈ P := S2 43313 (by norm_num) (by norm_num) (hnz (by norm_num)) (q43313.trans hd)
    have g7219 : 7219 ∈ P := S1 7219 (by norm_num) (by norm_num) (hnz (by norm_num)) 43313 g43313 (by norm_num)
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 7219 g7219 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2711: S6 7 [16267]
    have q16267 : 16267 ∣ 2 ^ 2711 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g16267 : 16267 ∈ P := S2 16267 (by norm_num) (by norm_num) (hnz (by norm_num)) (q16267.trans hd)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 16267 g16267 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2719: S6 7 [97]
    have q174017 : 174017 ∣ 2 ^ 2719 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g174017 : 174017 ∈ P := S2 174017 (by norm_num) (by norm_num) (hnz (by norm_num)) (q174017.trans hd)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 174017 g174017 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2741: S3 617 [398581, 2467]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q49339 : 49339 ∣ 2 ^ 2741 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g49339 : 49339 ∈ P := S2 49339 (by norm_num) (by norm_num) (hnz (by norm_num)) (q49339.trans hd)
    have g2467 : 2467 ∈ P := S1 2467 (by norm_num) (by norm_num) (hnz (by norm_num)) 49339 g49339 (by norm_num)
    exact absurd (S3 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 2467 g2467 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2753: S3 17 [5507, 398581]
    have q5507 : 5507 ∣ 2 ^ 2753 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g5507 : 5507 ∈ P := S2 5507 (by norm_num) (by norm_num) (hnz (by norm_num)) (q5507.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 5507 g5507 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2767: S3 5 [19, 79]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have q44273 : 44273 ∣ 2 ^ 2767 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g44273 : 44273 ∈ P := S2 44273 (by norm_num) (by norm_num) (hnz (by norm_num)) (q44273.trans hd)
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 44273 g44273 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 79 g79 (by norm_num) (by norm_num)) (by norm_num)

theorem w8_c7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ([2819, 2837, 2851, 2903, 2927, 2939, 2953, 2957, 2969, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3169, 3191, 3203, 3209] : List ℕ), m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2819: S3 5 [2542739, 42379]
    have q2542739 : 2542739 ∣ 2 ^ 2819 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2542739 : 2542739 ∈ P := S2 2542739 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2542739.trans hd)
    have g42379 : 42379 ∈ P := S1 42379 (by norm_num) (by norm_num) (hnz (by norm_num)) 2542739 g2542739 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2542739 g2542739 42379 g42379 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2837: S3 17 [2269601, 398581]
    have q2269601 : 2269601 ∣ 2 ^ 2837 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2269601 : 2269601 ∈ P := S2 2269601 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2269601.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2269601 g2269601 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2851: S3 7 [17107, 13]
    have q17107 : 17107 ∣ 2 ^ 2851 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g17107 : 17107 ∈ P := S2 17107 (by norm_num) (by norm_num) (hnz (by norm_num)) (q17107.trans hd)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 17107 g17107 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 17107 g17107 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2903: S3 5 [17419, 365779]
    have q17419 : 17419 ∣ 2 ^ 2903 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g17419 : 17419 ∈ P := S2 17419 (by norm_num) (by norm_num) (hnz (by norm_num)) (q17419.trans hd)
    have q365779 : 365779 ∣ 2 ^ 2903 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g365779 : 365779 ∈ P := S2 365779 (by norm_num) (by norm_num) (hnz (by norm_num)) (q365779.trans hd)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 17419 g17419 365779 g365779 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2927: S3 7 [1301, 13]
    have q23417 : 23417 ∣ 2 ^ 2927 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g23417 : 23417 ∈ P := S2 23417 (by norm_num) (by norm_num) (hnz (by norm_num)) (q23417.trans hd)
    have g1301 : 1301 ∈ P := S1 1301 (by norm_num) (by norm_num) (hnz (by norm_num)) 23417 g23417 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1301 g1301 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2939: S6 5 [94049]
    have q94049 : 94049 ∣ 2 ^ 2939 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g94049 : 94049 ∈ P := S2 94049 (by norm_num) (by norm_num) (hnz (by norm_num)) (q94049.trans hd)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 94049 g94049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2953: S3 5 [59, 117119]
    have q13820041 : 13820041 ∣ 2 ^ 2953 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g13820041 : 13820041 ∈ P := S2 13820041 (by norm_num) (by norm_num) (hnz (by norm_num)) (q13820041.trans hd)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 13820041 g13820041 (by norm_num)
    have g117119 : 117119 ∈ P := S1 117119 (by norm_num) (by norm_num) (hnz (by norm_num)) 13820041 g13820041 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 117119 g117119 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2957: S3 19 [398581, 151]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q70969 : 70969 ∣ 2 ^ 2957 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g70969 : 70969 ∈ P := S2 70969 (by norm_num) (by norm_num) (hnz (by norm_num)) (q70969.trans hd)
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 70969 g70969 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 151 g151 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2969: S3 5 [5939, 19]
    have q5939 : 5939 ∣ 2 ^ 2969 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g5939 : 5939 ∈ P := S2 5939 (by norm_num) (by norm_num) (hnz (by norm_num)) (q5939.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5939 g5939 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3037: S3 7 [48593, 2599673]
    have q48593 : 48593 ∣ 2 ^ 3037 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g48593 : 48593 ∈ P := S2 48593 (by norm_num) (by norm_num) (hnz (by norm_num)) (q48593.trans hd)
    have q2599673 : 2599673 ∣ 2 ^ 3037 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2599673 : 2599673 ∈ P := S2 2599673 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2599673.trans hd)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 48593 g48593 2599673 g2599673 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3061: S3 5 [9839, 19]
    have q275491 : 275491 ∣ 2 ^ 3061 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g275491 : 275491 ∈ P := S2 275491 (by norm_num) (by norm_num) (hnz (by norm_num)) (q275491.trans hd)
    have g9839 : 9839 ∈ P := S1 9839 (by norm_num) (by norm_num) (hnz (by norm_num)) 275491 g275491 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 9839 g9839 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3067: S3 7 [12781, 83]
    have q21395393 : 21395393 ∣ 2 ^ 3067 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g21395393 : 21395393 ∈ P := S2 21395393 (by norm_num) (by norm_num) (hnz (by norm_num)) (q21395393.trans hd)
    have g12781 : 12781 ∈ P := S1 12781 (by norm_num) (by norm_num) (hnz (by norm_num)) 21395393 g21395393 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 12781 g12781 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 12781 g12781 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3089: S6 5 [199]
    have q2001673 : 2001673 ∣ 2 ^ 3089 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2001673 : 2001673 ∈ P := S2 2001673 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2001673.trans hd)
    have g397 : 397 ∈ P := S1 397 (by norm_num) (by norm_num) (hnz (by norm_num)) 2001673 g2001673 (by norm_num)
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 397 g397 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3121: S6 53 [56179]
    have q56179 : 56179 ∣ 2 ^ 3121 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g56179 : 56179 ∈ P := S2 56179 (by norm_num) (by norm_num) (hnz (by norm_num)) (q56179.trans hd)
    exact S6 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 56179 g56179 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3137: S6 13 [6421]
    have q26582939 : 26582939 ∣ 2 ^ 3137 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g26582939 : 26582939 ∈ P := S2 26582939 (by norm_num) (by norm_num) (hnz (by norm_num)) (q26582939.trans hd)
    have g6421 : 6421 ∈ P := S1 6421 (by norm_num) (by norm_num) (hnz (by norm_num)) 26582939 g26582939 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 6421 g6421 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3167: S3 5 [1596169, 19]
    have q1596169 : 1596169 ∣ 2 ^ 3167 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g1596169 : 1596169 ∈ P := S2 1596169 (by norm_num) (by norm_num) (hnz (by norm_num)) (q1596169.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1596169 g1596169 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3169: S3 5 [5171809, 19]
    have q5171809 : 5171809 ∣ 2 ^ 3169 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g5171809 : 5171809 ∈ P := S2 5171809 (by norm_num) (by norm_num) (hnz (by norm_num)) (q5171809.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5171809 g5171809 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3191: S3 17 [3624977, 398581]
    have q3624977 : 3624977 ∣ 2 ^ 3191 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g3624977 : 3624977 ∈ P := S2 3624977 (by norm_num) (by norm_num) (hnz (by norm_num)) (q3624977.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 3624977 g3624977 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3203: S3 19 [398581, 37]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q44843 : 44843 ∣ 2 ^ 3203 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g44843 : 44843 ∈ P := S2 44843 (by norm_num) (by norm_num) (hnz (by norm_num)) (q44843.trans hd)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 44843 g44843 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3209: S3 5 [389, 19]
    have q25673 : 25673 ∣ 2 ^ 3209 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g25673 : 25673 ∈ P := S2 25673 (by norm_num) (by norm_num) (hnz (by norm_num)) (q25673.trans hd)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 25673 g25673 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem w8_c8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ([3217, 3221, 3253, 3307, 3323, 3329, 3331, 3347, 3361, 3371, 3373, 3389, 3407, 3413, 3449, 3457, 3491, 3511, 3533, 3547] : List ℕ), m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3217: S3 19 [398581, 569]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q7489177 : 7489177 ∣ 2 ^ 3217 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g7489177 : 7489177 ∈ P := S2 7489177 (by norm_num) (by norm_num) (hnz (by norm_num)) (q7489177.trans hd)
    have g569 : 569 ∈ P := S1 569 (by norm_num) (by norm_num) (hnz (by norm_num)) 7489177 g7489177 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 569 g569 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3221: S3 7 [1091, 13]
    have q135283 : 135283 ∣ 2 ^ 3221 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g135283 : 135283 ∈ P := S2 135283 (by norm_num) (by norm_num) (hnz (by norm_num)) (q135283.trans hd)
    have g1091 : 1091 ∈ P := S1 1091 (by norm_num) (by norm_num) (hnz (by norm_num)) 135283 g135283 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1091 g1091 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1091 g1091 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3253: S3 5 [7229, 117109]
    have q130121 : 130121 ∣ 2 ^ 3253 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g130121 : 130121 ∈ P := S2 130121 (by norm_num) (by norm_num) (hnz (by norm_num)) (q130121.trans hd)
    have g7229 : 7229 ∈ P := S1 7229 (by norm_num) (by norm_num) (hnz (by norm_num)) 130121 g130121 (by norm_num)
    have q234217 : 234217 ∣ 2 ^ 3253 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g234217 : 234217 ∈ P := S2 234217 (by norm_num) (by norm_num) (hnz (by norm_num)) (q234217.trans hd)
    have g117109 : 117109 ∈ P := S1 117109 (by norm_num) (by norm_num) (hnz (by norm_num)) 234217 g234217 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7229 g7229 117109 g117109 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3307: S6 11 [19843]
    have q19843 : 19843 ∣ 2 ^ 3307 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g19843 : 19843 ∈ P := S2 19843 (by norm_num) (by norm_num) (hnz (by norm_num)) (q19843.trans hd)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 19843 g19843 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3323: S3 5 [19, 139]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have q46523 : 46523 ∣ 2 ^ 3323 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g46523 : 46523 ∈ P := S2 46523 (by norm_num) (by norm_num) (hnz (by norm_num)) (q46523.trans hd)
    have g3877 : 3877 ∈ P := S1 3877 (by norm_num) (by norm_num) (hnz (by norm_num)) 46523 g46523 (by norm_num)
    have g277 : 277 ∈ P := S1 277 (by norm_num) (by norm_num) (hnz (by norm_num)) 3877 g3877 (by norm_num)
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 277 g277 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 139 g139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3329: S3 19 [398581, 37]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q6659 : 6659 ∣ 2 ^ 3329 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g6659 : 6659 ∈ P := S2 6659 (by norm_num) (by norm_num) (hnz (by norm_num)) (q6659.trans hd)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 6659 g6659 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3331: S3 5 [20219, 19]
    have q15609067 : 15609067 ∣ 2 ^ 3331 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g15609067 : 15609067 ∈ P := S2 15609067 (by norm_num) (by norm_num) (hnz (by norm_num)) (q15609067.trans hd)
    have g20219 : 20219 ∈ P := S1 20219 (by norm_num) (by norm_num) (hnz (by norm_num)) 15609067 g15609067 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 20219 g20219 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3347: S3 5 [4197139, 19]
    have q4197139 : 4197139 ∣ 2 ^ 3347 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g4197139 : 4197139 ∈ P := S2 4197139 (by norm_num) (by norm_num) (hnz (by norm_num)) (q4197139.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4197139 g4197139 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3361: S3 7 [83, 13]
    have q53777 : 53777 ∣ 2 ^ 3361 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g53777 : 53777 ∈ P := S2 53777 (by norm_num) (by norm_num) (hnz (by norm_num)) (q53777.trans hd)
    have g8963 : 8963 ∈ P := S1 8963 (by norm_num) (by norm_num) (hnz (by norm_num)) 53777 g53777 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 8963 g8963 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3371: S6 29 [809041]
    have q1618081 : 1618081 ∣ 2 ^ 3371 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g1618081 : 1618081 ∈ P := S2 1618081 (by norm_num) (by norm_num) (hnz (by norm_num)) (q1618081.trans hd)
    have g809041 : 809041 ∈ P := S1 809041 (by norm_num) (by norm_num) (hnz (by norm_num)) 1618081 g1618081 (by norm_num)
    exact S6 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 809041 g809041 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3373: S3 7 [181, 2059217]
    have q647617 : 647617 ∣ 2 ^ 3373 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g647617 : 647617 ∈ P := S2 647617 (by norm_num) (by norm_num) (hnz (by norm_num)) (q647617.trans hd)
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 647617 g647617 (by norm_num)
    have q8236867 : 8236867 ∣ 2 ^ 3373 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g8236867 : 8236867 ∈ P := S2 8236867 (by norm_num) (by norm_num) (hnz (by norm_num)) (q8236867.trans hd)
    have g2059217 : 2059217 ∈ P := S1 2059217 (by norm_num) (by norm_num) (hnz (by norm_num)) 8236867 g8236867 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 2059217 g2059217 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3389: S6 7 [2365523]
    have q2365523 : 2365523 ∣ 2 ^ 3389 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2365523 : 2365523 ∈ P := S2 2365523 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2365523.trans hd)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2365523 g2365523 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3407: S3 5 [7815659, 19]
    have q7815659 : 7815659 ∣ 2 ^ 3407 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g7815659 : 7815659 ∈ P := S2 7815659 (by norm_num) (by norm_num) (hnz (by norm_num)) (q7815659.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7815659 g7815659 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3413: S3 19 [398581, 569]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q6827 : 6827 ∣ 2 ^ 3413 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g6827 : 6827 ∈ P := S2 6827 (by norm_num) (by norm_num) (hnz (by norm_num)) (q6827.trans hd)
    have g569 : 569 ∈ P := S1 569 (by norm_num) (by norm_num) (hnz (by norm_num)) 6827 g6827 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 569 g569 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3449: S6 5 [6899]
    have q6899 : 6899 ∣ 2 ^ 3449 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g6899 : 6899 ∈ P := S2 6899 (by norm_num) (by norm_num) (hnz (by norm_num)) (q6899.trans hd)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6899 g6899 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3457: S3 5 [439, 19]
    have q55313 : 55313 ∣ 2 ^ 3457 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g55313 : 55313 ∈ P := S2 55313 (by norm_num) (by norm_num) (hnz (by norm_num)) (q55313.trans hd)
    have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 55313 g55313 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 439 g439 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3491: S6 7 [97]
    have q20947 : 20947 ∣ 2 ^ 3491 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g20947 : 20947 ∈ P := S2 20947 (by norm_num) (by norm_num) (hnz (by norm_num)) (q20947.trans hd)
    have g5237 : 5237 ∈ P := S1 5237 (by norm_num) (by norm_num) (hnz (by norm_num)) 20947 g20947 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 5237 g5237 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3511: S3 17 [1537819, 398581]
    have q1537819 : 1537819 ∣ 2 ^ 3511 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g1537819 : 1537819 ∈ P := S2 1537819 (by norm_num) (by norm_num) (hnz (by norm_num)) (q1537819.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1537819 g1537819 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3533: S3 17 [398581, 42397]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q84793 : 84793 ∣ 2 ^ 3533 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g84793 : 84793 ∈ P := S2 84793 (by norm_num) (by norm_num) (hnz (by norm_num)) (q84793.trans hd)
    have g42397 : 42397 ∈ P := S1 42397 (by norm_num) (by norm_num) (hnz (by norm_num)) 84793 g84793 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 42397 g42397 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3547: S3 17 [21283, 398581]
    have q21283 : 21283 ∣ 2 ^ 3547 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g21283 : 21283 ∈ P := S2 21283 (by norm_num) (by norm_num) (hnz (by norm_num)) (q21283.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 21283 g21283 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)

theorem w8_c9 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ([3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673] : List ℕ), m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3581: S3 5 [89, 19]
    have q23462713 : 23462713 ∣ 2 ^ 3581 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g23462713 : 23462713 ∈ P := S2 23462713 (by norm_num) (by norm_num) (hnz (by norm_num)) (q23462713.trans hd)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 23462713 g23462713 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3583: S6 5 [21499]
    have q21499 : 21499 ∣ 2 ^ 3583 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g21499 : 21499 ∈ P := S2 21499 (by norm_num) (by norm_num) (hnz (by norm_num)) (q21499.trans hd)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 21499 g21499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3593: S6 5 [599]
    have q7187 : 7187 ∣ 2 ^ 3593 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g7187 : 7187 ∈ P := S2 7187 (by norm_num) (by norm_num) (hnz (by norm_num)) (q7187.trans hd)
    have g599 : 599 ∈ P := S1 599 (by norm_num) (by norm_num) (hnz (by norm_num)) 7187 g7187 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 599 g599 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3631: S3 7 [13, 419]
    have q21787 : 21787 ∣ 2 ^ 3631 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g21787 : 21787 ∈ P := S2 21787 (by norm_num) (by norm_num) (hnz (by norm_num)) (q21787.trans hd)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 21787 g21787 (by norm_num)
    have g419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 21787 g21787 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 419 g419 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3643: S3 5 [19, 21859]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have q87433 : 87433 ∣ 2 ^ 3643 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g87433 : 87433 ∈ P := S2 87433 (by norm_num) (by norm_num) (hnz (by norm_num)) (q87433.trans hd)
    have g43717 : 43717 ∈ P := S1 43717 (by norm_num) (by norm_num) (hnz (by norm_num)) 87433 g87433 (by norm_num)
    have g21859 : 21859 ∈ P := S1 21859 (by norm_num) (by norm_num) (hnz (by norm_num)) 43717 g43717 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 21859 g21859 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3659: S3 19 [398581, 37]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q3183331 : 3183331 ∣ 2 ^ 3659 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g3183331 : 3183331 ∈ P := S2 3183331 (by norm_num) (by norm_num) (hnz (by norm_num)) (q3183331.trans hd)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 3183331 g3183331 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3671: S3 17 [398581, 5507]
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q22027 : 22027 ∣ 2 ^ 3671 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g22027 : 22027 ∈ P := S2 22027 (by norm_num) (by norm_num) (hnz (by norm_num)) (q22027.trans hd)
    have g5507 : 5507 ∈ P := S1 5507 (by norm_num) (by norm_num) (hnz (by norm_num)) 22027 g22027 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 5507 g5507 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3673: S3 19 [440761, 398581]
    have q440761 : 440761 ∣ 2 ^ 3673 + 1 := by
      apply dvd_two_pow_add_one_of_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g440761 : 440761 ∈ P := S2 440761 (by norm_num) (by norm_num) (hnz (by norm_num)) (q440761.trans hd)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 440761 g440761 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)

theorem w8_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ (([719, 727, 743, 751, 769, 773, 787, 797, 809, 821, 823, 853, 859, 877, 881, 883, 887, 911, 919, 929] : List ℕ) ++
    ([937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181] : List ℕ) ++
    ([1193, 1201, 1223, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1307, 1319, 1327, 1361, 1367, 1399, 1409, 1427, 1439, 1451] : List ℕ) ++
    ([1481, 1483, 1487, 1493, 1499, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699] : List ℕ) ++
    ([1721, 1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141] : List ℕ) ++
    ([2153, 2203, 2221, 2237, 2239, 2243, 2251, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399] : List ℕ) ++
    ([2441, 2447, 2477, 2503, 2543, 2549, 2551, 2579, 2593, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2767] : List ℕ) ++
    ([2819, 2837, 2851, 2903, 2927, 2939, 2953, 2957, 2969, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3169, 3191, 3203, 3209] : List ℕ) ++
    ([3217, 3221, 3253, 3307, 3323, 3329, 3331, 3347, 3361, 3371, 3373, 3389, 3407, 3413, 3449, 3457, 3491, 3511, 3533, 3547] : List ℕ) ++
    ([3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673] : List ℕ)), m % (2 * d) ≠ d := by
  intro d hd
  simp only [List.mem_append] at hd
  rcases hd with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact w8_c0 hP h3P E d h
  · exact w8_c1 hP h3P E d h
  · exact w8_c2 hP h3P E d h
  · exact w8_c3 hP h3P E d h
  · exact w8_c4 hP h3P E d h
  · exact w8_c5 hP h3P E d h
  · exact w8_c6 hP h3P E d h
  · exact w8_c7 hP h3P E d h
  · exact w8_c8 hP h3P E d h
  · exact w8_c9 hP h3P E d h

-- Section 2. Coverage.

theorem w8_cov {S PL K : List ℕ} {lo len F : ℕ}
    (h : (List.range' lo len).all (fun k => (List.range' 2 F).any (fun f => k % f == 0) || S.elem k ||
      PL.elem k || K.elem k) = true) :
    ∀ q, q.Prime → F + 2 ≤ q → lo ≤ q → q < lo + len → q ∉ S → q ∈ PL ∨ q ∈ K := by
  intro q hq hF h1 h2 hS
  have hk := List.all_eq_true.mp h q (List.mem_range'_1.mpr ⟨h1, h2⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hk
  rcases hk with ((⟨f, hf, hfz⟩ | h0) | h0) | h0
  · have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f (Nat.dvd_of_mod_eq_zero hfz) with rfl | rfl <;> omega
  · exact absurd h0 hS
  · exact Or.inl h0
  · exact Or.inr h0

theorem w8_v0 : (List.range' 401 400).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) ||
    ([401, 409, 431, 457, 463, 487, 491, 503, 521, 547, 563, 571, 593, 601, 613, 619, 643, 691, 701, 709, 733, 739, 757, 761, 811, 827, 829, 839, 857, 863, 907, 953, 983, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1109, 1117, 1123, 1129, 1163, 1187, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1423, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1543, 1549, 1553, 1583, 1597, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2557, 2591, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613, 3617, 3623, 3637] : List ℕ).elem k ||
    ([419, 421, 433, 439, 443, 449, 461, 467, 479, 499, 509, 523, 541, 557, 569, 577, 587, 599, 607, 617, 631, 641, 647, 653, 659, 661, 673, 677, 683] : List ℕ).elem k ||
    (([719, 727, 743, 751, 769, 773, 787, 797, 809, 821, 823, 853, 859, 877, 881, 883, 887, 911, 919, 929] : List ℕ) ++
    ([937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181] : List ℕ) ++
    ([1193, 1201, 1223, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1307, 1319, 1327, 1361, 1367, 1399, 1409, 1427, 1439, 1451] : List ℕ) ++
    ([1481, 1483, 1487, 1493, 1499, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699] : List ℕ) ++
    ([1721, 1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141] : List ℕ) ++
    ([2153, 2203, 2221, 2237, 2239, 2243, 2251, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399] : List ℕ) ++
    ([2441, 2447, 2477, 2503, 2543, 2549, 2551, 2579, 2593, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2767] : List ℕ) ++
    ([2819, 2837, 2851, 2903, 2927, 2939, 2953, 2957, 2969, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3169, 3191, 3203, 3209] : List ℕ) ++
    ([3217, 3221, 3253, 3307, 3323, 3329, 3331, 3347, 3361, 3371, 3373, 3389, 3407, 3413, 3449, 3457, 3491, 3511, 3533, 3547] : List ℕ) ++
    ([3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673] : List ℕ)).elem k) = true := by decide +kernel

theorem w8_v1 : (List.range' 801 400).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) ||
    ([401, 409, 431, 457, 463, 487, 491, 503, 521, 547, 563, 571, 593, 601, 613, 619, 643, 691, 701, 709, 733, 739, 757, 761, 811, 827, 829, 839, 857, 863, 907, 953, 983, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1109, 1117, 1123, 1129, 1163, 1187, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1423, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1543, 1549, 1553, 1583, 1597, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2557, 2591, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613, 3617, 3623, 3637] : List ℕ).elem k ||
    ([419, 421, 433, 439, 443, 449, 461, 467, 479, 499, 509, 523, 541, 557, 569, 577, 587, 599, 607, 617, 631, 641, 647, 653, 659, 661, 673, 677, 683] : List ℕ).elem k ||
    (([719, 727, 743, 751, 769, 773, 787, 797, 809, 821, 823, 853, 859, 877, 881, 883, 887, 911, 919, 929] : List ℕ) ++
    ([937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181] : List ℕ) ++
    ([1193, 1201, 1223, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1307, 1319, 1327, 1361, 1367, 1399, 1409, 1427, 1439, 1451] : List ℕ) ++
    ([1481, 1483, 1487, 1493, 1499, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699] : List ℕ) ++
    ([1721, 1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141] : List ℕ) ++
    ([2153, 2203, 2221, 2237, 2239, 2243, 2251, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399] : List ℕ) ++
    ([2441, 2447, 2477, 2503, 2543, 2549, 2551, 2579, 2593, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2767] : List ℕ) ++
    ([2819, 2837, 2851, 2903, 2927, 2939, 2953, 2957, 2969, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3169, 3191, 3203, 3209] : List ℕ) ++
    ([3217, 3221, 3253, 3307, 3323, 3329, 3331, 3347, 3361, 3371, 3373, 3389, 3407, 3413, 3449, 3457, 3491, 3511, 3533, 3547] : List ℕ) ++
    ([3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673] : List ℕ)).elem k) = true := by decide +kernel

theorem w8_v2 : (List.range' 1201 400).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) ||
    ([401, 409, 431, 457, 463, 487, 491, 503, 521, 547, 563, 571, 593, 601, 613, 619, 643, 691, 701, 709, 733, 739, 757, 761, 811, 827, 829, 839, 857, 863, 907, 953, 983, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1109, 1117, 1123, 1129, 1163, 1187, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1423, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1543, 1549, 1553, 1583, 1597, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2557, 2591, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613, 3617, 3623, 3637] : List ℕ).elem k ||
    ([419, 421, 433, 439, 443, 449, 461, 467, 479, 499, 509, 523, 541, 557, 569, 577, 587, 599, 607, 617, 631, 641, 647, 653, 659, 661, 673, 677, 683] : List ℕ).elem k ||
    (([719, 727, 743, 751, 769, 773, 787, 797, 809, 821, 823, 853, 859, 877, 881, 883, 887, 911, 919, 929] : List ℕ) ++
    ([937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181] : List ℕ) ++
    ([1193, 1201, 1223, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1307, 1319, 1327, 1361, 1367, 1399, 1409, 1427, 1439, 1451] : List ℕ) ++
    ([1481, 1483, 1487, 1493, 1499, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699] : List ℕ) ++
    ([1721, 1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141] : List ℕ) ++
    ([2153, 2203, 2221, 2237, 2239, 2243, 2251, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399] : List ℕ) ++
    ([2441, 2447, 2477, 2503, 2543, 2549, 2551, 2579, 2593, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2767] : List ℕ) ++
    ([2819, 2837, 2851, 2903, 2927, 2939, 2953, 2957, 2969, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3169, 3191, 3203, 3209] : List ℕ) ++
    ([3217, 3221, 3253, 3307, 3323, 3329, 3331, 3347, 3361, 3371, 3373, 3389, 3407, 3413, 3449, 3457, 3491, 3511, 3533, 3547] : List ℕ) ++
    ([3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673] : List ℕ)).elem k) = true := by decide +kernel

theorem w8_v3 : (List.range' 1601 400).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) ||
    ([401, 409, 431, 457, 463, 487, 491, 503, 521, 547, 563, 571, 593, 601, 613, 619, 643, 691, 701, 709, 733, 739, 757, 761, 811, 827, 829, 839, 857, 863, 907, 953, 983, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1109, 1117, 1123, 1129, 1163, 1187, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1423, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1543, 1549, 1553, 1583, 1597, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2557, 2591, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613, 3617, 3623, 3637] : List ℕ).elem k ||
    ([419, 421, 433, 439, 443, 449, 461, 467, 479, 499, 509, 523, 541, 557, 569, 577, 587, 599, 607, 617, 631, 641, 647, 653, 659, 661, 673, 677, 683] : List ℕ).elem k ||
    (([719, 727, 743, 751, 769, 773, 787, 797, 809, 821, 823, 853, 859, 877, 881, 883, 887, 911, 919, 929] : List ℕ) ++
    ([937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181] : List ℕ) ++
    ([1193, 1201, 1223, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1307, 1319, 1327, 1361, 1367, 1399, 1409, 1427, 1439, 1451] : List ℕ) ++
    ([1481, 1483, 1487, 1493, 1499, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699] : List ℕ) ++
    ([1721, 1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141] : List ℕ) ++
    ([2153, 2203, 2221, 2237, 2239, 2243, 2251, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399] : List ℕ) ++
    ([2441, 2447, 2477, 2503, 2543, 2549, 2551, 2579, 2593, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2767] : List ℕ) ++
    ([2819, 2837, 2851, 2903, 2927, 2939, 2953, 2957, 2969, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3169, 3191, 3203, 3209] : List ℕ) ++
    ([3217, 3221, 3253, 3307, 3323, 3329, 3331, 3347, 3361, 3371, 3373, 3389, 3407, 3413, 3449, 3457, 3491, 3511, 3533, 3547] : List ℕ) ++
    ([3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673] : List ℕ)).elem k) = true := by decide +kernel

theorem w8_v4 : (List.range' 2001 400).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) ||
    ([401, 409, 431, 457, 463, 487, 491, 503, 521, 547, 563, 571, 593, 601, 613, 619, 643, 691, 701, 709, 733, 739, 757, 761, 811, 827, 829, 839, 857, 863, 907, 953, 983, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1109, 1117, 1123, 1129, 1163, 1187, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1423, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1543, 1549, 1553, 1583, 1597, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2557, 2591, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613, 3617, 3623, 3637] : List ℕ).elem k ||
    ([419, 421, 433, 439, 443, 449, 461, 467, 479, 499, 509, 523, 541, 557, 569, 577, 587, 599, 607, 617, 631, 641, 647, 653, 659, 661, 673, 677, 683] : List ℕ).elem k ||
    (([719, 727, 743, 751, 769, 773, 787, 797, 809, 821, 823, 853, 859, 877, 881, 883, 887, 911, 919, 929] : List ℕ) ++
    ([937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181] : List ℕ) ++
    ([1193, 1201, 1223, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1307, 1319, 1327, 1361, 1367, 1399, 1409, 1427, 1439, 1451] : List ℕ) ++
    ([1481, 1483, 1487, 1493, 1499, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699] : List ℕ) ++
    ([1721, 1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141] : List ℕ) ++
    ([2153, 2203, 2221, 2237, 2239, 2243, 2251, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399] : List ℕ) ++
    ([2441, 2447, 2477, 2503, 2543, 2549, 2551, 2579, 2593, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2767] : List ℕ) ++
    ([2819, 2837, 2851, 2903, 2927, 2939, 2953, 2957, 2969, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3169, 3191, 3203, 3209] : List ℕ) ++
    ([3217, 3221, 3253, 3307, 3323, 3329, 3331, 3347, 3361, 3371, 3373, 3389, 3407, 3413, 3449, 3457, 3491, 3511, 3533, 3547] : List ℕ) ++
    ([3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673] : List ℕ)).elem k) = true := by decide +kernel

theorem w8_v5 : (List.range' 2401 400).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) ||
    ([401, 409, 431, 457, 463, 487, 491, 503, 521, 547, 563, 571, 593, 601, 613, 619, 643, 691, 701, 709, 733, 739, 757, 761, 811, 827, 829, 839, 857, 863, 907, 953, 983, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1109, 1117, 1123, 1129, 1163, 1187, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1423, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1543, 1549, 1553, 1583, 1597, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2557, 2591, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613, 3617, 3623, 3637] : List ℕ).elem k ||
    ([419, 421, 433, 439, 443, 449, 461, 467, 479, 499, 509, 523, 541, 557, 569, 577, 587, 599, 607, 617, 631, 641, 647, 653, 659, 661, 673, 677, 683] : List ℕ).elem k ||
    (([719, 727, 743, 751, 769, 773, 787, 797, 809, 821, 823, 853, 859, 877, 881, 883, 887, 911, 919, 929] : List ℕ) ++
    ([937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181] : List ℕ) ++
    ([1193, 1201, 1223, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1307, 1319, 1327, 1361, 1367, 1399, 1409, 1427, 1439, 1451] : List ℕ) ++
    ([1481, 1483, 1487, 1493, 1499, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699] : List ℕ) ++
    ([1721, 1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141] : List ℕ) ++
    ([2153, 2203, 2221, 2237, 2239, 2243, 2251, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399] : List ℕ) ++
    ([2441, 2447, 2477, 2503, 2543, 2549, 2551, 2579, 2593, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2767] : List ℕ) ++
    ([2819, 2837, 2851, 2903, 2927, 2939, 2953, 2957, 2969, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3169, 3191, 3203, 3209] : List ℕ) ++
    ([3217, 3221, 3253, 3307, 3323, 3329, 3331, 3347, 3361, 3371, 3373, 3389, 3407, 3413, 3449, 3457, 3491, 3511, 3533, 3547] : List ℕ) ++
    ([3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673] : List ℕ)).elem k) = true := by decide +kernel

theorem w8_v6 : (List.range' 2801 400).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) ||
    ([401, 409, 431, 457, 463, 487, 491, 503, 521, 547, 563, 571, 593, 601, 613, 619, 643, 691, 701, 709, 733, 739, 757, 761, 811, 827, 829, 839, 857, 863, 907, 953, 983, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1109, 1117, 1123, 1129, 1163, 1187, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1423, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1543, 1549, 1553, 1583, 1597, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2557, 2591, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613, 3617, 3623, 3637] : List ℕ).elem k ||
    ([419, 421, 433, 439, 443, 449, 461, 467, 479, 499, 509, 523, 541, 557, 569, 577, 587, 599, 607, 617, 631, 641, 647, 653, 659, 661, 673, 677, 683] : List ℕ).elem k ||
    (([719, 727, 743, 751, 769, 773, 787, 797, 809, 821, 823, 853, 859, 877, 881, 883, 887, 911, 919, 929] : List ℕ) ++
    ([937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181] : List ℕ) ++
    ([1193, 1201, 1223, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1307, 1319, 1327, 1361, 1367, 1399, 1409, 1427, 1439, 1451] : List ℕ) ++
    ([1481, 1483, 1487, 1493, 1499, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699] : List ℕ) ++
    ([1721, 1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141] : List ℕ) ++
    ([2153, 2203, 2221, 2237, 2239, 2243, 2251, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399] : List ℕ) ++
    ([2441, 2447, 2477, 2503, 2543, 2549, 2551, 2579, 2593, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2767] : List ℕ) ++
    ([2819, 2837, 2851, 2903, 2927, 2939, 2953, 2957, 2969, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3169, 3191, 3203, 3209] : List ℕ) ++
    ([3217, 3221, 3253, 3307, 3323, 3329, 3331, 3347, 3361, 3371, 3373, 3389, 3407, 3413, 3449, 3457, 3491, 3511, 3533, 3547] : List ℕ) ++
    ([3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673] : List ℕ)).elem k) = true := by decide +kernel

theorem w8_v7 : (List.range' 3201 400).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) ||
    ([401, 409, 431, 457, 463, 487, 491, 503, 521, 547, 563, 571, 593, 601, 613, 619, 643, 691, 701, 709, 733, 739, 757, 761, 811, 827, 829, 839, 857, 863, 907, 953, 983, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1109, 1117, 1123, 1129, 1163, 1187, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1423, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1543, 1549, 1553, 1583, 1597, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2557, 2591, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613, 3617, 3623, 3637] : List ℕ).elem k ||
    ([419, 421, 433, 439, 443, 449, 461, 467, 479, 499, 509, 523, 541, 557, 569, 577, 587, 599, 607, 617, 631, 641, 647, 653, 659, 661, 673, 677, 683] : List ℕ).elem k ||
    (([719, 727, 743, 751, 769, 773, 787, 797, 809, 821, 823, 853, 859, 877, 881, 883, 887, 911, 919, 929] : List ℕ) ++
    ([937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181] : List ℕ) ++
    ([1193, 1201, 1223, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1307, 1319, 1327, 1361, 1367, 1399, 1409, 1427, 1439, 1451] : List ℕ) ++
    ([1481, 1483, 1487, 1493, 1499, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699] : List ℕ) ++
    ([1721, 1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141] : List ℕ) ++
    ([2153, 2203, 2221, 2237, 2239, 2243, 2251, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399] : List ℕ) ++
    ([2441, 2447, 2477, 2503, 2543, 2549, 2551, 2579, 2593, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2767] : List ℕ) ++
    ([2819, 2837, 2851, 2903, 2927, 2939, 2953, 2957, 2969, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3169, 3191, 3203, 3209] : List ℕ) ++
    ([3217, 3221, 3253, 3307, 3323, 3329, 3331, 3347, 3361, 3371, 3373, 3389, 3407, 3413, 3449, 3457, 3491, 3511, 3533, 3547] : List ℕ) ++
    ([3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673] : List ℕ)).elem k) = true := by decide +kernel

theorem w8_v8 : (List.range' 3601 73).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) ||
    ([401, 409, 431, 457, 463, 487, 491, 503, 521, 547, 563, 571, 593, 601, 613, 619, 643, 691, 701, 709, 733, 739, 757, 761, 811, 827, 829, 839, 857, 863, 907, 953, 983, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1109, 1117, 1123, 1129, 1163, 1187, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1423, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1543, 1549, 1553, 1583, 1597, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2557, 2591, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613, 3617, 3623, 3637] : List ℕ).elem k ||
    ([419, 421, 433, 439, 443, 449, 461, 467, 479, 499, 509, 523, 541, 557, 569, 577, 587, 599, 607, 617, 631, 641, 647, 653, 659, 661, 673, 677, 683] : List ℕ).elem k ||
    (([719, 727, 743, 751, 769, 773, 787, 797, 809, 821, 823, 853, 859, 877, 881, 883, 887, 911, 919, 929] : List ℕ) ++
    ([937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181] : List ℕ) ++
    ([1193, 1201, 1223, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1307, 1319, 1327, 1361, 1367, 1399, 1409, 1427, 1439, 1451] : List ℕ) ++
    ([1481, 1483, 1487, 1493, 1499, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699] : List ℕ) ++
    ([1721, 1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141] : List ℕ) ++
    ([2153, 2203, 2221, 2237, 2239, 2243, 2251, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399] : List ℕ) ++
    ([2441, 2447, 2477, 2503, 2543, 2549, 2551, 2579, 2593, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2767] : List ℕ) ++
    ([2819, 2837, 2851, 2903, 2927, 2939, 2953, 2957, 2969, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3169, 3191, 3203, 3209] : List ℕ) ++
    ([3217, 3221, 3253, 3307, 3323, 3329, 3331, 3347, 3361, 3371, 3373, 3389, 3407, 3413, 3449, 3457, 3491, 3511, 3533, 3547] : List ℕ) ++
    ([3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673] : List ℕ)).elem k) = true := by decide +kernel

-- Section 3. The step.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he hodd hlo h3 h5 h7 hb hq hl hcard => ?_⟩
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
  have t1 := w8_sieve hP h3P E
  rw [ha] at t1
  have hK : ∀ q, q.Prime → 401 ≤ q → q ≤ 3673 → q ∉ ([401, 409, 431, 457, 463, 487, 491, 503, 521, 547, 563, 571, 593, 601, 613, 619, 643, 691, 701, 709, 733, 739, 757, 761, 811, 827, 829, 839, 857, 863, 907, 953, 983, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1109, 1117, 1123, 1129, 1163, 1187, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1423, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1543, 1549, 1553, 1583, 1597, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2557, 2591, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613, 3617, 3623, 3637] : List ℕ) → ¬ q ∣ padicValNat 2 n := by
    intro q hq hlo' hX hs hd
    have hm : padicValNat 2 n % (2 * q) = q :=
      odd_mul_of_dvd_odd hodd (Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))) hd
    have hc' : q ∈ ([419, 421, 433, 439, 443, 449, 461, 467, 479, 499, 509, 523, 541, 557, 569, 577, 587, 599, 607, 617, 631, 641, 647, 653, 659, 661, 673, 677, 683] : List ℕ) ∨ q ∈ (([719, 727, 743, 751, 769, 773, 787, 797, 809, 821, 823, 853, 859, 877, 881, 883, 887, 911, 919, 929] : List ℕ) ++
    ([937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181] : List ℕ) ++
    ([1193, 1201, 1223, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1307, 1319, 1327, 1361, 1367, 1399, 1409, 1427, 1439, 1451] : List ℕ) ++
    ([1481, 1483, 1487, 1493, 1499, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699] : List ℕ) ++
    ([1721, 1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141] : List ℕ) ++
    ([2153, 2203, 2221, 2237, 2239, 2243, 2251, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399] : List ℕ) ++
    ([2441, 2447, 2477, 2503, 2543, 2549, 2551, 2579, 2593, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2767] : List ℕ) ++
    ([2819, 2837, 2851, 2903, 2927, 2939, 2953, 2957, 2969, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3169, 3191, 3203, 3209] : List ℕ) ++
    ([3217, 3221, 3253, 3307, 3323, 3329, 3331, 3347, 3361, 3371, 3373, 3389, 3407, 3413, 3449, 3457, 3491, 3511, 3533, 3547] : List ℕ) ++
    ([3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673] : List ℕ)) := by
      rcases (show (401 ≤ q ∧ q < 801) ∨ (801 ≤ q ∧ q < 1201) ∨ (1201 ≤ q ∧ q < 1601) ∨ (1601 ≤ q ∧ q < 2001) ∨ (2001 ≤ q ∧ q < 2401) ∨ (2401 ≤ q ∧ q < 2801) ∨ (2801 ≤ q ∧ q < 3201) ∨ (3201 ≤ q ∧ q < 3601) ∨ (3601 ≤ q ∧ q < 3674) by omega) with hc | hc | hc | hc | hc | hc | hc | hc | hc
      · exact w8_cov w8_v0 q hq (by omega) hc.1 hc.2 hs
      · exact w8_cov w8_v1 q hq (by omega) hc.1 hc.2 hs
      · exact w8_cov w8_v2 q hq (by omega) hc.1 hc.2 hs
      · exact w8_cov w8_v3 q hq (by omega) hc.1 hc.2 hs
      · exact w8_cov w8_v4 q hq (by omega) hc.1 hc.2 hs
      · exact w8_cov w8_v5 q hq (by omega) hc.1 hc.2 hs
      · exact w8_cov w8_v6 q hq (by omega) hc.1 hc.2 hs
      · exact w8_cov w8_v7 q hq (by omega) hc.1 hc.2 hs
      · exact w8_cov w8_v8 q hq (by omega) hc.1 hc.2 hs
    rcases hc' with h0 | h0
    · exact hl q (by simpa using h0) hd
    · exact t1 q h0 hm
  by_cases hx : ∃ q, q.Prime ∧ 401 ≤ q ∧ q ≤ 3673 ∧ q ∣ padicValNat 2 n
  · exact (h1 n h hiff he hodd hlo h3 h5 h7 hb hq hK hx hcard).trans (le_max_left _ _)
  · have hno : ∀ q, q.Prime → 401 ≤ q → q ≤ 3673 → ¬ q ∣ padicValNat 2 n := fun q a b c d => hx ⟨q, a, b, c, d⟩
    exact (h2 n h hiff he hodd hlo h3 h5 h7 hb hq hno hcard).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
