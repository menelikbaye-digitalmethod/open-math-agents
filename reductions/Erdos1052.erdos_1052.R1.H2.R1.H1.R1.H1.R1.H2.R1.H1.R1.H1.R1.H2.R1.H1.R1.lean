import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1
-- Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1
-- (Erdos 1052, 3-adic exponent 11, a = v2(n) odd)
-- after extending its prime sieve on a = padicValNat 2 n from 1450 to 4861. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: P = the simple odd primes of n, balance equation
--   (2^a + 1)(1 + 3^11) prod_P (p + 1) = 2^(a+1) 3^11 prod_P p.
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   w8_sieve: a is none of 183 new primes q, 1451 <= q <= 4817 (as a is an odd prime, a = q makes 2^q + 1 = 2^a + 1): the primes of 2^q + 1 below
--   4.3 * 10^7 (divisibility checked by reduce_mod_char) and of 1 + 3^11 other than 2 are simple primes of n, odd
--   primes other than 3 of p + 1 for a simple p are simple again, and each chain ends in
--   a prime with two sources (118), a square dividing some p+1 (57), a prime dividing both 3^11+1 and some p+1 (8).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   w8_v*: kernel computations that every prime q in (1450, 4861] is in the survivor list S below or among the new
--   primes (trial division rules out composite q).
--   main: the parent's survivor list up to 1450 (a kernel check puts each member in S or among the new primes) and
--   the new sieve give a in S when a <= 4861; then the case split.
--
-- S = the 278 primes (parent survivors up to 1450, then primes in (1450, 4861]) with no chain closing.
-- H1 (OPEN): the parent conditions, with a in S (so a <= 4861).
-- H2 (OPEN): the parent conditions, and a > 4861.
-- Both keep all parent conditions (the parent's survivor premise is implied by each). No known unitary perfect number satisfies them.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1 hiding H1 H2 main

-- H1: a is in S.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    Nat.Prime (padicValNat 2 n) →
    409 ≤ padicValNat 2 n →
    padicValNat 2 n ∈ ([409, 503, 613, 619, 701, 739, 811, 827, 863, 953, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1117, 1123, 1129, 1187, 1201, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1409, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1531, 1543, 1549, 1553, 1583, 1597, 1601, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2251, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2377, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2551, 2557, 2591, 2593, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3407, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613, 3617, 3623, 3637, 3677, 3697, 3701, 3719, 3733, 3739, 3767, 3779, 3793, 3797, 3823, 3833, 3847, 3851, 3853, 3889, 3907, 3911, 3931, 3943, 3967, 4003, 4021, 4057, 4091, 4093, 4127, 4129, 4133, 4153, 4159, 4211, 4217, 4219, 4231, 4241, 4243, 4253, 4261, 4283, 4289, 4297, 4337, 4339, 4363, 4373, 4397, 4423, 4447, 4457, 4493, 4507, 4517, 4519, 4523, 4549, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4649, 4651, 4691, 4721, 4733, 4751, 4759, 4787, 4789, 4799, 4831, 4861] : List ℕ) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 7) →
    padicValNat 2 n ≤ A

-- H2: a > 4861.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    Nat.Prime (padicValNat 2 n) →
    409 ≤ padicValNat 2 n →
    4861 < padicValNat 2 n →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 7) →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem w8_zmod {d q : ℕ} (hq : 0 < q)
    (h : (2 : ZMod q) ^ d = ((q - 1 : ℕ) : ZMod q)) : q ∣ 2 ^ d + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [h, ← Nat.cast_add_one, Nat.sub_add_cancel hq, ZMod.natCast_self]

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
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ([1451, 1481, 1483, 1487, 1493, 1499, 1511, 1523, 1559, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1721] : List ℕ), m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1451: S3 7 [8707, 13]
    have q8707 : 8707 ∣ 2 ^ 1451 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g8707 : 8707 ∈ P := S2 8707 (by norm_num) (by norm_num) (hnz (by norm_num)) (q8707.trans hd)
    have g311 : 311 ∈ P := S1 311 (by norm_num) (by norm_num) (hnz (by norm_num)) 8707 g8707 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 311 g311 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 8707 g8707 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1481: S3 5 [145139, 19]
    have q145139 : 145139 ∣ 2 ^ 1481 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g145139 : 145139 ∈ P := S2 145139 (by norm_num) (by norm_num) (hnz (by norm_num)) (q145139.trans hd)
    have q2963 : 2963 ∣ 2 ^ 1481 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2963 : 2963 ∈ P := S2 2963 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2963.trans hd)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2963 g2963 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 145139 g145139 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1483: S3 7 [13, 83]
    have q31994243 : 31994243 ∣ 2 ^ 1483 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g31994243 : 31994243 ∈ P := S2 31994243 (by norm_num) (by norm_num) (hnz (by norm_num)) (q31994243.trans hd)
    have g296243 : 296243 ∈ P := S1 296243 (by norm_num) (by norm_num) (hnz (by norm_num)) 31994243 g31994243 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 296243 g296243 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1487: S3 17 [5112307, 67]
    have q5112307 : 5112307 ∣ 2 ^ 1487 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g5112307 : 5112307 ∈ P := S2 5112307 (by norm_num) (by norm_num) (hnz (by norm_num)) (q5112307.trans hd)
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 5112307 g5112307 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1493: S6 5 [391249]
    have q14084963 : 14084963 ∣ 2 ^ 1493 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g14084963 : 14084963 ∈ P := S2 14084963 (by norm_num) (by norm_num) (hnz (by norm_num)) (q14084963.trans hd)
    have g391249 : 391249 ∈ P := S1 391249 (by norm_num) (by norm_num) (hnz (by norm_num)) 14084963 g14084963 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 391249 g391249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1499: S3 17 [67, 2447]
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q2143571 : 2143571 ∣ 2 ^ 1499 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2143571 : 2143571 ∈ P := S2 2143571 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2143571.trans hd)
    have g2447 : 2447 ∈ P := S1 2447 (by norm_num) (by norm_num) (hnz (by norm_num)) 2143571 g2143571 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 2447 g2447 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1511: S3 7 [2267, 83]
    have q9067 : 9067 ∣ 2 ^ 1511 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g9067 : 9067 ∈ P := S2 9067 (by norm_num) (by norm_num) (hnz (by norm_num)) (q9067.trans hd)
    have g2267 : 2267 ∈ P := S1 2267 (by norm_num) (by norm_num) (hnz (by norm_num)) 9067 g9067 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2267 g2267 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1523: S3 7 [1777, 83]
    have q21323 : 21323 ∣ 2 ^ 1523 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g21323 : 21323 ∈ P := S2 21323 (by norm_num) (by norm_num) (hnz (by norm_num)) (q21323.trans hd)
    have g1777 : 1777 ∈ P := S1 1777 (by norm_num) (by norm_num) (hnz (by norm_num)) 21323 g21323 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1777 g1777 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1559: S3 7 [12473, 83]
    have q12473 : 12473 ∣ 2 ^ 1559 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g12473 : 12473 ∈ P := S2 12473 (by norm_num) (by norm_num) (hnz (by norm_num)) (q12473.trans hd)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 12473 g12473 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1567: S6 7 [2351]
    have q9403 : 9403 ∣ 2 ^ 1567 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g9403 : 9403 ∈ P := S2 9403 (by norm_num) (by norm_num) (hnz (by norm_num)) (q9403.trans hd)
    have g2351 : 2351 ∈ P := S1 2351 (by norm_num) (by norm_num) (hnz (by norm_num)) 9403 g9403 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2351 g2351 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1571: S3 5 [12569, 419]
    have q12569 : 12569 ∣ 2 ^ 1571 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g12569 : 12569 ∈ P := S2 12569 (by norm_num) (by norm_num) (hnz (by norm_num)) (q12569.trans hd)
    have g419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 12569 g12569 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12569 g12569 419 g419 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1579: S6 7 [97]
    have q34739 : 34739 ∣ 2 ^ 1579 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g34739 : 34739 ∈ P := S2 34739 (by norm_num) (by norm_num) (hnz (by norm_num)) (q34739.trans hd)
    have g193 : 193 ∈ P := S1 193 (by norm_num) (by norm_num) (hnz (by norm_num)) 34739 g34739 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 193 g193 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1609: S6 5 [149]
    have q16091 : 16091 ∣ 2 ^ 1609 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g16091 : 16091 ∈ P := S2 16091 (by norm_num) (by norm_num) (hnz (by norm_num)) (q16091.trans hd)
    have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 16091 g16091 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1613: S6 5 [3138899]
    have q3138899 : 3138899 ∣ 2 ^ 1613 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g3138899 : 3138899 ∈ P := S2 3138899 (by norm_num) (by norm_num) (hnz (by norm_num)) (q3138899.trans hd)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3138899 g3138899 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1621: S3 5 [29179, 2995609]
    have q29179 : 29179 ∣ 2 ^ 1621 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g29179 : 29179 ∈ P := S2 29179 (by norm_num) (by norm_num) (hnz (by norm_num)) (q29179.trans hd)
    have q2995609 : 2995609 ∣ 2 ^ 1621 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2995609 : 2995609 ∈ P := S2 2995609 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2995609.trans hd)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29179 g29179 2995609 g2995609 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1627: S3 5 [5375609, 59729]
    have q5375609 : 5375609 ∣ 2 ^ 1627 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g5375609 : 5375609 ∈ P := S2 5375609 (by norm_num) (by norm_num) (hnz (by norm_num)) (q5375609.trans hd)
    have g59729 : 59729 ∈ P := S1 59729 (by norm_num) (by norm_num) (hnz (by norm_num)) 5375609 g5375609 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5375609 g5375609 59729 g59729 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1667: S3 7 [6064547, 83]
    have q6064547 : 6064547 ∣ 2 ^ 1667 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g6064547 : 6064547 ∈ P := S2 6064547 (by norm_num) (by norm_num) (hnz (by norm_num)) (q6064547.trans hd)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 6064547 g6064547 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1669: S3 7 [13, 83]
    have q16691 : 16691 ∣ 2 ^ 1669 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g16691 : 16691 ∈ P := S2 16691 (by norm_num) (by norm_num) (hnz (by norm_num)) (q16691.trans hd)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 16691 g16691 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1699: S3 17 [118931, 67]
    have q118931 : 118931 ∣ 2 ^ 1699 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g118931 : 118931 ∈ P := S2 118931 (by norm_num) (by norm_num) (hnz (by norm_num)) (q118931.trans hd)
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 118931 g118931 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1721: S3 7 [2533313, 83]
    have q2533313 : 2533313 ∣ 2 ^ 1721 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2533313 : 2533313 ∈ P := S2 2533313 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2533313.trans hd)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2533313 g2533313 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem w8_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ([1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141, 2153] : List ℕ), m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1733: S6 17 [3467]
    have q3467 : 3467 ∣ 2 ^ 1733 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g3467 : 3467 ∈ P := S2 3467 (by norm_num) (by norm_num) (hnz (by norm_num)) (q3467.trans hd)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 3467 g3467 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1759: S3 17 [67, 2516543]
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q15099257 : 15099257 ∣ 2 ^ 1759 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g15099257 : 15099257 ∈ P := S2 15099257 (by norm_num) (by norm_num) (hnz (by norm_num)) (q15099257.trans hd)
    have g2516543 : 2516543 ∈ P := S1 2516543 (by norm_num) (by norm_num) (hnz (by norm_num)) 15099257 g15099257 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 2516543 g2516543 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1789: S3 7 [42937, 318443]
    have q42937 : 42937 ∣ 2 ^ 1789 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g42937 : 42937 ∈ P := S2 42937 (by norm_num) (by norm_num) (hnz (by norm_num)) (q42937.trans hd)
    have q318443 : 318443 ∣ 2 ^ 1789 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g318443 : 318443 ∈ P := S2 318443 (by norm_num) (by norm_num) (hnz (by norm_num)) (q318443.trans hd)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 42937 g42937 318443 g318443 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1823: S3 7 [167, 83]
    have q43753 : 43753 ∣ 2 ^ 1823 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g43753 : 43753 ∈ P := S2 43753 (by norm_num) (by norm_num) (hnz (by norm_num)) (q43753.trans hd)
    have g167 : 167 ∈ P := S1 167 (by norm_num) (by norm_num) (hnz (by norm_num)) 43753 g43753 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 167 g167 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1871: S3 17 [67, 29851]
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q1313443 : 1313443 ∣ 2 ^ 1871 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g1313443 : 1313443 ∈ P := S2 1313443 (by norm_num) (by norm_num) (hnz (by norm_num)) (q1313443.trans hd)
    have g29851 : 29851 ∈ P := S1 29851 (by norm_num) (by norm_num) (hnz (by norm_num)) 1313443 g1313443 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 29851 g29851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1889: S3 7 [3779, 83]
    have q3779 : 3779 ∣ 2 ^ 1889 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g3779 : 3779 ∈ P := S2 3779 (by norm_num) (by norm_num) (hnz (by norm_num)) (q3779.trans hd)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3779 g3779 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1933: S3 17 [67, 101]
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q278353 : 278353 ∣ 2 ^ 1933 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g278353 : 278353 ∈ P := S2 278353 (by norm_num) (by norm_num) (hnz (by norm_num)) (q278353.trans hd)
    have g139177 : 139177 ∈ P := S1 139177 (by norm_num) (by norm_num) (hnz (by norm_num)) 278353 g278353 (by norm_num)
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 139177 g139177 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1949: S3 5 [1251259, 79]
    have q1251259 : 1251259 ∣ 2 ^ 1949 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g1251259 : 1251259 ∈ P := S2 1251259 (by norm_num) (by norm_num) (hnz (by norm_num)) (q1251259.trans hd)
    have g62563 : 62563 ∈ P := S1 62563 (by norm_num) (by norm_num) (hnz (by norm_num)) 1251259 g1251259 (by norm_num)
    have g15641 : 15641 ∈ P := S1 15641 (by norm_num) (by norm_num) (hnz (by norm_num)) 62563 g62563 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 15641 g15641 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1251259 g1251259 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1973: S8 67 [378817]
    have q378817 : 378817 ∣ 2 ^ 1973 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g378817 : 378817 ∈ P := S2 378817 (by norm_num) (by norm_num) (hnz (by norm_num)) (q378817.trans hd)
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 378817 g378817 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1979: S8 67 [8802593]
    have q8802593 : 8802593 ∣ 2 ^ 1979 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g8802593 : 8802593 ∈ P := S2 8802593 (by norm_num) (by norm_num) (hnz (by norm_num)) (q8802593.trans hd)
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 8802593 g8802593 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 1987: S3 17 [67, 271]
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q11923 : 11923 ∣ 2 ^ 1987 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g11923 : 11923 ∈ P := S2 11923 (by norm_num) (by norm_num) (hnz (by norm_num)) (q11923.trans hd)
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 11923 g11923 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 271 g271 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2017: S3 7 [17785907, 433]
    have q17785907 : 17785907 ∣ 2 ^ 2017 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g17785907 : 17785907 ∈ P := S2 17785907 (by norm_num) (by norm_num) (hnz (by norm_num)) (q17785907.trans hd)
    have g433 : 433 ∈ P := S1 433 (by norm_num) (by norm_num) (hnz (by norm_num)) 17785907 g17785907 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 17785907 g17785907 433 g433 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2027: S6 13 [3041]
    have q12163 : 12163 ∣ 2 ^ 2027 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g12163 : 12163 ∈ P := S2 12163 (by norm_num) (by norm_num) (hnz (by norm_num)) (q12163.trans hd)
    have g3041 : 3041 ∈ P := S1 3041 (by norm_num) (by norm_num) (hnz (by norm_num)) 12163 g12163 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3041 g3041 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2029: S8 67 [3019153]
    have q3019153 : 3019153 ∣ 2 ^ 2029 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g3019153 : 3019153 ∈ P := S2 3019153 (by norm_num) (by norm_num) (hnz (by norm_num)) (q3019153.trans hd)
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 3019153 g3019153 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2069: S3 5 [4139, 89]
    have q4139 : 4139 ∣ 2 ^ 2069 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g4139 : 4139 ∈ P := S2 4139 (by norm_num) (by norm_num) (hnz (by norm_num)) (q4139.trans hd)
    have q16553 : 16553 ∣ 2 ^ 2069 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g16553 : 16553 ∈ P := S2 16553 (by norm_num) (by norm_num) (hnz (by norm_num)) (q16553.trans hd)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 16553 g16553 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4139 g4139 89 g89 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2081: S6 5 [16649]
    have q16649 : 16649 ∣ 2 ^ 2081 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g16649 : 16649 ∈ P := S2 16649 (by norm_num) (by norm_num) (hnz (by norm_num)) (q16649.trans hd)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 16649 g16649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2099: S6 23 [9521]
    have q34675481 : 34675481 ∣ 2 ^ 2099 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g34675481 : 34675481 ∈ P := S2 34675481 (by norm_num) (by norm_num) (hnz (by norm_num)) (q34675481.trans hd)
    have g9521 : 9521 ∈ P := S1 9521 (by norm_num) (by norm_num) (hnz (by norm_num)) 34675481 g34675481 (by norm_num)
    exact S6 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 9521 g9521 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2129: S3 17 [17033, 67]
    have q17033 : 17033 ∣ 2 ^ 2129 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g17033 : 17033 ∈ P := S2 17033 (by norm_num) (by norm_num) (hnz (by norm_num)) (q17033.trans hd)
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 17033 g17033 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2141: S3 17 [4283, 67]
    have q4283 : 4283 ∣ 2 ^ 2141 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g4283 : 4283 ∈ P := S2 4283 (by norm_num) (by norm_num) (hnz (by norm_num)) (q4283.trans hd)
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 4283 g4283 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2153: S6 5 [4340449]
    have q4340449 : 4340449 ∣ 2 ^ 2153 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g4340449 : 4340449 ∈ P := S2 4340449 (by norm_num) (by norm_num) (hnz (by norm_num)) (q4340449.trans hd)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4340449 g4340449 (by norm_num)

theorem w8_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ([2203, 2221, 2237, 2239, 2243, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2381, 2383, 2393, 2399, 2441, 2447, 2477] : List ℕ), m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2203: S8 661 [13219]
    have q13219 : 13219 ∣ 2 ^ 2203 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g13219 : 13219 ∈ P := S2 13219 (by norm_num) (by norm_num) (hnz (by norm_num)) (q13219.trans hd)
    exact S8 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 13219 g13219 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2221: S6 5 [1999]
    have q39979 : 39979 ∣ 2 ^ 2221 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g39979 : 39979 ∈ P := S2 39979 (by norm_num) (by norm_num) (hnz (by norm_num)) (q39979.trans hd)
    have g1999 : 1999 ∈ P := S1 1999 (by norm_num) (by norm_num) (hnz (by norm_num)) 39979 g39979 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1999 g1999 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2237: S3 7 [503, 83]
    have q4670857 : 4670857 ∣ 2 ^ 2237 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g4670857 : 4670857 ∈ P := S2 4670857 (by norm_num) (by norm_num) (hnz (by norm_num)) (q4670857.trans hd)
    have g503 : 503 ∈ P := S1 503 (by norm_num) (by norm_num) (hnz (by norm_num)) 4670857 g4670857 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 503 g503 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2239: S3 17 [107473, 67]
    have q107473 : 107473 ∣ 2 ^ 2239 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g107473 : 107473 ∈ P := S2 107473 (by norm_num) (by norm_num) (hnz (by norm_num)) (q107473.trans hd)
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 107473 g107473 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2243: S6 5 [3445249]
    have q6890497 : 6890497 ∣ 2 ^ 2243 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g6890497 : 6890497 ∈ P := S2 6890497 (by norm_num) (by norm_num) (hnz (by norm_num)) (q6890497.trans hd)
    have g3445249 : 3445249 ∈ P := S1 3445249 (by norm_num) (by norm_num) (hnz (by norm_num)) 6890497 g6890497 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3445249 g3445249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2269: S3 5 [109, 19]
    have q10659763 : 10659763 ∣ 2 ^ 2269 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g10659763 : 10659763 ∈ P := S2 10659763 (by norm_num) (by norm_num) (hnz (by norm_num)) (q10659763.trans hd)
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 10659763 g10659763 (by norm_num)
    have g1063 : 1063 ∈ P := S1 1063 (by norm_num) (by norm_num) (hnz (by norm_num)) 10659763 g10659763 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1063 g1063 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 109 g109 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2273: S3 5 [379, 19]
    have q4547 : 4547 ∣ 2 ^ 2273 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g4547 : 4547 ∈ P := S2 4547 (by norm_num) (by norm_num) (hnz (by norm_num)) (q4547.trans hd)
    have g379 : 379 ∈ P := S1 379 (by norm_num) (by norm_num) (hnz (by norm_num)) 4547 g4547 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 379 g379 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 379 g379 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2293: S3 5 [12625259, 29]
    have q12625259 : 12625259 ∣ 2 ^ 2293 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g12625259 : 12625259 ∈ P := S2 12625259 (by norm_num) (by norm_num) (hnz (by norm_num)) (q12625259.trans hd)
    have g210421 : 210421 ∈ P := S1 210421 (by norm_num) (by norm_num) (hnz (by norm_num)) 12625259 g12625259 (by norm_num)
    have g105211 : 105211 ∈ P := S1 105211 (by norm_num) (by norm_num) (hnz (by norm_num)) 210421 g210421 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 105211 g105211 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12625259 g12625259 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2333: S6 7 [1287817]
    have q1287817 : 1287817 ∣ 2 ^ 2333 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g1287817 : 1287817 ∈ P := S2 1287817 (by norm_num) (by norm_num) (hnz (by norm_num)) (q1287817.trans hd)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1287817 g1287817 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2339: S3 7 [13, 83]
    have q18713 : 18713 ∣ 2 ^ 2339 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g18713 : 18713 ∈ P := S2 18713 (by norm_num) (by norm_num) (hnz (by norm_num)) (q18713.trans hd)
    have g3119 : 3119 ∈ P := S1 3119 (by norm_num) (by norm_num) (hnz (by norm_num)) 18713 g18713 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3119 g3119 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2341: S6 7 [3037]
    have q224737 : 224737 ∣ 2 ^ 2341 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g224737 : 224737 ∈ P := S2 224737 (by norm_num) (by norm_num) (hnz (by norm_num)) (q224737.trans hd)
    have g3037 : 3037 ∈ P := S1 3037 (by norm_num) (by norm_num) (hnz (by norm_num)) 224737 g224737 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3037 g3037 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2347: S3 7 [14083, 503]
    have q14083 : 14083 ∣ 2 ^ 2347 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g14083 : 14083 ∈ P := S2 14083 (by norm_num) (by norm_num) (hnz (by norm_num)) (q14083.trans hd)
    have g503 : 503 ∈ P := S1 503 (by norm_num) (by norm_num) (hnz (by norm_num)) 14083 g14083 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 14083 g14083 503 g503 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2357: S6 5 [23249449]
    have q23249449 : 23249449 ∣ 2 ^ 2357 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g23249449 : 23249449 ∈ P := S2 23249449 (by norm_num) (by norm_num) (hnz (by norm_num)) (q23249449.trans hd)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 23249449 g23249449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2381: S3 7 [228577, 83]
    have q228577 : 228577 ∣ 2 ^ 2381 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g228577 : 228577 ∈ P := S2 228577 (by norm_num) (by norm_num) (hnz (by norm_num)) (q228577.trans hd)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 228577 g228577 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2383: S3 7 [181, 83]
    have q57193 : 57193 ∣ 2 ^ 2383 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g57193 : 57193 ∈ P := S2 57193 (by norm_num) (by norm_num) (hnz (by norm_num)) (q57193.trans hd)
    have g28597 : 28597 ∈ P := S1 28597 (by norm_num) (by norm_num) (hnz (by norm_num)) 57193 g57193 (by norm_num)
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 28597 g28597 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2393: S3 7 [4787, 83]
    have q4787 : 4787 ∣ 2 ^ 2393 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g4787 : 4787 ∈ P := S2 4787 (by norm_num) (by norm_num) (hnz (by norm_num)) (q4787.trans hd)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4787 g4787 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2399: S3 5 [3531329, 29]
    have q3531329 : 3531329 ∣ 2 ^ 2399 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g3531329 : 3531329 ∈ P := S2 3531329 (by norm_num) (by norm_num) (hnz (by norm_num)) (q3531329.trans hd)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 3531329 g3531329 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3531329 g3531329 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2441: S3 5 [1191209, 59]
    have q1191209 : 1191209 ∣ 2 ^ 2441 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g1191209 : 1191209 ∈ P := S2 1191209 (by norm_num) (by norm_num) (hnz (by norm_num)) (q1191209.trans hd)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 1191209 g1191209 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1191209 g1191209 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2447: S3 17 [67, 3671]
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q14683 : 14683 ∣ 2 ^ 2447 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g14683 : 14683 ∈ P := S2 14683 (by norm_num) (by norm_num) (hnz (by norm_num)) (q14683.trans hd)
    have g3671 : 3671 ∈ P := S1 3671 (by norm_num) (by norm_num) (hnz (by norm_num)) 14683 g14683 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 3671 g3671 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2477: S3 17 [118897, 67]
    have q118897 : 118897 ∣ 2 ^ 2477 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g118897 : 118897 ∈ P := S2 118897 (by norm_num) (by norm_num) (hnz (by norm_num)) (q118897.trans hd)
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 118897 g118897 67 g67 (by norm_num) (by norm_num)) (by norm_num)

theorem w8_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ([2503, 2543, 2549, 2579, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2819, 2837, 2851, 2903, 2927, 2939] : List ℕ), m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2503: S6 17 [577]
    have q33920657 : 33920657 ∣ 2 ^ 2503 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g33920657 : 33920657 ∈ P := S2 33920657 (by norm_num) (by norm_num) (hnz (by norm_num)) (q33920657.trans hd)
    have g1884481 : 1884481 ∈ P := S1 1884481 (by norm_num) (by norm_num) (hnz (by norm_num)) 33920657 g33920657 (by norm_num)
    have g577 : 577 ∈ P := S1 577 (by norm_num) (by norm_num) (hnz (by norm_num)) 1884481 g1884481 (by norm_num)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 577 g577 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2543: S3 7 [83, 13]
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    have q1464769 : 1464769 ∣ 2 ^ 2543 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g1464769 : 1464769 ∈ P := S2 1464769 (by norm_num) (by norm_num) (hnz (by norm_num)) (q1464769.trans hd)
    have g146477 : 146477 ∈ P := S1 146477 (by norm_num) (by norm_num) (hnz (by norm_num)) 1464769 g1464769 (by norm_num)
    have g24413 : 24413 ∈ P := S1 24413 (by norm_num) (by norm_num) (hnz (by norm_num)) 146477 g146477 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 24413 g24413 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2549: S6 5 [5099]
    have q5099 : 5099 ∣ 2 ^ 2549 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g5099 : 5099 ∈ P := S2 5099 (by norm_num) (by norm_num) (hnz (by norm_num)) (q5099.trans hd)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5099 g5099 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2579: S3 5 [29, 19]
    have q14891147 : 14891147 ∣ 2 ^ 2579 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g14891147 : 14891147 ∈ P := S2 14891147 (by norm_num) (by norm_num) (hnz (by norm_num)) (q14891147.trans hd)
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 14891147 g14891147 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    have g797 : 797 ∈ P := S1 797 (by norm_num) (by norm_num) (hnz (by norm_num)) 14891147 g14891147 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 797 g797 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2609: S6 7 [20873]
    have q20873 : 20873 ∣ 2 ^ 2609 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g20873 : 20873 ∈ P := S2 20873 (by norm_num) (by norm_num) (hnz (by norm_num)) (q20873.trans hd)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 20873 g20873 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2647: S3 5 [8110409, 439]
    have q8110409 : 8110409 ∣ 2 ^ 2647 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g8110409 : 8110409 ∈ P := S2 8110409 (by norm_num) (by norm_num) (hnz (by norm_num)) (q8110409.trans hd)
    have g3511 : 3511 ∈ P := S1 3511 (by norm_num) (by norm_num) (hnz (by norm_num)) 8110409 g8110409 (by norm_num)
    have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 3511 g3511 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8110409 g8110409 439 g439 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2689: S6 7 [523907]
    have q6286883 : 6286883 ∣ 2 ^ 2689 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g6286883 : 6286883 ∈ P := S2 6286883 (by norm_num) (by norm_num) (hnz (by norm_num)) (q6286883.trans hd)
    have g523907 : 523907 ∈ P := S1 523907 (by norm_num) (by norm_num) (hnz (by norm_num)) 6286883 g6286883 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 523907 g523907 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2693: S6 5 [449]
    have q5387 : 5387 ∣ 2 ^ 2693 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g5387 : 5387 ∈ P := S2 5387 (by norm_num) (by norm_num) (hnz (by norm_num)) (q5387.trans hd)
    have g449 : 449 ∈ P := S1 449 (by norm_num) (by norm_num) (hnz (by norm_num)) 5387 g5387 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 449 g449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2699: S3 5 [1039, 19]
    have q469627 : 469627 ∣ 2 ^ 2699 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g469627 : 469627 ∈ P := S2 469627 (by norm_num) (by norm_num) (hnz (by norm_num)) (q469627.trans hd)
    have g1039 : 1039 ∈ P := S1 1039 (by norm_num) (by norm_num) (hnz (by norm_num)) 469627 g469627 (by norm_num)
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 469627 g469627 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1039 g1039 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2707: S6 19 [7219]
    have q43313 : 43313 ∣ 2 ^ 2707 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g43313 : 43313 ∈ P := S2 43313 (by norm_num) (by norm_num) (hnz (by norm_num)) (q43313.trans hd)
    have g7219 : 7219 ∈ P := S1 7219 (by norm_num) (by norm_num) (hnz (by norm_num)) 43313 g43313 (by norm_num)
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 7219 g7219 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2711: S6 7 [16267]
    have q16267 : 16267 ∣ 2 ^ 2711 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g16267 : 16267 ∈ P := S2 16267 (by norm_num) (by norm_num) (hnz (by norm_num)) (q16267.trans hd)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 16267 g16267 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2719: S6 7 [97]
    have q174017 : 174017 ∣ 2 ^ 2719 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g174017 : 174017 ∈ P := S2 174017 (by norm_num) (by norm_num) (hnz (by norm_num)) (q174017.trans hd)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 174017 g174017 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2741: S3 5 [49339, 229]
    have q49339 : 49339 ∣ 2 ^ 2741 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g49339 : 49339 ∈ P := S2 49339 (by norm_num) (by norm_num) (hnz (by norm_num)) (q49339.trans hd)
    have q5483 : 5483 ∣ 2 ^ 2741 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g5483 : 5483 ∈ P := S2 5483 (by norm_num) (by norm_num) (hnz (by norm_num)) (q5483.trans hd)
    have g457 : 457 ∈ P := S1 457 (by norm_num) (by norm_num) (hnz (by norm_num)) 5483 g5483 (by norm_num)
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 457 g457 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 49339 g49339 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2753: S3 17 [5507, 67]
    have q5507 : 5507 ∣ 2 ^ 2753 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g5507 : 5507 ∈ P := S2 5507 (by norm_num) (by norm_num) (hnz (by norm_num)) (q5507.trans hd)
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 5507 g5507 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2819: S3 5 [2542739, 42379]
    have q2542739 : 2542739 ∣ 2 ^ 2819 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2542739 : 2542739 ∈ P := S2 2542739 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2542739.trans hd)
    have g42379 : 42379 ∈ P := S1 42379 (by norm_num) (by norm_num) (hnz (by norm_num)) 2542739 g2542739 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2542739 g2542739 42379 g42379 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2837: S3 17 [2269601, 67]
    have q2269601 : 2269601 ∣ 2 ^ 2837 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2269601 : 2269601 ∈ P := S2 2269601 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2269601.trans hd)
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2269601 g2269601 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2851: S3 7 [17107, 13]
    have q17107 : 17107 ∣ 2 ^ 2851 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g17107 : 17107 ∈ P := S2 17107 (by norm_num) (by norm_num) (hnz (by norm_num)) (q17107.trans hd)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 17107 g17107 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 17107 g17107 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2903: S8 67 [17419]
    have q17419 : 17419 ∣ 2 ^ 2903 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g17419 : 17419 ∈ P := S2 17419 (by norm_num) (by norm_num) (hnz (by norm_num)) (q17419.trans hd)
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 17419 g17419 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2927: S3 7 [1301, 83]
    have q23417 : 23417 ∣ 2 ^ 2927 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g23417 : 23417 ∈ P := S2 23417 (by norm_num) (by norm_num) (hnz (by norm_num)) (q23417.trans hd)
    have g1301 : 1301 ∈ P := S1 1301 (by norm_num) (by norm_num) (hnz (by norm_num)) 23417 g23417 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1301 g1301 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2939: S6 5 [94049]
    have q94049 : 94049 ∣ 2 ^ 2939 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g94049 : 94049 ∈ P := S2 94049 (by norm_num) (by norm_num) (hnz (by norm_num)) (q94049.trans hd)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 94049 g94049 (by norm_num)

theorem w8_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ([2953, 2957, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3169, 3191, 3203, 3209, 3217, 3221, 3253, 3307, 3323, 3329, 3331] : List ℕ), m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2953: S3 5 [59, 117119]
    have q13820041 : 13820041 ∣ 2 ^ 2953 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g13820041 : 13820041 ∈ P := S2 13820041 (by norm_num) (by norm_num) (hnz (by norm_num)) (q13820041.trans hd)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 13820041 g13820041 (by norm_num)
    have g117119 : 117119 ∈ P := S1 117119 (by norm_num) (by norm_num) (hnz (by norm_num)) 13820041 g13820041 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 117119 g117119 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 2957: S3 5 [70969, 19]
    have q70969 : 70969 ∣ 2 ^ 2957 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g70969 : 70969 ∈ P := S2 70969 (by norm_num) (by norm_num) (hnz (by norm_num)) (q70969.trans hd)
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 70969 g70969 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 151 g151 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 70969 g70969 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3037: S3 7 [48593, 2599673]
    have q48593 : 48593 ∣ 2 ^ 3037 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g48593 : 48593 ∈ P := S2 48593 (by norm_num) (by norm_num) (hnz (by norm_num)) (q48593.trans hd)
    have q2599673 : 2599673 ∣ 2 ^ 3037 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2599673 : 2599673 ∈ P := S2 2599673 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2599673.trans hd)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 48593 g48593 2599673 g2599673 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3061: S3 7 [275491, 41]
    have q275491 : 275491 ∣ 2 ^ 3061 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g275491 : 275491 ∈ P := S2 275491 (by norm_num) (by norm_num) (hnz (by norm_num)) (q275491.trans hd)
    have g9839 : 9839 ∈ P := S1 9839 (by norm_num) (by norm_num) (hnz (by norm_num)) 275491 g275491 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 9839 g9839 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 275491 g275491 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3067: S3 83 [12781, 331]
    have q21395393 : 21395393 ∣ 2 ^ 3067 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g21395393 : 21395393 ∈ P := S2 21395393 (by norm_num) (by norm_num) (hnz (by norm_num)) (q21395393.trans hd)
    have g12781 : 12781 ∈ P := S1 12781 (by norm_num) (by norm_num) (hnz (by norm_num)) 21395393 g21395393 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    exact absurd (S3 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 12781 g12781 331 g331 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3089: S6 5 [199]
    have q2001673 : 2001673 ∣ 2 ^ 3089 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2001673 : 2001673 ∈ P := S2 2001673 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2001673.trans hd)
    have g397 : 397 ∈ P := S1 397 (by norm_num) (by norm_num) (hnz (by norm_num)) 2001673 g2001673 (by norm_num)
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 397 g397 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3121: S6 53 [56179]
    have q56179 : 56179 ∣ 2 ^ 3121 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g56179 : 56179 ∈ P := S2 56179 (by norm_num) (by norm_num) (hnz (by norm_num)) (q56179.trans hd)
    exact S6 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 56179 g56179 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3137: S6 13 [6421]
    have q26582939 : 26582939 ∣ 2 ^ 3137 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g26582939 : 26582939 ∈ P := S2 26582939 (by norm_num) (by norm_num) (hnz (by norm_num)) (q26582939.trans hd)
    have g6421 : 6421 ∈ P := S1 6421 (by norm_num) (by norm_num) (hnz (by norm_num)) 26582939 g26582939 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 6421 g6421 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3167: S3 5 [1596169, 719]
    have q1596169 : 1596169 ∣ 2 ^ 3167 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g1596169 : 1596169 ∈ P := S2 1596169 (by norm_num) (by norm_num) (hnz (by norm_num)) (q1596169.trans hd)
    have g159617 : 159617 ∈ P := S1 159617 (by norm_num) (by norm_num) (hnz (by norm_num)) 1596169 g1596169 (by norm_num)
    have g719 : 719 ∈ P := S1 719 (by norm_num) (by norm_num) (hnz (by norm_num)) 159617 g159617 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1596169 g1596169 719 g719 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3169: S3 7 [5171809, 83]
    have q5171809 : 5171809 ∣ 2 ^ 3169 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g5171809 : 5171809 ∈ P := S2 5171809 (by norm_num) (by norm_num) (hnz (by norm_num)) (q5171809.trans hd)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 5171809 g5171809 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3191: S3 17 [3624977, 67]
    have q3624977 : 3624977 ∣ 2 ^ 3191 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g3624977 : 3624977 ∈ P := S2 3624977 (by norm_num) (by norm_num) (hnz (by norm_num)) (q3624977.trans hd)
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 3624977 g3624977 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3203: S3 17 [67, 101]
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q44843 : 44843 ∣ 2 ^ 3203 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g44843 : 44843 ∈ P := S2 44843 (by norm_num) (by norm_num) (hnz (by norm_num)) (q44843.trans hd)
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 44843 g44843 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3209: S3 7 [132817, 13]
    have q4781411 : 4781411 ∣ 2 ^ 3209 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g4781411 : 4781411 ∈ P := S2 4781411 (by norm_num) (by norm_num) (hnz (by norm_num)) (q4781411.trans hd)
    have g132817 : 132817 ∈ P := S1 132817 (by norm_num) (by norm_num) (hnz (by norm_num)) 4781411 g4781411 (by norm_num)
    have q25673 : 25673 ∣ 2 ^ 3209 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g25673 : 25673 ∈ P := S2 25673 (by norm_num) (by norm_num) (hnz (by norm_num)) (q25673.trans hd)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 25673 g25673 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 132817 g132817 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3217: S3 5 [569, 19]
    have q7489177 : 7489177 ∣ 2 ^ 3217 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g7489177 : 7489177 ∈ P := S2 7489177 (by norm_num) (by norm_num) (hnz (by norm_num)) (q7489177.trans hd)
    have g569 : 569 ∈ P := S1 569 (by norm_num) (by norm_num) (hnz (by norm_num)) 7489177 g7489177 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 569 g569 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 569 g569 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3221: S3 7 [1091, 13]
    have q135283 : 135283 ∣ 2 ^ 3221 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g135283 : 135283 ∈ P := S2 135283 (by norm_num) (by norm_num) (hnz (by norm_num)) (q135283.trans hd)
    have g1091 : 1091 ∈ P := S1 1091 (by norm_num) (by norm_num) (hnz (by norm_num)) 135283 g135283 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1091 g1091 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1091 g1091 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3253: S3 5 [7229, 117109]
    have q130121 : 130121 ∣ 2 ^ 3253 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g130121 : 130121 ∈ P := S2 130121 (by norm_num) (by norm_num) (hnz (by norm_num)) (q130121.trans hd)
    have g7229 : 7229 ∈ P := S1 7229 (by norm_num) (by norm_num) (hnz (by norm_num)) 130121 g130121 (by norm_num)
    have q234217 : 234217 ∣ 2 ^ 3253 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g234217 : 234217 ∈ P := S2 234217 (by norm_num) (by norm_num) (hnz (by norm_num)) (q234217.trans hd)
    have g117109 : 117109 ∈ P := S1 117109 (by norm_num) (by norm_num) (hnz (by norm_num)) 234217 g234217 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7229 g7229 117109 g117109 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3307: S6 11 [19843]
    have q19843 : 19843 ∣ 2 ^ 3307 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g19843 : 19843 ∈ P := S2 19843 (by norm_num) (by norm_num) (hnz (by norm_num)) (q19843.trans hd)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 19843 g19843 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3323: S3 7 [3877, 83]
    have q46523 : 46523 ∣ 2 ^ 3323 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g46523 : 46523 ∈ P := S2 46523 (by norm_num) (by norm_num) (hnz (by norm_num)) (q46523.trans hd)
    have g3877 : 3877 ∈ P := S1 3877 (by norm_num) (by norm_num) (hnz (by norm_num)) 46523 g46523 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3877 g3877 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3329: S3 5 [6659, 19]
    have q6659 : 6659 ∣ 2 ^ 3329 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g6659 : 6659 ∈ P := S2 6659 (by norm_num) (by norm_num) (hnz (by norm_num)) (q6659.trans hd)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 6659 g6659 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6659 g6659 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3331: S6 7 [97]
    have q15609067 : 15609067 ∣ 2 ^ 3331 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g15609067 : 15609067 ∈ P := S2 15609067 (by norm_num) (by norm_num) (hnz (by norm_num)) (q15609067.trans hd)
    have g193 : 193 ∈ P := S1 193 (by norm_num) (by norm_num) (hnz (by norm_num)) 15609067 g15609067 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 193 g193 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)

theorem w8_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ([3347, 3361, 3371, 3373, 3389, 3413, 3449, 3457, 3491, 3511, 3533, 3547, 3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673] : List ℕ), m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3347: S3 5 [4197139, 9539]
    have q4197139 : 4197139 ∣ 2 ^ 3347 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g4197139 : 4197139 ∈ P := S2 4197139 (by norm_num) (by norm_num) (hnz (by norm_num)) (q4197139.trans hd)
    have g209857 : 209857 ∈ P := S1 209857 (by norm_num) (by norm_num) (hnz (by norm_num)) 4197139 g4197139 (by norm_num)
    have g9539 : 9539 ∈ P := S1 9539 (by norm_num) (by norm_num) (hnz (by norm_num)) 209857 g209857 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4197139 g4197139 9539 g9539 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3361: S3 83 [8963, 331]
    have q53777 : 53777 ∣ 2 ^ 3361 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g53777 : 53777 ∈ P := S2 53777 (by norm_num) (by norm_num) (hnz (by norm_num)) (q53777.trans hd)
    have g8963 : 8963 ∈ P := S1 8963 (by norm_num) (by norm_num) (hnz (by norm_num)) 53777 g53777 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    exact absurd (S3 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 8963 g8963 331 g331 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3371: S6 29 [809041]
    have q1618081 : 1618081 ∣ 2 ^ 3371 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g1618081 : 1618081 ∈ P := S2 1618081 (by norm_num) (by norm_num) (hnz (by norm_num)) (q1618081.trans hd)
    have g809041 : 809041 ∈ P := S1 809041 (by norm_num) (by norm_num) (hnz (by norm_num)) 1618081 g1618081 (by norm_num)
    exact S6 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 809041 g809041 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3373: S3 7 [181, 2059217]
    have q647617 : 647617 ∣ 2 ^ 3373 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g647617 : 647617 ∈ P := S2 647617 (by norm_num) (by norm_num) (hnz (by norm_num)) (q647617.trans hd)
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 647617 g647617 (by norm_num)
    have q8236867 : 8236867 ∣ 2 ^ 3373 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g8236867 : 8236867 ∈ P := S2 8236867 (by norm_num) (by norm_num) (hnz (by norm_num)) (q8236867.trans hd)
    have g2059217 : 2059217 ∈ P := S1 2059217 (by norm_num) (by norm_num) (hnz (by norm_num)) 8236867 g8236867 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 2059217 g2059217 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3389: S6 7 [2365523]
    have q2365523 : 2365523 ∣ 2 ^ 3389 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2365523 : 2365523 ∈ P := S2 2365523 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2365523.trans hd)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2365523 g2365523 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3413: S3 5 [569, 19]
    have q6827 : 6827 ∣ 2 ^ 3413 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g6827 : 6827 ∈ P := S2 6827 (by norm_num) (by norm_num) (hnz (by norm_num)) (q6827.trans hd)
    have g569 : 569 ∈ P := S1 569 (by norm_num) (by norm_num) (hnz (by norm_num)) 6827 g6827 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 569 g569 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 569 g569 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3449: S6 5 [6899]
    have q6899 : 6899 ∣ 2 ^ 3449 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g6899 : 6899 ∈ P := S2 6899 (by norm_num) (by norm_num) (hnz (by norm_num)) (q6899.trans hd)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6899 g6899 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3457: S3 7 [55313, 83]
    have q55313 : 55313 ∣ 2 ^ 3457 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g55313 : 55313 ∈ P := S2 55313 (by norm_num) (by norm_num) (hnz (by norm_num)) (q55313.trans hd)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 55313 g55313 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3491: S6 7 [97]
    have q20947 : 20947 ∣ 2 ^ 3491 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g20947 : 20947 ∈ P := S2 20947 (by norm_num) (by norm_num) (hnz (by norm_num)) (q20947.trans hd)
    have g5237 : 5237 ∈ P := S1 5237 (by norm_num) (by norm_num) (hnz (by norm_num)) 20947 g20947 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 5237 g5237 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3511: S3 17 [1537819, 67]
    have q1537819 : 1537819 ∣ 2 ^ 3511 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g1537819 : 1537819 ∈ P := S2 1537819 (by norm_num) (by norm_num) (hnz (by norm_num)) (q1537819.trans hd)
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1537819 g1537819 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3533: S3 17 [67, 42397]
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q84793 : 84793 ∣ 2 ^ 3533 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g84793 : 84793 ∈ P := S2 84793 (by norm_num) (by norm_num) (hnz (by norm_num)) (q84793.trans hd)
    have g42397 : 42397 ∈ P := S1 42397 (by norm_num) (by norm_num) (hnz (by norm_num)) 84793 g84793 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 42397 g42397 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3547: S3 17 [21283, 67]
    have q21283 : 21283 ∣ 2 ^ 3547 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g21283 : 21283 ∈ P := S2 21283 (by norm_num) (by norm_num) (hnz (by norm_num)) (q21283.trans hd)
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 21283 g21283 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3581: S3 5 [89, 29]
    have q23462713 : 23462713 ∣ 2 ^ 3581 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g23462713 : 23462713 ∈ P := S2 23462713 (by norm_num) (by norm_num) (hnz (by norm_num)) (q23462713.trans hd)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 23462713 g23462713 (by norm_num)
    have g521 : 521 ∈ P := S1 521 (by norm_num) (by norm_num) (hnz (by norm_num)) 23462713 g23462713 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 521 g521 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3583: S6 5 [21499]
    have q21499 : 21499 ∣ 2 ^ 3583 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g21499 : 21499 ∈ P := S2 21499 (by norm_num) (by norm_num) (hnz (by norm_num)) (q21499.trans hd)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 21499 g21499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3593: S6 5 [599]
    have q7187 : 7187 ∣ 2 ^ 3593 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g7187 : 7187 ∈ P := S2 7187 (by norm_num) (by norm_num) (hnz (by norm_num)) (q7187.trans hd)
    have g599 : 599 ∈ P := S1 599 (by norm_num) (by norm_num) (hnz (by norm_num)) 7187 g7187 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 599 g599 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3631: S3 7 [13, 419]
    have q21787 : 21787 ∣ 2 ^ 3631 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g21787 : 21787 ∈ P := S2 21787 (by norm_num) (by norm_num) (hnz (by norm_num)) (q21787.trans hd)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 21787 g21787 (by norm_num)
    have g419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 21787 g21787 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 419 g419 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3643: S3 5 [21859, 929]
    have q87433 : 87433 ∣ 2 ^ 3643 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g87433 : 87433 ∈ P := S2 87433 (by norm_num) (by norm_num) (hnz (by norm_num)) (q87433.trans hd)
    have g43717 : 43717 ∈ P := S1 43717 (by norm_num) (by norm_num) (hnz (by norm_num)) 87433 g87433 (by norm_num)
    have g21859 : 21859 ∈ P := S1 21859 (by norm_num) (by norm_num) (hnz (by norm_num)) 43717 g43717 (by norm_num)
    have q4080161 : 4080161 ∣ 2 ^ 3643 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g4080161 : 4080161 ∈ P := S2 4080161 (by norm_num) (by norm_num) (hnz (by norm_num)) (q4080161.trans hd)
    have g680027 : 680027 ∈ P := S1 680027 (by norm_num) (by norm_num) (hnz (by norm_num)) 4080161 g4080161 (by norm_num)
    have g929 : 929 ∈ P := S1 929 (by norm_num) (by norm_num) (hnz (by norm_num)) 680027 g680027 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 21859 g21859 929 g929 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3659: S3 5 [19, 79]
    have q3183331 : 3183331 ∣ 2 ^ 3659 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g3183331 : 3183331 ∈ P := S2 3183331 (by norm_num) (by norm_num) (hnz (by norm_num)) (q3183331.trans hd)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 3183331 g3183331 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 3183331 g3183331 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3671: S3 17 [67, 5507]
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have q22027 : 22027 ∣ 2 ^ 3671 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g22027 : 22027 ∈ P := S2 22027 (by norm_num) (by norm_num) (hnz (by norm_num)) (q22027.trans hd)
    have g5507 : 5507 ∈ P := S1 5507 (by norm_num) (by norm_num) (hnz (by norm_num)) 22027 g22027 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 5507 g5507 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3673: S3 5 [19, 829]
    have q440761 : 440761 ∣ 2 ^ 3673 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g440761 : 440761 ∈ P := S2 440761 (by norm_num) (by norm_num) (hnz (by norm_num)) (q440761.trans hd)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 440761 g440761 (by norm_num)
    have g1657 : 1657 ∈ P := S1 1657 (by norm_num) (by norm_num) (hnz (by norm_num)) 440761 g440761 (by norm_num)
    have g829 : 829 ∈ P := S1 829 (by norm_num) (by norm_num) (hnz (by norm_num)) 1657 g1657 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 829 g829 (by norm_num) (by norm_num)) (by norm_num)

theorem w8_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ([3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3917, 3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019] : List ℕ), m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3691: S6 7 [22147]
    have q22147 : 22147 ∣ 2 ^ 3691 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g22147 : 22147 ∈ P := S2 22147 (by norm_num) (by norm_num) (hnz (by norm_num)) (q22147.trans hd)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 22147 g22147 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3709: S6 7 [3538387]
    have q3538387 : 3538387 ∣ 2 ^ 3709 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g3538387 : 3538387 ∈ P := S2 3538387 (by norm_num) (by norm_num) (hnz (by norm_num)) (q3538387.trans hd)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3538387 g3538387 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3727: S3 7 [797579, 83]
    have q797579 : 797579 ∣ 2 ^ 3727 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g797579 : 797579 ∈ P := S2 797579 (by norm_num) (by norm_num) (hnz (by norm_num)) (q797579.trans hd)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 797579 g797579 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3761: S3 17 [30089, 67]
    have q30089 : 30089 ∣ 2 ^ 3761 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g30089 : 30089 ∈ P := S2 30089 (by norm_num) (by norm_num) (hnz (by norm_num)) (q30089.trans hd)
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 30089 g30089 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3769: S6 5 [349]
    have q37691 : 37691 ∣ 2 ^ 3769 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g37691 : 37691 ∈ P := S2 37691 (by norm_num) (by norm_num) (hnz (by norm_num)) (q37691.trans hd)
    have g349 : 349 ∈ P := S1 349 (by norm_num) (by norm_num) (hnz (by norm_num)) 37691 g37691 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 349 g349 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3803: S6 5 [16794049]
    have q16794049 : 16794049 ∣ 2 ^ 3803 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g16794049 : 16794049 ∈ P := S2 16794049 (by norm_num) (by norm_num) (hnz (by norm_num)) (q16794049.trans hd)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 16794049 g16794049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3821: S6 7 [7643]
    have q7643 : 7643 ∣ 2 ^ 3821 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g7643 : 7643 ∈ P := S2 7643 (by norm_num) (by norm_num) (hnz (by norm_num)) (q7643.trans hd)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 7643 g7643 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3863: S3 5 [25055419, 29]
    have q25055419 : 25055419 ∣ 2 ^ 3863 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g25055419 : 25055419 ∈ P := S2 25055419 (by norm_num) (by norm_num) (hnz (by norm_num)) (q25055419.trans hd)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 25055419 g25055419 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 25055419 g25055419 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3877: S3 5 [22308259, 239]
    have q22308259 : 22308259 ∣ 2 ^ 3877 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g22308259 : 22308259 ∈ P := S2 22308259 (by norm_num) (by norm_num) (hnz (by norm_num)) (q22308259.trans hd)
    have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 22308259 g22308259 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 22308259 g22308259 239 g239 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3881: S6 5 [499]
    have q69859 : 69859 ∣ 2 ^ 3881 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g69859 : 69859 ∈ P := S2 69859 (by norm_num) (by norm_num) (hnz (by norm_num)) (q69859.trans hd)
    have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 69859 g69859 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3917: S8 67 [1741]
    have q31337 : 31337 ∣ 2 ^ 3917 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g31337 : 31337 ∈ P := S2 31337 (by norm_num) (by norm_num) (hnz (by norm_num)) (q31337.trans hd)
    have g1741 : 1741 ∈ P := S1 1741 (by norm_num) (by norm_num) (hnz (by norm_num)) 31337 g31337 (by norm_num)
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 1741 g1741 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3919: S3 5 [30967939, 29]
    have q30967939 : 30967939 ∣ 2 ^ 3919 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g30967939 : 30967939 ∈ P := S2 30967939 (by norm_num) (by norm_num) (hnz (by norm_num)) (q30967939.trans hd)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 30967939 g30967939 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 30967939 g30967939 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3923: S3 7 [13, 83]
    have q10953017 : 10953017 ∣ 2 ^ 3923 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g10953017 : 10953017 ∈ P := S2 10953017 (by norm_num) (by norm_num) (hnz (by norm_num)) (q10953017.trans hd)
    have g467 : 467 ∈ P := S1 467 (by norm_num) (by norm_num) (hnz (by norm_num)) 10953017 g10953017 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 467 g467 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3929: S3 5 [2640289, 264029]
    have q2640289 : 2640289 ∣ 2 ^ 3929 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2640289 : 2640289 ∈ P := S2 2640289 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2640289.trans hd)
    have g264029 : 264029 ∈ P := S1 264029 (by norm_num) (by norm_num) (hnz (by norm_num)) 2640289 g2640289 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2640289 g2640289 264029 g264029 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3947: S3 11 [307, 131]
    have q55259 : 55259 ∣ 2 ^ 3947 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g55259 : 55259 ∈ P := S2 55259 (by norm_num) (by norm_num) (hnz (by norm_num)) (q55259.trans hd)
    have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 55259 g55259 (by norm_num)
    have q1641953 : 1641953 ∣ 2 ^ 3947 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g1641953 : 1641953 ∈ P := S2 1641953 (by norm_num) (by norm_num) (hnz (by norm_num)) (q1641953.trans hd)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 1641953 g1641953 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 307 g307 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 3989: S3 17 [295187, 67]
    have q295187 : 295187 ∣ 2 ^ 3989 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g295187 : 295187 ∈ P := S2 295187 (by norm_num) (by norm_num) (hnz (by norm_num)) (q295187.trans hd)
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 295187 g295187 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4001: S6 7 [97]
    have q32009 : 32009 ∣ 2 ^ 4001 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g32009 : 32009 ∈ P := S2 32009 (by norm_num) (by norm_num) (hnz (by norm_num)) (q32009.trans hd)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 32009 g32009 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4007: S3 5 [8751289, 875129]
    have q8751289 : 8751289 ∣ 2 ^ 4007 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g8751289 : 8751289 ∈ P := S2 8751289 (by norm_num) (by norm_num) (hnz (by norm_num)) (q8751289.trans hd)
    have g875129 : 875129 ∈ P := S1 875129 (by norm_num) (by norm_num) (hnz (by norm_num)) 8751289 g8751289 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8751289 g8751289 875129 g875129 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4013: S3 19 [2094787, 227]
    have q2094787 : 2094787 ∣ 2 ^ 4013 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2094787 : 2094787 ∈ P := S2 2094787 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2094787.trans hd)
    have q224729 : 224729 ∣ 2 ^ 4013 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g224729 : 224729 ∈ P := S2 224729 (by norm_num) (by norm_num) (hnz (by norm_num)) (q224729.trans hd)
    have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 224729 g224729 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2094787 g2094787 227 g227 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4019: S3 5 [59, 29]
    have q1286081 : 1286081 ∣ 2 ^ 4019 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g1286081 : 1286081 ∈ P := S2 1286081 (by norm_num) (by norm_num) (hnz (by norm_num)) (q1286081.trans hd)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 1286081 g1286081 (by norm_num)
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 1286081 g1286081 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 29 g29 (by norm_num) (by norm_num)) (by norm_num)

theorem w8_c7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ([4027, 4049, 4051, 4073, 4079, 4099, 4111, 4139, 4157, 4177, 4201, 4229, 4259, 4271, 4273, 4327, 4349, 4357, 4391, 4409] : List ℕ), m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4027: S6 7 [2673929]
    have q2673929 : 2673929 ∣ 2 ^ 4027 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2673929 : 2673929 ∈ P := S2 2673929 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2673929.trans hd)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2673929 g2673929 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4049: S3 7 [72883, 3984217]
    have q72883 : 72883 ∣ 2 ^ 4049 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g72883 : 72883 ∈ P := S2 72883 (by norm_num) (by norm_num) (hnz (by norm_num)) (q72883.trans hd)
    have q3984217 : 3984217 ∣ 2 ^ 4049 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g3984217 : 3984217 ∈ P := S2 3984217 (by norm_num) (by norm_num) (hnz (by norm_num)) (q3984217.trans hd)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 72883 g72883 3984217 g3984217 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4051: S3 7 [89123, 13]
    have q89123 : 89123 ∣ 2 ^ 4051 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g89123 : 89123 ∈ P := S2 89123 (by norm_num) (by norm_num) (hnz (by norm_num)) (q89123.trans hd)
    have q64817 : 64817 ∣ 2 ^ 4051 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g64817 : 64817 ∈ P := S2 64817 (by norm_num) (by norm_num) (hnz (by norm_num)) (q64817.trans hd)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 64817 g64817 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 89123 g89123 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4073: S6 7 [97]
    have q8147 : 8147 ∣ 2 ^ 4073 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g8147 : 8147 ∈ P := S2 8147 (by norm_num) (by norm_num) (hnz (by norm_num)) (q8147.trans hd)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 8147 g8147 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4079: S6 47 [16373107]
    have q16373107 : 16373107 ∣ 2 ^ 4079 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g16373107 : 16373107 ∈ P := S2 16373107 (by norm_num) (by norm_num) (hnz (by norm_num)) (q16373107.trans hd)
    exact S6 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 16373107 g16373107 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4099: S3 7 [2164273, 83]
    have q2164273 : 2164273 ∣ 2 ^ 4099 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2164273 : 2164273 ∈ P := S2 2164273 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2164273.trans hd)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2164273 g2164273 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4111: S8 67 [1741]
    have q1274411 : 1274411 ∣ 2 ^ 4111 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g1274411 : 1274411 ∈ P := S2 1274411 (by norm_num) (by norm_num) (hnz (by norm_num)) (q1274411.trans hd)
    have g1741 : 1741 ∈ P := S1 1741 (by norm_num) (by norm_num) (hnz (by norm_num)) 1274411 g1274411 (by norm_num)
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 1741 g1741 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4139: S3 11 [57947, 439]
    have q57947 : 57947 ∣ 2 ^ 4139 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g57947 : 57947 ∈ P := S2 57947 (by norm_num) (by norm_num) (hnz (by norm_num)) (q57947.trans hd)
    have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 57947 g57947 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 57947 g57947 439 g439 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4157: S3 5 [21549889, 7669]
    have q21549889 : 21549889 ∣ 2 ^ 4157 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g21549889 : 21549889 ∈ P := S2 21549889 (by norm_num) (by norm_num) (hnz (by norm_num)) (q21549889.trans hd)
    have g7669 : 7669 ∈ P := S1 7669 (by norm_num) (by norm_num) (hnz (by norm_num)) 21549889 g21549889 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 21549889 g21549889 7669 g7669 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4177: S6 7 [97]
    have q27234041 : 27234041 ∣ 2 ^ 4177 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g27234041 : 27234041 ∈ P := S2 27234041 (by norm_num) (by norm_num) (hnz (by norm_num)) (q27234041.trans hd)
    have g412637 : 412637 ∈ P := S1 412637 (by norm_num) (by norm_num) (hnz (by norm_num)) 27234041 g27234041 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 412637 g412637 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4201: S3 17 [67217, 67]
    have q67217 : 67217 ∣ 2 ^ 4201 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g67217 : 67217 ∈ P := S2 67217 (by norm_num) (by norm_num) (hnz (by norm_num)) (q67217.trans hd)
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67217 g67217 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4229: S3 7 [13, 83]
    have q76123 : 76123 ∣ 2 ^ 4229 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g76123 : 76123 ∈ P := S2 76123 (by norm_num) (by norm_num) (hnz (by norm_num)) (q76123.trans hd)
    have g19031 : 19031 ∈ P := S1 19031 (by norm_num) (by norm_num) (hnz (by norm_num)) 76123 g76123 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 19031 g19031 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4259: S3 5 [51109, 19]
    have q102217 : 102217 ∣ 2 ^ 4259 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g102217 : 102217 ∈ P := S2 102217 (by norm_num) (by norm_num) (hnz (by norm_num)) (q102217.trans hd)
    have g51109 : 51109 ∈ P := S1 51109 (by norm_num) (by norm_num) (hnz (by norm_num)) 102217 g102217 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 51109 g51109 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 51109 g51109 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4271: S3 7 [13, 83]
    have q538147 : 538147 ∣ 2 ^ 4271 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g538147 : 538147 ∈ P := S2 538147 (by norm_num) (by norm_num) (hnz (by norm_num)) (q538147.trans hd)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 538147 g538147 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4273: S3 7 [4922497, 83]
    have q4922497 : 4922497 ∣ 2 ^ 4273 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g4922497 : 4922497 ∈ P := S2 4922497 (by norm_num) (by norm_num) (hnz (by norm_num)) (q4922497.trans hd)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4922497 g4922497 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4327: S3 7 [173081, 13]
    have q173081 : 173081 ∣ 2 ^ 4327 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g173081 : 173081 ∈ P := S2 173081 (by norm_num) (by norm_num) (hnz (by norm_num)) (q173081.trans hd)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 173081 g173081 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 173081 g173081 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4349: S6 5 [8699]
    have q8699 : 8699 ∣ 2 ^ 4349 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g8699 : 8699 ∈ P := S2 8699 (by norm_num) (by norm_num) (hnz (by norm_num)) (q8699.trans hd)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8699 g8699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4357: S8 67 [937]
    have q174281 : 174281 ∣ 2 ^ 4357 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g174281 : 174281 ∈ P := S2 174281 (by norm_num) (by norm_num) (hnz (by norm_num)) (q174281.trans hd)
    have g937 : 937 ∈ P := S1 937 (by norm_num) (by norm_num) (hnz (by norm_num)) 174281 g174281 (by norm_num)
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 937 g937 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4391: S6 5 [499]
    have q131731 : 131731 ∣ 2 ^ 4391 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g131731 : 131731 ∈ P := S2 131731 (by norm_num) (by norm_num) (hnz (by norm_num)) (q131731.trans hd)
    have g32933 : 32933 ∈ P := S1 32933 (by norm_num) (by norm_num) (hnz (by norm_num)) 131731 g131731 (by norm_num)
    have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 32933 g32933 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4409: S6 7 [8819]
    have q8819 : 8819 ∣ 2 ^ 4409 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g8819 : 8819 ∈ P := S2 8819 (by norm_num) (by norm_num) (hnz (by norm_num)) (q8819.trans hd)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 8819 g8819 (by norm_num)

theorem w8_c8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ([4421, 4441, 4451, 4463, 4481, 4483, 4513, 4547, 4561, 4639, 4643, 4657, 4663, 4673, 4679, 4703, 4723, 4729, 4783, 4793] : List ℕ), m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4421: S3 5 [79579, 29]
    have q79579 : 79579 ∣ 2 ^ 4421 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g79579 : 79579 ∈ P := S2 79579 (by norm_num) (by norm_num) (hnz (by norm_num)) (q79579.trans hd)
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 79579 g79579 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79579 g79579 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4441: S3 7 [79939, 13]
    have q79939 : 79939 ∣ 2 ^ 4441 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g79939 : 79939 ∈ P := S2 79939 (by norm_num) (by norm_num) (hnz (by norm_num)) (q79939.trans hd)
    have g571 : 571 ∈ P := S1 571 (by norm_num) (by norm_num) (hnz (by norm_num)) 79939 g79939 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 571 g571 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 79939 g79939 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4451: S3 13 [4094921, 1117]
    have q4094921 : 4094921 ∣ 2 ^ 4451 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g4094921 : 4094921 ∈ P := S2 4094921 (by norm_num) (by norm_num) (hnz (by norm_num)) (q4094921.trans hd)
    have g1117 : 1117 ∈ P := S1 1117 (by norm_num) (by norm_num) (hnz (by norm_num)) 4094921 g4094921 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 4094921 g4094921 1117 g1117 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4463: S6 7 [97]
    have q856897 : 856897 ∣ 2 ^ 4463 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g856897 : 856897 ∈ P := S2 856897 (by norm_num) (by norm_num) (hnz (by norm_num)) (q856897.trans hd)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 856897 g856897 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4481: S3 83 [8963, 331]
    have q8963 : 8963 ∣ 2 ^ 4481 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g8963 : 8963 ∈ P := S2 8963 (by norm_num) (by norm_num) (hnz (by norm_num)) (q8963.trans hd)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    exact absurd (S3 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 8963 g8963 331 g331 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4483: S6 5 [2716699]
    have q2716699 : 2716699 ∣ 2 ^ 4483 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2716699 : 2716699 ∈ P := S2 2716699 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2716699.trans hd)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2716699 g2716699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4513: S6 13 [337]
    have q153443 : 153443 ∣ 2 ^ 4513 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g153443 : 153443 ∈ P := S2 153443 (by norm_num) (by norm_num) (hnz (by norm_num)) (q153443.trans hd)
    have g673 : 673 ∈ P := S1 673 (by norm_num) (by norm_num) (hnz (by norm_num)) 153443 g153443 (by norm_num)
    have g337 : 337 ∈ P := S1 337 (by norm_num) (by norm_num) (hnz (by norm_num)) 673 g673 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 337 g337 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4547: S3 5 [19, 359]
    have q27283 : 27283 ∣ 2 ^ 4547 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g27283 : 27283 ∈ P := S2 27283 (by norm_num) (by norm_num) (hnz (by norm_num)) (q27283.trans hd)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 27283 g27283 (by norm_num)
    have g359 : 359 ∈ P := S1 359 (by norm_num) (by norm_num) (hnz (by norm_num)) 27283 g27283 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 359 g359 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4561: S3 5 [29, 359]
    have q957811 : 957811 ∣ 2 ^ 4561 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g957811 : 957811 ∈ P := S2 957811 (by norm_num) (by norm_num) (hnz (by norm_num)) (q957811.trans hd)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 957811 g957811 (by norm_num)
    have g359 : 359 ∈ P := S1 359 (by norm_num) (by norm_num) (hnz (by norm_num)) 957811 g957811 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 359 g359 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4639: S3 83 [8044027, 331]
    have q8044027 : 8044027 ∣ 2 ^ 4639 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g8044027 : 8044027 ∈ P := S2 8044027 (by norm_num) (by norm_num) (hnz (by norm_num)) (q8044027.trans hd)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    exact absurd (S3 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 8044027 g8044027 331 g331 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4643: S3 7 [5417, 83]
    have q65003 : 65003 ∣ 2 ^ 4643 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g65003 : 65003 ∈ P := S2 65003 (by norm_num) (by norm_num) (hnz (by norm_num)) (q65003.trans hd)
    have g5417 : 5417 ∈ P := S1 5417 (by norm_num) (by norm_num) (hnz (by norm_num)) 65003 g65003 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 5417 g5417 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4657: S6 5 [298049]
    have q298049 : 298049 ∣ 2 ^ 4657 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g298049 : 298049 ∈ P := S2 298049 (by norm_num) (by norm_num) (hnz (by norm_num)) (q298049.trans hd)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 298049 g298049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4663: S3 5 [74609, 829]
    have q74609 : 74609 ∣ 2 ^ 4663 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g74609 : 74609 ∈ P := S2 74609 (by norm_num) (by norm_num) (hnz (by norm_num)) (q74609.trans hd)
    have g829 : 829 ∈ P := S1 829 (by norm_num) (by norm_num) (hnz (by norm_num)) 74609 g74609 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 74609 g74609 829 g829 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4673: S3 5 [869179, 19]
    have q869179 : 869179 ∣ 2 ^ 4673 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g869179 : 869179 ∈ P := S2 869179 (by norm_num) (by norm_num) (hnz (by norm_num)) (q869179.trans hd)
    have g3343 : 3343 ∈ P := S1 3343 (by norm_num) (by norm_num) (hnz (by norm_num)) 869179 g869179 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 3343 g3343 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 869179 g869179 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4679: S6 5 [56149]
    have q112297 : 112297 ∣ 2 ^ 4679 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g112297 : 112297 ∈ P := S2 112297 (by norm_num) (by norm_num) (hnz (by norm_num)) (q112297.trans hd)
    have g56149 : 56149 ∈ P := S1 56149 (by norm_num) (by norm_num) (hnz (by norm_num)) 112297 g112297 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 56149 g56149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4703: S3 17 [28219, 67]
    have q28219 : 28219 ∣ 2 ^ 4703 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g28219 : 28219 ∈ P := S2 28219 (by norm_num) (by norm_num) (hnz (by norm_num)) (q28219.trans hd)
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 28219 g28219 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4723: S6 7 [170029]
    have q340057 : 340057 ∣ 2 ^ 4723 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g340057 : 340057 ∈ P := S2 340057 (by norm_num) (by norm_num) (hnz (by norm_num)) (q340057.trans hd)
    have g170029 : 170029 ∈ P := S1 170029 (by norm_num) (by norm_num) (hnz (by norm_num)) 340057 g340057 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 170029 g170029 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4729: S6 11 [113497]
    have q113497 : 113497 ∣ 2 ^ 4729 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g113497 : 113497 ∈ P := S2 113497 (by norm_num) (by norm_num) (hnz (by norm_num)) (q113497.trans hd)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 113497 g113497 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4783: S3 5 [79, 19]
    have q105227 : 105227 ∣ 2 ^ 4783 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g105227 : 105227 ∈ P := S2 105227 (by norm_num) (by norm_num) (hnz (by norm_num)) (q105227.trans hd)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 105227 g105227 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 105227 g105227 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4793: S3 17 [9587, 67]
    have q9587 : 9587 ∣ 2 ^ 4793 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g9587 : 9587 ∈ P := S2 9587 (by norm_num) (by norm_num) (hnz (by norm_num)) (q9587.trans hd)
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 9587 g9587 67 g67 (by norm_num) (by norm_num)) (by norm_num)

theorem w8_c9 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ([4801, 4813, 4817] : List ℕ), m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4801: S3 17 [2237267, 67]
    have q2237267 : 2237267 ∣ 2 ^ 4801 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g2237267 : 2237267 ∈ P := S2 2237267 (by norm_num) (by norm_num) (hnz (by norm_num)) (q2237267.trans hd)
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2237267 g2237267 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4813: S3 7 [48131, 83]
    have q48131 : 48131 ∣ 2 ^ 4813 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g48131 : 48131 ∈ P := S2 48131 (by norm_num) (by norm_num) (hnz (by norm_num)) (q48131.trans hd)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 48131 g48131 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul h  -- d = 4817: S6 7 [125243]
    have q125243 : 125243 ∣ 2 ^ 4817 + 1 := by
      apply w8_zmod (by norm_num)
      push_cast
      reduce_mod_char
    have g125243 : 125243 ∈ P := S2 125243 (by norm_num) (by norm_num) (hnz (by norm_num)) (q125243.trans hd)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 125243 g125243 (by norm_num)

theorem w8_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ (([1451, 1481, 1483, 1487, 1493, 1499, 1511, 1523, 1559, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1721] : List ℕ) ++
    ([1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141, 2153] : List ℕ) ++
    ([2203, 2221, 2237, 2239, 2243, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2381, 2383, 2393, 2399, 2441, 2447, 2477] : List ℕ) ++
    ([2503, 2543, 2549, 2579, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2819, 2837, 2851, 2903, 2927, 2939] : List ℕ) ++
    ([2953, 2957, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3169, 3191, 3203, 3209, 3217, 3221, 3253, 3307, 3323, 3329, 3331] : List ℕ) ++
    ([3347, 3361, 3371, 3373, 3389, 3413, 3449, 3457, 3491, 3511, 3533, 3547, 3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673] : List ℕ) ++
    ([3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3917, 3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019] : List ℕ) ++
    ([4027, 4049, 4051, 4073, 4079, 4099, 4111, 4139, 4157, 4177, 4201, 4229, 4259, 4271, 4273, 4327, 4349, 4357, 4391, 4409] : List ℕ) ++
    ([4421, 4441, 4451, 4463, 4481, 4483, 4513, 4547, 4561, 4639, 4643, 4657, 4663, 4673, 4679, 4703, 4723, 4729, 4783, 4793] : List ℕ) ++
    ([4801, 4813, 4817] : List ℕ)), m % (2 * d) ≠ d := by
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

theorem w8_v0 : (List.range' 1451 400).all (fun k => (List.range' 2 68).any (fun f => k % f == 0) ||
    ([409, 503, 613, 619, 701, 739, 811, 827, 863, 953, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1117, 1123, 1129, 1187, 1201, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1409, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1531, 1543, 1549, 1553, 1583, 1597, 1601, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2251, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2377, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2551, 2557, 2591, 2593, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3407, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613, 3617, 3623, 3637, 3677, 3697, 3701, 3719, 3733, 3739, 3767, 3779, 3793, 3797, 3823, 3833, 3847, 3851, 3853, 3889, 3907, 3911, 3931, 3943, 3967, 4003, 4021, 4057, 4091, 4093, 4127, 4129, 4133, 4153, 4159, 4211, 4217, 4219, 4231, 4241, 4243, 4253, 4261, 4283, 4289, 4297, 4337, 4339, 4363, 4373, 4397, 4423, 4447, 4457, 4493, 4507, 4517, 4519, 4523, 4549, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4649, 4651, 4691, 4721, 4733, 4751, 4759, 4787, 4789, 4799, 4831, 4861] : List ℕ).elem k ||
    ([] : List ℕ).elem k ||
    (([1451, 1481, 1483, 1487, 1493, 1499, 1511, 1523, 1559, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1721] : List ℕ) ++
    ([1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141, 2153] : List ℕ) ++
    ([2203, 2221, 2237, 2239, 2243, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2381, 2383, 2393, 2399, 2441, 2447, 2477] : List ℕ) ++
    ([2503, 2543, 2549, 2579, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2819, 2837, 2851, 2903, 2927, 2939] : List ℕ) ++
    ([2953, 2957, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3169, 3191, 3203, 3209, 3217, 3221, 3253, 3307, 3323, 3329, 3331] : List ℕ) ++
    ([3347, 3361, 3371, 3373, 3389, 3413, 3449, 3457, 3491, 3511, 3533, 3547, 3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673] : List ℕ) ++
    ([3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3917, 3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019] : List ℕ) ++
    ([4027, 4049, 4051, 4073, 4079, 4099, 4111, 4139, 4157, 4177, 4201, 4229, 4259, 4271, 4273, 4327, 4349, 4357, 4391, 4409] : List ℕ) ++
    ([4421, 4441, 4451, 4463, 4481, 4483, 4513, 4547, 4561, 4639, 4643, 4657, 4663, 4673, 4679, 4703, 4723, 4729, 4783, 4793] : List ℕ) ++
    ([4801, 4813, 4817] : List ℕ)).elem k) = true := by decide +kernel

theorem w8_v1 : (List.range' 1851 400).all (fun k => (List.range' 2 68).any (fun f => k % f == 0) ||
    ([409, 503, 613, 619, 701, 739, 811, 827, 863, 953, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1117, 1123, 1129, 1187, 1201, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1409, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1531, 1543, 1549, 1553, 1583, 1597, 1601, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2251, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2377, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2551, 2557, 2591, 2593, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3407, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613, 3617, 3623, 3637, 3677, 3697, 3701, 3719, 3733, 3739, 3767, 3779, 3793, 3797, 3823, 3833, 3847, 3851, 3853, 3889, 3907, 3911, 3931, 3943, 3967, 4003, 4021, 4057, 4091, 4093, 4127, 4129, 4133, 4153, 4159, 4211, 4217, 4219, 4231, 4241, 4243, 4253, 4261, 4283, 4289, 4297, 4337, 4339, 4363, 4373, 4397, 4423, 4447, 4457, 4493, 4507, 4517, 4519, 4523, 4549, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4649, 4651, 4691, 4721, 4733, 4751, 4759, 4787, 4789, 4799, 4831, 4861] : List ℕ).elem k ||
    ([] : List ℕ).elem k ||
    (([1451, 1481, 1483, 1487, 1493, 1499, 1511, 1523, 1559, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1721] : List ℕ) ++
    ([1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141, 2153] : List ℕ) ++
    ([2203, 2221, 2237, 2239, 2243, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2381, 2383, 2393, 2399, 2441, 2447, 2477] : List ℕ) ++
    ([2503, 2543, 2549, 2579, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2819, 2837, 2851, 2903, 2927, 2939] : List ℕ) ++
    ([2953, 2957, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3169, 3191, 3203, 3209, 3217, 3221, 3253, 3307, 3323, 3329, 3331] : List ℕ) ++
    ([3347, 3361, 3371, 3373, 3389, 3413, 3449, 3457, 3491, 3511, 3533, 3547, 3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673] : List ℕ) ++
    ([3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3917, 3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019] : List ℕ) ++
    ([4027, 4049, 4051, 4073, 4079, 4099, 4111, 4139, 4157, 4177, 4201, 4229, 4259, 4271, 4273, 4327, 4349, 4357, 4391, 4409] : List ℕ) ++
    ([4421, 4441, 4451, 4463, 4481, 4483, 4513, 4547, 4561, 4639, 4643, 4657, 4663, 4673, 4679, 4703, 4723, 4729, 4783, 4793] : List ℕ) ++
    ([4801, 4813, 4817] : List ℕ)).elem k) = true := by decide +kernel

theorem w8_v2 : (List.range' 2251 400).all (fun k => (List.range' 2 68).any (fun f => k % f == 0) ||
    ([409, 503, 613, 619, 701, 739, 811, 827, 863, 953, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1117, 1123, 1129, 1187, 1201, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1409, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1531, 1543, 1549, 1553, 1583, 1597, 1601, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2251, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2377, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2551, 2557, 2591, 2593, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3407, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613, 3617, 3623, 3637, 3677, 3697, 3701, 3719, 3733, 3739, 3767, 3779, 3793, 3797, 3823, 3833, 3847, 3851, 3853, 3889, 3907, 3911, 3931, 3943, 3967, 4003, 4021, 4057, 4091, 4093, 4127, 4129, 4133, 4153, 4159, 4211, 4217, 4219, 4231, 4241, 4243, 4253, 4261, 4283, 4289, 4297, 4337, 4339, 4363, 4373, 4397, 4423, 4447, 4457, 4493, 4507, 4517, 4519, 4523, 4549, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4649, 4651, 4691, 4721, 4733, 4751, 4759, 4787, 4789, 4799, 4831, 4861] : List ℕ).elem k ||
    ([] : List ℕ).elem k ||
    (([1451, 1481, 1483, 1487, 1493, 1499, 1511, 1523, 1559, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1721] : List ℕ) ++
    ([1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141, 2153] : List ℕ) ++
    ([2203, 2221, 2237, 2239, 2243, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2381, 2383, 2393, 2399, 2441, 2447, 2477] : List ℕ) ++
    ([2503, 2543, 2549, 2579, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2819, 2837, 2851, 2903, 2927, 2939] : List ℕ) ++
    ([2953, 2957, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3169, 3191, 3203, 3209, 3217, 3221, 3253, 3307, 3323, 3329, 3331] : List ℕ) ++
    ([3347, 3361, 3371, 3373, 3389, 3413, 3449, 3457, 3491, 3511, 3533, 3547, 3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673] : List ℕ) ++
    ([3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3917, 3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019] : List ℕ) ++
    ([4027, 4049, 4051, 4073, 4079, 4099, 4111, 4139, 4157, 4177, 4201, 4229, 4259, 4271, 4273, 4327, 4349, 4357, 4391, 4409] : List ℕ) ++
    ([4421, 4441, 4451, 4463, 4481, 4483, 4513, 4547, 4561, 4639, 4643, 4657, 4663, 4673, 4679, 4703, 4723, 4729, 4783, 4793] : List ℕ) ++
    ([4801, 4813, 4817] : List ℕ)).elem k) = true := by decide +kernel

theorem w8_v3 : (List.range' 2651 400).all (fun k => (List.range' 2 68).any (fun f => k % f == 0) ||
    ([409, 503, 613, 619, 701, 739, 811, 827, 863, 953, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1117, 1123, 1129, 1187, 1201, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1409, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1531, 1543, 1549, 1553, 1583, 1597, 1601, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2251, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2377, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2551, 2557, 2591, 2593, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3407, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613, 3617, 3623, 3637, 3677, 3697, 3701, 3719, 3733, 3739, 3767, 3779, 3793, 3797, 3823, 3833, 3847, 3851, 3853, 3889, 3907, 3911, 3931, 3943, 3967, 4003, 4021, 4057, 4091, 4093, 4127, 4129, 4133, 4153, 4159, 4211, 4217, 4219, 4231, 4241, 4243, 4253, 4261, 4283, 4289, 4297, 4337, 4339, 4363, 4373, 4397, 4423, 4447, 4457, 4493, 4507, 4517, 4519, 4523, 4549, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4649, 4651, 4691, 4721, 4733, 4751, 4759, 4787, 4789, 4799, 4831, 4861] : List ℕ).elem k ||
    ([] : List ℕ).elem k ||
    (([1451, 1481, 1483, 1487, 1493, 1499, 1511, 1523, 1559, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1721] : List ℕ) ++
    ([1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141, 2153] : List ℕ) ++
    ([2203, 2221, 2237, 2239, 2243, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2381, 2383, 2393, 2399, 2441, 2447, 2477] : List ℕ) ++
    ([2503, 2543, 2549, 2579, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2819, 2837, 2851, 2903, 2927, 2939] : List ℕ) ++
    ([2953, 2957, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3169, 3191, 3203, 3209, 3217, 3221, 3253, 3307, 3323, 3329, 3331] : List ℕ) ++
    ([3347, 3361, 3371, 3373, 3389, 3413, 3449, 3457, 3491, 3511, 3533, 3547, 3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673] : List ℕ) ++
    ([3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3917, 3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019] : List ℕ) ++
    ([4027, 4049, 4051, 4073, 4079, 4099, 4111, 4139, 4157, 4177, 4201, 4229, 4259, 4271, 4273, 4327, 4349, 4357, 4391, 4409] : List ℕ) ++
    ([4421, 4441, 4451, 4463, 4481, 4483, 4513, 4547, 4561, 4639, 4643, 4657, 4663, 4673, 4679, 4703, 4723, 4729, 4783, 4793] : List ℕ) ++
    ([4801, 4813, 4817] : List ℕ)).elem k) = true := by decide +kernel

theorem w8_v4 : (List.range' 3051 400).all (fun k => (List.range' 2 68).any (fun f => k % f == 0) ||
    ([409, 503, 613, 619, 701, 739, 811, 827, 863, 953, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1117, 1123, 1129, 1187, 1201, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1409, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1531, 1543, 1549, 1553, 1583, 1597, 1601, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2251, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2377, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2551, 2557, 2591, 2593, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3407, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613, 3617, 3623, 3637, 3677, 3697, 3701, 3719, 3733, 3739, 3767, 3779, 3793, 3797, 3823, 3833, 3847, 3851, 3853, 3889, 3907, 3911, 3931, 3943, 3967, 4003, 4021, 4057, 4091, 4093, 4127, 4129, 4133, 4153, 4159, 4211, 4217, 4219, 4231, 4241, 4243, 4253, 4261, 4283, 4289, 4297, 4337, 4339, 4363, 4373, 4397, 4423, 4447, 4457, 4493, 4507, 4517, 4519, 4523, 4549, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4649, 4651, 4691, 4721, 4733, 4751, 4759, 4787, 4789, 4799, 4831, 4861] : List ℕ).elem k ||
    ([] : List ℕ).elem k ||
    (([1451, 1481, 1483, 1487, 1493, 1499, 1511, 1523, 1559, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1721] : List ℕ) ++
    ([1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141, 2153] : List ℕ) ++
    ([2203, 2221, 2237, 2239, 2243, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2381, 2383, 2393, 2399, 2441, 2447, 2477] : List ℕ) ++
    ([2503, 2543, 2549, 2579, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2819, 2837, 2851, 2903, 2927, 2939] : List ℕ) ++
    ([2953, 2957, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3169, 3191, 3203, 3209, 3217, 3221, 3253, 3307, 3323, 3329, 3331] : List ℕ) ++
    ([3347, 3361, 3371, 3373, 3389, 3413, 3449, 3457, 3491, 3511, 3533, 3547, 3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673] : List ℕ) ++
    ([3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3917, 3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019] : List ℕ) ++
    ([4027, 4049, 4051, 4073, 4079, 4099, 4111, 4139, 4157, 4177, 4201, 4229, 4259, 4271, 4273, 4327, 4349, 4357, 4391, 4409] : List ℕ) ++
    ([4421, 4441, 4451, 4463, 4481, 4483, 4513, 4547, 4561, 4639, 4643, 4657, 4663, 4673, 4679, 4703, 4723, 4729, 4783, 4793] : List ℕ) ++
    ([4801, 4813, 4817] : List ℕ)).elem k) = true := by decide +kernel

theorem w8_v5 : (List.range' 3451 400).all (fun k => (List.range' 2 68).any (fun f => k % f == 0) ||
    ([409, 503, 613, 619, 701, 739, 811, 827, 863, 953, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1117, 1123, 1129, 1187, 1201, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1409, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1531, 1543, 1549, 1553, 1583, 1597, 1601, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2251, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2377, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2551, 2557, 2591, 2593, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3407, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613, 3617, 3623, 3637, 3677, 3697, 3701, 3719, 3733, 3739, 3767, 3779, 3793, 3797, 3823, 3833, 3847, 3851, 3853, 3889, 3907, 3911, 3931, 3943, 3967, 4003, 4021, 4057, 4091, 4093, 4127, 4129, 4133, 4153, 4159, 4211, 4217, 4219, 4231, 4241, 4243, 4253, 4261, 4283, 4289, 4297, 4337, 4339, 4363, 4373, 4397, 4423, 4447, 4457, 4493, 4507, 4517, 4519, 4523, 4549, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4649, 4651, 4691, 4721, 4733, 4751, 4759, 4787, 4789, 4799, 4831, 4861] : List ℕ).elem k ||
    ([] : List ℕ).elem k ||
    (([1451, 1481, 1483, 1487, 1493, 1499, 1511, 1523, 1559, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1721] : List ℕ) ++
    ([1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141, 2153] : List ℕ) ++
    ([2203, 2221, 2237, 2239, 2243, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2381, 2383, 2393, 2399, 2441, 2447, 2477] : List ℕ) ++
    ([2503, 2543, 2549, 2579, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2819, 2837, 2851, 2903, 2927, 2939] : List ℕ) ++
    ([2953, 2957, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3169, 3191, 3203, 3209, 3217, 3221, 3253, 3307, 3323, 3329, 3331] : List ℕ) ++
    ([3347, 3361, 3371, 3373, 3389, 3413, 3449, 3457, 3491, 3511, 3533, 3547, 3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673] : List ℕ) ++
    ([3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3917, 3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019] : List ℕ) ++
    ([4027, 4049, 4051, 4073, 4079, 4099, 4111, 4139, 4157, 4177, 4201, 4229, 4259, 4271, 4273, 4327, 4349, 4357, 4391, 4409] : List ℕ) ++
    ([4421, 4441, 4451, 4463, 4481, 4483, 4513, 4547, 4561, 4639, 4643, 4657, 4663, 4673, 4679, 4703, 4723, 4729, 4783, 4793] : List ℕ) ++
    ([4801, 4813, 4817] : List ℕ)).elem k) = true := by decide +kernel

theorem w8_v6 : (List.range' 3851 400).all (fun k => (List.range' 2 68).any (fun f => k % f == 0) ||
    ([409, 503, 613, 619, 701, 739, 811, 827, 863, 953, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1117, 1123, 1129, 1187, 1201, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1409, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1531, 1543, 1549, 1553, 1583, 1597, 1601, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2251, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2377, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2551, 2557, 2591, 2593, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3407, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613, 3617, 3623, 3637, 3677, 3697, 3701, 3719, 3733, 3739, 3767, 3779, 3793, 3797, 3823, 3833, 3847, 3851, 3853, 3889, 3907, 3911, 3931, 3943, 3967, 4003, 4021, 4057, 4091, 4093, 4127, 4129, 4133, 4153, 4159, 4211, 4217, 4219, 4231, 4241, 4243, 4253, 4261, 4283, 4289, 4297, 4337, 4339, 4363, 4373, 4397, 4423, 4447, 4457, 4493, 4507, 4517, 4519, 4523, 4549, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4649, 4651, 4691, 4721, 4733, 4751, 4759, 4787, 4789, 4799, 4831, 4861] : List ℕ).elem k ||
    ([] : List ℕ).elem k ||
    (([1451, 1481, 1483, 1487, 1493, 1499, 1511, 1523, 1559, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1721] : List ℕ) ++
    ([1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141, 2153] : List ℕ) ++
    ([2203, 2221, 2237, 2239, 2243, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2381, 2383, 2393, 2399, 2441, 2447, 2477] : List ℕ) ++
    ([2503, 2543, 2549, 2579, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2819, 2837, 2851, 2903, 2927, 2939] : List ℕ) ++
    ([2953, 2957, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3169, 3191, 3203, 3209, 3217, 3221, 3253, 3307, 3323, 3329, 3331] : List ℕ) ++
    ([3347, 3361, 3371, 3373, 3389, 3413, 3449, 3457, 3491, 3511, 3533, 3547, 3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673] : List ℕ) ++
    ([3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3917, 3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019] : List ℕ) ++
    ([4027, 4049, 4051, 4073, 4079, 4099, 4111, 4139, 4157, 4177, 4201, 4229, 4259, 4271, 4273, 4327, 4349, 4357, 4391, 4409] : List ℕ) ++
    ([4421, 4441, 4451, 4463, 4481, 4483, 4513, 4547, 4561, 4639, 4643, 4657, 4663, 4673, 4679, 4703, 4723, 4729, 4783, 4793] : List ℕ) ++
    ([4801, 4813, 4817] : List ℕ)).elem k) = true := by decide +kernel

theorem w8_v7 : (List.range' 4251 400).all (fun k => (List.range' 2 68).any (fun f => k % f == 0) ||
    ([409, 503, 613, 619, 701, 739, 811, 827, 863, 953, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1117, 1123, 1129, 1187, 1201, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1409, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1531, 1543, 1549, 1553, 1583, 1597, 1601, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2251, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2377, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2551, 2557, 2591, 2593, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3407, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613, 3617, 3623, 3637, 3677, 3697, 3701, 3719, 3733, 3739, 3767, 3779, 3793, 3797, 3823, 3833, 3847, 3851, 3853, 3889, 3907, 3911, 3931, 3943, 3967, 4003, 4021, 4057, 4091, 4093, 4127, 4129, 4133, 4153, 4159, 4211, 4217, 4219, 4231, 4241, 4243, 4253, 4261, 4283, 4289, 4297, 4337, 4339, 4363, 4373, 4397, 4423, 4447, 4457, 4493, 4507, 4517, 4519, 4523, 4549, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4649, 4651, 4691, 4721, 4733, 4751, 4759, 4787, 4789, 4799, 4831, 4861] : List ℕ).elem k ||
    ([] : List ℕ).elem k ||
    (([1451, 1481, 1483, 1487, 1493, 1499, 1511, 1523, 1559, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1721] : List ℕ) ++
    ([1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141, 2153] : List ℕ) ++
    ([2203, 2221, 2237, 2239, 2243, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2381, 2383, 2393, 2399, 2441, 2447, 2477] : List ℕ) ++
    ([2503, 2543, 2549, 2579, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2819, 2837, 2851, 2903, 2927, 2939] : List ℕ) ++
    ([2953, 2957, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3169, 3191, 3203, 3209, 3217, 3221, 3253, 3307, 3323, 3329, 3331] : List ℕ) ++
    ([3347, 3361, 3371, 3373, 3389, 3413, 3449, 3457, 3491, 3511, 3533, 3547, 3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673] : List ℕ) ++
    ([3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3917, 3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019] : List ℕ) ++
    ([4027, 4049, 4051, 4073, 4079, 4099, 4111, 4139, 4157, 4177, 4201, 4229, 4259, 4271, 4273, 4327, 4349, 4357, 4391, 4409] : List ℕ) ++
    ([4421, 4441, 4451, 4463, 4481, 4483, 4513, 4547, 4561, 4639, 4643, 4657, 4663, 4673, 4679, 4703, 4723, 4729, 4783, 4793] : List ℕ) ++
    ([4801, 4813, 4817] : List ℕ)).elem k) = true := by decide +kernel

theorem w8_v8 : (List.range' 4651 211).all (fun k => (List.range' 2 68).any (fun f => k % f == 0) ||
    ([409, 503, 613, 619, 701, 739, 811, 827, 863, 953, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1117, 1123, 1129, 1187, 1201, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1409, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1531, 1543, 1549, 1553, 1583, 1597, 1601, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2251, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2377, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2551, 2557, 2591, 2593, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3407, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613, 3617, 3623, 3637, 3677, 3697, 3701, 3719, 3733, 3739, 3767, 3779, 3793, 3797, 3823, 3833, 3847, 3851, 3853, 3889, 3907, 3911, 3931, 3943, 3967, 4003, 4021, 4057, 4091, 4093, 4127, 4129, 4133, 4153, 4159, 4211, 4217, 4219, 4231, 4241, 4243, 4253, 4261, 4283, 4289, 4297, 4337, 4339, 4363, 4373, 4397, 4423, 4447, 4457, 4493, 4507, 4517, 4519, 4523, 4549, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4649, 4651, 4691, 4721, 4733, 4751, 4759, 4787, 4789, 4799, 4831, 4861] : List ℕ).elem k ||
    ([] : List ℕ).elem k ||
    (([1451, 1481, 1483, 1487, 1493, 1499, 1511, 1523, 1559, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1721] : List ℕ) ++
    ([1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141, 2153] : List ℕ) ++
    ([2203, 2221, 2237, 2239, 2243, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2381, 2383, 2393, 2399, 2441, 2447, 2477] : List ℕ) ++
    ([2503, 2543, 2549, 2579, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2819, 2837, 2851, 2903, 2927, 2939] : List ℕ) ++
    ([2953, 2957, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3169, 3191, 3203, 3209, 3217, 3221, 3253, 3307, 3323, 3329, 3331] : List ℕ) ++
    ([3347, 3361, 3371, 3373, 3389, 3413, 3449, 3457, 3491, 3511, 3533, 3547, 3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673] : List ℕ) ++
    ([3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3917, 3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019] : List ℕ) ++
    ([4027, 4049, 4051, 4073, 4079, 4099, 4111, 4139, 4157, 4177, 4201, 4229, 4259, 4271, 4273, 4327, 4349, 4357, 4391, 4409] : List ℕ) ++
    ([4421, 4441, 4451, 4463, 4481, 4483, 4513, 4547, 4561, 4639, 4643, 4657, 4663, 4673, 4679, 4703, 4723, 4729, 4783, 4793] : List ℕ) ++
    ([4801, 4813, 4817] : List ℕ)).elem k) = true := by decide +kernel

-- Section 3. The step.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he hpr hlb hl hcard => ?_⟩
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
  have hsub : ∀ q ∈ ([409, 503, 613, 619, 701, 739, 811, 827, 863, 953, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1117, 1123, 1129, 1187, 1201, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1409, 1429, 1433, 1447] : List ℕ), q ∈ ([409, 503, 613, 619, 701, 739, 811, 827, 863, 953, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1117, 1123, 1129, 1187, 1201, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1409, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1531, 1543, 1549, 1553, 1583, 1597, 1601, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2251, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2377, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2551, 2557, 2591, 2593, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3407, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613, 3617, 3623, 3637, 3677, 3697, 3701, 3719, 3733, 3739, 3767, 3779, 3793, 3797, 3823, 3833, 3847, 3851, 3853, 3889, 3907, 3911, 3931, 3943, 3967, 4003, 4021, 4057, 4091, 4093, 4127, 4129, 4133, 4153, 4159, 4211, 4217, 4219, 4231, 4241, 4243, 4253, 4261, 4283, 4289, 4297, 4337, 4339, 4363, 4373, 4397, 4423, 4447, 4457, 4493, 4507, 4517, 4519, 4523, 4549, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4649, 4651, 4691, 4721, 4733, 4751, 4759, 4787, 4789, 4799, 4831, 4861] : List ℕ) ∨ q ∈ (([1451, 1481, 1483, 1487, 1493, 1499, 1511, 1523, 1559, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1721] : List ℕ) ++
    ([1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141, 2153] : List ℕ) ++
    ([2203, 2221, 2237, 2239, 2243, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2381, 2383, 2393, 2399, 2441, 2447, 2477] : List ℕ) ++
    ([2503, 2543, 2549, 2579, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2819, 2837, 2851, 2903, 2927, 2939] : List ℕ) ++
    ([2953, 2957, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3169, 3191, 3203, 3209, 3217, 3221, 3253, 3307, 3323, 3329, 3331] : List ℕ) ++
    ([3347, 3361, 3371, 3373, 3389, 3413, 3449, 3457, 3491, 3511, 3533, 3547, 3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673] : List ℕ) ++
    ([3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3917, 3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019] : List ℕ) ++
    ([4027, 4049, 4051, 4073, 4079, 4099, 4111, 4139, 4157, 4177, 4201, 4229, 4259, 4271, 4273, 4327, 4349, 4357, 4391, 4409] : List ℕ) ++
    ([4421, 4441, 4451, 4463, 4481, 4483, 4513, 4547, 4561, 4639, 4643, 4657, 4663, 4673, 4679, 4703, 4723, 4729, 4783, 4793] : List ℕ) ++
    ([4801, 4813, 4817] : List ℕ)) := by decide +kernel
  have hm : padicValNat 2 n % (2 * padicValNat 2 n) = padicValNat 2 n := Nat.mod_eq_of_lt (by omega)
  have notK : padicValNat 2 n ∉ (([1451, 1481, 1483, 1487, 1493, 1499, 1511, 1523, 1559, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1721] : List ℕ) ++
    ([1733, 1759, 1789, 1823, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2129, 2141, 2153] : List ℕ) ++
    ([2203, 2221, 2237, 2239, 2243, 2269, 2273, 2293, 2333, 2339, 2341, 2347, 2357, 2381, 2383, 2393, 2399, 2441, 2447, 2477] : List ℕ) ++
    ([2503, 2543, 2549, 2579, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2819, 2837, 2851, 2903, 2927, 2939] : List ℕ) ++
    ([2953, 2957, 3037, 3061, 3067, 3089, 3121, 3137, 3167, 3169, 3191, 3203, 3209, 3217, 3221, 3253, 3307, 3323, 3329, 3331] : List ℕ) ++
    ([3347, 3361, 3371, 3373, 3389, 3413, 3449, 3457, 3491, 3511, 3533, 3547, 3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673] : List ℕ) ++
    ([3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3917, 3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019] : List ℕ) ++
    ([4027, 4049, 4051, 4073, 4079, 4099, 4111, 4139, 4157, 4177, 4201, 4229, 4259, 4271, 4273, 4327, 4349, 4357, 4391, 4409] : List ℕ) ++
    ([4421, 4441, 4451, 4463, 4481, 4483, 4513, 4547, 4561, 4639, 4643, 4657, 4663, 4673, 4679, 4703, 4723, 4729, 4783, 4793] : List ℕ) ++
    ([4801, 4813, 4817] : List ℕ)) := fun h0 => t1 _ h0 hm
  by_cases hX : padicValNat 2 n ≤ 4861
  · have hK : padicValNat 2 n ∈ ([409, 503, 613, 619, 701, 739, 811, 827, 863, 953, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1117, 1123, 1129, 1187, 1201, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1409, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1531, 1543, 1549, 1553, 1583, 1597, 1601, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2251, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2377, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2551, 2557, 2591, 2593, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3407, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613, 3617, 3623, 3637, 3677, 3697, 3701, 3719, 3733, 3739, 3767, 3779, 3793, 3797, 3823, 3833, 3847, 3851, 3853, 3889, 3907, 3911, 3931, 3943, 3967, 4003, 4021, 4057, 4091, 4093, 4127, 4129, 4133, 4153, 4159, 4211, 4217, 4219, 4231, 4241, 4243, 4253, 4261, 4283, 4289, 4297, 4337, 4339, 4363, 4373, 4397, 4423, 4447, 4457, 4493, 4507, 4517, 4519, 4523, 4549, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4649, 4651, 4691, 4721, 4733, 4751, 4759, 4787, 4789, 4799, 4831, 4861] : List ℕ) := by
      by_cases hP0 : padicValNat 2 n ≤ 1450
      · rcases hsub _ (hl hP0) with h0 | h0
        · exact h0
        · exact absurd h0 notK
      by_contra hs
      rcases (show (1451 ≤ padicValNat 2 n ∧ padicValNat 2 n < 1851) ∨ (1851 ≤ padicValNat 2 n ∧ padicValNat 2 n < 2251) ∨ (2251 ≤ padicValNat 2 n ∧ padicValNat 2 n < 2651) ∨ (2651 ≤ padicValNat 2 n ∧ padicValNat 2 n < 3051) ∨ (3051 ≤ padicValNat 2 n ∧ padicValNat 2 n < 3451) ∨ (3451 ≤ padicValNat 2 n ∧ padicValNat 2 n < 3851) ∨ (3851 ≤ padicValNat 2 n ∧ padicValNat 2 n < 4251) ∨ (4251 ≤ padicValNat 2 n ∧ padicValNat 2 n < 4651) ∨ (4651 ≤ padicValNat 2 n ∧ padicValNat 2 n < 4862) by omega) with hc | hc | hc | hc | hc | hc | hc | hc | hc
      · exact notK ((w8_cov w8_v0 _ hpr (by omega) hc.1 hc.2 hs).resolve_left (by simp))
      · exact notK ((w8_cov w8_v1 _ hpr (by omega) hc.1 hc.2 hs).resolve_left (by simp))
      · exact notK ((w8_cov w8_v2 _ hpr (by omega) hc.1 hc.2 hs).resolve_left (by simp))
      · exact notK ((w8_cov w8_v3 _ hpr (by omega) hc.1 hc.2 hs).resolve_left (by simp))
      · exact notK ((w8_cov w8_v4 _ hpr (by omega) hc.1 hc.2 hs).resolve_left (by simp))
      · exact notK ((w8_cov w8_v5 _ hpr (by omega) hc.1 hc.2 hs).resolve_left (by simp))
      · exact notK ((w8_cov w8_v6 _ hpr (by omega) hc.1 hc.2 hs).resolve_left (by simp))
      · exact notK ((w8_cov w8_v7 _ hpr (by omega) hc.1 hc.2 hs).resolve_left (by simp))
      · exact notK ((w8_cov w8_v8 _ hpr (by omega) hc.1 hc.2 hs).resolve_left (by simp))
    exact (h1 n h hiff he hpr hlb hK hcard).trans (le_max_left _ _)
  · have hno : 4861 < padicValNat 2 n := by omega
    exact (h2 n h hiff he hpr hlb hno hcard).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
