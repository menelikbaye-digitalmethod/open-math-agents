import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 13, a = padicValNat 2 n = 8 mod 16, a >= 262, and a avoids the classes excluded there)
-- by whether a = padicValNat 2 n is an odd multiple of 472 (the smallest class d = 8 mod 16 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^13 + 1) prod (p + 1) = 2^(a+1) 3^13 prod p over the simple primes p.
-- Since a = 8 mod 16, only classes d = 8 mod 16 matter. The new classes d = 8k beyond the parent's range
-- 400 are listed as k in the hypotheses below (a mod 16k <> 8k).
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   y76_sieve: a is no odd multiple of any of 218 new values d = 8 mod 16, 808 <= d <= 89944,
--   none of them an odd multiple of a class d <= 400 excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^13 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in a prime with two sources (184), a prime dividing both 2^d+1 and some p+1 (1), a square dividing some p+1 (33).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the new classes give every k listed (checked by decide +kernel), then the case split.
--
-- H1 (OPEN): a mod 944 = 472.   H2 (OPEN): a mod 944 <> 472.
-- Both keep all parent conditions except the parent's list of k (classes 8k up to 51752), which is dropped
-- to make room: those classes follow from the other conditions by the parent file's sieve (x53_sieve),
-- so a proof of H1 or H2 can recover them with no hypothesis. The new classes below are disjoint from them.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1 hiding H1 H2 main

-- H1: a is bounded when a mod 944 = 472.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 944 = 472 →
    (∀ k ∈ ({101, 113, 131, 163, 191, 229, 359, 373, 389, 457, 587, 739, 827, 953, 991, 1019, 1163, 1319, 1321, 1453, 1523, 1759, 1789, 1871, 2003, 2029, 2207, 2347, 2381, 2473, 2621, 2677, 2753, 2791, 2801, 3023, 3181, 3187, 3517, 3763} ∪
      {3797, 3947, 4051, 4073, 4133, 4331, 4481, 4637, 4679, 4733, 4969, 4973, 6473, 6481, 6557, 6569, 6607, 6653, 6689, 6691, 6701, 6733, 6761, 6791, 6793, 6823, 6829, 6833, 6841, 6869, 6871, 6883, 6911, 6971, 6991, 7001, 7013, 7019, 7043, 7057} ∪
      {7069, 7121, 7177, 7321, 7333, 7367, 7411, 7537, 7541, 7577, 7583, 7589, 7607, 7639, 7717, 7789, 7793, 7823, 7841, 7873, 7883, 7949, 7951, 7963, 8003, 8009, 8011, 8039, 8093, 8123, 8171, 8219, 8269, 8291, 8429, 8461, 8543, 8563, 8581, 8597} ∪
      {8599, 8609, 8623, 8641, 8663, 8689, 8707, 8783, 8821, 8851, 8861, 8867, 8929, 8933, 8951, 8969, 9013, 9017, 9029, 9043, 9049, 9109, 9127, 9133, 9137, 9199, 9221, 9227, 9241, 9257, 9283, 9293, 9311, 9371, 9377, 9397, 9419, 9431, 9437, 9467} ∪
      {9479, 9491, 9497, 9551, 9587, 9593, 9623, 9629, 9679, 9689, 9719, 9739, 9787, 9817, 9901, 9929, 10033, 10061, 10079, 10103, 10111, 10139, 10141, 10163, 10211, 10253, 10267, 10273, 10303, 10313, 10333, 10337, 10391, 10433, 10453, 10459, 10529, 10541, 10589, 10597} ∪
      {10631, 10651, 10679, 10853, 10883, 10889, 10909, 10937, 10939, 10981, 11003, 11027, 11069, 11087, 11117, 11149, 11161, 11243} : Finset ℕ),
      padicValNat 2 n % (16 * k) ≠ 8 * k) →
    padicValNat 2 n % 48 = 40 →
    padicValNat 2 n % 848 = 424 →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 944 <> 472.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 944 ≠ 472 →
    (∀ k ∈ ({101, 113, 131, 163, 191, 229, 359, 373, 389, 457, 587, 739, 827, 953, 991, 1019, 1163, 1319, 1321, 1453, 1523, 1759, 1789, 1871, 2003, 2029, 2207, 2347, 2381, 2473, 2621, 2677, 2753, 2791, 2801, 3023, 3181, 3187, 3517, 3763} ∪
      {3797, 3947, 4051, 4073, 4133, 4331, 4481, 4637, 4679, 4733, 4969, 4973, 6473, 6481, 6557, 6569, 6607, 6653, 6689, 6691, 6701, 6733, 6761, 6791, 6793, 6823, 6829, 6833, 6841, 6869, 6871, 6883, 6911, 6971, 6991, 7001, 7013, 7019, 7043, 7057} ∪
      {7069, 7121, 7177, 7321, 7333, 7367, 7411, 7537, 7541, 7577, 7583, 7589, 7607, 7639, 7717, 7789, 7793, 7823, 7841, 7873, 7883, 7949, 7951, 7963, 8003, 8009, 8011, 8039, 8093, 8123, 8171, 8219, 8269, 8291, 8429, 8461, 8543, 8563, 8581, 8597} ∪
      {8599, 8609, 8623, 8641, 8663, 8689, 8707, 8783, 8821, 8851, 8861, 8867, 8929, 8933, 8951, 8969, 9013, 9017, 9029, 9043, 9049, 9109, 9127, 9133, 9137, 9199, 9221, 9227, 9241, 9257, 9283, 9293, 9311, 9371, 9377, 9397, 9419, 9431, 9437, 9467} ∪
      {9479, 9491, 9497, 9551, 9587, 9593, 9623, 9629, 9679, 9689, 9719, 9739, 9787, 9817, 9901, 9929, 10033, 10061, 10079, 10103, 10111, 10139, 10141, 10163, 10211, 10253, 10267, 10273, 10303, 10313, 10333, 10337, 10391, 10433, 10453, 10459, 10529, 10541, 10589, 10597} ∪
      {10631, 10651, 10679, 10853, 10883, 10889, 10909, 10937, 10939, 10981, 11003, 11027, 11069, 11087, 11117, 11149, 11161, 11243} : Finset ℕ),
      padicValNat 2 n % (16 * k) ≠ 8 * k) →
    padicValNat 2 n % 48 = 40 →
    padicValNat 2 n % 848 = 424 →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem y76_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({808, 904, 1048, 1304, 1528, 1832, 2872, 2984, 3112, 3656, 4696, 5912, 6616, 7624, 7928, 8152, 9304, 10552, 10568, 11624, 12184, 14072, 14312, 14968, 16024} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 808) h  -- d = 808: 5 | 1669+1, 19+1
    rw [show (2:ℕ) ^ 808 = (2 ^ 200) ^ 4 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g203617 : 203617 ∈ P := S2 203617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 203617 (by norm_num))
    have g1669 : 1669 ∈ P := S1 1669 (by norm_num) (by norm_num) (hnz (by norm_num)) 203617 g203617 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1669 g1669 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 904) h  -- d = 904: 17 | 398581+1, 67+1
    rw [show (2:ℕ) ^ 904 = (2 ^ 200) ^ 4 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g3617 : 3617 ∈ P := S2 3617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3617 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 3617 g3617 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1048) h  -- d = 1048: 5 | 1211489+1, 19+1
    rw [show (2:ℕ) ^ 1048 = (2 ^ 200) ^ 5 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1211489 : 1211489 ∈ P := S2 1211489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1211489 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1211489 g1211489 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1304) h  -- d = 1304: 5 | 41729+1, 19+1
    rw [show (2:ℕ) ^ 1304 = (2 ^ 200) ^ 6 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g41729 : 41729 ∈ P := S2 41729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41729 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 41729 g41729 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1528) h  -- d = 1528: 17 | 398581+1, 1019+1
    rw [show (2:ℕ) ^ 1528 = (2 ^ 200) ^ 7 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g6113 : 6113 ∈ P := S2 6113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6113 (by norm_num))
    have g1019 : 1019 ∈ P := S1 1019 (by norm_num) (by norm_num) (hnz (by norm_num)) 6113 g6113 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 1019 g1019 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1832) h  -- d = 1832: 5 | 43969+1, 19+1
    rw [show (2:ℕ) ^ 1832 = (2 ^ 200) ^ 9 * 2 ^ 32 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43969 : 43969 ∈ P := S2 43969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43969 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 43969 g43969 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2872) h  -- d = 2872: 5 | 11489+1, 19+1
    rw [show (2:ℕ) ^ 2872 = (2 ^ 200) ^ 14 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11489 : 11489 ∈ P := S2 11489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11489 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11489 g11489 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2984) h  -- d = 2984: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 2984 = (2 ^ 200) ^ 14 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g23873 : 23873 ∈ P := S2 23873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23873 (by norm_num))
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 23873 g23873 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3112) h  -- d = 3112: 19 | 149377+1, 398581+1
    rw [show (2:ℕ) ^ 3112 = (2 ^ 200) ^ 15 * 2 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g149377 : 149377 ∈ P := S2 149377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 149377 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 149377 g149377 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3656) h  -- d = 3656: 5 | 65809+1, 19+1
    rw [show (2:ℕ) ^ 3656 = (2 ^ 200) ^ 18 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g131617 : 131617 ∈ P := S2 131617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 131617 (by norm_num))
    have g65809 : 65809 ∈ P := S1 65809 (by norm_num) (by norm_num) (hnz (by norm_num)) 131617 g131617 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 65809 g65809 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4696) h  -- d = 4696: 5 | 131489+1, 19+1
    rw [show (2:ℕ) ^ 4696 = (2 ^ 200) ^ 23 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g131489 : 131489 ∈ P := S2 131489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 131489 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 131489 g131489 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5912) h  -- d = 5912: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 5912 = (2 ^ 200) ^ 29 * 2 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g47297 : 47297 ∈ P := S2 47297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47297 (by norm_num))
    have g7883 : 7883 ∈ P := S1 7883 (by norm_num) (by norm_num) (hnz (by norm_num)) 47297 g47297 (by norm_num)
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 7883 g7883 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6616) h  -- d = 6616: 7 | 79393+1, 13+1
    rw [show (2:ℕ) ^ 6616 = (2 ^ 200) ^ 33 * 2 ^ 16 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g79393 : 79393 ∈ P := S2 79393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 79393 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 79393 g79393 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7624) h  -- d = 7624: 17 | 30497+1, 398581+1
    rw [show (2:ℕ) ^ 7624 = (2 ^ 200) ^ 38 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30497 : 30497 ∈ P := S2 30497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30497 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 30497 g30497 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7928) h  -- d = 7928: 5 | 19+1, 619+1
    rw [show (2:ℕ) ^ 7928 = (2 ^ 200) ^ 39 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 39 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g348833 : 348833 ∈ P := S2 348833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 348833 (by norm_num))
    have g1237 : 1237 ∈ P := S1 1237 (by norm_num) (by norm_num) (hnz (by norm_num)) 348833 g348833 (by norm_num)
    have g619 : 619 ∈ P := S1 619 (by norm_num) (by norm_num) (hnz (by norm_num)) 1237 g1237 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 619 g619 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8152) h  -- d = 8152: 17 | 398581+1, 1087+1
    rw [show (2:ℕ) ^ 8152 = (2 ^ 200) ^ 40 * 2 ^ 152 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g32609 : 32609 ∈ P := S2 32609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32609 (by norm_num))
    have g1087 : 1087 ∈ P := S1 1087 (by norm_num) (by norm_num) (hnz (by norm_num)) 32609 g32609 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 1087 g1087 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9304) h  -- d = 9304: 17 | 398581+1, 67+1
    rw [show (2:ℕ) ^ 9304 = (2 ^ 200) ^ 46 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g558241 : 558241 ∈ P := S2 558241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 558241 (by norm_num))
    have g279121 : 279121 ∈ P := S1 279121 (by norm_num) (by norm_num) (hnz (by norm_num)) 558241 g558241 (by norm_num)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 279121 g279121 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10552) h  -- d = 10552: 5 | 19+1, 359+1
    rw [show (2:ℕ) ^ 10552 = (2 ^ 200) ^ 52 * 2 ^ 152 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g7892897 : 7892897 ∈ P := S2 7892897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7892897 (by norm_num))
    have g2153 : 2153 ∈ P := S1 2153 (by norm_num) (by norm_num) (hnz (by norm_num)) 7892897 g7892897 (by norm_num)
    have g359 : 359 ∈ P := S1 359 (by norm_num) (by norm_num) (hnz (by norm_num)) 2153 g2153 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 359 g359 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10568) h  -- d = 10568: 5 | 29+1, 19+1
    rw [show (2:ℕ) ^ 10568 = (2 ^ 200) ^ 52 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g253633 : 253633 ∈ P := S2 253633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 253633 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 253633 g253633 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11624) h  -- d = 11624: 17 | 398581+1, 101+1
    rw [show (2:ℕ) ^ 11624 = (2 ^ 200) ^ 58 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g511457 : 511457 ∈ P := S2 511457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 511457 (by norm_num))
    have g85243 : 85243 ∈ P := S1 85243 (by norm_num) (by norm_num) (hnz (by norm_num)) 511457 g511457 (by norm_num)
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 85243 g85243 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12184) h  -- d = 12184: 5 | 19+1, 5119+1
    rw [show (2:ℕ) ^ 12184 = (2 ^ 200) ^ 60 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g5897057 : 5897057 ∈ P := S2 5897057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5897057 (by norm_num))
    have g982843 : 982843 ∈ P := S1 982843 (by norm_num) (by norm_num) (hnz (by norm_num)) 5897057 g5897057 (by norm_num)
    have g245711 : 245711 ∈ P := S1 245711 (by norm_num) (by norm_num) (hnz (by norm_num)) 982843 g982843 (by norm_num)
    have g5119 : 5119 ∈ P := S1 5119 (by norm_num) (by norm_num) (hnz (by norm_num)) 245711 g245711 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 5119 g5119 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14072) h  -- d = 14072: 5 | 29+1, 19+1
    rw [show (2:ℕ) ^ 14072 = (2 ^ 200) ^ 70 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 70 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g112577 : 112577 ∈ P := S2 112577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 112577 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 112577 g112577 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14312) h  -- d = 14312: 17 | 2690657+1, 398581+1
    rw [show (2:ℕ) ^ 14312 = (2 ^ 200) ^ 71 * 2 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 71 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2690657 : 2690657 ∈ P := S2 2690657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2690657 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2690657 g2690657 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14968) h  -- d = 14968: 17 | 1077697+1, 398581+1
    rw [show (2:ℕ) ^ 14968 = (2 ^ 200) ^ 74 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 74 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1077697 : 1077697 ∈ P := S2 1077697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1077697 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1077697 g1077697 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16024) h  -- d = 16024: 5 | 59+1, 19+1
    rw [show (2:ℕ) ^ 16024 = (2 ^ 200) ^ 80 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1025537 : 1025537 ∈ P := S2 1025537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1025537 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 1025537 g1025537 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem y76_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({16232, 17656, 18776, 19048, 19784, 20968, 21416, 22024, 22328, 22408, 24184, 25448, 25496, 28136, 30104, 30376, 31576, 32408, 32584, 33064, 34648, 35848, 37096, 37432, 37864} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16232) h  -- d = 16232: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 16232 = (2 ^ 200) ^ 81 * 2 ^ 32 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 81 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g324641 : 324641 ∈ P := S2 324641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 324641 (by norm_num))
    have g887 : 887 ∈ P := S1 887 (by norm_num) (by norm_num) (hnz (by norm_num)) 324641 g324641 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 887 g887 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17656) h  -- d = 17656: 5 | 29+1, 19+1
    rw [show (2:ℕ) ^ 17656 = (2 ^ 200) ^ 88 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 88 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g211873 : 211873 ∈ P := S2 211873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 211873 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 211873 g211873 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18776) h  -- d = 18776: 13 | 600833+1, 103+1
    rw [show (2:ℕ) ^ 18776 = (2 ^ 200) ^ 93 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 93 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g600833 : 600833 ∈ P := S2 600833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 600833 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 600833 g600833 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19048) h  -- d = 19048: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 19048 = (2 ^ 200) ^ 95 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 95 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g457153 : 457153 ∈ P := S2 457153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 457153 (by norm_num))
    have g228577 : 228577 ∈ P := S1 228577 (by norm_num) (by norm_num) (hnz (by norm_num)) 457153 g457153 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 228577 g228577 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19784) h  -- d = 19784: 5 | 48989+1, 19+1
    rw [show (2:ℕ) ^ 19784 = (2 ^ 200) ^ 98 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 98 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2057537 : 2057537 ∈ P := S2 2057537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2057537 (by norm_num))
    have g48989 : 48989 ∈ P := S1 48989 (by norm_num) (by norm_num) (hnz (by norm_num)) 2057537 g2057537 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 48989 g48989 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20968) h  -- d = 20968: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 20968 = (2 ^ 200) ^ 104 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 104 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g83873 : 83873 ∈ P := S2 83873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 83873 (by norm_num))
    have g1997 : 1997 ∈ P := S1 1997 (by norm_num) (by norm_num) (hnz (by norm_num)) 83873 g83873 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 1997 g1997 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21416) h  -- d = 21416: 17 | 398581+1, 5711+1
    rw [show (2:ℕ) ^ 21416 = (2 ^ 200) ^ 107 * 2 ^ 16 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 107 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g171329 : 171329 ∈ P := S2 171329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 171329 (by norm_num))
    have g5711 : 5711 ∈ P := S1 5711 (by norm_num) (by norm_num) (hnz (by norm_num)) 171329 g171329 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 5711 g5711 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22024) h  -- d = 22024: 5 | 29+1, 19+1
    rw [show (2:ℕ) ^ 22024 = (2 ^ 200) ^ 110 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 110 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g880961 : 880961 ∈ P := S2 880961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 880961 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 880961 g880961 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22328) h  -- d = 22328: 5 | 24809+1, 19+1
    rw [show (2:ℕ) ^ 22328 = (2 ^ 200) ^ 111 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 111 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g446561 : 446561 ∈ P := S2 446561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 446561 (by norm_num))
    have g24809 : 24809 ∈ P := S1 24809 (by norm_num) (by norm_num) (hnz (by norm_num)) 446561 g446561 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 24809 g24809 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22408) h  -- d = 22408: 5 | 14939+1, 19+1
    rw [show (2:ℕ) ^ 22408 = (2 ^ 200) ^ 112 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 112 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g89633 : 89633 ∈ P := S2 89633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 89633 (by norm_num))
    have g14939 : 14939 ∈ P := S1 14939 (by norm_num) (by norm_num) (hnz (by norm_num)) 89633 g89633 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 14939 g14939 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24184) h  -- d = 24184: 13 | 701+1, 103+1
    rw [show (2:ℕ) ^ 24184 = (2 ^ 200) ^ 120 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 120 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g96737 : 96737 ∈ P := S2 96737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 96737 (by norm_num))
    have g701 : 701 ∈ P := S1 701 (by norm_num) (by norm_num) (hnz (by norm_num)) 96737 g96737 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 701 g701 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25448) h  -- d = 25448: 17 | 398581+1, 1427+1
    rw [show (2:ℕ) ^ 25448 = (2 ^ 200) ^ 127 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 127 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g305377 : 305377 ∈ P := S2 305377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 305377 (by norm_num))
    have g1427 : 1427 ∈ P := S1 1427 (by norm_num) (by norm_num) (hnz (by norm_num)) 305377 g305377 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 1427 g1427 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25496) h  -- d = 25496: 19 | 509921+1, 398581+1
    rw [show (2:ℕ) ^ 25496 = (2 ^ 200) ^ 127 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 127 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g509921 : 509921 ∈ P := S2 509921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 509921 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 509921 g509921 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 28136) h  -- d = 28136: 5 | 225089+1, 19+1
    rw [show (2:ℕ) ^ 28136 = (2 ^ 200) ^ 140 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 140 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g225089 : 225089 ∈ P := S2 225089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 225089 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 225089 g225089 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30104) h  -- d = 30104: 19 | 398581+1, 151+1
    rw [show (2:ℕ) ^ 30104 = (2 ^ 200) ^ 150 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 150 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g28538593 : 28538593 ∈ P := S2 28538593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28538593 (by norm_num))
    have g9661 : 9661 ∈ P := S1 9661 (by norm_num) (by norm_num) (hnz (by norm_num)) 28538593 g28538593 (by norm_num)
    have g4831 : 4831 ∈ P := S1 4831 (by norm_num) (by norm_num) (hnz (by norm_num)) 9661 g9661 (by norm_num)
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 4831 g4831 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 151 g151 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30376) h  -- d = 30376: 17 | 364513+1, 398581+1
    rw [show (2:ℕ) ^ 30376 = (2 ^ 200) ^ 151 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 151 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g364513 : 364513 ∈ P := S2 364513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 364513 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 364513 g364513 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 31576) h  -- d = 31576: 5 | 2778689+1, 19+1
    rw [show (2:ℕ) ^ 31576 = (2 ^ 200) ^ 157 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 157 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2778689 : 2778689 ∈ P := S2 2778689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2778689 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2778689 g2778689 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 32408) h  -- d = 32408: 17 | 398581+1, 5167+1
    rw [show (2:ℕ) ^ 32408 = (2 ^ 200) ^ 162 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 162 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1425953 : 1425953 ∈ P := S2 1425953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1425953 (by norm_num))
    have g10333 : 10333 ∈ P := S1 10333 (by norm_num) (by norm_num) (hnz (by norm_num)) 1425953 g1425953 (by norm_num)
    have g5167 : 5167 ∈ P := S1 5167 (by norm_num) (by norm_num) (hnz (by norm_num)) 10333 g10333 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 5167 g5167 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 32584) h  -- d = 32584: 13 | 130337+1, 103+1
    rw [show (2:ℕ) ^ 32584 = (2 ^ 200) ^ 162 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 162 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g130337 : 130337 ∈ P := S2 130337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 130337 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 130337 g130337 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 33064) h  -- d = 33064: 17 | 398581+1, 67+1
    rw [show (2:ℕ) ^ 33064 = (2 ^ 200) ^ 165 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 165 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g132257 : 132257 ∈ P := S2 132257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 132257 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 132257 g132257 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34648) h  -- d = 34648: 7 | 41+1, 13+1
    rw [show (2:ℕ) ^ 34648 = (2 ^ 200) ^ 173 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 173 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4296353 : 4296353 ∈ P := S2 4296353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4296353 (by norm_num))
    have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 4296353 g4296353 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35848) h  -- d = 35848: 5 | 7026209+1, 19+1
    rw [show (2:ℕ) ^ 35848 = (2 ^ 200) ^ 179 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 179 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7026209 : 7026209 ∈ P := S2 7026209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7026209 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7026209 g7026209 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37096) h  -- d = 37096: 17 | 38431457+1, 398581+1
    rw [show (2:ℕ) ^ 37096 = (2 ^ 200) ^ 185 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 185 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g38431457 : 38431457 ∈ P := S2 38431457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38431457 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 38431457 g38431457 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37432) h  -- d = 37432: 5 | 149729+1, 19+1
    rw [show (2:ℕ) ^ 37432 = (2 ^ 200) ^ 187 * 2 ^ 32 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 187 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g149729 : 149729 ∈ P := S2 149729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 149729 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149729 g149729 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37864) h  -- d = 37864: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 37864 = (2 ^ 200) ^ 189 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 189 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g3786401 : 3786401 ∈ P := S2 3786401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3786401 (by norm_num))
    have g20357 : 20357 ∈ P := S1 20357 (by norm_num) (by norm_num) (hnz (by norm_num)) 3786401 g3786401 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 20357 g20357 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)

theorem y76_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({39752, 39784, 51784, 51848, 52456, 52552, 52856, 53224, 53512, 53528, 53608, 53864, 54088, 54328, 54344, 54584, 54632, 54664, 54728, 54952, 54968, 55064, 55288, 55768, 55928} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39752) h  -- d = 39752: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 39752 = (2 ^ 200) ^ 198 * 2 ^ 152 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 198 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19876001 : 19876001 ∈ P := S2 19876001 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19876001 (by norm_num))
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 19876001 g19876001 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39784) h  -- d = 39784: 5 | 19+1, 79+1
    rw [show (2:ℕ) ^ 39784 = (2 ^ 200) ^ 198 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 198 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g9707297 : 9707297 ∈ P := S2 9707297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9707297 (by norm_num))
    have g1617883 : 1617883 ∈ P := S1 1617883 (by norm_num) (by norm_num) (hnz (by norm_num)) 9707297 g9707297 (by norm_num)
    have g631 : 631 ∈ P := S1 631 (by norm_num) (by norm_num) (hnz (by norm_num)) 1617883 g1617883 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 631 g631 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51784) h  -- d = 51784: 5 | 229+1, 19+1
    rw [show (2:ℕ) ^ 51784 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 2 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 2 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g38734433 : 38734433 ∈ P := S2 38734433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38734433 (by norm_num))
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 38734433 g38734433 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 229 g229 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51848) h  -- d = 51848: 43 | 257+1, 14724833+1
    rw [show (2:ℕ) ^ 51848 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 3 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 3 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g14724833 : 14724833 ∈ P := S2 14724833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14724833 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 14724833 g14724833 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52456) h  -- d = 52456: 5 | 89+1, 419+1
    rw [show (2:ℕ) ^ 52456 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15736801 : 15736801 ∈ P := S2 15736801 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15736801 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 15736801 g15736801 (by norm_num)
    have g419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 15736801 g15736801 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 419 g419 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52552) h  -- d = 52552: 7^2 | 210209+1
    rw [show (2:ℕ) ^ 52552 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g210209 : 210209 ∈ P := S2 210209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 210209 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 210209 g210209 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52856) h  -- d = 52856: 5 | 7459+1, 19+1
    rw [show (2:ℕ) ^ 52856 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 8 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 8 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6131297 : 6131297 ∈ P := S2 6131297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6131297 (by norm_num))
    have g7459 : 7459 ∈ P := S1 7459 (by norm_num) (by norm_num) (hnz (by norm_num)) 6131297 g6131297 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7459 g7459 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 53224) h  -- d = 53224: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 53224 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g212897 : 212897 ∈ P := S2 212897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 212897 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 212897 g212897 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 53512) h  -- d = 53512: 7 | 5779297+1, 13+1
    rw [show (2:ℕ) ^ 53512 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 11 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 11 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5779297 : 5779297 ∈ P := S2 5779297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5779297 (by norm_num))
    have g4495009 : 4495009 ∈ P := S2 4495009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4495009 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 4495009 g4495009 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 5779297 g5779297 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 53528) h  -- d = 53528: 19 | 398581+1, 113+1
    rw [show (2:ℕ) ^ 53528 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 11 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 11 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1070561 : 1070561 ∈ P := S2 1070561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1070561 (by norm_num))
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 1070561 g1070561 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 113 g113 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 53608) h  -- d = 53608: 5^2 | 24445249+1
    rw [show (2:ℕ) ^ 53608 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 12 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 12 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24445249 : 24445249 ∈ P := S2 24445249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24445249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 24445249 g24445249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 53864) h  -- d = 53864: 5 | 179+1, 19+1
    rw [show (2:ℕ) ^ 53864 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 13 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 13 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1292737 : 1292737 ∈ P := S2 1292737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1292737 (by norm_num))
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 1292737 g1292737 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 179 g179 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 54088) h  -- d = 54088: 7 | 865409+1, 13+1
    rw [show (2:ℕ) ^ 54088 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 14 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 14 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g865409 : 865409 ∈ P := S2 865409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 865409 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 865409 g865409 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 865409 g865409 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 54328) h  -- d = 54328: 5 | 19+1, 3019+1
    rw [show (2:ℕ) ^ 54328 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 15 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 15 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g217313 : 217313 ∈ P := S2 217313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 217313 (by norm_num))
    have g12073 : 12073 ∈ P := S1 12073 (by norm_num) (by norm_num) (hnz (by norm_num)) 217313 g217313 (by norm_num)
    have g6037 : 6037 ∈ P := S1 6037 (by norm_num) (by norm_num) (hnz (by norm_num)) 12073 g12073 (by norm_num)
    have g3019 : 3019 ∈ P := S1 3019 (by norm_num) (by norm_num) (hnz (by norm_num)) 6037 g6037 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 3019 g3019 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 54344) h  -- d = 54344: 7^2 | 1739009+1
    rw [show (2:ℕ) ^ 54344 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 15 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 15 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1739009 : 1739009 ∈ P := S2 1739009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1739009 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1739009 g1739009 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 54584) h  -- d = 54584: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 54584 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 16 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 16 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g436673 : 436673 ∈ P := S2 436673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 436673 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 436673 g436673 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 54632) h  -- d = 54632: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 54632 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g2622337 : 2622337 ∈ P := S2 2622337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2622337 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 2622337 g2622337 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 54664) h  -- d = 54664: 11 | 218657+1, 43+1
    rw [show (2:ℕ) ^ 54664 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g218657 : 218657 ∈ P := S2 218657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 218657 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 218657 g218657 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 54728) h  -- d = 54728: 5 | 8009+1, 19+1
    rw [show (2:ℕ) ^ 54728 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g656737 : 656737 ∈ P := S2 656737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 656737 (by norm_num))
    have g8009 : 8009 ∈ P := S1 8009 (by norm_num) (by norm_num) (hnz (by norm_num)) 656737 g656737 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8009 g8009 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 54952) h  -- d = 54952: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 54952 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 18 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 18 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g14727137 : 14727137 ∈ P := S2 14727137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14727137 (by norm_num))
    have g2454523 : 2454523 ∈ P := S1 2454523 (by norm_num) (by norm_num) (hnz (by norm_num)) 14727137 g14727137 (by norm_num)
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 2454523 g2454523 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 54968) h  -- d = 54968: 5^2 | 1978849+1
    rw [show (2:ℕ) ^ 54968 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 18 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 18 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1978849 : 1978849 ∈ P := S2 1978849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1978849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1978849 g1978849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 55064) h  -- d = 55064: 5 | 19+1, 379+1
    rw [show (2:ℕ) ^ 55064 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 19 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 19 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g37663777 : 37663777 ∈ P := S2 37663777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37663777 (by norm_num))
    have g757 : 757 ∈ P := S1 757 (by norm_num) (by norm_num) (hnz (by norm_num)) 37663777 g37663777 (by norm_num)
    have g379 : 379 ∈ P := S1 379 (by norm_num) (by norm_num) (hnz (by norm_num)) 757 g757 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 379 g379 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 55288) h  -- d = 55288: 7 | 8846081+1, 13+1
    rw [show (2:ℕ) ^ 55288 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 20 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 20 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8846081 : 8846081 ∈ P := S2 8846081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8846081 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 8846081 g8846081 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 55768) h  -- d = 55768: 5 | 3529+1, 5689+1
    rw [show (2:ℕ) ^ 55768 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 22 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 22 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g40152961 : 40152961 ∈ P := S2 40152961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40152961 (by norm_num))
    have g3529 : 3529 ∈ P := S1 3529 (by norm_num) (by norm_num) (hnz (by norm_num)) 40152961 g40152961 (by norm_num)
    have g5689 : 5689 ∈ P := S1 5689 (by norm_num) (by norm_num) (hnz (by norm_num)) 40152961 g40152961 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3529 g3529 5689 g5689 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 55928) h  -- d = 55928: 17 | 398581+1, 67+1
    rw [show (2:ℕ) ^ 55928 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 23 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 23 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g16778401 : 16778401 ∈ P := S2 16778401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16778401 (by norm_num))
    have g8389201 : 8389201 ∈ P := S1 8389201 (by norm_num) (by norm_num) (hnz (by norm_num)) 16778401 g16778401 (by norm_num)
    have g4194601 : 4194601 ∈ P := S1 4194601 (by norm_num) (by norm_num) (hnz (by norm_num)) 8389201 g8389201 (by norm_num)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 4194601 g4194601 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)

theorem y76_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({56008, 56104, 56152, 56344, 56456, 56552, 56968, 57416, 58568, 58664, 58936, 59288, 60296, 60328, 60616, 60664, 60712, 60856, 61112, 61736, 62312, 62344, 62584, 62728, 62984} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56008) h  -- d = 56008: 17 | 6272897+1, 398581+1
    rw [show (2:ℕ) ^ 56008 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 24 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 24 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6272897 : 6272897 ∈ P := S2 6272897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6272897 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 6272897 g6272897 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56104) h  -- d = 56104: 11 | 43+1, 373+1
    rw [show (2:ℕ) ^ 56104 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 24 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 24 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g1570913 : 1570913 ∈ P := S2 1570913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1570913 (by norm_num))
    have g9697 : 9697 ∈ P := S1 9697 (by norm_num) (by norm_num) (hnz (by norm_num)) 1570913 g1570913 (by norm_num)
    have g373 : 373 ∈ P := S1 373 (by norm_num) (by norm_num) (hnz (by norm_num)) 9697 g9697 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 373 g373 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56152) h  -- d = 56152: 11 | 10331969+1, 43+1
    rw [show (2:ℕ) ^ 56152 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 24 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 24 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10331969 : 10331969 ∈ P := S2 10331969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10331969 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 10331969 g10331969 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56344) h  -- d = 56344: 7 | 676129+1, 13+1
    rw [show (2:ℕ) ^ 56344 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 25 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 25 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g676129 : 676129 ∈ P := S2 676129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 676129 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 676129 g676129 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 676129 g676129 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56456) h  -- d = 56456: 7^2 | 677473+1
    rw [show (2:ℕ) ^ 56456 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 26 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 26 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g677473 : 677473 ∈ P := S2 677473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 677473 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 677473 g677473 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56552) h  -- d = 56552: 11 | 43+1, 213641+1
    rw [show (2:ℕ) ^ 56552 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 26 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 26 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g3845537 : 3845537 ∈ P := S2 3845537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3845537 (by norm_num))
    have g213641 : 213641 ∈ P := S1 213641 (by norm_num) (by norm_num) (hnz (by norm_num)) 3845537 g3845537 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 213641 g213641 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56968) h  -- d = 56968: 7 | 41+1, 13+1
    rw [show (2:ℕ) ^ 56968 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 28 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 28 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g227873 : 227873 ∈ P := S2 227873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 227873 (by norm_num))
    have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 227873 g227873 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
    have g233 : 233 ∈ P := S1 233 (by norm_num) (by norm_num) (hnz (by norm_num)) 227873 g227873 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 233 g233 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 57416) h  -- d = 57416: 5 | 3904289+1, 19+1
    rw [show (2:ℕ) ^ 57416 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 31 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 31 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3904289 : 3904289 ∈ P := S2 3904289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3904289 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3904289 g3904289 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58568) h  -- d = 58568: 11^2 | 2903+1
    rw [show (2:ℕ) ^ 58568 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 36 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 36 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4685441 : 4685441 ∈ P := S2 4685441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4685441 (by norm_num))
    have g2903 : 2903 ∈ P := S1 2903 (by norm_num) (by norm_num) (hnz (by norm_num)) 4685441 g4685441 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2903 g2903 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58664) h  -- d = 58664: 19 | 1407937+1, 398581+1
    rw [show (2:ℕ) ^ 58664 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 37 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 37 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1407937 : 1407937 ∈ P := S2 1407937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1407937 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1407937 g1407937 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58936) h  -- d = 58936: 19 | 10136993+1, 398581+1
    rw [show (2:ℕ) ^ 58936 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 38 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 38 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10136993 : 10136993 ∈ P := S2 10136993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10136993 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 10136993 g10136993 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 59288) h  -- d = 59288: 17 | 398581+1, 271+1
    rw [show (2:ℕ) ^ 59288 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 40 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 40 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g4743041 : 4743041 ∈ P := S2 4743041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4743041 (by norm_num))
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 4743041 g4743041 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 271 g271 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 60296) h  -- d = 60296: 11 | 43+1, 19381+1
    rw [show (2:ℕ) ^ 60296 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 45 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 45 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g2170657 : 2170657 ∈ P := S2 2170657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2170657 (by norm_num))
    have g155047 : 155047 ∈ P := S1 155047 (by norm_num) (by norm_num) (hnz (by norm_num)) 2170657 g2170657 (by norm_num)
    have g19381 : 19381 ∈ P := S1 19381 (by norm_num) (by norm_num) (hnz (by norm_num)) 155047 g155047 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 19381 g19381 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 60328) h  -- d = 60328: 19 | 398581+1, 911+1
    rw [show (2:ℕ) ^ 60328 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 45 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 45 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g24131201 : 24131201 ∈ P := S2 24131201 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24131201 (by norm_num))
    have g4021867 : 4021867 ∈ P := S1 4021867 (by norm_num) (by norm_num) (hnz (by norm_num)) 24131201 g24131201 (by norm_num)
    have g1005467 : 1005467 ∈ P := S1 1005467 (by norm_num) (by norm_num) (hnz (by norm_num)) 4021867 g4021867 (by norm_num)
    have g3643 : 3643 ∈ P := S1 3643 (by norm_num) (by norm_num) (hnz (by norm_num)) 1005467 g1005467 (by norm_num)
    have g911 : 911 ∈ P := S1 911 (by norm_num) (by norm_num) (hnz (by norm_num)) 3643 g3643 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 911 g911 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 60616) h  -- d = 60616: 19 | 7273921+1, 398581+1
    rw [show (2:ℕ) ^ 60616 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 47 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 47 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7273921 : 7273921 ∈ P := S2 7273921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7273921 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 7273921 g7273921 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 60664) h  -- d = 60664: 5 | 9827569+1, 19+1
    rw [show (2:ℕ) ^ 60664 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 47 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 47 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19655137 : 19655137 ∈ P := S2 19655137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19655137 (by norm_num))
    have g9827569 : 9827569 ∈ P := S1 9827569 (by norm_num) (by norm_num) (hnz (by norm_num)) 19655137 g19655137 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 9827569 g9827569 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 60712) h  -- d = 60712: 17 | 398581+1, 38011+1
    rw [show (2:ℕ) ^ 60712 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 47 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 47 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g8742529 : 8742529 ∈ P := S2 8742529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8742529 (by norm_num))
    have g38011 : 38011 ∈ P := S1 38011 (by norm_num) (by norm_num) (hnz (by norm_num)) 8742529 g8742529 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 38011 g38011 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 60856) h  -- d = 60856: 5 | 2921089+1, 59+1
    rw [show (2:ℕ) ^ 60856 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 48 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 48 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2921089 : 2921089 ∈ P := S2 2921089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2921089 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 2921089 g2921089 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2921089 g2921089 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 61112) h  -- d = 61112: 5 | 19+1, 79+1
    rw [show (2:ℕ) ^ 61112 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 49 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 49 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g488897 : 488897 ∈ P := S2 488897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 488897 (by norm_num))
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 488897 g488897 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 61736) h  -- d = 61736: 5^2 | 4198049+1
    rw [show (2:ℕ) ^ 61736 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 52 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 52 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4198049 : 4198049 ∈ P := S2 4198049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4198049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4198049 g4198049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62312) h  -- d = 62312: 17 | 1495489+1, 398581+1
    rw [show (2:ℕ) ^ 62312 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 55 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 55 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1495489 : 1495489 ∈ P := S2 1495489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1495489 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1495489 g1495489 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62344) h  -- d = 62344: 5 | 10723169+1, 89+1
    rw [show (2:ℕ) ^ 62344 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 55 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 55 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10723169 : 10723169 ∈ P := S2 10723169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10723169 (by norm_num))
    have g249377 : 249377 ∈ P := S2 249377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 249377 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 249377 g249377 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 10723169 g10723169 89 g89 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62584) h  -- d = 62584: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 62584 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 56 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 56 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g6258401 : 6258401 ∈ P := S2 6258401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6258401 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 6258401 g6258401 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62728) h  -- d = 62728: 5^2 | 27449+1
    rw [show (2:ℕ) ^ 62728 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 57 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 57 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39142273 : 39142273 ∈ P := S2 39142273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39142273 (by norm_num))
    have g27449 : 27449 ∈ P := S1 27449 (by norm_num) (by norm_num) (hnz (by norm_num)) 39142273 g39142273 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 27449 g27449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62984) h  -- d = 62984: 11 | 755809+1, 43+1
    rw [show (2:ℕ) ^ 62984 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 58 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 58 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g755809 : 755809 ∈ P := S2 755809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 755809 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 755809 g755809 43 g43 (by norm_num) (by norm_num)) (by norm_num)

theorem y76_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({63064, 63592, 63608, 63704, 64024, 64072, 64088, 64312, 64744, 64984, 65368, 65752, 66152, 66328, 67432, 67688, 68344, 68504, 68648, 68776, 68792, 68872, 68984, 69128, 69304} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 63064) h  -- d = 63064: 7 | 11351521+1, 13+1
    rw [show (2:ℕ) ^ 63064 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 59 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 59 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11351521 : 11351521 ∈ P := S2 11351521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11351521 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 11351521 g11351521 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 11351521 g11351521 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 63592) h  -- d = 63592: 17^2 | 3052417+1
    rw [show (2:ℕ) ^ 63592 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 61 * 2 ^ 192 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 61 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3052417 : 3052417 ∈ P := S2 3052417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3052417 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 3052417 g3052417 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 63608) h  -- d = 63608: 5 | 15011489+1, 19+1
    rw [show (2:ℕ) ^ 63608 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 62 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 62 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15011489 : 15011489 ∈ P := S2 15011489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15011489 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 15011489 g15011489 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 63704) h  -- d = 63704: 5 | 5860769+1, 195359+1
    rw [show (2:ℕ) ^ 63704 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 62 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 62 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5860769 : 5860769 ∈ P := S2 5860769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5860769 (by norm_num))
    have g195359 : 195359 ∈ P := S1 195359 (by norm_num) (by norm_num) (hnz (by norm_num)) 5860769 g5860769 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5860769 g5860769 195359 g195359 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 64024) h  -- d = 64024: 17 | 398581+1, 271+1
    rw [show (2:ℕ) ^ 64024 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 64 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 64 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g13060897 : 13060897 ∈ P := S2 13060897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13060897 (by norm_num))
    have g12983 : 12983 ∈ P := S1 12983 (by norm_num) (by norm_num) (hnz (by norm_num)) 13060897 g13060897 (by norm_num)
    have g541 : 541 ∈ P := S1 541 (by norm_num) (by norm_num) (hnz (by norm_num)) 12983 g12983 (by norm_num)
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 541 g541 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 271 g271 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 64072) h  -- d = 64072: 13^2 | 1025153+1
    rw [show (2:ℕ) ^ 64072 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 64 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 64 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1025153 : 1025153 ∈ P := S2 1025153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1025153 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1025153 g1025153 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 64088) h  -- d = 64088: 5 | 229+1, 4229+1
    rw [show (2:ℕ) ^ 64088 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 64 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 64 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17431937 : 17431937 ∈ P := S2 17431937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17431937 (by norm_num))
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 17431937 g17431937 (by norm_num)
    have g4229 : 4229 ∈ P := S1 4229 (by norm_num) (by norm_num) (hnz (by norm_num)) 17431937 g17431937 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 229 g229 4229 g4229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 64312) h  -- d = 64312: 5^2 | 257249+1
    rw [show (2:ℕ) ^ 64312 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 65 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 65 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257249 : 257249 ∈ P := S2 257249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 257249 g257249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 64744) h  -- d = 64744: 257 | 2^64744+1, 11653921+1
    rw [show (2:ℕ) ^ 64744 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 67 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 67 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11653921 : 11653921 ∈ P := S2 11653921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11653921 (by norm_num))
    exact S4 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num)) 11653921 g11653921 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 64984) h  -- d = 64984: 7^2 | 5718593+1
    rw [show (2:ℕ) ^ 64984 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 68 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 68 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5718593 : 5718593 ∈ P := S2 5718593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5718593 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 5718593 g5718593 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 65368) h  -- d = 65368: 17 | 398581+1, 5883121+1
    rw [show (2:ℕ) ^ 65368 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 70 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 70 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g11766241 : 11766241 ∈ P := S2 11766241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11766241 (by norm_num))
    have g5883121 : 5883121 ∈ P := S1 5883121 (by norm_num) (by norm_num) (hnz (by norm_num)) 11766241 g11766241 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 5883121 g5883121 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 65752) h  -- d = 65752: 11 | 263009+1, 43+1
    rw [show (2:ℕ) ^ 65752 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 72 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 72 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g263009 : 263009 ∈ P := S2 263009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 263009 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 263009 g263009 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 66152) h  -- d = 66152: 17^2 | 1323041+1
    rw [show (2:ℕ) ^ 66152 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 74 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 74 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1323041 : 1323041 ∈ P := S2 1323041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1323041 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1323041 g1323041 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 66328) h  -- d = 66328: 7 | 265313+1, 13+1
    rw [show (2:ℕ) ^ 66328 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 75 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 75 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g265313 : 265313 ∈ P := S2 265313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 265313 (by norm_num))
    have g6317 : 6317 ∈ P := S1 6317 (by norm_num) (by norm_num) (hnz (by norm_num)) 265313 g265313 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 6317 g6317 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 265313 g265313 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 67432) h  -- d = 67432: 7 | 2697281+1, 223+1
    rw [show (2:ℕ) ^ 67432 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 81 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 81 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2697281 : 2697281 ∈ P := S2 2697281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2697281 (by norm_num))
    have g21407 : 21407 ∈ P := S1 21407 (by norm_num) (by norm_num) (hnz (by norm_num)) 2697281 g2697281 (by norm_num)
    have g223 : 223 ∈ P := S1 223 (by norm_num) (by norm_num) (hnz (by norm_num)) 21407 g21407 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2697281 g2697281 223 g223 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 67688) h  -- d = 67688: 43 | 257+1, 38183+1
    rw [show (2:ℕ) ^ 67688 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 82 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 82 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g2978273 : 2978273 ∈ P := S2 2978273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2978273 (by norm_num))
    have g38183 : 38183 ∈ P := S1 38183 (by norm_num) (by norm_num) (hnz (by norm_num)) 2978273 g2978273 (by norm_num)
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 38183 g38183 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 68344) h  -- d = 68344: 5 | 820129+1, 29+1
    rw [show (2:ℕ) ^ 68344 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 85 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 85 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g820129 : 820129 ∈ P := S2 820129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 820129 (by norm_num))
    have g5740897 : 5740897 ∈ P := S2 5740897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5740897 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 5740897 g5740897 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 820129 g820129 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 68504) h  -- d = 68504: 5^2 | 822049+1
    rw [show (2:ℕ) ^ 68504 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 86 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 86 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g822049 : 822049 ∈ P := S2 822049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 822049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 822049 g822049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 68648) h  -- d = 68648: 11 | 27733793+1, 43+1
    rw [show (2:ℕ) ^ 68648 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 87 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 87 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27733793 : 27733793 ∈ P := S2 27733793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27733793 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 27733793 g27733793 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 68776) h  -- d = 68776: 17 | 2751041+1, 398581+1
    rw [show (2:ℕ) ^ 68776 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 87 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 87 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2751041 : 2751041 ∈ P := S2 2751041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2751041 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2751041 g2751041 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 68792) h  -- d = 68792: 17 | 12382561+1, 398581+1
    rw [show (2:ℕ) ^ 68792 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 87 * 2 ^ 192 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 87 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12382561 : 12382561 ∈ P := S2 12382561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12382561 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 12382561 g12382561 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 68872) h  -- d = 68872: 5 | 275489+1, 19+1
    rw [show (2:ℕ) ^ 68872 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 88 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 88 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g275489 : 275489 ∈ P := S2 275489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 275489 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 275489 g275489 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 68984) h  -- d = 68984: 5^2 | 76649+1
    rw [show (2:ℕ) ^ 68984 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 88 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 88 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1379681 : 1379681 ∈ P := S2 1379681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1379681 (by norm_num))
    have g76649 : 76649 ∈ P := S1 76649 (by norm_num) (by norm_num) (hnz (by norm_num)) 1379681 g1379681 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 76649 g76649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 69128) h  -- d = 69128: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 69128 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 89 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 89 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g10507457 : 10507457 ∈ P := S2 10507457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10507457 (by norm_num))
    have g5857 : 5857 ∈ P := S1 5857 (by norm_num) (by norm_num) (hnz (by norm_num)) 10507457 g10507457 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 5857 g5857 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 69304) h  -- d = 69304: 17 | 398581+1, 15401+1
    rw [show (2:ℕ) ^ 69304 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 90 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 90 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g277217 : 277217 ∈ P := S2 277217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 277217 (by norm_num))
    have g15401 : 15401 ∈ P := S1 15401 (by norm_num) (by norm_num) (hnz (by norm_num)) 277217 g277217 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 15401 g15401 (by norm_num) (by norm_num)) (by norm_num)

theorem y76_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({69512, 69656, 70264, 70568, 70808, 70888, 70936, 71432, 71464, 71608, 71752, 72104, 72136, 72232, 72344, 72392, 72872, 73016, 73064, 73096, 73592, 73768, 73816, 73928, 74056} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 69512) h  -- d = 69512: 5 | 3058529+1, 79+1
    rw [show (2:ℕ) ^ 69512 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 91 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 91 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3058529 : 3058529 ∈ P := S2 3058529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3058529 (by norm_num))
    have g1390241 : 1390241 ∈ P := S2 1390241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1390241 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 1390241 g1390241 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3058529 g3058529 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 69656) h  -- d = 69656: 11 | 4179361+1, 43+1
    rw [show (2:ℕ) ^ 69656 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 92 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 92 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4179361 : 4179361 ∈ P := S2 4179361 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4179361 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 4179361 g4179361 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 70264) h  -- d = 70264: 7^2 | 10399073+1
    rw [show (2:ℕ) ^ 70264 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 95 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 95 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10399073 : 10399073 ∈ P := S2 10399073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10399073 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 10399073 g10399073 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 70568) h  -- d = 70568: 17 | 398581+1, 101+1
    rw [show (2:ℕ) ^ 70568 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 96 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 96 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g12419969 : 12419969 ∈ P := S2 12419969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12419969 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 12419969 g12419969 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 70808) h  -- d = 70808: 19 | 398581+1, 4027+1
    rw [show (2:ℕ) ^ 70808 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 98 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 98 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1699393 : 1699393 ∈ P := S2 1699393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1699393 (by norm_num))
    have g4027 : 4027 ∈ P := S1 4027 (by norm_num) (by norm_num) (hnz (by norm_num)) 1699393 g1699393 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 4027 g4027 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 70888) h  -- d = 70888: 5 | 59+1, 89+1
    rw [show (2:ℕ) ^ 70888 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 98 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 98 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g283553 : 283553 ∈ P := S2 283553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 283553 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 283553 g283553 (by norm_num)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 283553 g283553 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 89 g89 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 70936) h  -- d = 70936: 17 | 398581+1, 14551+1
    rw [show (2:ℕ) ^ 70936 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 98 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 98 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1134977 : 1134977 ∈ P := S2 1134977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1134977 (by norm_num))
    have g14551 : 14551 ∈ P := S1 14551 (by norm_num) (by norm_num) (hnz (by norm_num)) 1134977 g1134977 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 14551 g14551 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 71432) h  -- d = 71432: 19 | 1714369+1, 398581+1
    rw [show (2:ℕ) ^ 71432 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 101 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 101 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1714369 : 1714369 ∈ P := S2 1714369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1714369 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1714369 g1714369 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 71464) h  -- d = 71464: 5^2 | 260999+1
    rw [show (2:ℕ) ^ 71464 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 101 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 101 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12005953 : 12005953 ∈ P := S2 12005953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12005953 (by norm_num))
    have g260999 : 260999 ∈ P := S1 260999 (by norm_num) (by norm_num) (hnz (by norm_num)) 12005953 g12005953 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 260999 g260999 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 71608) h  -- d = 71608: 11 | 859297+1, 43+1
    rw [show (2:ℕ) ^ 71608 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 102 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 102 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g859297 : 859297 ∈ P := S2 859297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 859297 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 859297 g859297 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 71752) h  -- d = 71752: 13 | 2131+1, 103+1
    rw [show (2:ℕ) ^ 71752 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 102 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 102 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24395681 : 24395681 ∈ P := S2 24395681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24395681 (by norm_num))
    have g4065947 : 4065947 ∈ P := S1 4065947 (by norm_num) (by norm_num) (hnz (by norm_num)) 24395681 g24395681 (by norm_num)
    have g2131 : 2131 ∈ P := S1 2131 (by norm_num) (by norm_num) (hnz (by norm_num)) 4065947 g4065947 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2131 g2131 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72104) h  -- d = 72104: 11 | 43+1, 75239+1
    rw [show (2:ℕ) ^ 72104 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 104 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 104 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g3460993 : 3460993 ∈ P := S2 3460993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3460993 (by norm_num))
    have g75239 : 75239 ∈ P := S1 75239 (by norm_num) (by norm_num) (hnz (by norm_num)) 3460993 g3460993 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 75239 g75239 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72136) h  -- d = 72136: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 72136 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 104 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 104 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1154177 : 1154177 ∈ P := S2 1154177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1154177 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 1154177 g1154177 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72232) h  -- d = 72232: 29^2 | 24558881+1
    rw [show (2:ℕ) ^ 72232 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 105 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 105 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24558881 : 24558881 ∈ P := S2 24558881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24558881 (by norm_num))
    exact S6 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 24558881 g24558881 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72344) h  -- d = 72344: 5 | 79+1, 19+1
    rw [show (2:ℕ) ^ 72344 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 105 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 105 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23439457 : 23439457 ∈ P := S2 23439457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23439457 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 23439457 g23439457 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72392) h  -- d = 72392: 17 | 36485569+1, 398581+1
    rw [show (2:ℕ) ^ 72392 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 105 * 2 ^ 192 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 105 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36485569 : 36485569 ∈ P := S2 36485569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36485569 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 36485569 g36485569 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72872) h  -- d = 72872: 19 | 12242497+1, 398581+1
    rw [show (2:ℕ) ^ 72872 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 108 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 108 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12242497 : 12242497 ∈ P := S2 12242497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12242497 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 12242497 g12242497 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 73016) h  -- d = 73016: 11 | 876193+1, 43+1
    rw [show (2:ℕ) ^ 73016 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 109 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 109 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g876193 : 876193 ∈ P := S2 876193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 876193 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 876193 g876193 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 73064) h  -- d = 73064: 43 | 257+1, 876769+1
    rw [show (2:ℕ) ^ 73064 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 109 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 109 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g876769 : 876769 ∈ P := S2 876769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 876769 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 876769 g876769 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 73096) h  -- d = 73096: 5 | 19+1, 1009+1
    rw [show (2:ℕ) ^ 73096 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 109 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 109 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g11695361 : 11695361 ∈ P := S2 11695361 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11695361 (by norm_num))
    have g12107 : 12107 ∈ P := S1 12107 (by norm_num) (by norm_num) (hnz (by norm_num)) 11695361 g11695361 (by norm_num)
    have g1009 : 1009 ∈ P := S1 1009 (by norm_num) (by norm_num) (hnz (by norm_num)) 12107 g12107 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 1009 g1009 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 73592) h  -- d = 73592: 5 | 1766209+1, 239+1
    rw [show (2:ℕ) ^ 73592 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 111 * 2 ^ 192 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 111 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1766209 : 1766209 ∈ P := S2 1766209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1766209 (by norm_num))
    have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 1766209 g1766209 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1766209 g1766209 239 g239 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 73768) h  -- d = 73768: 7 | 13+1, 1191637+1
    rw [show (2:ℕ) ^ 73768 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 112 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 112 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30982561 : 30982561 ∈ P := S2 30982561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30982561 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 30982561 g30982561 (by norm_num)
    have g1191637 : 1191637 ∈ P := S1 1191637 (by norm_num) (by norm_num) (hnz (by norm_num)) 30982561 g30982561 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 1191637 g1191637 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 73816) h  -- d = 73816: 7 | 885793+1, 13+1
    rw [show (2:ℕ) ^ 73816 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 113 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 113 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g885793 : 885793 ∈ P := S2 885793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 885793 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 885793 g885793 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 885793 g885793 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 73928) h  -- d = 73928: 7 | 13+1, 13901+1
    rw [show (2:ℕ) ^ 73928 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 113 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 113 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3252833 : 3252833 ∈ P := S2 3252833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3252833 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3252833 g3252833 (by norm_num)
    have g13901 : 13901 ∈ P := S1 13901 (by norm_num) (by norm_num) (hnz (by norm_num)) 3252833 g3252833 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 13901 g13901 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 74056) h  -- d = 74056: 11 | 43+1, 373+1
    rw [show (2:ℕ) ^ 74056 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 114 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 114 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g3554689 : 3554689 ∈ P := S2 3554689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3554689 (by norm_num))
    have g373 : 373 ∈ P := S1 373 (by norm_num) (by norm_num) (hnz (by norm_num)) 3554689 g3554689 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 373 g373 (by norm_num) (by norm_num)) (by norm_num)

theorem y76_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({74264, 74344, 74488, 74968, 75016, 75176, 75352, 75448, 75496, 75736, 75832, 75928, 75976, 76408, 76696, 76744, 76984, 77032, 77432, 77512, 77752, 77912, 78296, 78536, 79208} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 74264) h  -- d = 74264: 5^2 | 24655649+1
    rw [show (2:ℕ) ^ 74264 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 115 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 115 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24655649 : 24655649 ∈ P := S2 24655649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24655649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 24655649 g24655649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 74344) h  -- d = 74344: 17 | 398581+1, 5507+1
    rw [show (2:ℕ) ^ 74344 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 115 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 115 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g297377 : 297377 ∈ P := S2 297377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 297377 (by norm_num))
    have g5507 : 5507 ∈ P := S1 5507 (by norm_num) (by norm_num) (hnz (by norm_num)) 297377 g297377 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 5507 g5507 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 74488) h  -- d = 74488: 5 | 19+1, 89+1
    rw [show (2:ℕ) ^ 74488 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 116 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 116 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g297953 : 297953 ∈ P := S2 297953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 297953 (by norm_num))
    have g16553 : 16553 ∈ P := S1 16553 (by norm_num) (by norm_num) (hnz (by norm_num)) 297953 g297953 (by norm_num)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 16553 g16553 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 89 g89 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 74968) h  -- d = 74968: 11 | 9296033+1, 43+1
    rw [show (2:ℕ) ^ 74968 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 118 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 118 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9296033 : 9296033 ∈ P := S2 9296033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9296033 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 9296033 g9296033 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 75016) h  -- d = 75016: 7 | 13+1, 2393+1
    rw [show (2:ℕ) ^ 75016 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 119 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 119 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23705057 : 23705057 ∈ P := S2 23705057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23705057 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 23705057 g23705057 (by norm_num)
    have g2393 : 2393 ∈ P := S1 2393 (by norm_num) (by norm_num) (hnz (by norm_num)) 23705057 g23705057 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 2393 g2393 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 75176) h  -- d = 75176: 5^2 | 149+1
    rw [show (2:ℕ) ^ 75176 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 119 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 119 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8119009 : 8119009 ∈ P := S2 8119009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8119009 (by norm_num))
    have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 8119009 g8119009 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 75352) h  -- d = 75352: 17 | 301409+1, 398581+1
    rw [show (2:ℕ) ^ 75352 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 120 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 120 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g301409 : 301409 ∈ P := S2 301409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 301409 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 301409 g301409 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 75448) h  -- d = 75448: 5 | 179+1, 19+1
    rw [show (2:ℕ) ^ 75448 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 121 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 121 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g301793 : 301793 ∈ P := S2 301793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 301793 (by norm_num))
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 301793 g301793 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 179 g179 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 75496) h  -- d = 75496: 17 | 398581+1, 3523147+1
    rw [show (2:ℕ) ^ 75496 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 121 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 121 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g21138881 : 21138881 ∈ P := S2 21138881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21138881 (by norm_num))
    have g3523147 : 3523147 ∈ P := S1 3523147 (by norm_num) (by norm_num) (hnz (by norm_num)) 21138881 g21138881 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 3523147 g3523147 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 75736) h  -- d = 75736: 13^2 | 1013+1
    rw [show (2:ℕ) ^ 75736 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 122 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 122 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3938273 : 3938273 ∈ P := S2 3938273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3938273 (by norm_num))
    have g72931 : 72931 ∈ P := S1 72931 (by norm_num) (by norm_num) (hnz (by norm_num)) 3938273 g3938273 (by norm_num)
    have g18233 : 18233 ∈ P := S1 18233 (by norm_num) (by norm_num) (hnz (by norm_num)) 72931 g72931 (by norm_num)
    have g1013 : 1013 ∈ P := S1 1013 (by norm_num) (by norm_num) (hnz (by norm_num)) 18233 g18233 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1013 g1013 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 75832) h  -- d = 75832: 5 | 6369889+1, 439+1
    rw [show (2:ℕ) ^ 75832 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 123 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 123 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6369889 : 6369889 ∈ P := S2 6369889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6369889 (by norm_num))
    have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 6369889 g6369889 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6369889 g6369889 439 g439 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 75928) h  -- d = 75928: 5 | 359+1, 19+1
    rw [show (2:ℕ) ^ 75928 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 123 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 123 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g303713 : 303713 ∈ P := S2 303713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 303713 (by norm_num))
    have g359 : 359 ∈ P := S1 359 (by norm_num) (by norm_num) (hnz (by norm_num)) 303713 g303713 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 359 g359 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 75976) h  -- d = 75976: 5 | 19+1, 42209+1
    rw [show (2:ℕ) ^ 75976 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 123 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 123 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g3039041 : 3039041 ∈ P := S2 3039041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3039041 (by norm_num))
    have g506507 : 506507 ∈ P := S1 506507 (by norm_num) (by norm_num) (hnz (by norm_num)) 3039041 g3039041 (by norm_num)
    have g42209 : 42209 ∈ P := S1 42209 (by norm_num) (by norm_num) (hnz (by norm_num)) 506507 g506507 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 42209 g42209 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 76408) h  -- d = 76408: 19 | 305633+1, 398581+1
    rw [show (2:ℕ) ^ 76408 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 126 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 126 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g305633 : 305633 ∈ P := S2 305633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 305633 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 305633 g305633 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 76696) h  -- d = 76696: 17 | 398581+1, 5813+1
    rw [show (2:ℕ) ^ 76696 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 127 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 127 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g15032417 : 15032417 ∈ P := S2 15032417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15032417 (by norm_num))
    have g5813 : 5813 ∈ P := S1 5813 (by norm_num) (by norm_num) (hnz (by norm_num)) 15032417 g15032417 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 5813 g5813 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 76744) h  -- d = 76744: 11 | 3990689+1, 43+1
    rw [show (2:ℕ) ^ 76744 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 127 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 127 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3990689 : 3990689 ∈ P := S2 3990689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3990689 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3990689 g3990689 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 76984) h  -- d = 76984: 17 | 398581+1, 82483+1
    rw [show (2:ℕ) ^ 76984 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 128 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 128 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g9238081 : 9238081 ∈ P := S2 9238081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9238081 (by norm_num))
    have g659863 : 659863 ∈ P := S1 659863 (by norm_num) (by norm_num) (hnz (by norm_num)) 9238081 g9238081 (by norm_num)
    have g82483 : 82483 ∈ P := S1 82483 (by norm_num) (by norm_num) (hnz (by norm_num)) 659863 g659863 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 82483 g82483 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 77032) h  -- d = 77032: 5 | 308129+1, 19+1
    rw [show (2:ℕ) ^ 77032 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 129 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 129 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g308129 : 308129 ∈ P := S2 308129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 308129 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 308129 g308129 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 77432) h  -- d = 77432: 11 | 2787553+1, 36857633+1
    rw [show (2:ℕ) ^ 77432 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 131 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 131 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2787553 : 2787553 ∈ P := S2 2787553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2787553 (by norm_num))
    have g36857633 : 36857633 ∈ P := S2 36857633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36857633 (by norm_num))
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2787553 g2787553 36857633 g36857633 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 77512) h  -- d = 77512: 5^2 | 310049+1
    rw [show (2:ℕ) ^ 77512 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 131 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 131 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g310049 : 310049 ∈ P := S2 310049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 310049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 310049 g310049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 77752) h  -- d = 77752: 5^2 | 1866049+1
    rw [show (2:ℕ) ^ 77752 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 132 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 132 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1866049 : 1866049 ∈ P := S2 1866049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1866049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1866049 g1866049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 77912) h  -- d = 77912: 5^2 | 31476449+1
    rw [show (2:ℕ) ^ 77912 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 133 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 133 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g31476449 : 31476449 ∈ P := S2 31476449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31476449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 31476449 g31476449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 78296) h  -- d = 78296: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 78296 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 135 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 135 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g7203233 : 7203233 ∈ P := S2 7203233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7203233 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 7203233 g7203233 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 78536) h  -- d = 78536: 5 | 628289+1, 179+1
    rw [show (2:ℕ) ^ 78536 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 136 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 136 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g628289 : 628289 ∈ P := S2 628289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 628289 (by norm_num))
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 628289 g628289 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 628289 g628289 179 g179 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 79208) h  -- d = 79208: 7 | 20663+1, 41+1
    rw [show (2:ℕ) ^ 79208 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 140 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 140 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g950497 : 950497 ∈ P := S2 950497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 950497 (by norm_num))
    have g20663 : 20663 ∈ P := S1 20663 (by norm_num) (by norm_num) (hnz (by norm_num)) 950497 g950497 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 20663 g20663 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 20663 g20663 41 g41 (by norm_num) (by norm_num)) (by norm_num)

theorem y76_c7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({79432, 80264, 80488, 80632, 80824, 80888, 81112, 81128, 81304, 81688, 82024, 82136, 82184, 82424, 82504, 82664, 82696, 83128, 83464, 83624, 83672, 84232, 84328, 84712, 84776} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 79432) h  -- d = 79432: 5^2 | 5083649+1
    rw [show (2:ℕ) ^ 79432 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 141 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 141 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5083649 : 5083649 ∈ P := S2 5083649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5083649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5083649 g5083649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 80264) h  -- d = 80264: 11 | 642113+1, 43+1
    rw [show (2:ℕ) ^ 80264 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 145 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 145 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g642113 : 642113 ∈ P := S2 642113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 642113 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 642113 g642113 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 80488) h  -- d = 80488: 43 | 257+1, 25112257+1
    rw [show (2:ℕ) ^ 80488 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 146 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 146 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g25112257 : 25112257 ∈ P := S2 25112257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25112257 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 25112257 g25112257 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 80632) h  -- d = 80632: 7 | 21609377+1, 41+1
    rw [show (2:ℕ) ^ 80632 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 147 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 147 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21609377 : 21609377 ∈ P := S2 21609377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21609377 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 21609377 g21609377 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 21609377 g21609377 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 80824) h  -- d = 80824: 5 | 969889+1, 96989+1
    rw [show (2:ℕ) ^ 80824 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 148 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 148 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g969889 : 969889 ∈ P := S2 969889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 969889 (by norm_num))
    have g96989 : 96989 ∈ P := S1 96989 (by norm_num) (by norm_num) (hnz (by norm_num)) 969889 g969889 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 969889 g969889 96989 g96989 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 80888) h  -- d = 80888: 5 | 5338609+1, 19+1
    rw [show (2:ℕ) ^ 80888 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 148 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 148 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10677217 : 10677217 ∈ P := S2 10677217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10677217 (by norm_num))
    have g5338609 : 5338609 ∈ P := S1 5338609 (by norm_num) (by norm_num) (hnz (by norm_num)) 10677217 g10677217 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5338609 g5338609 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 81112) h  -- d = 81112: 5^2 | 324449+1
    rw [show (2:ℕ) ^ 81112 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 149 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 149 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g324449 : 324449 ∈ P := S2 324449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 324449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 324449 g324449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 81128) h  -- d = 81128: 5 | 486769+1, 19+1
    rw [show (2:ℕ) ^ 81128 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 149 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 149 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g973537 : 973537 ∈ P := S2 973537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 973537 (by norm_num))
    have g486769 : 486769 ∈ P := S1 486769 (by norm_num) (by norm_num) (hnz (by norm_num)) 973537 g973537 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 486769 g486769 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 81304) h  -- d = 81304: 17 | 398581+1, 67+1
    rw [show (2:ℕ) ^ 81304 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 150 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 150 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g325217 : 325217 ∈ P := S2 325217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 325217 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 325217 g325217 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 81688) h  -- d = 81688: 5^2 | 149+1
    rw [show (2:ℕ) ^ 81688 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 152 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 152 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19605121 : 19605121 ∈ P := S2 19605121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19605121 (by norm_num))
    have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 19605121 g19605121 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 82024) h  -- d = 82024: 5 | 5309+1, 19+1
    rw [show (2:ℕ) ^ 82024 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 154 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 154 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3280961 : 3280961 ∈ P := S2 3280961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3280961 (by norm_num))
    have g5309 : 5309 ∈ P := S1 5309 (by norm_num) (by norm_num) (hnz (by norm_num)) 3280961 g3280961 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5309 g5309 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 82136) h  -- d = 82136: 7^2 | 657089+1
    rw [show (2:ℕ) ^ 82136 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 154 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 154 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g657089 : 657089 ∈ P := S2 657089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 657089 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 657089 g657089 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 82184) h  -- d = 82184: 19 | 398581+1, 3571+1
    rw [show (2:ℕ) ^ 82184 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 154 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 154 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g11505761 : 11505761 ∈ P := S2 11505761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11505761 (by norm_num))
    have g3571 : 3571 ∈ P := S1 3571 (by norm_num) (by norm_num) (hnz (by norm_num)) 11505761 g11505761 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 3571 g3571 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 82424) h  -- d = 82424: 5 | 269+1, 19+1
    rw [show (2:ℕ) ^ 82424 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 156 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 156 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3626657 : 3626657 ∈ P := S2 3626657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3626657 (by norm_num))
    have g269 : 269 ∈ P := S1 269 (by norm_num) (by norm_num) (hnz (by norm_num)) 3626657 g3626657 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 269 g269 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 82504) h  -- d = 82504: 19 | 9900481+1, 398581+1
    rw [show (2:ℕ) ^ 82504 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 156 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 156 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9900481 : 9900481 ∈ P := S2 9900481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9900481 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 9900481 g9900481 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 82664) h  -- d = 82664: 5 | 7605089+1, 229+1
    rw [show (2:ℕ) ^ 82664 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 157 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 157 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7605089 : 7605089 ∈ P := S2 7605089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7605089 (by norm_num))
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 7605089 g7605089 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7605089 g7605089 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 82696) h  -- d = 82696: 7 | 9923521+1, 251+1
    rw [show (2:ℕ) ^ 82696 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 157 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 157 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9923521 : 9923521 ∈ P := S2 9923521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9923521 (by norm_num))
    have g708823 : 708823 ∈ P := S1 708823 (by norm_num) (by norm_num) (hnz (by norm_num)) 9923521 g9923521 (by norm_num)
    have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 708823 g708823 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 9923521 g9923521 251 g251 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 83128) h  -- d = 83128: 7^2 | 332513+1
    rw [show (2:ℕ) ^ 83128 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 159 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 159 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g332513 : 332513 ∈ P := S2 332513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 332513 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 332513 g332513 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 83464) h  -- d = 83464: 5 | 1001569+1, 19+1
    rw [show (2:ℕ) ^ 83464 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 161 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 161 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1001569 : 1001569 ∈ P := S2 1001569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1001569 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1001569 g1001569 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 83624) h  -- d = 83624: 5 | 19+1, 35839+1
    rw [show (2:ℕ) ^ 83624 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 162 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 162 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g4013953 : 4013953 ∈ P := S2 4013953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4013953 (by norm_num))
    have g286711 : 286711 ∈ P := S1 286711 (by norm_num) (by norm_num) (hnz (by norm_num)) 4013953 g4013953 (by norm_num)
    have g35839 : 35839 ∈ P := S1 35839 (by norm_num) (by norm_num) (hnz (by norm_num)) 286711 g286711 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 35839 g35839 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 83672) h  -- d = 83672: 7 | 41+1, 83+1
    rw [show (2:ℕ) ^ 83672 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 162 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 162 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19077217 : 19077217 ∈ P := S2 19077217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19077217 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 19077217 g19077217 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 19077217 g19077217 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 84232) h  -- d = 84232: 11 | 336929+1, 43+1
    rw [show (2:ℕ) ^ 84232 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 165 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 165 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g336929 : 336929 ∈ P := S2 336929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 336929 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 336929 g336929 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 84328) h  -- d = 84328: 17 | 337313+1, 398581+1
    rw [show (2:ℕ) ^ 84328 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 165 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 165 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g337313 : 337313 ∈ P := S2 337313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 337313 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 337313 g337313 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 84712) h  -- d = 84712: 17 | 8471201+1, 398581+1
    rw [show (2:ℕ) ^ 84712 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 167 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 167 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8471201 : 8471201 ∈ P := S2 8471201 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8471201 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 8471201 g8471201 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 84776) h  -- d = 84776: 13^2 | 5086561+1
    rw [show (2:ℕ) ^ 84776 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 167 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 167 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5086561 : 5086561 ∈ P := S2 5086561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5086561 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 5086561 g5086561 (by norm_num)

theorem y76_c8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({85048, 85208, 85432, 86824, 87064, 87112, 87272, 87496, 87512, 87848, 88024, 88216, 88552, 88696, 88936, 89192, 89288, 89944} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 85048) h  -- d = 85048: 11^2 | 50093+1
    rw [show (2:ℕ) ^ 85048 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 169 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 169 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30957473 : 30957473 ∈ P := S2 30957473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30957473 (by norm_num))
    have g50093 : 50093 ∈ P := S1 50093 (by norm_num) (by norm_num) (hnz (by norm_num)) 30957473 g30957473 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 50093 g50093 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 85208) h  -- d = 85208: 13 | 233+1, 103+1
    rw [show (2:ℕ) ^ 85208 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 170 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 170 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1704161 : 1704161 ∈ P := S2 1704161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1704161 (by norm_num))
    have g233 : 233 ∈ P := S1 233 (by norm_num) (by norm_num) (hnz (by norm_num)) 1704161 g1704161 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 233 g233 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 85432) h  -- d = 85432: 5 | 341729+1, 19+1
    rw [show (2:ℕ) ^ 85432 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 171 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 171 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g341729 : 341729 ∈ P := S2 341729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 341729 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 341729 g341729 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 86824) h  -- d = 86824: 43 | 257+1, 1041889+1
    rw [show (2:ℕ) ^ 86824 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 178 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 178 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g1041889 : 1041889 ∈ P := S2 1041889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1041889 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 1041889 g1041889 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 87064) h  -- d = 87064: 5 | 19+1, 266029+1
    rw [show (2:ℕ) ^ 87064 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 179 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 179 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g19154081 : 19154081 ∈ P := S2 19154081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19154081 (by norm_num))
    have g3192347 : 3192347 ∈ P := S1 3192347 (by norm_num) (by norm_num) (hnz (by norm_num)) 19154081 g19154081 (by norm_num)
    have g266029 : 266029 ∈ P := S1 266029 (by norm_num) (by norm_num) (hnz (by norm_num)) 3192347 g3192347 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 266029 g266029 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 87112) h  -- d = 87112: 19 | 398581+1, 227+1
    rw [show (2:ℕ) ^ 87112 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 179 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 179 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g29618081 : 29618081 ∈ P := S2 29618081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29618081 (by norm_num))
    have g1361 : 1361 ∈ P := S1 1361 (by norm_num) (by norm_num) (hnz (by norm_num)) 29618081 g29618081 (by norm_num)
    have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 1361 g1361 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 227 g227 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 87272) h  -- d = 87272: 5 | 19+1, 4139+1
    rw [show (2:ℕ) ^ 87272 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 180 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 180 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g12218081 : 12218081 ∈ P := S2 12218081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12218081 (by norm_num))
    have g49667 : 49667 ∈ P := S1 49667 (by norm_num) (by norm_num) (hnz (by norm_num)) 12218081 g12218081 (by norm_num)
    have g4139 : 4139 ∈ P := S1 4139 (by norm_num) (by norm_num) (hnz (by norm_num)) 49667 g49667 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 4139 g4139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 87496) h  -- d = 87496: 17 | 1049953+1, 398581+1
    rw [show (2:ℕ) ^ 87496 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 181 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 181 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1049953 : 1049953 ∈ P := S2 1049953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1049953 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1049953 g1049953 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 87512) h  -- d = 87512: 11 | 43+1, 373+1
    rw [show (2:ℕ) ^ 87512 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 181 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 181 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g21002881 : 21002881 ∈ P := S2 21002881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21002881 (by norm_num))
    have g10501441 : 10501441 ∈ P := S1 10501441 (by norm_num) (by norm_num) (hnz (by norm_num)) 21002881 g21002881 (by norm_num)
    have g373 : 373 ∈ P := S1 373 (by norm_num) (by norm_num) (hnz (by norm_num)) 10501441 g10501441 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 373 g373 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 87848) h  -- d = 87848: 11 | 26003009+1, 43+1
    rw [show (2:ℕ) ^ 87848 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 183 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 183 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26003009 : 26003009 ∈ P := S2 26003009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26003009 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 26003009 g26003009 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 88024) h  -- d = 88024: 5 | 19+1, 79+1
    rw [show (2:ℕ) ^ 88024 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 184 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 184 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g352097 : 352097 ∈ P := S2 352097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 352097 (by norm_num))
    have g631 : 631 ∈ P := S1 631 (by norm_num) (by norm_num) (hnz (by norm_num)) 352097 g352097 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 631 g631 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 88216) h  -- d = 88216: 19 | 3528641+1, 398581+1
    rw [show (2:ℕ) ^ 88216 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 185 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 185 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3528641 : 3528641 ∈ P := S2 3528641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3528641 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 3528641 g3528641 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 88552) h  -- d = 88552: 5 | 354209+1, 19+1
    rw [show (2:ℕ) ^ 88552 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 186 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 186 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g354209 : 354209 ∈ P := S2 354209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 354209 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 354209 g354209 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 88696) h  -- d = 88696: 7^2 | 1419137+1
    rw [show (2:ℕ) ^ 88696 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 187 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 187 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1419137 : 1419137 ∈ P := S2 1419137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1419137 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1419137 g1419137 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 88936) h  -- d = 88936: 19 | 398581+1, 84701+1
    rw [show (2:ℕ) ^ 88936 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 188 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 188 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g3557441 : 3557441 ∈ P := S2 3557441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3557441 (by norm_num))
    have g84701 : 84701 ∈ P := S1 84701 (by norm_num) (by norm_num) (hnz (by norm_num)) 3557441 g3557441 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 84701 g84701 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 89192) h  -- d = 89192: 5^2 | 3924449+1
    rw [show (2:ℕ) ^ 89192 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 189 * 2 ^ 192 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 189 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3924449 : 3924449 ∈ P := S2 3924449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3924449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3924449 g3924449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 89288) h  -- d = 89288: 5 | 2539+1, 19+1
    rw [show (2:ℕ) ^ 89288 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 190 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 190 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1071457 : 1071457 ∈ P := S2 1071457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1071457 (by norm_num))
    have g2539 : 2539 ∈ P := S1 2539 (by norm_num) (by norm_num) (hnz (by norm_num)) 1071457 g1071457 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2539 g2539 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 89944) h  -- d = 89944: 17 | 1079329+1, 398581+1
    rw [show (2:ℕ) ^ 89944 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 193 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 193 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1079329 : 1079329 ∈ P := S2 1079329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1079329 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1079329 g1079329 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)

theorem y76_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ (({808, 904, 1048, 1304, 1528, 1832, 2872, 2984, 3112, 3656, 4696, 5912, 6616, 7624, 7928, 8152, 9304, 10552, 10568, 11624, 12184, 14072, 14312, 14968, 16024} : Finset ℕ) ∪
      ({16232, 17656, 18776, 19048, 19784, 20968, 21416, 22024, 22328, 22408, 24184, 25448, 25496, 28136, 30104, 30376, 31576, 32408, 32584, 33064, 34648, 35848, 37096, 37432, 37864} : Finset ℕ) ∪
      ({39752, 39784, 51784, 51848, 52456, 52552, 52856, 53224, 53512, 53528, 53608, 53864, 54088, 54328, 54344, 54584, 54632, 54664, 54728, 54952, 54968, 55064, 55288, 55768, 55928} : Finset ℕ) ∪
      ({56008, 56104, 56152, 56344, 56456, 56552, 56968, 57416, 58568, 58664, 58936, 59288, 60296, 60328, 60616, 60664, 60712, 60856, 61112, 61736, 62312, 62344, 62584, 62728, 62984} : Finset ℕ) ∪
      ({63064, 63592, 63608, 63704, 64024, 64072, 64088, 64312, 64744, 64984, 65368, 65752, 66152, 66328, 67432, 67688, 68344, 68504, 68648, 68776, 68792, 68872, 68984, 69128, 69304} : Finset ℕ) ∪
      ({69512, 69656, 70264, 70568, 70808, 70888, 70936, 71432, 71464, 71608, 71752, 72104, 72136, 72232, 72344, 72392, 72872, 73016, 73064, 73096, 73592, 73768, 73816, 73928, 74056} : Finset ℕ) ∪
      ({74264, 74344, 74488, 74968, 75016, 75176, 75352, 75448, 75496, 75736, 75832, 75928, 75976, 76408, 76696, 76744, 76984, 77032, 77432, 77512, 77752, 77912, 78296, 78536, 79208} : Finset ℕ) ∪
      ({79432, 80264, 80488, 80632, 80824, 80888, 81112, 81128, 81304, 81688, 82024, 82136, 82184, 82424, 82504, 82664, 82696, 83128, 83464, 83624, 83672, 84232, 84328, 84712, 84776} : Finset ℕ) ∪
      ({85048, 85208, 85432, 86824, 87064, 87112, 87272, 87496, 87512, 87848, 88024, 88216, 88552, 88696, 88936, 89192, 89288, 89944} : Finset ℕ)),
      m % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · exact y76_c0 hP h3P E d h
  · exact y76_c1 hP h3P E d h
  · exact y76_c2 hP h3P E d h
  · exact y76_c3 hP h3P E d h
  · exact y76_c4 hP h3P E d h
  · exact y76_c5 hP h3P E d h
  · exact y76_c6 hP h3P E d h
  · exact y76_c7 hP h3P E d h
  · exact y76_c8 hP h3P E d h

-- Section 2. The step.
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he b2 b3 hf b5 b6 _ => ?_⟩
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
  have t1 := y76_sieve hP h3P E
  rw [ha] at t1
  have hsub : ∀ k ∈ ({101, 113, 131, 163, 191, 229, 359, 373, 389, 457, 587, 739, 827, 953, 991, 1019, 1163, 1319, 1321, 1453, 1523, 1759, 1789, 1871, 2003, 2029, 2207, 2347, 2381, 2473, 2621, 2677, 2753, 2791, 2801, 3023, 3181, 3187, 3517, 3763} ∪
      {3797, 3947, 4051, 4073, 4133, 4331, 4481, 4637, 4679, 4733, 4969, 4973, 6473, 6481, 6557, 6569, 6607, 6653, 6689, 6691, 6701, 6733, 6761, 6791, 6793, 6823, 6829, 6833, 6841, 6869, 6871, 6883, 6911, 6971, 6991, 7001, 7013, 7019, 7043, 7057} ∪
      {7069, 7121, 7177, 7321, 7333, 7367, 7411, 7537, 7541, 7577, 7583, 7589, 7607, 7639, 7717, 7789, 7793, 7823, 7841, 7873, 7883, 7949, 7951, 7963, 8003, 8009, 8011, 8039, 8093, 8123, 8171, 8219, 8269, 8291, 8429, 8461, 8543, 8563, 8581, 8597} ∪
      {8599, 8609, 8623, 8641, 8663, 8689, 8707, 8783, 8821, 8851, 8861, 8867, 8929, 8933, 8951, 8969, 9013, 9017, 9029, 9043, 9049, 9109, 9127, 9133, 9137, 9199, 9221, 9227, 9241, 9257, 9283, 9293, 9311, 9371, 9377, 9397, 9419, 9431, 9437, 9467} ∪
      {9479, 9491, 9497, 9551, 9587, 9593, 9623, 9629, 9679, 9689, 9719, 9739, 9787, 9817, 9901, 9929, 10033, 10061, 10079, 10103, 10111, 10139, 10141, 10163, 10211, 10253, 10267, 10273, 10303, 10313, 10333, 10337, 10391, 10433, 10453, 10459, 10529, 10541, 10589, 10597} ∪
      {10631, 10651, 10679, 10853, 10883, 10889, 10909, 10937, 10939, 10981, 11003, 11027, 11069, 11087, 11117, 11149, 11161, 11243} : Finset ℕ),
      8 * k ∈ (({808, 904, 1048, 1304, 1528, 1832, 2872, 2984, 3112, 3656, 4696, 5912, 6616, 7624, 7928, 8152, 9304, 10552, 10568, 11624, 12184, 14072, 14312, 14968, 16024} : Finset ℕ) ∪
      ({16232, 17656, 18776, 19048, 19784, 20968, 21416, 22024, 22328, 22408, 24184, 25448, 25496, 28136, 30104, 30376, 31576, 32408, 32584, 33064, 34648, 35848, 37096, 37432, 37864} : Finset ℕ) ∪
      ({39752, 39784, 51784, 51848, 52456, 52552, 52856, 53224, 53512, 53528, 53608, 53864, 54088, 54328, 54344, 54584, 54632, 54664, 54728, 54952, 54968, 55064, 55288, 55768, 55928} : Finset ℕ) ∪
      ({56008, 56104, 56152, 56344, 56456, 56552, 56968, 57416, 58568, 58664, 58936, 59288, 60296, 60328, 60616, 60664, 60712, 60856, 61112, 61736, 62312, 62344, 62584, 62728, 62984} : Finset ℕ) ∪
      ({63064, 63592, 63608, 63704, 64024, 64072, 64088, 64312, 64744, 64984, 65368, 65752, 66152, 66328, 67432, 67688, 68344, 68504, 68648, 68776, 68792, 68872, 68984, 69128, 69304} : Finset ℕ) ∪
      ({69512, 69656, 70264, 70568, 70808, 70888, 70936, 71432, 71464, 71608, 71752, 72104, 72136, 72232, 72344, 72392, 72872, 73016, 73064, 73096, 73592, 73768, 73816, 73928, 74056} : Finset ℕ) ∪
      ({74264, 74344, 74488, 74968, 75016, 75176, 75352, 75448, 75496, 75736, 75832, 75928, 75976, 76408, 76696, 76744, 76984, 77032, 77432, 77512, 77752, 77912, 78296, 78536, 79208} : Finset ℕ) ∪
      ({79432, 80264, 80488, 80632, 80824, 80888, 81112, 81128, 81304, 81688, 82024, 82136, 82184, 82424, 82504, 82664, 82696, 83128, 83464, 83624, 83672, 84232, 84328, 84712, 84776} : Finset ℕ) ∪
      ({85048, 85208, 85432, 86824, 87064, 87112, 87272, 87496, 87512, 87848, 88024, 88216, 88552, 88696, 88936, 89192, 89288, 89944} : Finset ℕ)) := by decide +kernel
  have hK : ∀ k ∈ ({101, 113, 131, 163, 191, 229, 359, 373, 389, 457, 587, 739, 827, 953, 991, 1019, 1163, 1319, 1321, 1453, 1523, 1759, 1789, 1871, 2003, 2029, 2207, 2347, 2381, 2473, 2621, 2677, 2753, 2791, 2801, 3023, 3181, 3187, 3517, 3763} ∪
      {3797, 3947, 4051, 4073, 4133, 4331, 4481, 4637, 4679, 4733, 4969, 4973, 6473, 6481, 6557, 6569, 6607, 6653, 6689, 6691, 6701, 6733, 6761, 6791, 6793, 6823, 6829, 6833, 6841, 6869, 6871, 6883, 6911, 6971, 6991, 7001, 7013, 7019, 7043, 7057} ∪
      {7069, 7121, 7177, 7321, 7333, 7367, 7411, 7537, 7541, 7577, 7583, 7589, 7607, 7639, 7717, 7789, 7793, 7823, 7841, 7873, 7883, 7949, 7951, 7963, 8003, 8009, 8011, 8039, 8093, 8123, 8171, 8219, 8269, 8291, 8429, 8461, 8543, 8563, 8581, 8597} ∪
      {8599, 8609, 8623, 8641, 8663, 8689, 8707, 8783, 8821, 8851, 8861, 8867, 8929, 8933, 8951, 8969, 9013, 9017, 9029, 9043, 9049, 9109, 9127, 9133, 9137, 9199, 9221, 9227, 9241, 9257, 9283, 9293, 9311, 9371, 9377, 9397, 9419, 9431, 9437, 9467} ∪
      {9479, 9491, 9497, 9551, 9587, 9593, 9623, 9629, 9679, 9689, 9719, 9739, 9787, 9817, 9901, 9929, 10033, 10061, 10079, 10103, 10111, 10139, 10141, 10163, 10211, 10253, 10267, 10273, 10303, 10313, 10333, 10337, 10391, 10433, 10453, 10459, 10529, 10541, 10589, 10597} ∪
      {10631, 10651, 10679, 10853, 10883, 10889, 10909, 10937, 10939, 10981, 11003, 11027, 11069, 11087, 11117, 11149, 11161, 11243} : Finset ℕ),
      padicValNat 2 n % (16 * k) ≠ 8 * k := fun k hk => by
    have := t1 _ (hsub k hk)
    rwa [show 2 * (8 * k) = 16 * k by ring] at this
  by_cases hc : padicValNat 2 n % 944 = 472
  · exact (h1 n h hiff he b2 b3 hf hc hK b5 b6).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 hf hc hK b5 b6).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
