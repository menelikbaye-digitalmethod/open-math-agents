import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 13, a = padicValNat 2 n = 8 mod 16, a >= 262, and a avoids the classes excluded there)
-- by whether a = padicValNat 2 n is an odd multiple of 568 (the smallest class d = 8 mod 16 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^13 + 1) prod (p + 1) = 2^(a+1) 3^13 prod p over the simple primes p.
-- Since a = 8 mod 16, only classes d = 8 mod 16 matter. The new classes d = 8k beyond the parent's range
-- 400 are listed as k in the hypotheses below (a mod 16k <> 8k).
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   gbb6a1c2_sieve: a is no odd multiple of any of 199 new values d = 8 mod 16, 145736 <= d <= 201464,
--   none of them an odd multiple of a class d <= 400 excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^13 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in a prime with two sources (153), a prime dividing both 2^d+1 and some p+1 (5), a square dividing some p+1 (41).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the new classes give every k listed (checked by decide +kernel), then the case split.
--
-- H1 (OPEN): a mod 1136 = 568.   H2 (OPEN): a mod 1136 <> 568.
-- Both keep all parent conditions except the parent's list of k (classes 8k up to 145624), which is dropped
-- to make room: those classes follow from the other conditions by the parent file's sieve (va1_sieve),
-- so a proof of H1 or H2 can recover them with no hypothesis. The new classes below are disjoint from them.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 main

-- H1: a is bounded when a mod 1136 = 568.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 1136 = 568 →
    (∀ k ∈ ({18217, 18269, 18353, 18427, 18461, 18467, 18503, 18517, 18553, 18583, 18587, 18593, 18719, 18727, 18743, 18757, 18769, 18793, 18899, 18919, 19043, 19079, 19121, 19181, 19211, 19213, 19231, 19267, 19319, 19381, 19387, 19421, 19429, 19451, 19477, 19541, 19543, 19553, 19559, 19603} ∪
      {19637, 19699, 19709, 19727, 19739, 19753, 19759, 19763, 19793, 19801, 19843, 19883, 19891, 19919, 19949, 19951, 19973, 19991, 20047, 20093, 20129, 20143, 20231, 20233, 20323, 20341, 20347, 20393, 20411, 20431, 20521, 20543, 20549, 20591, 20641, 20681, 20693, 20707, 20747, 20759} ∪
      {20773, 20803, 20807, 20929, 21023, 21031, 21059, 21061, 21121, 21227, 21251, 21319, 21401, 21407, 21419, 21433, 21503, 21523, 21557, 21559, 21577, 21611, 21613, 21751, 21767, 21787, 21821, 21839, 21893, 21943, 21961, 22013, 22031, 22037, 22063, 22073, 22091, 22093, 22229, 22247} ∪
      {22259, 22327, 22343, 22361, 22409, 22441, 22447, 22483, 22499, 22531, 22571, 22613, 22699, 22703, 22709, 22717, 22727, 22783, 22849, 22853, 22877, 22901, 22943, 22963, 22993, 23011, 23017, 23027, 23059, 23143, 23173, 23189, 23213, 23267, 23339, 23371, 23417, 23447, 23489, 23563} ∪
      {23599, 23663, 23743, 23747, 23761, 23767, 23801, 23819, 23873, 23893, 23909, 23929, 23971, 23977, 24019, 24103, 24121, 24137, 24329, 24337, 24413, 24419, 24473, 24533, 24671, 24779, 24809, 24821, 24841, 24851, 24907, 24943, 24967, 24977, 25031, 25037, 25057, 25169, 25183} : Finset ℕ),
      padicValNat 2 n % (16 * k) ≠ 8 * k) →
    padicValNat 2 n % 976 ≠ 488 →
    padicValNat 2 n % 944 = 472 →
    padicValNat 2 n % 48 = 40 →
    padicValNat 2 n % 848 ≠ 424 →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 1136 <> 568.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 1136 ≠ 568 →
    (∀ k ∈ ({18217, 18269, 18353, 18427, 18461, 18467, 18503, 18517, 18553, 18583, 18587, 18593, 18719, 18727, 18743, 18757, 18769, 18793, 18899, 18919, 19043, 19079, 19121, 19181, 19211, 19213, 19231, 19267, 19319, 19381, 19387, 19421, 19429, 19451, 19477, 19541, 19543, 19553, 19559, 19603} ∪
      {19637, 19699, 19709, 19727, 19739, 19753, 19759, 19763, 19793, 19801, 19843, 19883, 19891, 19919, 19949, 19951, 19973, 19991, 20047, 20093, 20129, 20143, 20231, 20233, 20323, 20341, 20347, 20393, 20411, 20431, 20521, 20543, 20549, 20591, 20641, 20681, 20693, 20707, 20747, 20759} ∪
      {20773, 20803, 20807, 20929, 21023, 21031, 21059, 21061, 21121, 21227, 21251, 21319, 21401, 21407, 21419, 21433, 21503, 21523, 21557, 21559, 21577, 21611, 21613, 21751, 21767, 21787, 21821, 21839, 21893, 21943, 21961, 22013, 22031, 22037, 22063, 22073, 22091, 22093, 22229, 22247} ∪
      {22259, 22327, 22343, 22361, 22409, 22441, 22447, 22483, 22499, 22531, 22571, 22613, 22699, 22703, 22709, 22717, 22727, 22783, 22849, 22853, 22877, 22901, 22943, 22963, 22993, 23011, 23017, 23027, 23059, 23143, 23173, 23189, 23213, 23267, 23339, 23371, 23417, 23447, 23489, 23563} ∪
      {23599, 23663, 23743, 23747, 23761, 23767, 23801, 23819, 23873, 23893, 23909, 23929, 23971, 23977, 24019, 24103, 24121, 24137, 24329, 24337, 24413, 24419, 24473, 24533, 24671, 24779, 24809, 24821, 24841, 24851, 24907, 24943, 24967, 24977, 25031, 25037, 25057, 25169, 25183} : Finset ℕ),
      padicValNat 2 n % (16 * k) ≠ 8 * k) →
    padicValNat 2 n % 976 ≠ 488 →
    padicValNat 2 n % 944 = 472 →
    padicValNat 2 n % 48 = 40 →
    padicValNat 2 n % 848 ≠ 424 →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem gbb6a1c2_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({145736, 146152, 146824, 147416, 147688, 147736, 148024, 148136, 148424, 148664, 148696, 148744, 149752, 149816, 149944, 150056, 150152, 150344, 151192, 151352, 152344, 152632, 152968, 153448, 153688} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 145736) h  -- d = 145736: 11 | 1165889+1, 43+1
    rw [show (2:ℕ) ^ 145736 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 216 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 216 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1165889 : 1165889 ∈ P := S2 1165889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1165889 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1165889 g1165889 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 146152) h  -- d = 146152: 5^2 | 1499+1
    rw [show (2:ℕ) ^ 146152 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 218 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 218 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g584609 : 584609 ∈ P := S2 584609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 584609 (by norm_num))
    have g1499 : 1499 ∈ P := S1 1499 (by norm_num) (by norm_num) (hnz (by norm_num)) 584609 g584609 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1499 g1499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 146824) h  -- d = 146824: 5 | 19+1, 2719+1
    rw [show (2:ℕ) ^ 146824 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 222 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 222 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g587297 : 587297 ∈ P := S2 587297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 587297 (by norm_num))
    have g97883 : 97883 ∈ P := S1 97883 (by norm_num) (by norm_num) (hnz (by norm_num)) 587297 g587297 (by norm_num)
    have g2719 : 2719 ∈ P := S1 2719 (by norm_num) (by norm_num) (hnz (by norm_num)) 97883 g97883 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 2719 g2719 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 147416) h  -- d = 147416: 19 | 1179329+1, 398581+1
    rw [show (2:ℕ) ^ 147416 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 225 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 225 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1179329 : 1179329 ∈ P := S2 1179329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1179329 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1179329 g1179329 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 147688) h  -- d = 147688: 5 | 98459+1, 19+1
    rw [show (2:ℕ) ^ 147688 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 226 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 226 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g590753 : 590753 ∈ P := S2 590753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 590753 (by norm_num))
    have g98459 : 98459 ∈ P := S1 98459 (by norm_num) (by norm_num) (hnz (by norm_num)) 590753 g590753 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 98459 g98459 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 147736) h  -- d = 147736: 19 | 14773601+1, 398581+1
    rw [show (2:ℕ) ^ 147736 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 226 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 226 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14773601 : 14773601 ∈ P := S2 14773601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14773601 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 14773601 g14773601 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 148024) h  -- d = 148024: 5 | 1776289+1, 19+1
    rw [show (2:ℕ) ^ 148024 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 228 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 228 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1776289 : 1776289 ∈ P := S2 1776289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1776289 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1776289 g1776289 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 148136) h  -- d = 148136: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 148136 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 228 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 228 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4740353 : 4740353 ∈ P := S2 4740353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4740353 (by norm_num))
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 4740353 g4740353 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 148424) h  -- d = 148424: 17 | 1781089+1, 398581+1
    rw [show (2:ℕ) ^ 148424 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 230 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 230 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1781089 : 1781089 ∈ P := S2 1781089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1781089 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1781089 g1781089 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 148664) h  -- d = 148664: 5 | 9439+1, 19+1
    rw [show (2:ℕ) ^ 148664 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 231 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 231 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1189313 : 1189313 ∈ P := S2 1189313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1189313 (by norm_num))
    have g9439 : 9439 ∈ P := S1 9439 (by norm_num) (by norm_num) (hnz (by norm_num)) 1189313 g1189313 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 9439 g9439 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 148696) h  -- d = 148696: 17 | 1784353+1, 398581+1
    rw [show (2:ℕ) ^ 148696 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 231 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 231 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1784353 : 1784353 ∈ P := S2 1784353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1784353 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1784353 g1784353 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 148744) h  -- d = 148744: 5 | 89+1, 19+1
    rw [show (2:ℕ) ^ 148744 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 231 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 231 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9519617 : 9519617 ∈ P := S2 9519617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9519617 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 9519617 g9519617 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 149752) h  -- d = 149752: 5 | 599009+1, 19+1
    rw [show (2:ℕ) ^ 149752 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 236 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 236 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g599009 : 599009 ∈ P := S2 599009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 599009 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 599009 g599009 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 149816) h  -- d = 149816: 257 | 2^149816+1, 35955841+1
    rw [show (2:ℕ) ^ 149816 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 237 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 237 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35955841 : 35955841 ∈ P := S2 35955841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35955841 (by norm_num))
    exact S4 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num)) 35955841 g35955841 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 149944) h  -- d = 149944: 5 | 38839+1, 19+1
    rw [show (2:ℕ) ^ 149944 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 237 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 237 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36586337 : 36586337 ∈ P := S2 36586337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36586337 (by norm_num))
    have g38839 : 38839 ∈ P := S1 38839 (by norm_num) (by norm_num) (hnz (by norm_num)) 36586337 g36586337 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 38839 g38839 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 150056) h  -- d = 150056: 5^2 | 1200449+1
    rw [show (2:ℕ) ^ 150056 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 238 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 238 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1200449 : 1200449 ∈ P := S2 1200449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1200449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1200449 g1200449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 150152) h  -- d = 150152: 257 | 2^150152+1, 1201217+1
    rw [show (2:ℕ) ^ 150152 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 238 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 238 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1201217 : 1201217 ∈ P := S2 1201217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1201217 (by norm_num))
    exact S4 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num)) 1201217 g1201217 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 150344) h  -- d = 150344: 257 | 2^150344+1, 180413+1
    rw [show (2:ℕ) ^ 150344 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 239 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 239 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1804129 : 1804129 ∈ P := S2 1804129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1804129 (by norm_num))
    have g180413 : 180413 ∈ P := S1 180413 (by norm_num) (by norm_num) (hnz (by norm_num)) 1804129 g1804129 (by norm_num)
    exact S4 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num)) 180413 g180413 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 151192) h  -- d = 151192: 11 | 43+1, 197207+1
    rw [show (2:ℕ) ^ 151192 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 243 * 2 ^ 192 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 243 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g9071521 : 9071521 ∈ P := S2 9071521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9071521 (by norm_num))
    have g197207 : 197207 ∈ P := S1 197207 (by norm_num) (by norm_num) (hnz (by norm_num)) 9071521 g9071521 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 197207 g197207 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 151352) h  -- d = 151352: 19 | 3027041+1, 398581+1
    rw [show (2:ℕ) ^ 151352 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 244 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 244 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3027041 : 3027041 ∈ P := S2 3027041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3027041 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 3027041 g3027041 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 152344) h  -- d = 152344: 43 | 257+1, 7921889+1
    rw [show (2:ℕ) ^ 152344 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 249 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 249 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g7921889 : 7921889 ∈ P := S2 7921889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7921889 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 7921889 g7921889 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 152632) h  -- d = 152632: 5 | 1933339+1, 19+1
    rw [show (2:ℕ) ^ 152632 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 251 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 251 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11600033 : 11600033 ∈ P := S2 11600033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11600033 (by norm_num))
    have g1933339 : 1933339 ∈ P := S1 1933339 (by norm_num) (by norm_num) (hnz (by norm_num)) 11600033 g11600033 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1933339 g1933339 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 152968) h  -- d = 152968: 5 | 1259+1, 19+1
    rw [show (2:ℕ) ^ 152968 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 252 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 252 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g611873 : 611873 ∈ P := S2 611873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 611873 (by norm_num))
    have g1259 : 1259 ∈ P := S1 1259 (by norm_num) (by norm_num) (hnz (by norm_num)) 611873 g611873 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1259 g1259 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 153448) h  -- d = 153448: 11^2 | 1841377+1
    rw [show (2:ℕ) ^ 153448 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 255 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 255 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1841377 : 1841377 ∈ P := S2 1841377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1841377 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1841377 g1841377 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 153688) h  -- d = 153688: 7^2 | 614753+1
    rw [show (2:ℕ) ^ 153688 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 0 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 0 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g614753 : 614753 ∈ P := S2 614753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 614753 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 614753 g614753 (by norm_num)

theorem gbb6a1c2_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({153704, 153848, 154136, 154552, 155048, 155096, 155368, 155432, 155608, 155816, 156328, 156344, 156424, 156472, 156824, 157096, 157592, 157672, 157816, 157912, 158024, 158072, 158104, 158344, 158408} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 153704) h  -- d = 153704: 5 | 20288929+1, 19+1
    rw [show (2:ℕ) ^ 153704 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 0 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 0 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20288929 : 20288929 ∈ P := S2 20288929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20288929 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 20288929 g20288929 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 153848) h  -- d = 153848: 5 | 24000289+1, 19+1
    rw [show (2:ℕ) ^ 153848 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 1 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 1 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24000289 : 24000289 ∈ P := S2 24000289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24000289 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 24000289 g24000289 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 154136) h  -- d = 154136: 5 | 7398529+1, 19+1
    rw [show (2:ℕ) ^ 154136 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 2 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 2 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7398529 : 7398529 ∈ P := S2 7398529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7398529 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7398529 g7398529 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 154552) h  -- d = 154552: 5^2 | 149+1
    rw [show (2:ℕ) ^ 154552 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 4 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 4 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12982369 : 12982369 ∈ P := S2 12982369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12982369 (by norm_num))
    have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 12982369 g12982369 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 155048) h  -- d = 155048: 13^2 | 337+1
    rw [show (2:ℕ) ^ 155048 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 7 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 7 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3721153 : 3721153 ∈ P := S2 3721153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3721153 (by norm_num))
    have g337 : 337 ∈ P := S1 337 (by norm_num) (by norm_num) (hnz (by norm_num)) 3721153 g3721153 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 337 g337 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 155096) h  -- d = 155096: 5 | 1240769+1, 59+1
    rw [show (2:ℕ) ^ 155096 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 7 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 7 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1240769 : 1240769 ∈ P := S2 1240769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1240769 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 1240769 g1240769 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1240769 g1240769 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 155368) h  -- d = 155368: 7^2 | 14797+1
    rw [show (2:ℕ) ^ 155368 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 8 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 8 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g621473 : 621473 ∈ P := S2 621473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 621473 (by norm_num))
    have g14797 : 14797 ∈ P := S1 14797 (by norm_num) (by norm_num) (hnz (by norm_num)) 621473 g621473 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 14797 g14797 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 155432) h  -- d = 155432: 5^2 | 1450699+1
    rw [show (2:ℕ) ^ 155432 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 9 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 9 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8704193 : 8704193 ∈ P := S2 8704193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8704193 (by norm_num))
    have g1450699 : 1450699 ∈ P := S1 1450699 (by norm_num) (by norm_num) (hnz (by norm_num)) 8704193 g8704193 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1450699 g1450699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 155608) h  -- d = 155608: 5 | 89+1, 19+1
    rw [show (2:ℕ) ^ 155608 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 10 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 10 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13071073 : 13071073 ∈ P := S2 13071073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13071073 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 13071073 g13071073 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 155816) h  -- d = 155816: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 155816 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 11 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 11 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1246529 : 1246529 ∈ P := S2 1246529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1246529 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 1246529 g1246529 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 156328) h  -- d = 156328: 5^2 | 2501249+1
    rw [show (2:ℕ) ^ 156328 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 13 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 13 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2501249 : 2501249 ∈ P := S2 2501249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2501249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2501249 g2501249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 156344) h  -- d = 156344: 5 | 29+1, 19+1
    rw [show (2:ℕ) ^ 156344 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 13 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 13 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16259777 : 16259777 ∈ P := S2 16259777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16259777 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 16259777 g16259777 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 156424) h  -- d = 156424: 7 | 2897+1, 13+1
    rw [show (2:ℕ) ^ 156424 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 14 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 14 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g625697 : 625697 ∈ P := S2 625697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 625697 (by norm_num))
    have g11587 : 11587 ∈ P := S1 11587 (by norm_num) (by norm_num) (hnz (by norm_num)) 625697 g625697 (by norm_num)
    have g2897 : 2897 ∈ P := S1 2897 (by norm_num) (by norm_num) (hnz (by norm_num)) 11587 g11587 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2897 g2897 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 156472) h  -- d = 156472: 17 | 398581+1, 149021+1
    rw [show (2:ℕ) ^ 156472 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 14 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 14 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g6258881 : 6258881 ∈ P := S2 6258881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6258881 (by norm_num))
    have g149021 : 149021 ∈ P := S1 149021 (by norm_num) (by norm_num) (hnz (by norm_num)) 6258881 g6258881 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 149021 g149021 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 156824) h  -- d = 156824: 11 | 1254593+1, 43+1
    rw [show (2:ℕ) ^ 156824 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 16 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 16 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1254593 : 1254593 ∈ P := S2 1254593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1254593 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1254593 g1254593 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 157096) h  -- d = 157096: 19 | 4398689+1, 398581+1
    rw [show (2:ℕ) ^ 157096 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 17 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 17 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4398689 : 4398689 ∈ P := S2 4398689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4398689 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 4398689 g4398689 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 157592) h  -- d = 157592: 13 | 8825153+1, 14143+1
    rw [show (2:ℕ) ^ 157592 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 19 * 2 ^ 192 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 19 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8825153 : 8825153 ∈ P := S2 8825153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8825153 (by norm_num))
    have g113143 : 113143 ∈ P := S1 113143 (by norm_num) (by norm_num) (hnz (by norm_num)) 8825153 g8825153 (by norm_num)
    have g14143 : 14143 ∈ P := S1 14143 (by norm_num) (by norm_num) (hnz (by norm_num)) 113143 g113143 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 8825153 g8825153 14143 g14143 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 157672) h  -- d = 157672: 5 | 630689+1, 19+1
    rw [show (2:ℕ) ^ 157672 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 20 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 20 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g630689 : 630689 ∈ P := S2 630689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 630689 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 630689 g630689 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 157816) h  -- d = 157816: 7 | 6312641+1, 223+1
    rw [show (2:ℕ) ^ 157816 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 21 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 21 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6312641 : 6312641 ∈ P := S2 6312641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6312641 (by norm_num))
    have g150301 : 150301 ∈ P := S1 150301 (by norm_num) (by norm_num) (hnz (by norm_num)) 6312641 g6312641 (by norm_num)
    have g223 : 223 ∈ P := S1 223 (by norm_num) (by norm_num) (hnz (by norm_num)) 150301 g150301 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 6312641 g6312641 223 g223 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 157912) h  -- d = 157912: 17^2 | 37898881+1
    rw [show (2:ℕ) ^ 157912 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 21 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 21 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g37898881 : 37898881 ∈ P := S2 37898881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37898881 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 37898881 g37898881 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 158024) h  -- d = 158024: 19 | 398581+1, 1790939+1
    rw [show (2:ℕ) ^ 158024 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 22 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 22 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g10745633 : 10745633 ∈ P := S2 10745633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10745633 (by norm_num))
    have g1790939 : 1790939 ∈ P := S1 1790939 (by norm_num) (by norm_num) (hnz (by norm_num)) 10745633 g10745633 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 1790939 g1790939 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 158072) h  -- d = 158072: 5 | 30109+1, 19+1
    rw [show (2:ℕ) ^ 158072 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 22 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 22 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1264577 : 1264577 ∈ P := S2 1264577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1264577 (by norm_num))
    have g30109 : 30109 ∈ P := S1 30109 (by norm_num) (by norm_num) (hnz (by norm_num)) 1264577 g1264577 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 30109 g30109 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 158104) h  -- d = 158104: 5 | 737819+1, 19+1
    rw [show (2:ℕ) ^ 158104 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 22 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 22 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4426913 : 4426913 ∈ P := S2 4426913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4426913 (by norm_num))
    have g737819 : 737819 ∈ P := S1 737819 (by norm_num) (by norm_num) (hnz (by norm_num)) 4426913 g4426913 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 737819 g737819 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 158344) h  -- d = 158344: 19 | 398581+1, 105563+1
    rw [show (2:ℕ) ^ 158344 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 23 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 23 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g633377 : 633377 ∈ P := S2 633377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 633377 (by norm_num))
    have g105563 : 105563 ∈ P := S1 105563 (by norm_num) (by norm_num) (hnz (by norm_num)) 633377 g633377 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 105563 g105563 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 158408) h  -- d = 158408: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 158408 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 24 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 24 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g12672641 : 12672641 ∈ P := S2 12672641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12672641 (by norm_num))
    have g2112107 : 2112107 ∈ P := S1 2112107 (by norm_num) (by norm_num) (hnz (by norm_num)) 12672641 g12672641 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 2112107 g2112107 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)

theorem gbb6a1c2_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({158744, 159064, 159128, 159352, 159592, 159608, 159784, 159928, 160376, 160744, 161032, 161144, 161848, 161864, 162584, 162728, 162776, 163144, 163288, 163448, 164168, 164344, 164392, 164728, 165128} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 158744) h  -- d = 158744: 23^2 | 3809857+1
    rw [show (2:ℕ) ^ 158744 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 25 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 25 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3809857 : 3809857 ∈ P := S2 3809857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3809857 (by norm_num))
    exact S6 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 3809857 g3809857 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 159064) h  -- d = 159064: 5^2 | 15149+1
    rw [show (2:ℕ) ^ 159064 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 27 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 27 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g636257 : 636257 ∈ P := S2 636257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 636257 (by norm_num))
    have g15149 : 15149 ∈ P := S1 15149 (by norm_num) (by norm_num) (hnz (by norm_num)) 636257 g636257 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 15149 g15149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 159128) h  -- d = 159128: 5 | 176809+1, 19+1
    rw [show (2:ℕ) ^ 159128 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 27 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 27 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3182561 : 3182561 ∈ P := S2 3182561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3182561 (by norm_num))
    have g176809 : 176809 ∈ P := S1 176809 (by norm_num) (by norm_num) (hnz (by norm_num)) 3182561 g3182561 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 176809 g176809 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 159352) h  -- d = 159352: 5 | 637409+1, 19+1
    rw [show (2:ℕ) ^ 159352 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 28 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 28 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g637409 : 637409 ∈ P := S2 637409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 637409 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 637409 g637409 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 159592) h  -- d = 159592: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 159592 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 29 * 2 ^ 192 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 29 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g33195137 : 33195137 ∈ P := S2 33195137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33195137 (by norm_num))
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 33195137 g33195137 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 159608) h  -- d = 159608: 7 | 15322369+1, 307+1
    rw [show (2:ℕ) ^ 159608 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 30 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 30 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15322369 : 15322369 ∈ P := S2 15322369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15322369 (by norm_num))
    have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 15322369 g15322369 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 15322369 g15322369 307 g307 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 159784) h  -- d = 159784: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 159784 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 30 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 30 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g639137 : 639137 ∈ P := S2 639137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 639137 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 639137 g639137 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 159928) h  -- d = 159928: 5 | 106619+1, 19+1
    rw [show (2:ℕ) ^ 159928 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 31 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 31 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g639713 : 639713 ∈ P := S2 639713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 639713 (by norm_num))
    have g106619 : 106619 ∈ P := S1 106619 (by norm_num) (by norm_num) (hnz (by norm_num)) 639713 g639713 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 106619 g106619 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 160376) h  -- d = 160376: 11 | 43+1, 962257+1
    rw [show (2:ℕ) ^ 160376 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 33 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 33 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g1924513 : 1924513 ∈ P := S2 1924513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1924513 (by norm_num))
    have g962257 : 962257 ∈ P := S1 962257 (by norm_num) (by norm_num) (hnz (by norm_num)) 1924513 g1924513 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 962257 g962257 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 160744) h  -- d = 160744: 7^2 | 642977+1
    rw [show (2:ℕ) ^ 160744 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 35 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 35 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g642977 : 642977 ∈ P := S2 642977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 642977 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 642977 g642977 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 161032) h  -- d = 161032: 17 | 644129+1, 398581+1
    rw [show (2:ℕ) ^ 161032 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 37 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 37 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g644129 : 644129 ∈ P := S2 644129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 644129 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 644129 g644129 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 161144) h  -- d = 161144: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 161144 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 37 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 37 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1289153 : 1289153 ∈ P := S2 1289153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1289153 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 1289153 g1289153 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 161848) h  -- d = 161848: 13 | 17341+1, 103+1
    rw [show (2:ℕ) ^ 161848 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 41 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 41 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1942177 : 1942177 ∈ P := S2 1942177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1942177 (by norm_num))
    have g138727 : 138727 ∈ P := S1 138727 (by norm_num) (by norm_num) (hnz (by norm_num)) 1942177 g1942177 (by norm_num)
    have g17341 : 17341 ∈ P := S1 17341 (by norm_num) (by norm_num) (hnz (by norm_num)) 138727 g138727 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 17341 g17341 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 161864) h  -- d = 161864: 5^2 | 5179649+1
    rw [show (2:ℕ) ^ 161864 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 41 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 41 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5179649 : 5179649 ∈ P := S2 5179649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5179649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5179649 g5179649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 162584) h  -- d = 162584: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 162584 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 44 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 44 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g3251681 : 3251681 ∈ P := S2 3251681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3251681 (by norm_num))
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 3251681 g3251681 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 162728) h  -- d = 162728: 19 | 9763681+1, 398581+1
    rw [show (2:ℕ) ^ 162728 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 45 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 45 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9763681 : 9763681 ∈ P := S2 9763681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9763681 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 9763681 g9763681 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 162776) h  -- d = 162776: 5^2 | 7813249+1
    rw [show (2:ℕ) ^ 162776 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 45 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 45 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7813249 : 7813249 ∈ P := S2 7813249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7813249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7813249 g7813249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 163144) h  -- d = 163144: 5 | 1957729+1, 1429+1
    rw [show (2:ℕ) ^ 163144 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 47 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 47 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1957729 : 1957729 ∈ P := S2 1957729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1957729 (by norm_num))
    have g1429 : 1429 ∈ P := S1 1429 (by norm_num) (by norm_num) (hnz (by norm_num)) 1957729 g1957729 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1957729 g1957729 1429 g1429 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 163288) h  -- d = 163288: 5^2 | 13799+1
    rw [show (2:ℕ) ^ 163288 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 48 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 48 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3918913 : 3918913 ∈ P := S2 3918913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3918913 (by norm_num))
    have g1959457 : 1959457 ∈ P := S1 1959457 (by norm_num) (by norm_num) (hnz (by norm_num)) 3918913 g3918913 (by norm_num)
    have g13799 : 13799 ∈ P := S1 13799 (by norm_num) (by norm_num) (hnz (by norm_num)) 1959457 g1959457 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 13799 g13799 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 163448) h  -- d = 163448: 5 | 8609+1, 19+1
    rw [show (2:ℕ) ^ 163448 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 49 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 49 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22882721 : 22882721 ∈ P := S2 22882721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22882721 (by norm_num))
    have g8609 : 8609 ∈ P := S1 8609 (by norm_num) (by norm_num) (hnz (by norm_num)) 22882721 g22882721 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8609 g8609 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 164168) h  -- d = 164168: 5^2 | 102149+1
    rw [show (2:ℕ) ^ 164168 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 52 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 52 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9193409 : 9193409 ∈ P := S2 9193409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9193409 (by norm_num))
    have g102149 : 102149 ∈ P := S1 102149 (by norm_num) (by norm_num) (hnz (by norm_num)) 9193409 g9193409 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 102149 g102149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 164344) h  -- d = 164344: 61^2 | 1972129+1
    rw [show (2:ℕ) ^ 164344 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 53 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 53 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1972129 : 1972129 ∈ P := S2 1972129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1972129 (by norm_num))
    exact S6 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 1972129 g1972129 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 164392) h  -- d = 164392: 19 | 42084353+1, 398581+1
    rw [show (2:ℕ) ^ 164392 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 53 * 2 ^ 192 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 53 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g42084353 : 42084353 ∈ P := S2 42084353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42084353 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 42084353 g42084353 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 164728) h  -- d = 164728: 17^2 | 109819+1
    rw [show (2:ℕ) ^ 164728 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 55 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 55 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g658913 : 658913 ∈ P := S2 658913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 658913 (by norm_num))
    have g109819 : 109819 ∈ P := S1 109819 (by norm_num) (by norm_num) (hnz (by norm_num)) 658913 g658913 (by norm_num)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 109819 g109819 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 165128) h  -- d = 165128: 11 | 43+1, 15377+1
    rw [show (2:ℕ) ^ 165128 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 57 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 57 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g29062529 : 29062529 ∈ P := S2 29062529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29062529 (by norm_num))
    have g15377 : 15377 ∈ P := S1 15377 (by norm_num) (by norm_num) (hnz (by norm_num)) 29062529 g29062529 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 15377 g15377 (by norm_num) (by norm_num)) (by norm_num)

theorem gbb6a1c2_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({165448, 165544, 165656, 165976, 166072, 166184, 166424, 166456, 167432, 168184, 168248, 168472, 168488, 168968, 169816, 170008, 170552, 171208, 171256, 171352, 171464, 172024, 172184, 172456, 172472} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 165448) h  -- d = 165448: 11 | 8603297+1, 43+1
    rw [show (2:ℕ) ^ 165448 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 59 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 59 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8603297 : 8603297 ∈ P := S2 8603297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8603297 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 8603297 g8603297 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 165544) h  -- d = 165544: 11 | 662177+1, 43+1
    rw [show (2:ℕ) ^ 165544 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 59 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 59 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g662177 : 662177 ∈ P := S2 662177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 662177 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 662177 g662177 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 165656) h  -- d = 165656: 5 | 359+1, 19+1
    rw [show (2:ℕ) ^ 165656 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 60 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 60 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5300993 : 5300993 ∈ P := S2 5300993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5300993 (by norm_num))
    have g359 : 359 ∈ P := S1 359 (by norm_num) (by norm_num) (hnz (by norm_num)) 5300993 g5300993 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 359 g359 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 165976) h  -- d = 165976: 5 | 4647329+1, 19+1
    rw [show (2:ℕ) ^ 165976 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 61 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 61 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4647329 : 4647329 ∈ P := S2 4647329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4647329 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4647329 g4647329 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 166072) h  -- d = 166072: 5^2 | 30557249+1
    rw [show (2:ℕ) ^ 166072 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 62 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 62 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30557249 : 30557249 ∈ P := S2 30557249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30557249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 30557249 g30557249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 166184) h  -- d = 166184: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 166184 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 62 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 62 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7976833 : 7976833 ∈ P := S2 7976833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7976833 (by norm_num))
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 7976833 g7976833 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 166424) h  -- d = 166424: 19 | 1997089+1, 398581+1
    rw [show (2:ℕ) ^ 166424 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 64 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 64 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1997089 : 1997089 ∈ P := S2 1997089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1997089 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1997089 g1997089 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 166456) h  -- d = 166456: 5 | 19+1, 359+1
    rw [show (2:ℕ) ^ 166456 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 64 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 64 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g1997473 : 1997473 ∈ P := S2 1997473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1997473 (by norm_num))
    have g998737 : 998737 ∈ P := S1 998737 (by norm_num) (by norm_num) (hnz (by norm_num)) 1997473 g1997473 (by norm_num)
    have g359 : 359 ∈ P := S1 359 (by norm_num) (by norm_num) (hnz (by norm_num)) 998737 g998737 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 359 g359 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 167432) h  -- d = 167432: 11 | 3348641+1, 43+1
    rw [show (2:ℕ) ^ 167432 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 69 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 69 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3348641 : 3348641 ∈ P := S2 3348641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3348641 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3348641 g3348641 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 168184) h  -- d = 168184: 5 | 22200289+1, 13789+1
    rw [show (2:ℕ) ^ 168184 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 72 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 72 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22200289 : 22200289 ∈ P := S2 22200289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22200289 (by norm_num))
    have g13789 : 13789 ∈ P := S1 13789 (by norm_num) (by norm_num) (hnz (by norm_num)) 22200289 g22200289 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 22200289 g22200289 13789 g13789 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 168248) h  -- d = 168248: 13 | 3691+1, 103+1
    rw [show (2:ℕ) ^ 168248 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 73 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 73 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4037953 : 4037953 ∈ P := S2 4037953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4037953 (by norm_num))
    have g3691 : 3691 ∈ P := S1 3691 (by norm_num) (by norm_num) (hnz (by norm_num)) 4037953 g4037953 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3691 g3691 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 168472) h  -- d = 168472: 11 | 4717217+1, 43+1
    rw [show (2:ℕ) ^ 168472 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 74 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 74 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4717217 : 4717217 ∈ P := S2 4717217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4717217 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 4717217 g4717217 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 168488) h  -- d = 168488: 43 | 257+1, 15500897+1
    rw [show (2:ℕ) ^ 168488 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 74 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 74 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g15500897 : 15500897 ∈ P := S2 15500897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15500897 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 15500897 g15500897 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 168968) h  -- d = 168968: 7^2 | 17572673+1
    rw [show (2:ℕ) ^ 168968 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 76 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 76 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17572673 : 17572673 ∈ P := S2 17572673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17572673 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 17572673 g17572673 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 169816) h  -- d = 169816: 19 | 398581+1, 211469+1
    rw [show (2:ℕ) ^ 169816 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 81 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 81 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g22415713 : 22415713 ∈ P := S2 22415713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22415713 (by norm_num))
    have g211469 : 211469 ∈ P := S1 211469 (by norm_num) (by norm_num) (hnz (by norm_num)) 22415713 g22415713 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 211469 g211469 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 170008) h  -- d = 170008: 11 | 43+1, 197+1
    rw [show (2:ℕ) ^ 170008 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 82 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 82 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g22441057 : 22441057 ∈ P := S2 22441057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22441057 (by norm_num))
    have g197 : 197 ∈ P := S1 197 (by norm_num) (by norm_num) (hnz (by norm_num)) 22441057 g22441057 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 197 g197 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 170552) h  -- d = 170552: 11 | 1364417+1, 43+1
    rw [show (2:ℕ) ^ 170552 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 84 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 84 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1364417 : 1364417 ∈ P := S2 1364417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1364417 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1364417 g1364417 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 171208) h  -- d = 171208: 5 | 72469+1, 19+1
    rw [show (2:ℕ) ^ 171208 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 88 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 88 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27393281 : 27393281 ∈ P := S2 27393281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27393281 (by norm_num))
    have g72469 : 72469 ∈ P := S1 72469 (by norm_num) (by norm_num) (hnz (by norm_num)) 27393281 g27393281 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 72469 g72469 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 171256) h  -- d = 171256: 11 | 43+1, 281621+1
    rw [show (2:ℕ) ^ 171256 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 88 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 88 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g25345889 : 25345889 ∈ P := S2 25345889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25345889 (by norm_num))
    have g281621 : 281621 ∈ P := S1 281621 (by norm_num) (by norm_num) (hnz (by norm_num)) 25345889 g25345889 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 281621 g281621 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 171352) h  -- d = 171352: 7 | 2741633+1, 13+1
    rw [show (2:ℕ) ^ 171352 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 88 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 88 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2741633 : 2741633 ∈ P := S2 2741633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2741633 (by norm_num))
    have g7253 : 7253 ∈ P := S1 7253 (by norm_num) (by norm_num) (hnz (by norm_num)) 2741633 g2741633 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 7253 g7253 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2741633 g2741633 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 171464) h  -- d = 171464: 97^2 | 32235233+1
    rw [show (2:ℕ) ^ 171464 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 89 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 89 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g32235233 : 32235233 ∈ P := S2 32235233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32235233 (by norm_num))
    exact S6 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 32235233 g32235233 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 172024) h  -- d = 172024: 11 | 43+1, 109+1
    rw [show (2:ℕ) ^ 172024 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 92 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 92 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g35780993 : 35780993 ∈ P := S2 35780993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35780993 (by norm_num))
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 35780993 g35780993 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 109 g109 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 172184) h  -- d = 172184: 5 | 2066209+1, 19+1
    rw [show (2:ℕ) ^ 172184 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 92 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 92 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2066209 : 2066209 ∈ P := S2 2066209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2066209 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2066209 g2066209 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 172456) h  -- d = 172456: 7 | 83+1, 2113+1
    rw [show (2:ℕ) ^ 172456 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 94 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 94 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20694721 : 20694721 ∈ P := S2 20694721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20694721 (by norm_num))
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 20694721 g20694721 (by norm_num)
    have g2113 : 2113 ∈ P := S1 2113 (by norm_num) (by norm_num) (hnz (by norm_num)) 20694721 g20694721 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 2113 g2113 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 172472) h  -- d = 172472: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 172472 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 94 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 94 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g3449441 : 3449441 ∈ P := S2 3449441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3449441 (by norm_num))
    have g574907 : 574907 ∈ P := S1 574907 (by norm_num) (by norm_num) (hnz (by norm_num)) 3449441 g3449441 (by norm_num)
    have g2083 : 2083 ∈ P := S1 2083 (by norm_num) (by norm_num) (hnz (by norm_num)) 574907 g574907 (by norm_num)
    have g521 : 521 ∈ P := S1 521 (by norm_num) (by norm_num) (hnz (by norm_num)) 2083 g2083 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 521 g521 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)

theorem gbb6a1c2_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({172616, 172888, 172904, 174008, 174136, 174296, 174568, 174712, 175144, 175544, 175688, 176104, 176248, 176296, 176504, 176584, 176728, 176744, 177832, 177976, 178072, 178616, 178744, 178888, 179272} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 172616) h  -- d = 172616: 257 | 2^172616+1, 79669+1
    rw [show (2:ℕ) ^ 172616 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 95 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 95 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2071393 : 2071393 ∈ P := S2 2071393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2071393 (by norm_num))
    have g79669 : 79669 ∈ P := S1 79669 (by norm_num) (by norm_num) (hnz (by norm_num)) 2071393 g2071393 (by norm_num)
    exact S4 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num)) 79669 g79669 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 172888) h  -- d = 172888: 17 | 398581+1, 115259+1
    rw [show (2:ℕ) ^ 172888 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 96 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 96 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g691553 : 691553 ∈ P := S2 691553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 691553 (by norm_num))
    have g115259 : 115259 ∈ P := S1 115259 (by norm_num) (by norm_num) (hnz (by norm_num)) 691553 g691553 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 115259 g115259 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 172904) h  -- d = 172904: 43 | 257+1, 14523937+1
    rw [show (2:ℕ) ^ 172904 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 96 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 96 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g14523937 : 14523937 ∈ P := S2 14523937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14523937 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 14523937 g14523937 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 174008) h  -- d = 174008: 43 | 257+1, 3480161+1
    rw [show (2:ℕ) ^ 174008 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 102 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 102 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g3480161 : 3480161 ∈ P := S2 3480161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3480161 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 3480161 g3480161 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 174136) h  -- d = 174136: 17 | 15323969+1, 398581+1
    rw [show (2:ℕ) ^ 174136 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 102 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 102 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15323969 : 15323969 ∈ P := S2 15323969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15323969 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 15323969 g15323969 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 174296) h  -- d = 174296: 17 | 398581+1, 1223+1
    rw [show (2:ℕ) ^ 174296 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 103 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 103 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g23007073 : 23007073 ∈ P := S2 23007073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23007073 (by norm_num))
    have g11503537 : 11503537 ∈ P := S1 11503537 (by norm_num) (by norm_num) (hnz (by norm_num)) 23007073 g23007073 (by norm_num)
    have g1223 : 1223 ∈ P := S1 1223 (by norm_num) (by norm_num) (hnz (by norm_num)) 11503537 g11503537 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 1223 g1223 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 174568) h  -- d = 174568: 17 | 398581+1, 67+1
    rw [show (2:ℕ) ^ 174568 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 104 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 104 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g698273 : 698273 ∈ P := S2 698273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 698273 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 698273 g698273 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 174712) h  -- d = 174712: 5^2 | 698849+1
    rw [show (2:ℕ) ^ 174712 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 105 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 105 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g698849 : 698849 ∈ P := S2 698849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 698849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 698849 g698849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 175144) h  -- d = 175144: 7 | 18915553+1, 1351111+1
    rw [show (2:ℕ) ^ 175144 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 107 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 107 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18915553 : 18915553 ∈ P := S2 18915553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18915553 (by norm_num))
    have g1351111 : 1351111 ∈ P := S1 1351111 (by norm_num) (by norm_num) (hnz (by norm_num)) 18915553 g18915553 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 18915553 g18915553 1351111 g1351111 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 175544) h  -- d = 175544: 19 | 2106529+1, 398581+1
    rw [show (2:ℕ) ^ 175544 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 109 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 109 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2106529 : 2106529 ∈ P := S2 2106529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2106529 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2106529 g2106529 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 175688) h  -- d = 175688: 5 | 79+1, 19+1
    rw [show (2:ℕ) ^ 175688 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 110 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 110 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3513761 : 3513761 ∈ P := S2 3513761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3513761 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 3513761 g3513761 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 176104) h  -- d = 176104: 5^2 | 2113249+1
    rw [show (2:ℕ) ^ 176104 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 112 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 112 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2113249 : 2113249 ∈ P := S2 2113249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2113249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2113249 g2113249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 176248) h  -- d = 176248: 5 | 1057489+1, 19+1
    rw [show (2:ℕ) ^ 176248 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 113 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 113 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2114977 : 2114977 ∈ P := S2 2114977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2114977 (by norm_num))
    have g1057489 : 1057489 ∈ P := S1 1057489 (by norm_num) (by norm_num) (hnz (by norm_num)) 2114977 g2114977 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1057489 g1057489 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 176296) h  -- d = 176296: 23 | 23976257+1, 173741+1
    rw [show (2:ℕ) ^ 176296 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 113 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 113 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23976257 : 23976257 ∈ P := S2 23976257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23976257 (by norm_num))
    have g173741 : 173741 ∈ P := S1 173741 (by norm_num) (by norm_num) (hnz (by norm_num)) 23976257 g23976257 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 23976257 g23976257 173741 g173741 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 176504) h  -- d = 176504: 5^2 | 2118049+1
    rw [show (2:ℕ) ^ 176504 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 114 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 114 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4236097 : 4236097 ∈ P := S2 4236097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4236097 (by norm_num))
    have g2118049 : 2118049 ∈ P := S1 2118049 (by norm_num) (by norm_num) (hnz (by norm_num)) 4236097 g4236097 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2118049 g2118049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 176584) h  -- d = 176584: 13 | 103+1, 701+1
    rw [show (2:ℕ) ^ 176584 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 114 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 114 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g706337 : 706337 ∈ P := S2 706337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 706337 (by norm_num))
    have g39241 : 39241 ∈ P := S1 39241 (by norm_num) (by norm_num) (hnz (by norm_num)) 706337 g706337 (by norm_num)
    have g2803 : 2803 ∈ P := S1 2803 (by norm_num) (by norm_num) (hnz (by norm_num)) 39241 g39241 (by norm_num)
    have g701 : 701 ∈ P := S1 701 (by norm_num) (by norm_num) (hnz (by norm_num)) 2803 g2803 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 701 g701 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 176728) h  -- d = 176728: 19 | 706913+1, 398581+1
    rw [show (2:ℕ) ^ 176728 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 115 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 115 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g706913 : 706913 ∈ P := S2 706913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 706913 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 706913 g706913 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 176744) h  -- d = 176744: 7 | 26865089+1, 42643+1
    rw [show (2:ℕ) ^ 176744 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 115 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 115 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26865089 : 26865089 ∈ P := S2 26865089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26865089 (by norm_num))
    have g42643 : 42643 ∈ P := S1 42643 (by norm_num) (by norm_num) (hnz (by norm_num)) 26865089 g26865089 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 26865089 g26865089 42643 g42643 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 177832) h  -- d = 177832: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 177832 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 121 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 121 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g711329 : 711329 ∈ P := S2 711329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 711329 (by norm_num))
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 711329 g711329 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 177976) h  -- d = 177976: 7^2 | 2135713+1
    rw [show (2:ℕ) ^ 177976 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 121 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 121 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2135713 : 2135713 ∈ P := S2 2135713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2135713 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2135713 g2135713 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 178072) h  -- d = 178072: 5^2 | 14958049+1
    rw [show (2:ℕ) ^ 178072 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 122 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 122 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14958049 : 14958049 ∈ P := S2 14958049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14958049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 14958049 g14958049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 178616) h  -- d = 178616: 17 | 398581+1, 15877+1
    rw [show (2:ℕ) ^ 178616 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 125 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 125 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1428929 : 1428929 ∈ P := S2 1428929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1428929 (by norm_num))
    have g15877 : 15877 ∈ P := S1 15877 (by norm_num) (by norm_num) (hnz (by norm_num)) 1428929 g1428929 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 15877 g15877 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 178744) h  -- d = 178744: 5 | 19+1, 79+1
    rw [show (2:ℕ) ^ 178744 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 125 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 125 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g7149761 : 7149761 ∈ P := S2 7149761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7149761 (by norm_num))
    have g132403 : 132403 ∈ P := S1 132403 (by norm_num) (by norm_num) (hnz (by norm_num)) 7149761 g7149761 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 132403 g132403 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 178888) h  -- d = 178888: 5 | 6439969+1, 7759+1
    rw [show (2:ℕ) ^ 178888 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 126 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 126 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6439969 : 6439969 ∈ P := S2 6439969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6439969 (by norm_num))
    have g7759 : 7759 ∈ P := S1 7759 (by norm_num) (by norm_num) (hnz (by norm_num)) 6439969 g6439969 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6439969 g6439969 7759 g7759 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 179272) h  -- d = 179272: 11 | 717089+1, 43+1
    rw [show (2:ℕ) ^ 179272 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 128 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 128 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g717089 : 717089 ∈ P := S2 717089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 717089 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 717089 g717089 43 g43 (by norm_num) (by norm_num)) (by norm_num)

theorem gbb6a1c2_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({179528, 179576, 179864, 179992, 180248, 180568, 180904, 181592, 181624, 181672, 181736, 181816, 182264, 182792, 182824, 183016, 183208, 183544, 183704, 183944, 184088, 184136, 184216, 184472, 185144} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 179528) h  -- d = 179528: 29^2 | 23697697+1
    rw [show (2:ℕ) ^ 179528 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 129 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 129 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23697697 : 23697697 ∈ P := S2 23697697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23697697 (by norm_num))
    exact S6 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 23697697 g23697697 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 179576) h  -- d = 179576: 5 | 19+1, 59+1
    rw [show (2:ℕ) ^ 179576 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 129 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 129 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g2154913 : 2154913 ∈ P := S2 2154913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2154913 (by norm_num))
    have g1077457 : 1077457 ∈ P := S1 1077457 (by norm_num) (by norm_num) (hnz (by norm_num)) 2154913 g2154913 (by norm_num)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 1077457 g1077457 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 179864) h  -- d = 179864: 17 | 398581+1, 101+1
    rw [show (2:ℕ) ^ 179864 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 131 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 131 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g2158369 : 2158369 ∈ P := S2 2158369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2158369 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 2158369 g2158369 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 179992) h  -- d = 179992: 17 | 398581+1, 10799521+1
    rw [show (2:ℕ) ^ 179992 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 131 * 2 ^ 192 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 131 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g21599041 : 21599041 ∈ P := S2 21599041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21599041 (by norm_num))
    have g10799521 : 10799521 ∈ P := S1 10799521 (by norm_num) (by norm_num) (hnz (by norm_num)) 21599041 g21599041 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 10799521 g10799521 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 180248) h  -- d = 180248: 17 | 2162977+1, 398581+1
    rw [show (2:ℕ) ^ 180248 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 133 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 133 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2162977 : 2162977 ∈ P := S2 2162977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2162977 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2162977 g2162977 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 180568) h  -- d = 180568: 11 | 43+1, 593+1
    rw [show (2:ℕ) ^ 180568 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 134 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 134 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g722273 : 722273 ∈ P := S2 722273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 722273 (by norm_num))
    have g593 : 593 ∈ P := S1 593 (by norm_num) (by norm_num) (hnz (by norm_num)) 722273 g722273 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 593 g593 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 180904) h  -- d = 180904: 5 | 19+1, 359+1
    rw [show (2:ℕ) ^ 180904 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 136 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 136 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g723617 : 723617 ∈ P := S2 723617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 723617 (by norm_num))
    have g5743 : 5743 ∈ P := S1 5743 (by norm_num) (by norm_num) (hnz (by norm_num)) 723617 g723617 (by norm_num)
    have g359 : 359 ∈ P := S1 359 (by norm_num) (by norm_num) (hnz (by norm_num)) 5743 g5743 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 359 g359 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 181592) h  -- d = 181592: 7^2 | 97+1
    rw [show (2:ℕ) ^ 181592 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 139 * 2 ^ 192 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 139 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4358209 : 4358209 ∈ P := S2 4358209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4358209 (by norm_num))
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 4358209 g4358209 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 181624) h  -- d = 181624: 31^2 | 40361+1
    rw [show (2:ℕ) ^ 181624 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 140 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 140 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g726497 : 726497 ∈ P := S2 726497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 726497 (by norm_num))
    have g40361 : 40361 ∈ P := S1 40361 (by norm_num) (by norm_num) (hnz (by norm_num)) 726497 g726497 (by norm_num)
    exact S6 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 40361 g40361 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 181672) h  -- d = 181672: 5 | 726689+1, 19+1
    rw [show (2:ℕ) ^ 181672 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 140 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 140 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g726689 : 726689 ∈ P := S2 726689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 726689 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 726689 g726689 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 181736) h  -- d = 181736: 5 | 1453889+1, 19+1
    rw [show (2:ℕ) ^ 181736 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 140 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 140 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1453889 : 1453889 ∈ P := S2 1453889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1453889 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1453889 g1453889 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 181816) h  -- d = 181816: 5 | 37817729+1, 139+1
    rw [show (2:ℕ) ^ 181816 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 141 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 141 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g37817729 : 37817729 ∈ P := S2 37817729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37817729 (by norm_num))
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 37817729 g37817729 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 37817729 g37817729 139 g139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 182264) h  -- d = 182264: 5^2 | 149+1
    rw [show (2:ℕ) ^ 182264 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 143 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 143 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1458113 : 1458113 ∈ P := S2 1458113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1458113 (by norm_num))
    have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 1458113 g1458113 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 182792) h  -- d = 182792: 11 | 43+1, 593+1
    rw [show (2:ℕ) ^ 182792 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 145 * 2 ^ 192 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 145 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g1462337 : 1462337 ∈ P := S2 1462337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1462337 (by norm_num))
    have g593 : 593 ∈ P := S1 593 (by norm_num) (by norm_num) (hnz (by norm_num)) 1462337 g1462337 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 593 g593 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 182824) h  -- d = 182824: 5 | 2193889+1, 20476289+1
    rw [show (2:ℕ) ^ 182824 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 146 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 146 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2193889 : 2193889 ∈ P := S2 2193889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2193889 (by norm_num))
    have g20476289 : 20476289 ∈ P := S2 20476289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20476289 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2193889 g2193889 20476289 g20476289 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 183016) h  -- d = 183016: 7 | 32942881+1, 2353063+1
    rw [show (2:ℕ) ^ 183016 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 147 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 147 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g32942881 : 32942881 ∈ P := S2 32942881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32942881 (by norm_num))
    have g2353063 : 2353063 ∈ P := S1 2353063 (by norm_num) (by norm_num) (hnz (by norm_num)) 32942881 g32942881 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 32942881 g32942881 2353063 g2353063 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 183208) h  -- d = 183208: 7 | 41+1, 83+1
    rw [show (2:ℕ) ^ 183208 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 148 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 148 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g732833 : 732833 ∈ P := S2 732833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 732833 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 732833 g732833 (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 732833 g732833 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 183544) h  -- d = 183544: 11 | 43+1, 122363+1
    rw [show (2:ℕ) ^ 183544 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 149 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 149 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g734177 : 734177 ∈ P := S2 734177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 734177 (by norm_num))
    have g122363 : 122363 ∈ P := S1 122363 (by norm_num) (by norm_num) (hnz (by norm_num)) 734177 g734177 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 122363 g122363 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 183704) h  -- d = 183704: 19 | 398581+1, 113+1
    rw [show (2:ℕ) ^ 183704 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 150 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 150 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g3674081 : 3674081 ∈ P := S2 3674081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3674081 (by norm_num))
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 3674081 g3674081 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 113 g113 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 183944) h  -- d = 183944: 5 | 29+1, 19+1
    rw [show (2:ℕ) ^ 183944 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 151 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 151 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3678881 : 3678881 ∈ P := S2 3678881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3678881 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 3678881 g3678881 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 184088) h  -- d = 184088: 7^2 | 3681761+1
    rw [show (2:ℕ) ^ 184088 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 152 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 152 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3681761 : 3681761 ∈ P := S2 3681761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3681761 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3681761 g3681761 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 184136) h  -- d = 184136: 11 | 13257793+1, 43+1
    rw [show (2:ℕ) ^ 184136 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 152 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 152 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13257793 : 13257793 ∈ P := S2 13257793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13257793 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 13257793 g13257793 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 184216) h  -- d = 184216: 11 | 43+1, 12671+1
    rw [show (2:ℕ) ^ 184216 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 153 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 153 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g9579233 : 9579233 ∈ P := S2 9579233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9579233 (by norm_num))
    have g228077 : 228077 ∈ P := S1 228077 (by norm_num) (by norm_num) (hnz (by norm_num)) 9579233 g9579233 (by norm_num)
    have g12671 : 12671 ∈ P := S1 12671 (by norm_num) (by norm_num) (hnz (by norm_num)) 228077 g228077 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 12671 g12671 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 184472) h  -- d = 184472: 7^2 | 1191973+1
    rw [show (2:ℕ) ^ 184472 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 154 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 154 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30991297 : 30991297 ∈ P := S2 30991297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30991297 (by norm_num))
    have g1191973 : 1191973 ∈ P := S1 1191973 (by norm_num) (by norm_num) (hnz (by norm_num)) 30991297 g30991297 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1191973 g1191973 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 185144) h  -- d = 185144: 5 | 19+1, 1789+1
    rw [show (2:ℕ) ^ 185144 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 157 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 157 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g1481153 : 1481153 ∈ P := S2 1481153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1481153 (by norm_num))
    have g10733 : 10733 ∈ P := S1 10733 (by norm_num) (by norm_num) (hnz (by norm_num)) 1481153 g1481153 (by norm_num)
    have g1789 : 1789 ∈ P := S1 1789 (by norm_num) (by norm_num) (hnz (by norm_num)) 10733 g10733 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 1789 g1789 (by norm_num) (by norm_num)) (by norm_num)

theorem gbb6a1c2_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({185384, 185512, 185704, 186136, 186712, 186968, 187336, 187576, 187912, 188504, 188792, 189304, 189944, 189976, 190088, 190136, 190408, 190552, 190984, 191144, 191272, 191432, 191768, 191816, 192152} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 185384) h  -- d = 185384: 5 | 19+1, 3169+1
    rw [show (2:ℕ) ^ 185384 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 158 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 158 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g1483073 : 1483073 ∈ P := S2 1483073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1483073 (by norm_num))
    have g82393 : 82393 ∈ P := S1 82393 (by norm_num) (by norm_num) (hnz (by norm_num)) 1483073 g1483073 (by norm_num)
    have g3169 : 3169 ∈ P := S1 3169 (by norm_num) (by norm_num) (hnz (by norm_num)) 82393 g82393 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 3169 g3169 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 185512) h  -- d = 185512: 5^2 | 494699+1
    rw [show (2:ℕ) ^ 185512 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 159 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 159 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2968193 : 2968193 ∈ P := S2 2968193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2968193 (by norm_num))
    have g494699 : 494699 ∈ P := S1 494699 (by norm_num) (by norm_num) (hnz (by norm_num)) 2968193 g2968193 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 494699 g494699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 185704) h  -- d = 185704: 43 | 257+1, 859+1
    rw [show (2:ℕ) ^ 185704 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 160 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 160 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g37883617 : 37883617 ∈ P := S2 37883617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37883617 (by norm_num))
    have g859 : 859 ∈ P := S1 859 (by norm_num) (by norm_num) (hnz (by norm_num)) 37883617 g37883617 (by norm_num)
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 859 g859 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 186136) h  -- d = 186136: 257 | 2^186136+1, 3083+1
    rw [show (2:ℕ) ^ 186136 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 162 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 162 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2978177 : 2978177 ∈ P := S2 2978177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2978177 (by norm_num))
    have g3083 : 3083 ∈ P := S1 3083 (by norm_num) (by norm_num) (hnz (by norm_num)) 2978177 g2978177 (by norm_num)
    exact S4 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num)) 3083 g3083 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 186712) h  -- d = 186712: 29^2 | 31367617+1
    rw [show (2:ℕ) ^ 186712 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 165 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 165 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g31367617 : 31367617 ∈ P := S2 31367617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31367617 (by norm_num))
    exact S6 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 31367617 g31367617 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 186968) h  -- d = 186968: 13 | 2243617+1, 86293+1
    rw [show (2:ℕ) ^ 186968 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 166 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 166 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4487233 : 4487233 ∈ P := S2 4487233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4487233 (by norm_num))
    have g2243617 : 2243617 ∈ P := S1 2243617 (by norm_num) (by norm_num) (hnz (by norm_num)) 4487233 g4487233 (by norm_num)
    have g86293 : 86293 ∈ P := S1 86293 (by norm_num) (by norm_num) (hnz (by norm_num)) 2243617 g2243617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2243617 g2243617 86293 g86293 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 187336) h  -- d = 187336: 17 | 11240161+1, 398581+1
    rw [show (2:ℕ) ^ 187336 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 168 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 168 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11240161 : 11240161 ∈ P := S2 11240161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11240161 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 11240161 g11240161 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 187576) h  -- d = 187576: 67^2 | 5252129+1
    rw [show (2:ℕ) ^ 187576 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 169 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 169 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5252129 : 5252129 ∈ P := S2 5252129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5252129 (by norm_num))
    exact S6 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 5252129 g5252129 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 187912) h  -- d = 187912: 5 | 19+1, 79+1
    rw [show (2:ℕ) ^ 187912 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 171 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 171 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g22549441 : 22549441 ∈ P := S2 22549441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22549441 (by norm_num))
    have g11274721 : 11274721 ∈ P := S1 11274721 (by norm_num) (by norm_num) (hnz (by norm_num)) 22549441 g22549441 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 11274721 g11274721 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 188504) h  -- d = 188504: 5 | 6032129+1, 19+1
    rw [show (2:ℕ) ^ 188504 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 174 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 174 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6032129 : 6032129 ∈ P := S2 6032129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6032129 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6032129 g6032129 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 188792) h  -- d = 188792: 5^2 | 199+1
    rw [show (2:ℕ) ^ 188792 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 175 * 2 ^ 192 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 175 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1510337 : 1510337 ∈ P := S2 1510337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1510337 (by norm_num))
    have g1193 : 1193 ∈ P := S1 1193 (by norm_num) (by norm_num) (hnz (by norm_num)) 1510337 g1510337 (by norm_num)
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 1193 g1193 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 189304) h  -- d = 189304: 5 | 81019+1, 19+1
    rw [show (2:ℕ) ^ 189304 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 178 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 178 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39375233 : 39375233 ∈ P := S2 39375233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39375233 (by norm_num))
    have g81019 : 81019 ∈ P := S1 81019 (by norm_num) (by norm_num) (hnz (by norm_num)) 39375233 g39375233 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 81019 g81019 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 189944) h  -- d = 189944: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 189944 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 181 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 181 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g4558657 : 4558657 ∈ P := S2 4558657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4558657 (by norm_num))
    have g175333 : 175333 ∈ P := S1 175333 (by norm_num) (by norm_num) (hnz (by norm_num)) 4558657 g4558657 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 175333 g175333 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 189976) h  -- d = 189976: 11 | 41034817+1, 43+1
    rw [show (2:ℕ) ^ 189976 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 181 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 181 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g41034817 : 41034817 ∈ P := S2 41034817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41034817 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 41034817 g41034817 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 190088) h  -- d = 190088: 5 | 19+1, 59+1
    rw [show (2:ℕ) ^ 190088 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 182 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 182 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g4562113 : 4562113 ∈ P := S2 4562113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4562113 (by norm_num))
    have g2281057 : 2281057 ∈ P := S1 2281057 (by norm_num) (by norm_num) (hnz (by norm_num)) 4562113 g4562113 (by norm_num)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 2281057 g2281057 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 190136) h  -- d = 190136: 5 | 1521089+1, 19+1
    rw [show (2:ℕ) ^ 190136 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 182 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 182 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1521089 : 1521089 ∈ P := S2 1521089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1521089 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1521089 g1521089 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 190408) h  -- d = 190408: 17 | 761633+1, 398581+1
    rw [show (2:ℕ) ^ 190408 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 184 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 184 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g761633 : 761633 ∈ P := S2 761633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 761633 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 761633 g761633 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 190552) h  -- d = 190552: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 190552 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 184 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 184 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g3048833 : 3048833 ∈ P := S2 3048833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3048833 (by norm_num))
    have g22093 : 22093 ∈ P := S1 22093 (by norm_num) (by norm_num) (hnz (by norm_num)) 3048833 g3048833 (by norm_num)
    have g11047 : 11047 ∈ P := S1 11047 (by norm_num) (by norm_num) (hnz (by norm_num)) 22093 g22093 (by norm_num)
    have g1381 : 1381 ∈ P := S1 1381 (by norm_num) (by norm_num) (hnz (by norm_num)) 11047 g11047 (by norm_num)
    have g691 : 691 ∈ P := S1 691 (by norm_num) (by norm_num) (hnz (by norm_num)) 1381 g1381 (by norm_num)
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 691 g691 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 190984) h  -- d = 190984: 43 | 257+1, 763937+1
    rw [show (2:ℕ) ^ 190984 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 186 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 186 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g763937 : 763937 ∈ P := S2 763937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 763937 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 763937 g763937 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 191144) h  -- d = 191144: 5 | 2293729+1, 19+1
    rw [show (2:ℕ) ^ 191144 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 187 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 187 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2293729 : 2293729 ∈ P := S2 2293729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2293729 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2293729 g2293729 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 191272) h  -- d = 191272: 19 | 398581+1, 911+1
    rw [show (2:ℕ) ^ 191272 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 188 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 188 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g9181057 : 9181057 ∈ P := S2 9181057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9181057 (by norm_num))
    have g911 : 911 ∈ P := S1 911 (by norm_num) (by norm_num) (hnz (by norm_num)) 9181057 g9181057 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 911 g911 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 191432) h  -- d = 191432: 7 | 223+1, 13+1
    rw [show (2:ℕ) ^ 191432 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 189 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 189 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15314561 : 15314561 ∈ P := S2 15314561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15314561 (by norm_num))
    have g5351 : 5351 ∈ P := S1 5351 (by norm_num) (by norm_num) (hnz (by norm_num)) 15314561 g15314561 (by norm_num)
    have g223 : 223 ∈ P := S1 223 (by norm_num) (by norm_num) (hnz (by norm_num)) 5351 g5351 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 223 g223 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 191768) h  -- d = 191768: 5 | 1150609+1, 19+1
    rw [show (2:ℕ) ^ 191768 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 190 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 190 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2301217 : 2301217 ∈ P := S2 2301217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2301217 (by norm_num))
    have g1150609 : 1150609 ∈ P := S1 1150609 (by norm_num) (by norm_num) (hnz (by norm_num)) 2301217 g2301217 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1150609 g1150609 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 191816) h  -- d = 191816: 17 | 3836321+1, 398581+1
    rw [show (2:ℕ) ^ 191816 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 191 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 191 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3836321 : 3836321 ∈ P := S2 3836321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3836321 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 3836321 g3836321 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 192152) h  -- d = 192152: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 192152 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 192 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 192 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g3843041 : 3843041 ∈ P := S2 3843041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3843041 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 3843041 g3843041 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)

theorem gbb6a1c2_c7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({192824, 192968, 193096, 194632, 194696, 195304, 195352, 195784, 196264, 197368, 198232, 198472, 198568, 198728, 198808, 199256, 199544, 199736, 199816, 200248, 200296, 200456, 201352, 201464} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 192824) h  -- d = 192824: 5^2 | 29309249+1
    rw [show (2:ℕ) ^ 192824 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 196 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 196 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g29309249 : 29309249 ∈ P := S2 29309249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29309249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29309249 g29309249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 192968) h  -- d = 192968: 7 | 8490593+1, 83+1
    rw [show (2:ℕ) ^ 192968 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 196 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 196 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8490593 : 8490593 ∈ P := S2 8490593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8490593 (by norm_num))
    have g4631233 : 4631233 ∈ P := S2 4631233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4631233 (by norm_num))
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 4631233 g4631233 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 8490593 g8490593 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 193096) h  -- d = 193096: 17 | 398581+1, 165511+1
    rw [show (2:ℕ) ^ 193096 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 197 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 197 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g2317153 : 2317153 ∈ P := S2 2317153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2317153 (by norm_num))
    have g165511 : 165511 ∈ P := S1 165511 (by norm_num) (by norm_num) (hnz (by norm_num)) 2317153 g2317153 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 165511 g165511 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 194632) h  -- d = 194632: 5 | 778529+1, 19+1
    rw [show (2:ℕ) ^ 194632 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 205 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 205 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g778529 : 778529 ∈ P := S2 778529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 778529 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 778529 g778529 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 194696) h  -- d = 194696: 19 | 2336353+1, 398581+1
    rw [show (2:ℕ) ^ 194696 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 205 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 205 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2336353 : 2336353 ∈ P := S2 2336353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2336353 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2336353 g2336353 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 195304) h  -- d = 195304: 17 | 781217+1, 398581+1
    rw [show (2:ℕ) ^ 195304 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 208 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 208 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g781217 : 781217 ∈ P := S2 781217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 781217 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 781217 g781217 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 195352) h  -- d = 195352: 11 | 43+1, 263+1
    rw [show (2:ℕ) ^ 195352 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 208 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 208 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g23442241 : 23442241 ∈ P := S2 23442241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23442241 (by norm_num))
    have g263 : 263 ∈ P := S1 263 (by norm_num) (by norm_num) (hnz (by norm_num)) 23442241 g23442241 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 263 g263 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 195784) h  -- d = 195784: 5^2 | 149+1
    rw [show (2:ℕ) ^ 195784 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 210 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 210 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g783137 : 783137 ∈ P := S2 783137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 783137 (by norm_num))
    have g130523 : 130523 ∈ P := S1 130523 (by norm_num) (by norm_num) (hnz (by norm_num)) 783137 g783137 (by norm_num)
    have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 130523 g130523 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 196264) h  -- d = 196264: 5 | 21981569+1, 359+1
    rw [show (2:ℕ) ^ 196264 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 213 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 213 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21981569 : 21981569 ∈ P := S2 21981569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21981569 (by norm_num))
    have g359 : 359 ∈ P := S1 359 (by norm_num) (by norm_num) (hnz (by norm_num)) 21981569 g21981569 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 21981569 g21981569 359 g359 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 197368) h  -- d = 197368: 7 | 789473+1, 13+1
    rw [show (2:ℕ) ^ 197368 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 218 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 218 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g789473 : 789473 ∈ P := S2 789473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 789473 (by norm_num))
    have g18797 : 18797 ∈ P := S1 18797 (by norm_num) (by norm_num) (hnz (by norm_num)) 789473 g789473 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 18797 g18797 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 789473 g789473 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 198232) h  -- d = 198232: 5 | 792929+1, 19+1
    rw [show (2:ℕ) ^ 198232 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 223 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 223 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g792929 : 792929 ∈ P := S2 792929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 792929 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 792929 g792929 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 198472) h  -- d = 198472: 11 | 43+1, 8821+1
    rw [show (2:ℕ) ^ 198472 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 224 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 224 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g793889 : 793889 ∈ P := S2 793889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 793889 (by norm_num))
    have g8821 : 8821 ∈ P := S1 8821 (by norm_num) (by norm_num) (hnz (by norm_num)) 793889 g793889 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 8821 g8821 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 198568) h  -- d = 198568: 11 | 43+1, 1191409+1
    rw [show (2:ℕ) ^ 198568 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 224 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 224 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g2382817 : 2382817 ∈ P := S2 2382817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2382817 (by norm_num))
    have g1191409 : 1191409 ∈ P := S1 1191409 (by norm_num) (by norm_num) (hnz (by norm_num)) 2382817 g2382817 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 1191409 g1191409 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 198728) h  -- d = 198728: 43 | 257+1, 4769473+1
    rw [show (2:ℕ) ^ 198728 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 225 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 225 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g4769473 : 4769473 ∈ P := S2 4769473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4769473 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 4769473 g4769473 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 198808) h  -- d = 198808: 11 | 795233+1, 43+1
    rw [show (2:ℕ) ^ 198808 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 226 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 226 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g795233 : 795233 ∈ P := S2 795233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 795233 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 795233 g795233 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 199256) h  -- d = 199256: 11 | 6376193+1, 43+1
    rw [show (2:ℕ) ^ 199256 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 228 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 228 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6376193 : 6376193 ∈ P := S2 6376193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6376193 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 6376193 g6376193 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 199544) h  -- d = 199544: 43 | 257+1, 13568993+1
    rw [show (2:ℕ) ^ 199544 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 229 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 229 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g13568993 : 13568993 ∈ P := S2 13568993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13568993 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 13568993 g13568993 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 199736) h  -- d = 199736: 11 | 2396833+1, 43+1
    rw [show (2:ℕ) ^ 199736 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 230 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 230 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2396833 : 2396833 ∈ P := S2 2396833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2396833 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2396833 g2396833 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 199816) h  -- d = 199816: 11 | 43+1, 197+1
    rw [show (2:ℕ) ^ 199816 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 231 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 231 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g19182337 : 19182337 ∈ P := S2 19182337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19182337 (by norm_num))
    have g787 : 787 ∈ P := S1 787 (by norm_num) (by norm_num) (hnz (by norm_num)) 19182337 g19182337 (by norm_num)
    have g197 : 197 ∈ P := S1 197 (by norm_num) (by norm_num) (hnz (by norm_num)) 787 g787 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 197 g197 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 200248) h  -- d = 200248: 5^2 | 133499+1
    rw [show (2:ℕ) ^ 200248 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 233 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 233 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g800993 : 800993 ∈ P := S2 800993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 800993 (by norm_num))
    have g133499 : 133499 ∈ P := S1 133499 (by norm_num) (by norm_num) (hnz (by norm_num)) 800993 g800993 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 133499 g133499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 200296) h  -- d = 200296: 5 | 919+1, 19+1
    rw [show (2:ℕ) ^ 200296 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 233 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 233 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8011841 : 8011841 ∈ P := S2 8011841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8011841 (by norm_num))
    have g919 : 919 ∈ P := S1 919 (by norm_num) (by norm_num) (hnz (by norm_num)) 8011841 g8011841 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 919 g919 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 200456) h  -- d = 200456: 5^2 | 1603649+1
    rw [show (2:ℕ) ^ 200456 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 234 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 234 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1603649 : 1603649 ∈ P := S2 1603649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1603649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1603649 g1603649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 201352) h  -- d = 201352: 17 | 398581+1, 11321+1
    rw [show (2:ℕ) ^ 201352 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 238 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 238 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g5637857 : 5637857 ∈ P := S2 5637857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5637857 (by norm_num))
    have g11321 : 11321 ∈ P := S1 11321 (by norm_num) (by norm_num) (hnz (by norm_num)) 5637857 g5637857 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 11321 g11321 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 201464) h  -- d = 201464: 17 | 16117121+1, 398581+1
    rw [show (2:ℕ) ^ 201464 = ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 239 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 3 * (2 ^ 200) ^ 239 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16117121 : 16117121 ∈ P := S2 16117121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16117121 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 16117121 g16117121 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)

theorem gbb6a1c2_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ (({145736, 146152, 146824, 147416, 147688, 147736, 148024, 148136, 148424, 148664, 148696, 148744, 149752, 149816, 149944, 150056, 150152, 150344, 151192, 151352, 152344, 152632, 152968, 153448, 153688} : Finset ℕ) ∪
      ({153704, 153848, 154136, 154552, 155048, 155096, 155368, 155432, 155608, 155816, 156328, 156344, 156424, 156472, 156824, 157096, 157592, 157672, 157816, 157912, 158024, 158072, 158104, 158344, 158408} : Finset ℕ) ∪
      ({158744, 159064, 159128, 159352, 159592, 159608, 159784, 159928, 160376, 160744, 161032, 161144, 161848, 161864, 162584, 162728, 162776, 163144, 163288, 163448, 164168, 164344, 164392, 164728, 165128} : Finset ℕ) ∪
      ({165448, 165544, 165656, 165976, 166072, 166184, 166424, 166456, 167432, 168184, 168248, 168472, 168488, 168968, 169816, 170008, 170552, 171208, 171256, 171352, 171464, 172024, 172184, 172456, 172472} : Finset ℕ) ∪
      ({172616, 172888, 172904, 174008, 174136, 174296, 174568, 174712, 175144, 175544, 175688, 176104, 176248, 176296, 176504, 176584, 176728, 176744, 177832, 177976, 178072, 178616, 178744, 178888, 179272} : Finset ℕ) ∪
      ({179528, 179576, 179864, 179992, 180248, 180568, 180904, 181592, 181624, 181672, 181736, 181816, 182264, 182792, 182824, 183016, 183208, 183544, 183704, 183944, 184088, 184136, 184216, 184472, 185144} : Finset ℕ) ∪
      ({185384, 185512, 185704, 186136, 186712, 186968, 187336, 187576, 187912, 188504, 188792, 189304, 189944, 189976, 190088, 190136, 190408, 190552, 190984, 191144, 191272, 191432, 191768, 191816, 192152} : Finset ℕ) ∪
      ({192824, 192968, 193096, 194632, 194696, 195304, 195352, 195784, 196264, 197368, 198232, 198472, 198568, 198728, 198808, 199256, 199544, 199736, 199816, 200248, 200296, 200456, 201352, 201464} : Finset ℕ)),
      m % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact gbb6a1c2_c0 hP h3P E d h
  · exact gbb6a1c2_c1 hP h3P E d h
  · exact gbb6a1c2_c2 hP h3P E d h
  · exact gbb6a1c2_c3 hP h3P E d h
  · exact gbb6a1c2_c4 hP h3P E d h
  · exact gbb6a1c2_c5 hP h3P E d h
  · exact gbb6a1c2_c6 hP h3P E d h
  · exact gbb6a1c2_c7 hP h3P E d h

-- Section 2. The step.
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he b2 b3 hf b5 _ b7 b8 b9 => ?_⟩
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
  have t1 := gbb6a1c2_sieve hP h3P E
  rw [ha] at t1
  have hsub : ∀ k ∈ ({18217, 18269, 18353, 18427, 18461, 18467, 18503, 18517, 18553, 18583, 18587, 18593, 18719, 18727, 18743, 18757, 18769, 18793, 18899, 18919, 19043, 19079, 19121, 19181, 19211, 19213, 19231, 19267, 19319, 19381, 19387, 19421, 19429, 19451, 19477, 19541, 19543, 19553, 19559, 19603} ∪
      {19637, 19699, 19709, 19727, 19739, 19753, 19759, 19763, 19793, 19801, 19843, 19883, 19891, 19919, 19949, 19951, 19973, 19991, 20047, 20093, 20129, 20143, 20231, 20233, 20323, 20341, 20347, 20393, 20411, 20431, 20521, 20543, 20549, 20591, 20641, 20681, 20693, 20707, 20747, 20759} ∪
      {20773, 20803, 20807, 20929, 21023, 21031, 21059, 21061, 21121, 21227, 21251, 21319, 21401, 21407, 21419, 21433, 21503, 21523, 21557, 21559, 21577, 21611, 21613, 21751, 21767, 21787, 21821, 21839, 21893, 21943, 21961, 22013, 22031, 22037, 22063, 22073, 22091, 22093, 22229, 22247} ∪
      {22259, 22327, 22343, 22361, 22409, 22441, 22447, 22483, 22499, 22531, 22571, 22613, 22699, 22703, 22709, 22717, 22727, 22783, 22849, 22853, 22877, 22901, 22943, 22963, 22993, 23011, 23017, 23027, 23059, 23143, 23173, 23189, 23213, 23267, 23339, 23371, 23417, 23447, 23489, 23563} ∪
      {23599, 23663, 23743, 23747, 23761, 23767, 23801, 23819, 23873, 23893, 23909, 23929, 23971, 23977, 24019, 24103, 24121, 24137, 24329, 24337, 24413, 24419, 24473, 24533, 24671, 24779, 24809, 24821, 24841, 24851, 24907, 24943, 24967, 24977, 25031, 25037, 25057, 25169, 25183} : Finset ℕ),
      8 * k ∈ (({145736, 146152, 146824, 147416, 147688, 147736, 148024, 148136, 148424, 148664, 148696, 148744, 149752, 149816, 149944, 150056, 150152, 150344, 151192, 151352, 152344, 152632, 152968, 153448, 153688} : Finset ℕ) ∪
      ({153704, 153848, 154136, 154552, 155048, 155096, 155368, 155432, 155608, 155816, 156328, 156344, 156424, 156472, 156824, 157096, 157592, 157672, 157816, 157912, 158024, 158072, 158104, 158344, 158408} : Finset ℕ) ∪
      ({158744, 159064, 159128, 159352, 159592, 159608, 159784, 159928, 160376, 160744, 161032, 161144, 161848, 161864, 162584, 162728, 162776, 163144, 163288, 163448, 164168, 164344, 164392, 164728, 165128} : Finset ℕ) ∪
      ({165448, 165544, 165656, 165976, 166072, 166184, 166424, 166456, 167432, 168184, 168248, 168472, 168488, 168968, 169816, 170008, 170552, 171208, 171256, 171352, 171464, 172024, 172184, 172456, 172472} : Finset ℕ) ∪
      ({172616, 172888, 172904, 174008, 174136, 174296, 174568, 174712, 175144, 175544, 175688, 176104, 176248, 176296, 176504, 176584, 176728, 176744, 177832, 177976, 178072, 178616, 178744, 178888, 179272} : Finset ℕ) ∪
      ({179528, 179576, 179864, 179992, 180248, 180568, 180904, 181592, 181624, 181672, 181736, 181816, 182264, 182792, 182824, 183016, 183208, 183544, 183704, 183944, 184088, 184136, 184216, 184472, 185144} : Finset ℕ) ∪
      ({185384, 185512, 185704, 186136, 186712, 186968, 187336, 187576, 187912, 188504, 188792, 189304, 189944, 189976, 190088, 190136, 190408, 190552, 190984, 191144, 191272, 191432, 191768, 191816, 192152} : Finset ℕ) ∪
      ({192824, 192968, 193096, 194632, 194696, 195304, 195352, 195784, 196264, 197368, 198232, 198472, 198568, 198728, 198808, 199256, 199544, 199736, 199816, 200248, 200296, 200456, 201352, 201464} : Finset ℕ)) := by decide +kernel
  have hK : ∀ k ∈ ({18217, 18269, 18353, 18427, 18461, 18467, 18503, 18517, 18553, 18583, 18587, 18593, 18719, 18727, 18743, 18757, 18769, 18793, 18899, 18919, 19043, 19079, 19121, 19181, 19211, 19213, 19231, 19267, 19319, 19381, 19387, 19421, 19429, 19451, 19477, 19541, 19543, 19553, 19559, 19603} ∪
      {19637, 19699, 19709, 19727, 19739, 19753, 19759, 19763, 19793, 19801, 19843, 19883, 19891, 19919, 19949, 19951, 19973, 19991, 20047, 20093, 20129, 20143, 20231, 20233, 20323, 20341, 20347, 20393, 20411, 20431, 20521, 20543, 20549, 20591, 20641, 20681, 20693, 20707, 20747, 20759} ∪
      {20773, 20803, 20807, 20929, 21023, 21031, 21059, 21061, 21121, 21227, 21251, 21319, 21401, 21407, 21419, 21433, 21503, 21523, 21557, 21559, 21577, 21611, 21613, 21751, 21767, 21787, 21821, 21839, 21893, 21943, 21961, 22013, 22031, 22037, 22063, 22073, 22091, 22093, 22229, 22247} ∪
      {22259, 22327, 22343, 22361, 22409, 22441, 22447, 22483, 22499, 22531, 22571, 22613, 22699, 22703, 22709, 22717, 22727, 22783, 22849, 22853, 22877, 22901, 22943, 22963, 22993, 23011, 23017, 23027, 23059, 23143, 23173, 23189, 23213, 23267, 23339, 23371, 23417, 23447, 23489, 23563} ∪
      {23599, 23663, 23743, 23747, 23761, 23767, 23801, 23819, 23873, 23893, 23909, 23929, 23971, 23977, 24019, 24103, 24121, 24137, 24329, 24337, 24413, 24419, 24473, 24533, 24671, 24779, 24809, 24821, 24841, 24851, 24907, 24943, 24967, 24977, 25031, 25037, 25057, 25169, 25183} : Finset ℕ),
      padicValNat 2 n % (16 * k) ≠ 8 * k := fun k hk => by
    have := t1 _ (hsub k hk)
    rwa [show 2 * (8 * k) = 16 * k by ring] at this
  by_cases hc : padicValNat 2 n % 1136 = 568
  · exact (h1 n h hiff he b2 b3 hf hc hK b5 b7 b8 b9).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 hf hc hK b5 b7 b8 b9).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
