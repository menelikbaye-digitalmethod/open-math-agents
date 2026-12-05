import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 13, a = padicValNat 2 n = 8 mod 16, a >= 262, and a avoids the classes excluded there)
-- by whether a = padicValNat 2 n is an odd multiple of 488 (the smallest class d = 8 mod 16 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^13 + 1) prod (p + 1) = 2^(a+1) 3^13 prod p over the simple primes p.
-- Since a = 8 mod 16, only classes d = 8 mod 16 matter. The new classes d = 8k beyond the parent's range
-- 400 are listed as k in the hypotheses below (a mod 16k <> 8k).
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   va1_sieve: a is no odd multiple of any of 203 new values d = 8 mod 16, 90184 <= d <= 145624,
--   none of them an odd multiple of a class d <= 400 excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^13 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in a prime with two sources (154), a prime dividing both 2^d+1 and some p+1 (1), a square dividing some p+1 (48).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the new classes give every k listed (checked by decide +kernel), then the case split.
--
-- H1 (OPEN): a mod 976 = 488.   H2 (OPEN): a mod 976 <> 488.
-- Both keep all parent conditions except the parent's list of k (classes 8k up to 89944), which is dropped
-- to make room: those classes follow from the other conditions by the parent file's sieve (y77_sieve),
-- so a proof of H1 or H2 can recover them with no hypothesis. The new classes below are disjoint from them.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1 hiding H1 H2 main

-- H1: a is bounded when a mod 976 = 488.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 976 = 488 →
    (∀ k ∈ ({11273, 11353, 11369, 11371, 11423, 11467, 11489, 11497, 11519, 11537, 11551, 11579, 11593, 11621, 11657, 11681, 11731, 11771, 11779, 11801, 11821, 11831, 11903, 11933, 11953, 11959, 11969, 11981, 12011, 12041, 12043, 12097, 12101, 12109, 12113, 12139, 12241, 12251, 12281, 12329} ∪
      {12347, 12367, 12409, 12413, 12433, 12553, 12577, 12583, 12601, 12611, 12637, 12641, 12647, 12671, 12697, 12703, 12821, 12851, 12919, 12923, 12941, 13033, 13037, 13043, 13093, 13103, 13147, 13183, 13187, 13217, 13241, 13267, 13337, 13367, 13381, 13417, 13441, 13451, 13463, 13513} ∪
      {13523, 13613, 13619, 13723, 13781, 13901, 13999, 14107, 14143, 14153, 14173, 14219, 14249, 14257, 14303, 14347, 14423, 14431, 14437, 14489, 14549, 14551, 14591, 14621, 14713, 14717, 14723, 14741, 14767, 14779, 14821, 14867, 14891, 14969, 15023, 15131, 15149, 15151, 15187, 15193} ∪
      {15259, 15263, 15311, 15319, 15359, 15413, 15427, 15527, 15541, 15551, 15569, 15607, 15643, 15683, 15739, 15773, 15823, 15881, 15901, 15913, 15919, 15923, 16061, 16063, 16067, 16073, 16087, 16097, 16127, 16139, 16183, 16187, 16231, 16267, 16361, 16433, 16453, 16477, 16487, 16519} ∪
      {16529, 16547, 16579, 16589, 16657, 16741, 16747, 16829, 16831, 16921, 16963, 16993, 17027, 17093, 17113, 17137, 17159, 17189, 17209, 17257, 17327, 17377, 17387, 17389, 17399, 17489, 17609, 17681, 17783, 17789, 17851, 17911, 17921, 17923, 17977, 17981, 17987, 18061, 18143, 18169} ∪
      {18181, 18199, 18203} : Finset ℕ),
      padicValNat 2 n % (16 * k) ≠ 8 * k) →
    padicValNat 2 n % 944 = 472 →
    padicValNat 2 n % 48 = 40 →
    padicValNat 2 n % 848 ≠ 424 →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 976 <> 488.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 976 ≠ 488 →
    (∀ k ∈ ({11273, 11353, 11369, 11371, 11423, 11467, 11489, 11497, 11519, 11537, 11551, 11579, 11593, 11621, 11657, 11681, 11731, 11771, 11779, 11801, 11821, 11831, 11903, 11933, 11953, 11959, 11969, 11981, 12011, 12041, 12043, 12097, 12101, 12109, 12113, 12139, 12241, 12251, 12281, 12329} ∪
      {12347, 12367, 12409, 12413, 12433, 12553, 12577, 12583, 12601, 12611, 12637, 12641, 12647, 12671, 12697, 12703, 12821, 12851, 12919, 12923, 12941, 13033, 13037, 13043, 13093, 13103, 13147, 13183, 13187, 13217, 13241, 13267, 13337, 13367, 13381, 13417, 13441, 13451, 13463, 13513} ∪
      {13523, 13613, 13619, 13723, 13781, 13901, 13999, 14107, 14143, 14153, 14173, 14219, 14249, 14257, 14303, 14347, 14423, 14431, 14437, 14489, 14549, 14551, 14591, 14621, 14713, 14717, 14723, 14741, 14767, 14779, 14821, 14867, 14891, 14969, 15023, 15131, 15149, 15151, 15187, 15193} ∪
      {15259, 15263, 15311, 15319, 15359, 15413, 15427, 15527, 15541, 15551, 15569, 15607, 15643, 15683, 15739, 15773, 15823, 15881, 15901, 15913, 15919, 15923, 16061, 16063, 16067, 16073, 16087, 16097, 16127, 16139, 16183, 16187, 16231, 16267, 16361, 16433, 16453, 16477, 16487, 16519} ∪
      {16529, 16547, 16579, 16589, 16657, 16741, 16747, 16829, 16831, 16921, 16963, 16993, 17027, 17093, 17113, 17137, 17159, 17189, 17209, 17257, 17327, 17377, 17387, 17389, 17399, 17489, 17609, 17681, 17783, 17789, 17851, 17911, 17921, 17923, 17977, 17981, 17987, 18061, 18143, 18169} ∪
      {18181, 18199, 18203} : Finset ℕ),
      padicValNat 2 n % (16 * k) ≠ 8 * k) →
    padicValNat 2 n % 944 = 472 →
    padicValNat 2 n % 48 = 40 →
    padicValNat 2 n % 848 ≠ 424 →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem va1_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({90184, 90824, 90952, 90968, 91384, 91736, 91912, 91976, 92152, 92296, 92408, 92632, 92744, 92968, 93256, 93448, 93848, 94168, 94232, 94408, 94568, 94648, 95224, 95464, 95624} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 90184) h  -- d = 90184: 5 | 1082209+1, 19+1
    rw [show (2:ℕ) ^ 90184 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 194 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 194 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1082209 : 1082209 ∈ P := S2 1082209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1082209 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1082209 g1082209 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 90824) h  -- d = 90824: 17 | 398581+1, 67+1
    rw [show (2:ℕ) ^ 90824 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 198 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 198 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g2179777 : 2179777 ∈ P := S2 2179777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2179777 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 2179777 g2179777 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 90952) h  -- d = 90952: 17 | 398581+1, 67+1
    rw [show (2:ℕ) ^ 90952 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 198 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 198 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g363809 : 363809 ∈ P := S2 363809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 363809 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 363809 g363809 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 90968) h  -- d = 90968: 43 | 257+1, 859+1
    rw [show (2:ℕ) ^ 90968 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 198 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 198 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g1819361 : 1819361 ∈ P := S2 1819361 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1819361 (by norm_num))
    have g859 : 859 ∈ P := S1 859 (by norm_num) (by norm_num) (hnz (by norm_num)) 1819361 g1819361 (by norm_num)
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 859 g859 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 91384) h  -- d = 91384: 19^2 | 16814657+1
    rw [show (2:ℕ) ^ 91384 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 200 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 200 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16814657 : 16814657 ∈ P := S2 16814657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16814657 (by norm_num))
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 16814657 g16814657 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 91736) h  -- d = 91736: 7^2 | 1100833+1
    rw [show (2:ℕ) ^ 91736 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 202 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 202 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1100833 : 1100833 ∈ P := S2 1100833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1100833 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1100833 g1100833 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 91912) h  -- d = 91912: 5^2 | 367649+1
    rw [show (2:ℕ) ^ 91912 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 203 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 203 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g367649 : 367649 ∈ P := S2 367649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 367649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 367649 g367649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 91976) h  -- d = 91976: 257 | 2^91976+1, 11037121+1
    rw [show (2:ℕ) ^ 91976 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 203 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 203 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11037121 : 11037121 ∈ P := S2 11037121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11037121 (by norm_num))
    exact S4 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num)) 11037121 g11037121 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 92152) h  -- d = 92152: 11 | 368609+1, 43+1
    rw [show (2:ℕ) ^ 92152 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 204 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 204 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g368609 : 368609 ∈ P := S2 368609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 368609 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 368609 g368609 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 92296) h  -- d = 92296: 11 | 43+1, 79111+1
    rw [show (2:ℕ) ^ 92296 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 205 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 205 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g1107553 : 1107553 ∈ P := S2 1107553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1107553 (by norm_num))
    have g79111 : 79111 ∈ P := S1 79111 (by norm_num) (by norm_num) (hnz (by norm_num)) 1107553 g1107553 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 79111 g79111 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 92408) h  -- d = 92408: 5^2 | 5174849+1
    rw [show (2:ℕ) ^ 92408 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 206 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 206 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5174849 : 5174849 ∈ P := S2 5174849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5174849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5174849 g5174849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 92632) h  -- d = 92632: 5 | 370529+1, 179+1
    rw [show (2:ℕ) ^ 92632 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 207 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 207 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g370529 : 370529 ∈ P := S2 370529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 370529 (by norm_num))
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 370529 g370529 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 370529 g370529 179 g179 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 92744) h  -- d = 92744: 19^2 | 680123+1
    rw [show (2:ℕ) ^ 92744 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 207 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 207 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4080737 : 4080737 ∈ P := S2 4080737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4080737 (by norm_num))
    have g680123 : 680123 ∈ P := S1 680123 (by norm_num) (by norm_num) (hnz (by norm_num)) 4080737 g4080737 (by norm_num)
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 680123 g680123 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 92968) h  -- d = 92968: 5 | 1487489+1, 179+1
    rw [show (2:ℕ) ^ 92968 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 208 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 208 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1487489 : 1487489 ∈ P := S2 1487489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1487489 (by norm_num))
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 1487489 g1487489 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1487489 g1487489 179 g179 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 93256) h  -- d = 93256: 11 | 43+1, 62171+1
    rw [show (2:ℕ) ^ 93256 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 210 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 210 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g1492097 : 1492097 ∈ P := S2 1492097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1492097 (by norm_num))
    have g248683 : 248683 ∈ P := S1 248683 (by norm_num) (by norm_num) (hnz (by norm_num)) 1492097 g1492097 (by norm_num)
    have g62171 : 62171 ∈ P := S1 62171 (by norm_num) (by norm_num) (hnz (by norm_num)) 248683 g248683 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 62171 g62171 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 93448) h  -- d = 93448: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 93448 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 211 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 211 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g5980673 : 5980673 ∈ P := S2 5980673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5980673 (by norm_num))
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 5980673 g5980673 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 93848) h  -- d = 93848: 17 | 398581+1, 271+1
    rw [show (2:ℕ) ^ 93848 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 213 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 213 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g12387937 : 12387937 ∈ P := S2 12387937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12387937 (by norm_num))
    have g3793 : 3793 ∈ P := S1 3793 (by norm_num) (by norm_num) (hnz (by norm_num)) 12387937 g12387937 (by norm_num)
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 3793 g3793 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 271 g271 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 94168) h  -- d = 94168: 7^2 | 28627073+1
    rw [show (2:ℕ) ^ 94168 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 214 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 214 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28627073 : 28627073 ∈ P := S2 28627073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28627073 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 28627073 g28627073 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 94232) h  -- d = 94232: 43^2 | 26008033+1
    rw [show (2:ℕ) ^ 94232 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 215 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 215 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26008033 : 26008033 ∈ P := S2 26008033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26008033 (by norm_num))
    exact S6 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 26008033 g26008033 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 94408) h  -- d = 94408: 5 | 62939+1, 19+1
    rw [show (2:ℕ) ^ 94408 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 216 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 216 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g377633 : 377633 ∈ P := S2 377633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 377633 (by norm_num))
    have g62939 : 62939 ∈ P := S1 62939 (by norm_num) (by norm_num) (hnz (by norm_num)) 377633 g377633 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 62939 g62939 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 94568) h  -- d = 94568: 11 | 1891361+1, 43+1
    rw [show (2:ℕ) ^ 94568 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 216 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 216 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1891361 : 1891361 ∈ P := S2 1891361 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1891361 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1891361 g1891361 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 94648) h  -- d = 94648: 19 | 378593+1, 398581+1
    rw [show (2:ℕ) ^ 94648 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 217 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 217 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g378593 : 378593 ∈ P := S2 378593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 378593 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 378593 g378593 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 95224) h  -- d = 95224: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 95224 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 220 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 220 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g6094337 : 6094337 ∈ P := S2 6094337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6094337 (by norm_num))
    have g1015723 : 1015723 ∈ P := S1 1015723 (by norm_num) (by norm_num) (hnz (by norm_num)) 6094337 g6094337 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 1015723 g1015723 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 95464) h  -- d = 95464: 19 | 4964129+1, 398581+1
    rw [show (2:ℕ) ^ 95464 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 221 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 221 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4964129 : 4964129 ∈ P := S2 4964129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4964129 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 4964129 g4964129 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 95624) h  -- d = 95624: 11 | 1912481+1, 43+1
    rw [show (2:ℕ) ^ 95624 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 222 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 222 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1912481 : 1912481 ∈ P := S2 1912481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1912481 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1912481 g1912481 43 g43 (by norm_num) (by norm_num)) (by norm_num)

theorem va1_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({95672, 95752, 95848, 96088, 96328, 96344, 96776, 96808, 96872, 96904, 97112, 97928, 98008, 98248, 98632, 98776, 98936, 99272, 99304, 99464, 100424, 100616, 100664, 100808, 100888} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 95672) h  -- d = 95672: 13 | 39103+1, 103+1
    rw [show (2:ℕ) ^ 95672 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 222 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 222 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28701601 : 28701601 ∈ P := S2 28701601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28701601 (by norm_num))
    have g39103 : 39103 ∈ P := S1 39103 (by norm_num) (by norm_num) (hnz (by norm_num)) 28701601 g28701601 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 39103 g39103 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 95752) h  -- d = 95752: 7^2 | 1532033+1
    rw [show (2:ℕ) ^ 95752 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 222 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 222 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1532033 : 1532033 ∈ P := S2 1532033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1532033 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1532033 g1532033 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 95848) h  -- d = 95848: 11 | 383393+1, 43+1
    rw [show (2:ℕ) ^ 95848 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 223 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 223 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g383393 : 383393 ∈ P := S2 383393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 383393 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 383393 g383393 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 96088) h  -- d = 96088: 5 | 576529+1, 19+1
    rw [show (2:ℕ) ^ 96088 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 224 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 224 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1153057 : 1153057 ∈ P := S2 1153057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1153057 (by norm_num))
    have g576529 : 576529 ∈ P := S1 576529 (by norm_num) (by norm_num) (hnz (by norm_num)) 1153057 g1153057 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 576529 g576529 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 96328) h  -- d = 96328: 13 | 103+1, 10321+1
    rw [show (2:ℕ) ^ 96328 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 225 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 225 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g2311873 : 2311873 ∈ P := S2 2311873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2311873 (by norm_num))
    have g1155937 : 1155937 ∈ P := S1 1155937 (by norm_num) (by norm_num) (hnz (by norm_num)) 2311873 g2311873 (by norm_num)
    have g82567 : 82567 ∈ P := S1 82567 (by norm_num) (by norm_num) (hnz (by norm_num)) 1155937 g1155937 (by norm_num)
    have g10321 : 10321 ∈ P := S1 10321 (by norm_num) (by norm_num) (hnz (by norm_num)) 82567 g82567 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 10321 g10321 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 96344) h  -- d = 96344: 5 | 29+1, 30269+1
    rw [show (2:ℕ) ^ 96344 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 225 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 225 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15800417 : 15800417 ∈ P := S2 15800417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15800417 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 15800417 g15800417 (by norm_num)
    have g30269 : 30269 ∈ P := S1 30269 (by norm_num) (by norm_num) (hnz (by norm_num)) 15800417 g15800417 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 30269 g30269 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 96776) h  -- d = 96776: 11 | 1161313+1, 43+1
    rw [show (2:ℕ) ^ 96776 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 227 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 227 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1161313 : 1161313 ∈ P := S2 1161313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1161313 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1161313 g1161313 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 96808) h  -- d = 96808: 5 | 809+1, 19+1
    rw [show (2:ℕ) ^ 96808 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 228 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 228 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22459457 : 22459457 ∈ P := S2 22459457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22459457 (by norm_num))
    have g809 : 809 ∈ P := S1 809 (by norm_num) (by norm_num) (hnz (by norm_num)) 22459457 g22459457 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 809 g809 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 96872) h  -- d = 96872: 5 | 2324929+1, 29+1
    rw [show (2:ℕ) ^ 96872 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 228 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 228 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2324929 : 2324929 ∈ P := S2 2324929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2324929 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 2324929 g2324929 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2324929 g2324929 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 96904) h  -- d = 96904: 19 | 2713313+1, 398581+1
    rw [show (2:ℕ) ^ 96904 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 228 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 228 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2713313 : 2713313 ∈ P := S2 2713313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2713313 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2713313 g2713313 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 97112) h  -- d = 97112: 5 | 2330689+1, 233069+1
    rw [show (2:ℕ) ^ 97112 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 229 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 229 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2330689 : 2330689 ∈ P := S2 2330689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2330689 (by norm_num))
    have g233069 : 233069 ∈ P := S1 233069 (by norm_num) (by norm_num) (hnz (by norm_num)) 2330689 g2330689 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2330689 g2330689 233069 g233069 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 97928) h  -- d = 97928: 5^2 | 21152449+1
    rw [show (2:ℕ) ^ 97928 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 233 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 233 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21152449 : 21152449 ∈ P := S2 21152449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21152449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 21152449 g21152449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 98008) h  -- d = 98008: 7^2 | 293+1
    rw [show (2:ℕ) ^ 98008 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 234 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 234 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g392033 : 392033 ∈ P := S2 392033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 392033 (by norm_num))
    have g293 : 293 ∈ P := S1 293 (by norm_num) (by norm_num) (hnz (by norm_num)) 392033 g392033 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 293 g293 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 98248) h  -- d = 98248: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 98248 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 235 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 235 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g1178977 : 1178977 ∈ P := S2 1178977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1178977 (by norm_num))
    have g2083 : 2083 ∈ P := S1 2083 (by norm_num) (by norm_num) (hnz (by norm_num)) 1178977 g1178977 (by norm_num)
    have g521 : 521 ∈ P := S1 521 (by norm_num) (by norm_num) (hnz (by norm_num)) 2083 g2083 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 521 g521 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 98632) h  -- d = 98632: 19 | 8679617+1, 398581+1
    rw [show (2:ℕ) ^ 98632 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 237 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 237 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8679617 : 8679617 ∈ P := S2 8679617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8679617 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 8679617 g8679617 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 98776) h  -- d = 98776: 5 | 22520929+1, 2539+1
    rw [show (2:ℕ) ^ 98776 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 237 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 237 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22520929 : 22520929 ∈ P := S2 22520929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22520929 (by norm_num))
    have g2539 : 2539 ∈ P := S1 2539 (by norm_num) (by norm_num) (hnz (by norm_num)) 22520929 g22520929 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 22520929 g22520929 2539 g2539 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 98936) h  -- d = 98936: 19 | 1187233+1, 398581+1
    rw [show (2:ℕ) ^ 98936 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 238 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 238 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1187233 : 1187233 ∈ P := S2 1187233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1187233 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1187233 g1187233 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 99272) h  -- d = 99272: 11 | 43+1, 19183+1
    rw [show (2:ℕ) ^ 99272 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 240 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 240 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g7941761 : 7941761 ∈ P := S2 7941761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7941761 (by norm_num))
    have g19183 : 19183 ∈ P := S1 19183 (by norm_num) (by norm_num) (hnz (by norm_num)) 7941761 g7941761 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 19183 g19183 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 99304) h  -- d = 99304: 5 | 239+1, 59+1
    rw [show (2:ℕ) ^ 99304 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 240 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 240 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g397217 : 397217 ∈ P := S2 397217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 397217 (by norm_num))
    have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 397217 g397217 (by norm_num)
    have g8341537 : 8341537 ∈ P := S2 8341537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8341537 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 8341537 g8341537 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 239 g239 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 99464) h  -- d = 99464: 19^2 | 2887+1
    rw [show (2:ℕ) ^ 99464 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 241 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 241 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8354977 : 8354977 ∈ P := S2 8354977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8354977 (by norm_num))
    have g2887 : 2887 ∈ P := S1 2887 (by norm_num) (by norm_num) (hnz (by norm_num)) 8354977 g8354977 (by norm_num)
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2887 g2887 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 100424) h  -- d = 100424: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 100424 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 246 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 246 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1205089 : 1205089 ∈ P := S2 1205089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1205089 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 1205089 g1205089 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 100616) h  -- d = 100616: 17 | 398581+1, 67+1
    rw [show (2:ℕ) ^ 100616 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 247 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 247 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g12073921 : 12073921 ∈ P := S2 12073921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12073921 (by norm_num))
    have g862423 : 862423 ∈ P := S1 862423 (by norm_num) (by norm_num) (hnz (by norm_num)) 12073921 g12073921 (by norm_num)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 862423 g862423 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 100664) h  -- d = 100664: 11^2 | 21340769+1
    rw [show (2:ℕ) ^ 100664 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 247 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 247 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21340769 : 21340769 ∈ P := S2 21340769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21340769 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 21340769 g21340769 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 100808) h  -- d = 100808: 7 | 1209697+1, 1217+1
    rw [show (2:ℕ) ^ 100808 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 248 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 248 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1209697 : 1209697 ∈ P := S2 1209697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1209697 (by norm_num))
    have g1217 : 1217 ∈ P := S1 1217 (by norm_num) (by norm_num) (hnz (by norm_num)) 1209697 g1209697 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1209697 g1209697 1217 g1217 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 100888) h  -- d = 100888: 103 | 403553+1, 617+1
    rw [show (2:ℕ) ^ 100888 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 248 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 248 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g403553 : 403553 ∈ P := S2 403553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 403553 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 403553 g403553 617 g617 (by norm_num) (by norm_num)) (by norm_num)

theorem va1_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({101096, 101128, 101176, 101368, 101576, 101624, 102568, 102808, 103352, 103384, 103528, 104264, 104296, 104344, 104744, 104824, 105176, 105464, 105496, 105736, 105928, 106136, 106696, 106936, 107048} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 101096) h  -- d = 101096: 5 | 89+1, 19+1
    rw [show (2:ℕ) ^ 101096 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 249 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 249 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15770977 : 15770977 ∈ P := S2 15770977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15770977 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 15770977 g15770977 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 101128) h  -- d = 101128: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 101128 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 249 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 249 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g8494753 : 8494753 ∈ P := S2 8494753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8494753 (by norm_num))
    have g4247377 : 4247377 ∈ P := S1 4247377 (by norm_num) (by norm_num) (hnz (by norm_num)) 8494753 g8494753 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 4247377 g4247377 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 101176) h  -- d = 101176: 11^2 | 1214113+1
    rw [show (2:ℕ) ^ 101176 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 249 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 249 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1214113 : 1214113 ∈ P := S2 1214113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1214113 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1214113 g1214113 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 101368) h  -- d = 101368: 19^2 | 129959+1
    rw [show (2:ℕ) ^ 101368 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 250 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 250 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10136801 : 10136801 ∈ P := S2 10136801 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10136801 (by norm_num))
    have g129959 : 129959 ∈ P := S1 129959 (by norm_num) (by norm_num) (hnz (by norm_num)) 10136801 g10136801 (by norm_num)
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 129959 g129959 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 101576) h  -- d = 101576: 17 | 17064769+1, 398581+1
    rw [show (2:ℕ) ^ 101576 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 251 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 251 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17064769 : 17064769 ∈ P := S2 17064769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17064769 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 17064769 g17064769 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 101624) h  -- d = 101624: 5^2 | 121949+1
    rw [show (2:ℕ) ^ 101624 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 252 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 252 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1219489 : 1219489 ∈ P := S2 1219489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1219489 (by norm_num))
    have g121949 : 121949 ∈ P := S1 121949 (by norm_num) (by norm_num) (hnz (by norm_num)) 1219489 g1219489 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 121949 g121949 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 102568) h  -- d = 102568: 11 | 1641089+1, 43+1
    rw [show (2:ℕ) ^ 102568 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 0 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 0 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1641089 : 1641089 ∈ P := S2 1641089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1641089 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1641089 g1641089 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 102808) h  -- d = 102808: 5 | 53639+1, 19+1
    rw [show (2:ℕ) ^ 102808 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 2 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 2 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2467393 : 2467393 ∈ P := S2 2467393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2467393 (by norm_num))
    have g53639 : 53639 ∈ P := S1 53639 (by norm_num) (by norm_num) (hnz (by norm_num)) 2467393 g2467393 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 53639 g53639 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 103352) h  -- d = 103352: 11 | 21083809+1, 43+1
    rw [show (2:ℕ) ^ 103352 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 4 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 4 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21083809 : 21083809 ∈ P := S2 21083809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21083809 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 21083809 g21083809 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 103384) h  -- d = 103384: 11 | 43+1, 439+1
    rw [show (2:ℕ) ^ 103384 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 4 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 4 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g413537 : 413537 ∈ P := S2 413537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 413537 (by norm_num))
    have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 413537 g413537 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 439 g439 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 103528) h  -- d = 103528: 5 | 19+1, 109+1
    rw [show (2:ℕ) ^ 103528 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 5 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 5 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g4141121 : 4141121 ∈ P := S2 4141121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4141121 (by norm_num))
    have g690187 : 690187 ∈ P := S1 690187 (by norm_num) (by norm_num) (hnz (by norm_num)) 4141121 g4141121 (by norm_num)
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 690187 g690187 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 109 g109 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 104264) h  -- d = 104264: 5 | 32530369+1, 29+1
    rw [show (2:ℕ) ^ 104264 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 9 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 9 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g32530369 : 32530369 ∈ P := S2 32530369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32530369 (by norm_num))
    have g27525697 : 27525697 ∈ P := S2 27525697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27525697 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 27525697 g27525697 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 32530369 g32530369 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 104296) h  -- d = 104296: 5 | 11263969+1, 19+1
    rw [show (2:ℕ) ^ 104296 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 9 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 9 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22527937 : 22527937 ∈ P := S2 22527937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22527937 (by norm_num))
    have g11263969 : 11263969 ∈ P := S1 11263969 (by norm_num) (by norm_num) (hnz (by norm_num)) 22527937 g22527937 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11263969 g11263969 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 104344) h  -- d = 104344: 7 | 13+1, 223+1
    rw [show (2:ℕ) ^ 104344 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 9 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 9 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g417377 : 417377 ∈ P := S2 417377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 417377 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 417377 g417377 (by norm_num)
    have g5351 : 5351 ∈ P := S1 5351 (by norm_num) (by norm_num) (hnz (by norm_num)) 417377 g417377 (by norm_num)
    have g223 : 223 ∈ P := S1 223 (by norm_num) (by norm_num) (hnz (by norm_num)) 5351 g5351 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 223 g223 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 104744) h  -- d = 104744: 11 | 17178017+1, 43+1
    rw [show (2:ℕ) ^ 104744 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 11 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 11 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17178017 : 17178017 ∈ P := S2 17178017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17178017 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 17178017 g17178017 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 104824) h  -- d = 104824: 17 | 8805217+1, 398581+1
    rw [show (2:ℕ) ^ 104824 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 12 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 12 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8805217 : 8805217 ∈ P := S2 8805217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8805217 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 8805217 g8805217 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 105176) h  -- d = 105176: 5 | 19+1, 9439+1
    rw [show (2:ℕ) ^ 105176 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 13 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 13 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g5889857 : 5889857 ∈ P := S2 5889857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5889857 (by norm_num))
    have g75511 : 75511 ∈ P := S1 75511 (by norm_num) (by norm_num) (hnz (by norm_num)) 5889857 g5889857 (by norm_num)
    have g9439 : 9439 ∈ P := S1 9439 (by norm_num) (by norm_num) (hnz (by norm_num)) 75511 g75511 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 9439 g9439 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 105464) h  -- d = 105464: 11 | 7593409+1, 43+1
    rw [show (2:ℕ) ^ 105464 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 15 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 15 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7593409 : 7593409 ∈ P := S2 7593409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7593409 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 7593409 g7593409 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 105496) h  -- d = 105496: 5 | 479+1, 19+1
    rw [show (2:ℕ) ^ 105496 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 15 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 15 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27006977 : 27006977 ∈ P := S2 27006977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27006977 (by norm_num))
    have g479 : 479 ∈ P := S1 479 (by norm_num) (by norm_num) (hnz (by norm_num)) 27006977 g27006977 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 479 g479 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 105736) h  -- d = 105736: 19 | 11842433+1, 398581+1
    rw [show (2:ℕ) ^ 105736 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 16 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 16 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11842433 : 11842433 ∈ P := S2 11842433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11842433 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 11842433 g11842433 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 105928) h  -- d = 105928: 11 | 43+1, 70619+1
    rw [show (2:ℕ) ^ 105928 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 17 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 17 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g423713 : 423713 ∈ P := S2 423713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 423713 (by norm_num))
    have g70619 : 70619 ∈ P := S1 70619 (by norm_num) (by norm_num) (hnz (by norm_num)) 423713 g423713 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 70619 g70619 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 106136) h  -- d = 106136: 7^2 | 881+1
    rw [show (2:ℕ) ^ 106136 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 18 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 18 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7641793 : 7641793 ∈ P := S2 7641793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7641793 (by norm_num))
    have g881 : 881 ∈ P := S1 881 (by norm_num) (by norm_num) (hnz (by norm_num)) 7641793 g7641793 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 881 g881 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 106696) h  -- d = 106696: 5 | 19+1, 719+1
    rw [show (2:ℕ) ^ 106696 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 21 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 21 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g6401761 : 6401761 ∈ P := S2 6401761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6401761 (by norm_num))
    have g3200881 : 3200881 ∈ P := S1 3200881 (by norm_num) (by norm_num) (hnz (by norm_num)) 6401761 g6401761 (by norm_num)
    have g30197 : 30197 ∈ P := S1 30197 (by norm_num) (by norm_num) (hnz (by norm_num)) 3200881 g3200881 (by norm_num)
    have g719 : 719 ∈ P := S1 719 (by norm_num) (by norm_num) (hnz (by norm_num)) 30197 g30197 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 719 g719 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 106936) h  -- d = 106936: 5 | 15826529+1, 19+1
    rw [show (2:ℕ) ^ 106936 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 22 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 22 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15826529 : 15826529 ∈ P := S2 15826529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15826529 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 15826529 g15826529 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 107048) h  -- d = 107048: 19 | 398581+1, 4673+1
    rw [show (2:ℕ) ^ 107048 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 23 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 23 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g4710113 : 4710113 ∈ P := S2 4710113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4710113 (by norm_num))
    have g261673 : 261673 ∈ P := S1 261673 (by norm_num) (by norm_num) (hnz (by norm_num)) 4710113 g4710113 (by norm_num)
    have g18691 : 18691 ∈ P := S1 18691 (by norm_num) (by norm_num) (hnz (by norm_num)) 261673 g261673 (by norm_num)
    have g4673 : 4673 ∈ P := S1 4673 (by norm_num) (by norm_num) (hnz (by norm_num)) 18691 g18691 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 4673 g4673 (by norm_num) (by norm_num)) (by norm_num)

theorem va1_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({107336, 107528, 107608, 107704, 108104, 108184, 108904, 108952, 109784, 110248, 111208, 111992, 112856, 113144, 113224, 113384, 113752, 113992, 114056, 114424, 114776, 115384, 115448, 115496, 115912} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 107336) h  -- d = 107336: 11 | 1288033+1, 43+1
    rw [show (2:ℕ) ^ 107336 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 24 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 24 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1288033 : 1288033 ∈ P := S2 1288033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1288033 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1288033 g1288033 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 107528) h  -- d = 107528: 17 | 6021569+1, 398581+1
    rw [show (2:ℕ) ^ 107528 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 25 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 25 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6021569 : 6021569 ∈ P := S2 6021569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6021569 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 6021569 g6021569 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 107608) h  -- d = 107608: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 107608 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 26 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 26 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g430433 : 430433 ∈ P := S2 430433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 430433 (by norm_num))
    have g2657 : 2657 ∈ P := S1 2657 (by norm_num) (by norm_num) (hnz (by norm_num)) 430433 g430433 (by norm_num)
    have g443 : 443 ∈ P := S1 443 (by norm_num) (by norm_num) (hnz (by norm_num)) 2657 g2657 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 443 g443 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 107704) h  -- d = 107704: 7^2 | 5169793+1
    rw [show (2:ℕ) ^ 107704 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 26 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 26 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5169793 : 5169793 ∈ P := S2 5169793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5169793 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 5169793 g5169793 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 108104) h  -- d = 108104: 19 | 11675233+1, 398581+1
    rw [show (2:ℕ) ^ 108104 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 28 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 28 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11675233 : 11675233 ∈ P := S2 11675233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11675233 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 11675233 g11675233 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 108184) h  -- d = 108184: 5^2 | 18607649+1
    rw [show (2:ℕ) ^ 108184 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 28 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 28 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18607649 : 18607649 ∈ P := S2 18607649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18607649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 18607649 g18607649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 108904) h  -- d = 108904: 5^2 | 1306849+1
    rw [show (2:ℕ) ^ 108904 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 32 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 32 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1306849 : 1306849 ∈ P := S2 1306849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1306849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1306849 g1306849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 108952) h  -- d = 108952: 5 | 290539+1, 19+1
    rw [show (2:ℕ) ^ 108952 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 32 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 32 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1743233 : 1743233 ∈ P := S2 1743233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1743233 (by norm_num))
    have g290539 : 290539 ∈ P := S1 290539 (by norm_num) (by norm_num) (hnz (by norm_num)) 1743233 g1743233 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 290539 g290539 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 109784) h  -- d = 109784: 5 | 1317409+1, 19+1
    rw [show (2:ℕ) ^ 109784 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 36 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 36 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1317409 : 1317409 ∈ P := S2 1317409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1317409 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1317409 g1317409 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 110248) h  -- d = 110248: 19 | 7937857+1, 398581+1
    rw [show (2:ℕ) ^ 110248 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 39 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 39 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7937857 : 7937857 ∈ P := S2 7937857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7937857 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 7937857 g7937857 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 111208) h  -- d = 111208: 13 | 444833+1, 103+1
    rw [show (2:ℕ) ^ 111208 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 44 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 44 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g444833 : 444833 ∈ P := S2 444833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 444833 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 444833 g444833 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 111992) h  -- d = 111992: 11 | 26878081+1, 43+1
    rw [show (2:ℕ) ^ 111992 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 47 * 2 ^ 192 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 47 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26878081 : 26878081 ∈ P := S2 26878081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26878081 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 26878081 g26878081 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 112856) h  -- d = 112856: 5 | 19+1, 4219+1
    rw [show (2:ℕ) ^ 112856 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 52 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 52 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g10834177 : 10834177 ∈ P := S2 10834177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10834177 (by norm_num))
    have g50627 : 50627 ∈ P := S1 50627 (by norm_num) (by norm_num) (hnz (by norm_num)) 10834177 g10834177 (by norm_num)
    have g4219 : 4219 ∈ P := S1 4219 (by norm_num) (by norm_num) (hnz (by norm_num)) 50627 g50627 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 4219 g4219 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 113144) h  -- d = 113144: 5 | 19+1, 1357729+1
    rw [show (2:ℕ) ^ 113144 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 53 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 53 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g5430913 : 5430913 ∈ P := S2 5430913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5430913 (by norm_num))
    have g2715457 : 2715457 ∈ P := S1 2715457 (by norm_num) (by norm_num) (hnz (by norm_num)) 5430913 g5430913 (by norm_num)
    have g1357729 : 1357729 ∈ P := S1 1357729 (by norm_num) (by norm_num) (hnz (by norm_num)) 2715457 g2715457 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 1357729 g1357729 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 113224) h  -- d = 113224: 19 | 1358689+1, 398581+1
    rw [show (2:ℕ) ^ 113224 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 54 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 54 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1358689 : 1358689 ∈ P := S2 1358689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1358689 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1358689 g1358689 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 113384) h  -- d = 113384: 5 | 19+1, 79+1
    rw [show (2:ℕ) ^ 113384 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 54 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 54 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g907073 : 907073 ∈ P := S2 907073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 907073 (by norm_num))
    have g313 : 313 ∈ P := S1 313 (by norm_num) (by norm_num) (hnz (by norm_num)) 907073 g907073 (by norm_num)
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 113752) h  -- d = 113752: 5 | 19+1, 3889+1
    rw [show (2:ℕ) ^ 113752 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 56 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 56 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g1820033 : 1820033 ∈ P := S2 1820033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1820033 (by norm_num))
    have g101113 : 101113 ∈ P := S1 101113 (by norm_num) (by norm_num) (hnz (by norm_num)) 1820033 g1820033 (by norm_num)
    have g3889 : 3889 ∈ P := S1 3889 (by norm_num) (by norm_num) (hnz (by norm_num)) 101113 g101113 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 3889 g3889 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 113992) h  -- d = 113992: 5^2 | 15199+1
    rw [show (2:ℕ) ^ 113992 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 57 * 2 ^ 192 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 57 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g455969 : 455969 ∈ P := S2 455969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 455969 (by norm_num))
    have g15199 : 15199 ∈ P := S1 15199 (by norm_num) (by norm_num) (hnz (by norm_num)) 455969 g455969 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 15199 g15199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 114056) h  -- d = 114056: 5^2 | 912449+1
    rw [show (2:ℕ) ^ 114056 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 58 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 58 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g912449 : 912449 ∈ P := S2 912449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 912449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 912449 g912449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 114424) h  -- d = 114424: 13 | 76283+1, 103+1
    rw [show (2:ℕ) ^ 114424 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 60 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 60 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g457697 : 457697 ∈ P := S2 457697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 457697 (by norm_num))
    have g76283 : 76283 ∈ P := S1 76283 (by norm_num) (by norm_num) (hnz (by norm_num)) 457697 g457697 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 76283 g76283 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 114776) h  -- d = 114776: 5 | 8952529+1, 19+1
    rw [show (2:ℕ) ^ 114776 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 61 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 61 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17905057 : 17905057 ∈ P := S2 17905057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17905057 (by norm_num))
    have g8952529 : 8952529 ∈ P := S1 8952529 (by norm_num) (by norm_num) (hnz (by norm_num)) 17905057 g17905057 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8952529 g8952529 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 115384) h  -- d = 115384: 7^2 | 35999809+1
    rw [show (2:ℕ) ^ 115384 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 64 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 64 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35999809 : 35999809 ∈ P := S2 35999809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35999809 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 35999809 g35999809 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 115448) h  -- d = 115448: 7^2 | 2770753+1
    rw [show (2:ℕ) ^ 115448 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 65 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 65 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2770753 : 2770753 ∈ P := S2 2770753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2770753 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2770753 g2770753 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 115496) h  -- d = 115496: 5 | 709+1, 359+1
    rw [show (2:ℕ) ^ 115496 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 65 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 65 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2309921 : 2309921 ∈ P := S2 2309921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2309921 (by norm_num))
    have g709 : 709 ∈ P := S1 709 (by norm_num) (by norm_num) (hnz (by norm_num)) 2309921 g2309921 (by norm_num)
    have g20327297 : 20327297 ∈ P := S2 20327297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20327297 (by norm_num))
    have g359 : 359 ∈ P := S1 359 (by norm_num) (by norm_num) (hnz (by norm_num)) 20327297 g20327297 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 709 g709 359 g359 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 115912) h  -- d = 115912: 5^2 | 463649+1
    rw [show (2:ℕ) ^ 115912 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 67 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 67 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g463649 : 463649 ∈ P := S2 463649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 463649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 463649 g463649 (by norm_num)

theorem va1_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({116392, 116408, 116728, 116968, 117704, 117736, 117784, 117928, 118136, 118232, 118568, 118936, 119128, 119752, 120184, 121048, 121192, 121208, 121496, 121544, 122072, 122104, 122488, 122552, 122872} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 116392) h  -- d = 116392: 17 | 398581+1, 271+1
    rw [show (2:ℕ) ^ 116392 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 69 * 2 ^ 192 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 69 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g3258977 : 3258977 ∈ P := S2 3258977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3258977 (by norm_num))
    have g543163 : 543163 ∈ P := S1 543163 (by norm_num) (by norm_num) (hnz (by norm_num)) 3258977 g3258977 (by norm_num)
    have g541 : 541 ∈ P := S1 541 (by norm_num) (by norm_num) (hnz (by norm_num)) 543163 g543163 (by norm_num)
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 541 g541 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 271 g271 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 116408) h  -- d = 116408: 7^2 | 97+1
    rw [show (2:ℕ) ^ 116408 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 70 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 70 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2793793 : 2793793 ∈ P := S2 2793793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2793793 (by norm_num))
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 2793793 g2793793 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 116728) h  -- d = 116728: 17 | 398581+1, 11117+1
    rw [show (2:ℕ) ^ 116728 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 71 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 71 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g466913 : 466913 ∈ P := S2 466913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 466913 (by norm_num))
    have g11117 : 11117 ∈ P := S1 11117 (by norm_num) (by norm_num) (hnz (by norm_num)) 466913 g466913 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 11117 g11117 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 116968) h  -- d = 116968: 5 | 11228929+1, 22639+1
    rw [show (2:ℕ) ^ 116968 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 72 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 72 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11228929 : 11228929 ∈ P := S2 11228929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11228929 (by norm_num))
    have g1403617 : 1403617 ∈ P := S2 1403617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1403617 (by norm_num))
    have g22639 : 22639 ∈ P := S1 22639 (by norm_num) (by norm_num) (hnz (by norm_num)) 1403617 g1403617 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11228929 g11228929 22639 g22639 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 117704) h  -- d = 117704: 5^2 | 449+1
    rw [show (2:ℕ) ^ 117704 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 76 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 76 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8003873 : 8003873 ∈ P := S2 8003873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8003873 (by norm_num))
    have g449 : 449 ∈ P := S1 449 (by norm_num) (by norm_num) (hnz (by norm_num)) 8003873 g8003873 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 449 g449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 117736) h  -- d = 117736: 17 | 398581+1, 706417+1
    rw [show (2:ℕ) ^ 117736 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 76 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 76 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1412833 : 1412833 ∈ P := S2 1412833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1412833 (by norm_num))
    have g706417 : 706417 ∈ P := S1 706417 (by norm_num) (by norm_num) (hnz (by norm_num)) 1412833 g1412833 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 706417 g706417 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 117784) h  -- d = 117784: 17 | 471137+1, 398581+1
    rw [show (2:ℕ) ^ 117784 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 76 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 76 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g471137 : 471137 ∈ P := S2 471137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 471137 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 471137 g471137 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 117928) h  -- d = 117928: 5^2 | 1886849+1
    rw [show (2:ℕ) ^ 117928 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 77 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 77 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1886849 : 1886849 ∈ P := S2 1886849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1886849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1886849 g1886849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 118136) h  -- d = 118136: 5 | 26935009+1, 19+1
    rw [show (2:ℕ) ^ 118136 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 78 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 78 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26935009 : 26935009 ∈ P := S2 26935009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26935009 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 26935009 g26935009 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 118232) h  -- d = 118232: 19 | 9931489+1, 398581+1
    rw [show (2:ℕ) ^ 118232 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 79 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 79 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9931489 : 9931489 ∈ P := S2 9931489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9931489 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 9931489 g9931489 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 118568) h  -- d = 118568: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 118568 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 80 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 80 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g40787393 : 40787393 ∈ P := S2 40787393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40787393 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 40787393 g40787393 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 118936) h  -- d = 118936: 17 | 398581+1, 67+1
    rw [show (2:ℕ) ^ 118936 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 82 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 82 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1427233 : 1427233 ∈ P := S2 1427233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1427233 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 1427233 g1427233 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 119128) h  -- d = 119128: 5^2 | 199+1
    rw [show (2:ℕ) ^ 119128 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 83 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 83 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7147681 : 7147681 ∈ P := S2 7147681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7147681 (by norm_num))
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 7147681 g7147681 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 119752) h  -- d = 119752: 7 | 27303457+1, 13+1
    rw [show (2:ℕ) ^ 119752 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 86 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 86 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27303457 : 27303457 ∈ P := S2 27303457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27303457 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 27303457 g27303457 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 27303457 g27303457 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 120184) h  -- d = 120184: 19 | 480737+1, 398581+1
    rw [show (2:ℕ) ^ 120184 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 88 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 88 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g480737 : 480737 ∈ P := S2 480737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 480737 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 480737 g480737 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 121048) h  -- d = 121048: 17 | 484193+1, 398581+1
    rw [show (2:ℕ) ^ 121048 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 93 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 93 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g484193 : 484193 ∈ P := S2 484193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 484193 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 484193 g484193 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 121192) h  -- d = 121192: 7^2 | 293+1
    rw [show (2:ℕ) ^ 121192 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 93 * 2 ^ 192 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 93 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1939073 : 1939073 ∈ P := S2 1939073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1939073 (by norm_num))
    have g293 : 293 ∈ P := S1 293 (by norm_num) (by norm_num) (hnz (by norm_num)) 1939073 g1939073 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 293 g293 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 121208) h  -- d = 121208: 7 | 3878657+1, 83+1
    rw [show (2:ℕ) ^ 121208 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 94 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 94 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3878657 : 3878657 ∈ P := S2 3878657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3878657 (by norm_num))
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 3878657 g3878657 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3878657 g3878657 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 121496) h  -- d = 121496: 5 | 79+1, 19+1
    rw [show (2:ℕ) ^ 121496 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 95 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 95 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16037473 : 16037473 ∈ P := S2 16037473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16037473 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 16037473 g16037473 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 121544) h  -- d = 121544: 5 | 162059+1, 19+1
    rw [show (2:ℕ) ^ 121544 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 95 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 95 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g972353 : 972353 ∈ P := S2 972353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 972353 (by norm_num))
    have g162059 : 162059 ∈ P := S1 162059 (by norm_num) (by norm_num) (hnz (by norm_num)) 972353 g972353 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 162059 g162059 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 122072) h  -- d = 122072: 5^2 | 4801499+1
    rw [show (2:ℕ) ^ 122072 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 98 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 98 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28808993 : 28808993 ∈ P := S2 28808993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28808993 (by norm_num))
    have g4801499 : 4801499 ∈ P := S1 4801499 (by norm_num) (by norm_num) (hnz (by norm_num)) 28808993 g28808993 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4801499 g4801499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 122104) h  -- d = 122104: 5^2 | 1465249+1
    rw [show (2:ℕ) ^ 122104 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 98 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 98 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1465249 : 1465249 ∈ P := S2 1465249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1465249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1465249 g1465249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 122488) h  -- d = 122488: 5 | 19+1, 1229+1
    rw [show (2:ℕ) ^ 122488 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 100 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 100 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g1469857 : 1469857 ∈ P := S2 1469857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1469857 (by norm_num))
    have g56533 : 56533 ∈ P := S1 56533 (by norm_num) (by norm_num) (hnz (by norm_num)) 1469857 g1469857 (by norm_num)
    have g1229 : 1229 ∈ P := S1 1229 (by norm_num) (by norm_num) (hnz (by norm_num)) 56533 g56533 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 1229 g1229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 122552) h  -- d = 122552: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 122552 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 100 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 100 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g35294977 : 35294977 ∈ P := S2 35294977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35294977 (by norm_num))
    have g1997 : 1997 ∈ P := S1 1997 (by norm_num) (by norm_num) (hnz (by norm_num)) 35294977 g35294977 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 1997 g1997 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 122872) h  -- d = 122872: 43 | 257+1, 491489+1
    rw [show (2:ℕ) ^ 122872 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 102 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 102 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g491489 : 491489 ∈ P := S2 491489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 491489 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 491489 g491489 (by norm_num) (by norm_num)) (by norm_num)

theorem va1_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({123304, 123416, 124216, 124328, 124408, 124552, 124856, 125144, 125464, 125912, 126184, 126584, 127048, 127208, 127304, 127352, 127384, 128488, 128504, 128536, 128584, 128696, 128776, 129016, 129112} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 123304) h  -- d = 123304: 17 | 23674369+1, 398581+1
    rw [show (2:ℕ) ^ 123304 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 104 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 104 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23674369 : 23674369 ∈ P := S2 23674369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23674369 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 23674369 g23674369 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 123416) h  -- d = 123416: 5 | 658219+1, 19+1
    rw [show (2:ℕ) ^ 123416 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 105 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 105 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3949313 : 3949313 ∈ P := S2 3949313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3949313 (by norm_num))
    have g658219 : 658219 ∈ P := S1 658219 (by norm_num) (by norm_num) (hnz (by norm_num)) 3949313 g3949313 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 658219 g658219 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 124216) h  -- d = 124216: 11 | 23849473+1, 43+1
    rw [show (2:ℕ) ^ 124216 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 109 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 109 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23849473 : 23849473 ∈ P := S2 23849473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23849473 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 23849473 g23849473 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 124328) h  -- d = 124328: 17 | 398581+1, 12511+1
    rw [show (2:ℕ) ^ 124328 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 109 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 109 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g3978497 : 3978497 ∈ P := S2 3978497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3978497 (by norm_num))
    have g12511 : 12511 ∈ P := S1 12511 (by norm_num) (by norm_num) (hnz (by norm_num)) 3978497 g3978497 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 12511 g12511 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 124408) h  -- d = 124408: 11 | 43+1, 82939+1
    rw [show (2:ℕ) ^ 124408 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 110 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 110 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g497633 : 497633 ∈ P := S2 497633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 497633 (by norm_num))
    have g82939 : 82939 ∈ P := S1 82939 (by norm_num) (by norm_num) (hnz (by norm_num)) 497633 g497633 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 82939 g82939 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 124552) h  -- d = 124552: 5 | 25408609+1, 89+1
    rw [show (2:ℕ) ^ 124552 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 110 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 110 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25408609 : 25408609 ∈ P := S2 25408609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25408609 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 25408609 g25408609 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 25408609 g25408609 89 g89 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 124856) h  -- d = 124856: 11 | 26968897+1, 43+1
    rw [show (2:ℕ) ^ 124856 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 112 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 112 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26968897 : 26968897 ∈ P := S2 26968897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26968897 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 26968897 g26968897 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 125144) h  -- d = 125144: 11^2 | 1001153+1
    rw [show (2:ℕ) ^ 125144 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 113 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 113 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1001153 : 1001153 ∈ P := S2 1001153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1001153 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1001153 g1001153 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 125464) h  -- d = 125464: 23 | 6022273+1, 1471+1
    rw [show (2:ℕ) ^ 125464 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 115 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 115 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6022273 : 6022273 ∈ P := S2 6022273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6022273 (by norm_num))
    have g1471 : 1471 ∈ P := S1 1471 (by norm_num) (by norm_num) (hnz (by norm_num)) 6022273 g6022273 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 6022273 g6022273 1471 g1471 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 125912) h  -- d = 125912: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 125912 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 117 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 117 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g1007297 : 1007297 ∈ P := S2 1007297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1007297 (by norm_num))
    have g523 : 523 ∈ P := S1 523 (by norm_num) (by norm_num) (hnz (by norm_num)) 1007297 g1007297 (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 523 g523 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 126184) h  -- d = 126184: 7 | 6056833+1, 41+1
    rw [show (2:ℕ) ^ 126184 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 118 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 118 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6056833 : 6056833 ∈ P := S2 6056833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6056833 (by norm_num))
    have g432631 : 432631 ∈ P := S1 432631 (by norm_num) (by norm_num) (hnz (by norm_num)) 6056833 g6056833 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 432631 g432631 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 6056833 g6056833 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 126584) h  -- d = 126584: 5^2 | 37049+1
    rw [show (2:ℕ) ^ 126584 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 120 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 120 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6076033 : 6076033 ∈ P := S2 6076033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6076033 (by norm_num))
    have g3038017 : 3038017 ∈ P := S1 3038017 (by norm_num) (by norm_num) (hnz (by norm_num)) 6076033 g6076033 (by norm_num)
    have g37049 : 37049 ∈ P := S1 37049 (by norm_num) (by norm_num) (hnz (by norm_num)) 3038017 g3038017 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 37049 g37049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 127048) h  -- d = 127048: 17 | 3049153+1, 398581+1
    rw [show (2:ℕ) ^ 127048 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 123 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 123 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3049153 : 3049153 ∈ P := S2 3049153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3049153 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 3049153 g3049153 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 127208) h  -- d = 127208: 7^2 | 3052993+1
    rw [show (2:ℕ) ^ 127208 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 124 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 124 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3052993 : 3052993 ∈ P := S2 3052993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3052993 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3052993 g3052993 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 127304) h  -- d = 127304: 7 | 77797+1, 5557+1
    rw [show (2:ℕ) ^ 127304 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 124 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 124 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5601377 : 5601377 ∈ P := S2 5601377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5601377 (by norm_num))
    have g933563 : 933563 ∈ P := S1 933563 (by norm_num) (by norm_num) (hnz (by norm_num)) 5601377 g5601377 (by norm_num)
    have g77797 : 77797 ∈ P := S1 77797 (by norm_num) (by norm_num) (hnz (by norm_num)) 933563 g933563 (by norm_num)
    have g5557 : 5557 ∈ P := S1 5557 (by norm_num) (by norm_num) (hnz (by norm_num)) 77797 g77797 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 77797 g77797 5557 g5557 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 127352) h  -- d = 127352: 19 | 1018817+1, 398581+1
    rw [show (2:ℕ) ^ 127352 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 124 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 124 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1018817 : 1018817 ∈ P := S2 1018817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1018817 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1018817 g1018817 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 127384) h  -- d = 127384: 5 | 14267009+1, 109+1
    rw [show (2:ℕ) ^ 127384 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 124 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 124 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14267009 : 14267009 ∈ P := S2 14267009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14267009 (by norm_num))
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 14267009 g14267009 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 14267009 g14267009 109 g109 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 128488) h  -- d = 128488: 11^2 | 6681377+1
    rw [show (2:ℕ) ^ 128488 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 130 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 130 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6681377 : 6681377 ∈ P := S2 6681377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6681377 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 6681377 g6681377 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 128504) h  -- d = 128504: 17 | 398581+1, 67+1
    rw [show (2:ℕ) ^ 128504 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 130 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 130 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g8738273 : 8738273 ∈ P := S2 8738273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8738273 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 8738273 g8738273 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 128536) h  -- d = 128536: 5 | 3599009+1, 39989+1
    rw [show (2:ℕ) ^ 128536 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 130 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 130 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3599009 : 3599009 ∈ P := S2 3599009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3599009 (by norm_num))
    have g39989 : 39989 ∈ P := S1 39989 (by norm_num) (by norm_num) (hnz (by norm_num)) 3599009 g3599009 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3599009 g3599009 39989 g39989 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 128584) h  -- d = 128584: 617 | 26231137+1, 398581+1
    rw [show (2:ℕ) ^ 128584 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 130 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 130 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26231137 : 26231137 ∈ P := S2 26231137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26231137 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 26231137 g26231137 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 128696) h  -- d = 128696: 19 | 20076577+1, 398581+1
    rw [show (2:ℕ) ^ 128696 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 131 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 131 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20076577 : 20076577 ∈ P := S2 20076577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20076577 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 20076577 g20076577 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 128776) h  -- d = 128776: 43 | 257+1, 26573+1
    rw [show (2:ℕ) ^ 128776 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 131 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 131 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g6696353 : 6696353 ∈ P := S2 6696353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6696353 (by norm_num))
    have g159437 : 159437 ∈ P := S1 159437 (by norm_num) (by norm_num) (hnz (by norm_num)) 6696353 g6696353 (by norm_num)
    have g26573 : 26573 ∈ P := S1 26573 (by norm_num) (by norm_num) (hnz (by norm_num)) 159437 g159437 (by norm_num)
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 26573 g26573 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 129016) h  -- d = 129016: 5 | 26835329+1, 19+1
    rw [show (2:ℕ) ^ 129016 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 133 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 133 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26835329 : 26835329 ∈ P := S2 26835329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26835329 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 26835329 g26835329 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 129112) h  -- d = 129112: 5^2 | 516449+1
    rw [show (2:ℕ) ^ 129112 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 133 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 133 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g516449 : 516449 ∈ P := S2 516449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 516449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 516449 g516449 (by norm_num)

theorem va1_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({129464, 129496, 129848, 130136, 130888, 131464, 131624, 131816, 131896, 132152, 132232, 132376, 132632, 132712, 133256, 133928, 133976, 134632, 134648, 135368, 135704, 135944, 136216, 136744, 136904} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 129464) h  -- d = 129464: 19 | 2589281+1, 398581+1
    rw [show (2:ℕ) ^ 129464 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 135 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 135 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2589281 : 2589281 ∈ P := S2 2589281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2589281 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2589281 g2589281 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 129496) h  -- d = 129496: 11 | 43+1, 571+1
    rw [show (2:ℕ) ^ 129496 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 135 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 135 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g5179841 : 5179841 ∈ P := S2 5179841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5179841 (by norm_num))
    have g95923 : 95923 ∈ P := S1 95923 (by norm_num) (by norm_num) (hnz (by norm_num)) 5179841 g5179841 (by norm_num)
    have g23981 : 23981 ∈ P := S1 23981 (by norm_num) (by norm_num) (hnz (by norm_num)) 95923 g95923 (by norm_num)
    have g571 : 571 ∈ P := S1 571 (by norm_num) (by norm_num) (hnz (by norm_num)) 23981 g23981 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 571 g571 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 129848) h  -- d = 129848: 11 | 30644129+1, 43+1
    rw [show (2:ℕ) ^ 129848 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 137 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 137 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30644129 : 30644129 ∈ P := S2 30644129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30644129 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 30644129 g30644129 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 130136) h  -- d = 130136: 17 | 398581+1, 67+1
    rw [show (2:ℕ) ^ 130136 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 138 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 138 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1561633 : 1561633 ∈ P := S2 1561633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1561633 (by norm_num))
    have g780817 : 780817 ∈ P := S1 780817 (by norm_num) (by norm_num) (hnz (by norm_num)) 1561633 g1561633 (by norm_num)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 780817 g780817 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 130888) h  -- d = 130888: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 130888 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 142 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 142 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g16230113 : 16230113 ∈ P := S2 16230113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16230113 (by norm_num))
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 16230113 g16230113 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 131464) h  -- d = 131464: 11^2 | 5807+1
    rw [show (2:ℕ) ^ 131464 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 145 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 145 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9465409 : 9465409 ∈ P := S2 9465409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9465409 (by norm_num))
    have g5807 : 5807 ∈ P := S1 5807 (by norm_num) (by norm_num) (hnz (by norm_num)) 9465409 g9465409 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 5807 g5807 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 131624) h  -- d = 131624: 5^2 | 175499+1
    rw [show (2:ℕ) ^ 131624 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 146 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 146 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1052993 : 1052993 ∈ P := S2 1052993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1052993 (by norm_num))
    have g175499 : 175499 ∈ P := S1 175499 (by norm_num) (by norm_num) (hnz (by norm_num)) 1052993 g1052993 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 175499 g175499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 131816) h  -- d = 131816: 5^2 | 199+1
    rw [show (2:ℕ) ^ 131816 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 147 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 147 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17399713 : 17399713 ∈ P := S2 17399713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17399713 (by norm_num))
    have g8699857 : 8699857 ∈ P := S1 8699857 (by norm_num) (by norm_num) (hnz (by norm_num)) 17399713 g17399713 (by norm_num)
    have g397 : 397 ∈ P := S1 397 (by norm_num) (by norm_num) (hnz (by norm_num)) 8699857 g8699857 (by norm_num)
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 397 g397 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 131896) h  -- d = 131896: 11^2 | 5275841+1
    rw [show (2:ℕ) ^ 131896 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 147 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 147 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5275841 : 5275841 ∈ P := S2 5275841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5275841 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 5275841 g5275841 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 132152) h  -- d = 132152: 5 | 13743809+1, 109+1
    rw [show (2:ℕ) ^ 132152 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 148 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 148 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13743809 : 13743809 ∈ P := S2 13743809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13743809 (by norm_num))
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 13743809 g13743809 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 13743809 g13743809 109 g109 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 132232) h  -- d = 132232: 5 | 528929+1, 19+1
    rw [show (2:ℕ) ^ 132232 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 149 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 149 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g528929 : 528929 ∈ P := S2 528929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 528929 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 528929 g528929 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 132376) h  -- d = 132376: 11 | 10060577+1, 43+1
    rw [show (2:ℕ) ^ 132376 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 149 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 149 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10060577 : 10060577 ∈ P := S2 10060577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10060577 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 10060577 g10060577 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 132632) h  -- d = 132632: 5 | 89+1, 19+1
    rw [show (2:ℕ) ^ 132632 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 151 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 151 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1061057 : 1061057 ∈ P := S2 1061057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1061057 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 1061057 g1061057 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 132712) h  -- d = 132712: 11 | 12740353+1, 43+1
    rw [show (2:ℕ) ^ 132712 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 151 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 151 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12740353 : 12740353 ∈ P := S2 12740353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12740353 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 12740353 g12740353 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 133256) h  -- d = 133256: 5^2 | 1066049+1
    rw [show (2:ℕ) ^ 133256 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 154 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 154 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1066049 : 1066049 ∈ P := S2 1066049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1066049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1066049 g1066049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 133928) h  -- d = 133928: 7^2 | 97+1
    rw [show (2:ℕ) ^ 133928 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 157 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 157 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5892833 : 5892833 ∈ P := S2 5892833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5892833 (by norm_num))
    have g11833 : 11833 ∈ P := S1 11833 (by norm_num) (by norm_num) (hnz (by norm_num)) 5892833 g5892833 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 11833 g11833 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 133976) h  -- d = 133976: 5 | 14469409+1, 19+1
    rw [show (2:ℕ) ^ 133976 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 157 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 157 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14469409 : 14469409 ∈ P := S2 14469409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14469409 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 14469409 g14469409 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 134632) h  -- d = 134632: 5 | 538529+1, 29+1
    rw [show (2:ℕ) ^ 134632 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 161 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 161 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g538529 : 538529 ∈ P := S2 538529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 538529 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 538529 g538529 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 538529 g538529 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 134648) h  -- d = 134648: 7 | 41+1, 13+1
    rw [show (2:ℕ) ^ 134648 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 161 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 161 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1615777 : 1615777 ∈ P := S2 1615777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1615777 (by norm_num))
    have g5897 : 5897 ∈ P := S1 5897 (by norm_num) (by norm_num) (hnz (by norm_num)) 1615777 g1615777 (by norm_num)
    have g983 : 983 ∈ P := S1 983 (by norm_num) (by norm_num) (hnz (by norm_num)) 5897 g5897 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 983 g983 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 135368) h  -- d = 135368: 17 | 1624417+1, 398581+1
    rw [show (2:ℕ) ^ 135368 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 164 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 164 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1624417 : 1624417 ∈ P := S2 1624417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1624417 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1624417 g1624417 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 135704) h  -- d = 135704: 7 | 25512353+1, 67493+1
    rw [show (2:ℕ) ^ 135704 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 166 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 166 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25512353 : 25512353 ∈ P := S2 25512353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25512353 (by norm_num))
    have g67493 : 67493 ∈ P := S1 67493 (by norm_num) (by norm_num) (hnz (by norm_num)) 25512353 g25512353 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 25512353 g25512353 67493 g67493 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 135944) h  -- d = 135944: 11 | 43+1, 11419297+1
    rw [show (2:ℕ) ^ 135944 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 167 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 167 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g22838593 : 22838593 ∈ P := S2 22838593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22838593 (by norm_num))
    have g11419297 : 11419297 ∈ P := S1 11419297 (by norm_num) (by norm_num) (hnz (by norm_num)) 22838593 g22838593 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 11419297 g11419297 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 136216) h  -- d = 136216: 5 | 62869+1, 19+1
    rw [show (2:ℕ) ^ 136216 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 169 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 169 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1634593 : 1634593 ∈ P := S2 1634593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1634593 (by norm_num))
    have g62869 : 62869 ∈ P := S1 62869 (by norm_num) (by norm_num) (hnz (by norm_num)) 1634593 g1634593 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 62869 g62869 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 136744) h  -- d = 136744: 5 | 7110689+1, 19+1
    rw [show (2:ℕ) ^ 136744 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 171 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 171 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7110689 : 7110689 ∈ P := S2 7110689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7110689 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7110689 g7110689 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 136904) h  -- d = 136904: 13^2 | 3285697+1
    rw [show (2:ℕ) ^ 136904 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 172 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 172 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3285697 : 3285697 ∈ P := S2 3285697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3285697 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3285697 g3285697 (by norm_num)

theorem va1_c7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({137096, 137272, 137512, 137672, 138056, 138616, 139016, 139096, 139112, 139192, 139912, 140872, 141448, 142264, 142312, 142808, 143288, 143368, 143384, 143816, 143848, 143896, 144488, 145144, 145352} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 137096) h  -- d = 137096: 17 | 19193441+1, 398581+1
    rw [show (2:ℕ) ^ 137096 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 173 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 173 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19193441 : 19193441 ∈ P := S2 19193441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19193441 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 19193441 g19193441 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 137272) h  -- d = 137272: 5 | 549089+1, 19+1
    rw [show (2:ℕ) ^ 137272 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 174 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 174 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g549089 : 549089 ∈ P := S2 549089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 549089 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 549089 g549089 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 137512) h  -- d = 137512: 5^2 | 550049+1
    rw [show (2:ℕ) ^ 137512 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 175 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 175 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g550049 : 550049 ∈ P := S2 550049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 550049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 550049 g550049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 137672) h  -- d = 137672: 5 | 3304129+1, 19+1
    rw [show (2:ℕ) ^ 137672 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 176 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 176 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3304129 : 3304129 ∈ P := S2 3304129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3304129 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3304129 g3304129 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 138056) h  -- d = 138056: 5^2 | 1104449+1
    rw [show (2:ℕ) ^ 138056 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 178 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 178 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1104449 : 1104449 ∈ P := S2 1104449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1104449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1104449 g1104449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 138616) h  -- d = 138616: 5 | 19+1, 79+1
    rw [show (2:ℕ) ^ 138616 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 181 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 181 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g4990177 : 4990177 ∈ P := S2 4990177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4990177 (by norm_num))
    have g53087 : 53087 ∈ P := S1 53087 (by norm_num) (by norm_num) (hnz (by norm_num)) 4990177 g4990177 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 53087 g53087 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 139016) h  -- d = 139016: 5 | 1112129+1, 19+1
    rw [show (2:ℕ) ^ 139016 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 183 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 183 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1112129 : 1112129 ∈ P := S2 1112129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1112129 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1112129 g1112129 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 139096) h  -- d = 139096: 7 | 17471+1, 13+1
    rw [show (2:ℕ) ^ 139096 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 183 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 183 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7232993 : 7232993 ∈ P := S2 7232993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7232993 (by norm_num))
    have g17471 : 17471 ∈ P := S1 17471 (by norm_num) (by norm_num) (hnz (by norm_num)) 7232993 g7232993 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 17471 g17471 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 17471 g17471 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 139112) h  -- d = 139112: 5 | 29+1, 143909+1
    rw [show (2:ℕ) ^ 139112 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 183 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 183 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8346721 : 8346721 ∈ P := S2 8346721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8346721 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 8346721 g8346721 (by norm_num)
    have g143909 : 143909 ∈ P := S1 143909 (by norm_num) (by norm_num) (hnz (by norm_num)) 8346721 g8346721 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 143909 g143909 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 139192) h  -- d = 139192: 17 | 398581+1, 67+1
    rw [show (2:ℕ) ^ 139192 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 183 * 2 ^ 192 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 183 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g556769 : 556769 ∈ P := S2 556769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 556769 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 556769 g556769 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 139912) h  -- d = 139912: 5^2 | 559649+1
    rw [show (2:ℕ) ^ 139912 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 187 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 187 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g559649 : 559649 ∈ P := S2 559649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 559649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 559649 g559649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 140872) h  -- d = 140872: 5 | 563489+1, 19+1
    rw [show (2:ℕ) ^ 140872 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 192 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 192 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g563489 : 563489 ∈ P := S2 563489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 563489 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 563489 g563489 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 141448) h  -- d = 141448: 7 | 2263169+1, 13+1
    rw [show (2:ℕ) ^ 141448 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 195 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 195 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2263169 : 2263169 ∈ P := S2 2263169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2263169 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2263169 g2263169 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2263169 g2263169 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 142264) h  -- d = 142264: 11 | 15364513+1, 43+1
    rw [show (2:ℕ) ^ 142264 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 199 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 199 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15364513 : 15364513 ∈ P := S2 15364513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15364513 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 15364513 g15364513 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 142312) h  -- d = 142312: 5^2 | 569249+1
    rw [show (2:ℕ) ^ 142312 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 199 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 199 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g569249 : 569249 ∈ P := S2 569249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 569249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 569249 g569249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 142808) h  -- d = 142808: 17 | 10282177+1, 398581+1
    rw [show (2:ℕ) ^ 142808 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 202 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 202 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10282177 : 10282177 ∈ P := S2 10282177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10282177 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 10282177 g10282177 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 143288) h  -- d = 143288: 5 | 79+1, 19+1
    rw [show (2:ℕ) ^ 143288 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 204 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 204 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6304673 : 6304673 ∈ P := S2 6304673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6304673 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 6304673 g6304673 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 143368) h  -- d = 143368: 11 | 573473+1, 43+1
    rw [show (2:ℕ) ^ 143368 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 204 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 204 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g573473 : 573473 ∈ P := S2 573473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 573473 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 573473 g573473 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 143384) h  -- d = 143384: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 143384 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 204 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 204 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1147073 : 1147073 ∈ P := S2 1147073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1147073 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 1147073 g1147073 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 143816) h  -- d = 143816: 103 | 17921+1, 617+1
    rw [show (2:ℕ) ^ 143816 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 207 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 207 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11505281 : 11505281 ∈ P := S2 11505281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11505281 (by norm_num))
    have g17921 : 17921 ∈ P := S1 17921 (by norm_num) (by norm_num) (hnz (by norm_num)) 11505281 g11505281 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 17921 g17921 617 g617 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 143848) h  -- d = 143848: 5 | 16759+1, 19+1
    rw [show (2:ℕ) ^ 143848 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 207 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 207 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3452353 : 3452353 ∈ P := S2 3452353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3452353 (by norm_num))
    have g16759 : 16759 ∈ P := S1 16759 (by norm_num) (by norm_num) (hnz (by norm_num)) 3452353 g3452353 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 16759 g16759 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 143896) h  -- d = 143896: 11 | 19569857+1, 43+1
    rw [show (2:ℕ) ^ 143896 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 207 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 207 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19569857 : 19569857 ∈ P := S2 19569857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19569857 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 19569857 g19569857 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 144488) h  -- d = 144488: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 144488 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 210 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 210 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g3467713 : 3467713 ∈ P := S2 3467713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3467713 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 3467713 g3467713 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 145144) h  -- d = 145144: 17 | 398581+1, 96763+1
    rw [show (2:ℕ) ^ 145144 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 213 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 213 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g580577 : 580577 ∈ P := S2 580577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 580577 (by norm_num))
    have g96763 : 96763 ∈ P := S1 96763 (by norm_num) (by norm_num) (hnz (by norm_num)) 580577 g580577 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 96763 g96763 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 145352) h  -- d = 145352: 5 | 6395489+1, 19+1
    rw [show (2:ℕ) ^ 145352 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 214 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 214 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6395489 : 6395489 ∈ P := S2 6395489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6395489 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6395489 g6395489 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem va1_c8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({145448, 145592, 145624} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 145448) h  -- d = 145448: 5 | 19+1, 7459+1
    rw [show (2:ℕ) ^ 145448 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 215 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 215 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g4654337 : 4654337 ∈ P := S2 4654337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4654337 (by norm_num))
    have g59671 : 59671 ∈ P := S1 59671 (by norm_num) (by norm_num) (hnz (by norm_num)) 4654337 g4654337 (by norm_num)
    have g7459 : 7459 ∈ P := S1 7459 (by norm_num) (by norm_num) (hnz (by norm_num)) 59671 g59671 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 7459 g7459 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 145592) h  -- d = 145592: 5 | 3494209+1, 19+1
    rw [show (2:ℕ) ^ 145592 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 215 * 2 ^ 192 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 215 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6988417 : 6988417 ∈ P := S2 6988417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6988417 (by norm_num))
    have g3494209 : 3494209 ∈ P := S1 3494209 (by norm_num) (by norm_num) (hnz (by norm_num)) 6988417 g6988417 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3494209 g3494209 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 145624) h  -- d = 145624: 5^2 | 174749+1
    rw [show (2:ℕ) ^ 145624 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 216 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 216 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1747489 : 1747489 ∈ P := S2 1747489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1747489 (by norm_num))
    have g174749 : 174749 ∈ P := S1 174749 (by norm_num) (by norm_num) (hnz (by norm_num)) 1747489 g1747489 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 174749 g174749 (by norm_num)

theorem va1_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ (({90184, 90824, 90952, 90968, 91384, 91736, 91912, 91976, 92152, 92296, 92408, 92632, 92744, 92968, 93256, 93448, 93848, 94168, 94232, 94408, 94568, 94648, 95224, 95464, 95624} : Finset ℕ) ∪
      ({95672, 95752, 95848, 96088, 96328, 96344, 96776, 96808, 96872, 96904, 97112, 97928, 98008, 98248, 98632, 98776, 98936, 99272, 99304, 99464, 100424, 100616, 100664, 100808, 100888} : Finset ℕ) ∪
      ({101096, 101128, 101176, 101368, 101576, 101624, 102568, 102808, 103352, 103384, 103528, 104264, 104296, 104344, 104744, 104824, 105176, 105464, 105496, 105736, 105928, 106136, 106696, 106936, 107048} : Finset ℕ) ∪
      ({107336, 107528, 107608, 107704, 108104, 108184, 108904, 108952, 109784, 110248, 111208, 111992, 112856, 113144, 113224, 113384, 113752, 113992, 114056, 114424, 114776, 115384, 115448, 115496, 115912} : Finset ℕ) ∪
      ({116392, 116408, 116728, 116968, 117704, 117736, 117784, 117928, 118136, 118232, 118568, 118936, 119128, 119752, 120184, 121048, 121192, 121208, 121496, 121544, 122072, 122104, 122488, 122552, 122872} : Finset ℕ) ∪
      ({123304, 123416, 124216, 124328, 124408, 124552, 124856, 125144, 125464, 125912, 126184, 126584, 127048, 127208, 127304, 127352, 127384, 128488, 128504, 128536, 128584, 128696, 128776, 129016, 129112} : Finset ℕ) ∪
      ({129464, 129496, 129848, 130136, 130888, 131464, 131624, 131816, 131896, 132152, 132232, 132376, 132632, 132712, 133256, 133928, 133976, 134632, 134648, 135368, 135704, 135944, 136216, 136744, 136904} : Finset ℕ) ∪
      ({137096, 137272, 137512, 137672, 138056, 138616, 139016, 139096, 139112, 139192, 139912, 140872, 141448, 142264, 142312, 142808, 143288, 143368, 143384, 143816, 143848, 143896, 144488, 145144, 145352} : Finset ℕ) ∪
      ({145448, 145592, 145624} : Finset ℕ)),
      m % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · exact va1_c0 hP h3P E d h
  · exact va1_c1 hP h3P E d h
  · exact va1_c2 hP h3P E d h
  · exact va1_c3 hP h3P E d h
  · exact va1_c4 hP h3P E d h
  · exact va1_c5 hP h3P E d h
  · exact va1_c6 hP h3P E d h
  · exact va1_c7 hP h3P E d h
  · exact va1_c8 hP h3P E d h

-- Section 2. The step.
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he b2 b3 hf b5 _ b7 b8 => ?_⟩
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
  have t1 := va1_sieve hP h3P E
  rw [ha] at t1
  have hsub : ∀ k ∈ ({11273, 11353, 11369, 11371, 11423, 11467, 11489, 11497, 11519, 11537, 11551, 11579, 11593, 11621, 11657, 11681, 11731, 11771, 11779, 11801, 11821, 11831, 11903, 11933, 11953, 11959, 11969, 11981, 12011, 12041, 12043, 12097, 12101, 12109, 12113, 12139, 12241, 12251, 12281, 12329} ∪
      {12347, 12367, 12409, 12413, 12433, 12553, 12577, 12583, 12601, 12611, 12637, 12641, 12647, 12671, 12697, 12703, 12821, 12851, 12919, 12923, 12941, 13033, 13037, 13043, 13093, 13103, 13147, 13183, 13187, 13217, 13241, 13267, 13337, 13367, 13381, 13417, 13441, 13451, 13463, 13513} ∪
      {13523, 13613, 13619, 13723, 13781, 13901, 13999, 14107, 14143, 14153, 14173, 14219, 14249, 14257, 14303, 14347, 14423, 14431, 14437, 14489, 14549, 14551, 14591, 14621, 14713, 14717, 14723, 14741, 14767, 14779, 14821, 14867, 14891, 14969, 15023, 15131, 15149, 15151, 15187, 15193} ∪
      {15259, 15263, 15311, 15319, 15359, 15413, 15427, 15527, 15541, 15551, 15569, 15607, 15643, 15683, 15739, 15773, 15823, 15881, 15901, 15913, 15919, 15923, 16061, 16063, 16067, 16073, 16087, 16097, 16127, 16139, 16183, 16187, 16231, 16267, 16361, 16433, 16453, 16477, 16487, 16519} ∪
      {16529, 16547, 16579, 16589, 16657, 16741, 16747, 16829, 16831, 16921, 16963, 16993, 17027, 17093, 17113, 17137, 17159, 17189, 17209, 17257, 17327, 17377, 17387, 17389, 17399, 17489, 17609, 17681, 17783, 17789, 17851, 17911, 17921, 17923, 17977, 17981, 17987, 18061, 18143, 18169} ∪
      {18181, 18199, 18203} : Finset ℕ),
      8 * k ∈ (({90184, 90824, 90952, 90968, 91384, 91736, 91912, 91976, 92152, 92296, 92408, 92632, 92744, 92968, 93256, 93448, 93848, 94168, 94232, 94408, 94568, 94648, 95224, 95464, 95624} : Finset ℕ) ∪
      ({95672, 95752, 95848, 96088, 96328, 96344, 96776, 96808, 96872, 96904, 97112, 97928, 98008, 98248, 98632, 98776, 98936, 99272, 99304, 99464, 100424, 100616, 100664, 100808, 100888} : Finset ℕ) ∪
      ({101096, 101128, 101176, 101368, 101576, 101624, 102568, 102808, 103352, 103384, 103528, 104264, 104296, 104344, 104744, 104824, 105176, 105464, 105496, 105736, 105928, 106136, 106696, 106936, 107048} : Finset ℕ) ∪
      ({107336, 107528, 107608, 107704, 108104, 108184, 108904, 108952, 109784, 110248, 111208, 111992, 112856, 113144, 113224, 113384, 113752, 113992, 114056, 114424, 114776, 115384, 115448, 115496, 115912} : Finset ℕ) ∪
      ({116392, 116408, 116728, 116968, 117704, 117736, 117784, 117928, 118136, 118232, 118568, 118936, 119128, 119752, 120184, 121048, 121192, 121208, 121496, 121544, 122072, 122104, 122488, 122552, 122872} : Finset ℕ) ∪
      ({123304, 123416, 124216, 124328, 124408, 124552, 124856, 125144, 125464, 125912, 126184, 126584, 127048, 127208, 127304, 127352, 127384, 128488, 128504, 128536, 128584, 128696, 128776, 129016, 129112} : Finset ℕ) ∪
      ({129464, 129496, 129848, 130136, 130888, 131464, 131624, 131816, 131896, 132152, 132232, 132376, 132632, 132712, 133256, 133928, 133976, 134632, 134648, 135368, 135704, 135944, 136216, 136744, 136904} : Finset ℕ) ∪
      ({137096, 137272, 137512, 137672, 138056, 138616, 139016, 139096, 139112, 139192, 139912, 140872, 141448, 142264, 142312, 142808, 143288, 143368, 143384, 143816, 143848, 143896, 144488, 145144, 145352} : Finset ℕ) ∪
      ({145448, 145592, 145624} : Finset ℕ)) := by decide +kernel
  have hK : ∀ k ∈ ({11273, 11353, 11369, 11371, 11423, 11467, 11489, 11497, 11519, 11537, 11551, 11579, 11593, 11621, 11657, 11681, 11731, 11771, 11779, 11801, 11821, 11831, 11903, 11933, 11953, 11959, 11969, 11981, 12011, 12041, 12043, 12097, 12101, 12109, 12113, 12139, 12241, 12251, 12281, 12329} ∪
      {12347, 12367, 12409, 12413, 12433, 12553, 12577, 12583, 12601, 12611, 12637, 12641, 12647, 12671, 12697, 12703, 12821, 12851, 12919, 12923, 12941, 13033, 13037, 13043, 13093, 13103, 13147, 13183, 13187, 13217, 13241, 13267, 13337, 13367, 13381, 13417, 13441, 13451, 13463, 13513} ∪
      {13523, 13613, 13619, 13723, 13781, 13901, 13999, 14107, 14143, 14153, 14173, 14219, 14249, 14257, 14303, 14347, 14423, 14431, 14437, 14489, 14549, 14551, 14591, 14621, 14713, 14717, 14723, 14741, 14767, 14779, 14821, 14867, 14891, 14969, 15023, 15131, 15149, 15151, 15187, 15193} ∪
      {15259, 15263, 15311, 15319, 15359, 15413, 15427, 15527, 15541, 15551, 15569, 15607, 15643, 15683, 15739, 15773, 15823, 15881, 15901, 15913, 15919, 15923, 16061, 16063, 16067, 16073, 16087, 16097, 16127, 16139, 16183, 16187, 16231, 16267, 16361, 16433, 16453, 16477, 16487, 16519} ∪
      {16529, 16547, 16579, 16589, 16657, 16741, 16747, 16829, 16831, 16921, 16963, 16993, 17027, 17093, 17113, 17137, 17159, 17189, 17209, 17257, 17327, 17377, 17387, 17389, 17399, 17489, 17609, 17681, 17783, 17789, 17851, 17911, 17921, 17923, 17977, 17981, 17987, 18061, 18143, 18169} ∪
      {18181, 18199, 18203} : Finset ℕ),
      padicValNat 2 n % (16 * k) ≠ 8 * k := fun k hk => by
    have := t1 _ (hsub k hk)
    rwa [show 2 * (8 * k) = 16 * k by ring] at this
  by_cases hc : padicValNat 2 n % 976 = 488
  · exact (h1 n h hiff he b2 b3 hf hc hK b5 b7 b8).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 hf hc hK b5 b7 b8).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
