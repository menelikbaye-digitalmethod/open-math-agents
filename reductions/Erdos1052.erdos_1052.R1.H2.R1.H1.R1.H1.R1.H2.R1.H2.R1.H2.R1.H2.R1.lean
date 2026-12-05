import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 13, a = padicValNat 2 n = 40 mod 48, a >= 262, and a avoids the classes excluded there)
-- by whether a = padicValNat 2 n is an odd multiple of 424 (the smallest class d = 8 mod 16 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^13 + 1) prod (p + 1) = 2^(a+1) 3^13 prod p over the simple primes p.
-- Since a = 8 mod 16, only classes d = 8 mod 16 matter. Writing d = 8k, the parent's list of excluded d
-- becomes the list of k in the hypotheses below (a mod 16k <> 8k), which leaves room for the new classes.
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   x53_sieve: a is no odd multiple of any of 56 new values d = 8 mod 16, 40184 <= d <= 51752,
--   none of them an odd multiple of a class excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^13 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in a prime with two sources (45), a square dividing some p+1 (11).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the parent's list and the new classes give every k listed (checked by decide +kernel), then the case split.
--
-- H1 (OPEN): a mod 848 = 424.   H2 (OPEN): a mod 848 <> 424.
-- Both keep all parent conditions (the parent's list in the shorter form) and add the new classes.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1 hiding H1 H2 main

-- H1: a is bounded when a mod 848 = 424.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 48 = 40 →
    padicValNat 2 n % 848 = 424 →
    (∀ k ∈ ({67, 89, 97, 103, 107, 173, 179, 193, 211, 223, 227, 233, 239, 257, 263, 271, 277, 317, 331, 353, 383, 397, 409, 419, 443, 449, 463, 479, 487, 503, 523, 547, 571, 607, 613, 641, 673, 701, 719, 751} ∪
      {757, 769, 787, 821, 857, 877, 881, 887, 907, 941, 971, 1013, 1091, 1151, 1193, 1213, 1223, 1229, 1237, 1283, 1289, 1303, 1427, 1471, 1483, 1499, 1511, 1553, 1559, 1567, 1571, 1583, 1621, 1627, 1657, 1667, 1693, 1721, 1733, 1741} ∪
      {1777, 1787, 1831, 1873, 1879, 1907, 1913, 1933, 1951, 1993, 2063, 2081, 2089, 2099, 2129, 2137, 2243, 2269, 2281, 2293, 2297, 2309, 2311, 2339, 2371, 2393, 2399, 2411, 2417, 2423, 2459, 2467, 2477, 2531, 2539, 2549, 2551, 2591, 2683, 2687} ∪
      {2699, 2719, 2729, 2741, 2777, 2789, 2819, 2879, 2909, 2917, 2969, 2999, 3011, 3083, 3109, 3119, 3127, 3167, 3203, 3233, 3251, 3313, 3323, 3331, 3359, 3391, 3413, 3457, 3461, 3467, 3469, 3491, 3541, 3581, 3583, 3607, 3617, 3677, 3691, 3697} ∪
      {3721, 3727, 3779, 3793, 3803, 3821, 3833, 3847, 3881, 3943, 3989, 4027, 4093, 4187, 4231, 4241, 4261, 4273, 4289, 4349, 4397, 4409, 4463, 4513, 4591, 4597, 4621, 4639, 4657, 4661, 4721, 4723, 4799, 4801, 4831, 4931, 4937, 4987, 4999, 5023} ∪
      {5081, 5099, 5147, 5167, 5209, 5233, 5237, 5261, 5273, 5309, 5329, 5333, 5347, 5351, 5353, 5387, 5399, 5407, 5413, 5507, 5519, 5563, 5623, 5651, 5653, 5669, 5741, 5821, 5843, 5857, 5861, 5897, 5939, 5953, 5959, 5987, 5989, 6037, 6073, 6079} ∪
      {6151, 6161, 6221, 6241, 6247, 6287, 6311, 6317, 6329, 6367, 6373, 6379, 6389, 6431, 6469} : Finset ℕ),
      padicValNat 2 n % (16 * k) ≠ 8 * k) →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 848 <> 424.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 48 = 40 →
    padicValNat 2 n % 848 ≠ 424 →
    (∀ k ∈ ({67, 89, 97, 103, 107, 173, 179, 193, 211, 223, 227, 233, 239, 257, 263, 271, 277, 317, 331, 353, 383, 397, 409, 419, 443, 449, 463, 479, 487, 503, 523, 547, 571, 607, 613, 641, 673, 701, 719, 751} ∪
      {757, 769, 787, 821, 857, 877, 881, 887, 907, 941, 971, 1013, 1091, 1151, 1193, 1213, 1223, 1229, 1237, 1283, 1289, 1303, 1427, 1471, 1483, 1499, 1511, 1553, 1559, 1567, 1571, 1583, 1621, 1627, 1657, 1667, 1693, 1721, 1733, 1741} ∪
      {1777, 1787, 1831, 1873, 1879, 1907, 1913, 1933, 1951, 1993, 2063, 2081, 2089, 2099, 2129, 2137, 2243, 2269, 2281, 2293, 2297, 2309, 2311, 2339, 2371, 2393, 2399, 2411, 2417, 2423, 2459, 2467, 2477, 2531, 2539, 2549, 2551, 2591, 2683, 2687} ∪
      {2699, 2719, 2729, 2741, 2777, 2789, 2819, 2879, 2909, 2917, 2969, 2999, 3011, 3083, 3109, 3119, 3127, 3167, 3203, 3233, 3251, 3313, 3323, 3331, 3359, 3391, 3413, 3457, 3461, 3467, 3469, 3491, 3541, 3581, 3583, 3607, 3617, 3677, 3691, 3697} ∪
      {3721, 3727, 3779, 3793, 3803, 3821, 3833, 3847, 3881, 3943, 3989, 4027, 4093, 4187, 4231, 4241, 4261, 4273, 4289, 4349, 4397, 4409, 4463, 4513, 4591, 4597, 4621, 4639, 4657, 4661, 4721, 4723, 4799, 4801, 4831, 4931, 4937, 4987, 4999, 5023} ∪
      {5081, 5099, 5147, 5167, 5209, 5233, 5237, 5261, 5273, 5309, 5329, 5333, 5347, 5351, 5353, 5387, 5399, 5407, 5413, 5507, 5519, 5563, 5623, 5651, 5653, 5669, 5741, 5821, 5843, 5857, 5861, 5897, 5939, 5953, 5959, 5987, 5989, 6037, 6073, 6079} ∪
      {6151, 6161, 6221, 6241, 6247, 6287, 6311, 6317, 6329, 6367, 6373, 6379, 6389, 6431, 6469} : Finset ℕ),
      padicValNat 2 n % (16 * k) ≠ 8 * k) →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem x53_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({40184, 40648, 40792, 41176, 41336, 41672, 41864, 41896, 42088, 42184, 42472, 42632, 42664, 42776, 42808, 42824, 43096, 43192, 43256, 43304, 44056, 44152, 44504, 44984, 45208} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 40184) h  -- d = 40184: 7^2 | 964417+1
    rw [show (2:ℕ) ^ 40184 = (2 ^ 200) ^ 200 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 200 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g964417 : 964417 ∈ P := S2 964417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 964417 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 964417 g964417 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 40648) h  -- d = 40648: 13^2 | 3041+1
    rw [show (2:ℕ) ^ 40648 = (2 ^ 200) ^ 203 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 203 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2438881 : 2438881 ∈ P := S2 2438881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2438881 (by norm_num))
    have g3041 : 3041 ∈ P := S1 3041 (by norm_num) (by norm_num) (hnz (by norm_num)) 2438881 g2438881 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3041 g3041 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 40792) h  -- d = 40792: 7^2 | 163169+1
    rw [show (2:ℕ) ^ 40792 = (2 ^ 200) ^ 203 * 2 ^ 192 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 203 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g163169 : 163169 ∈ P := S2 163169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 163169 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 163169 g163169 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 41176) h  -- d = 41176: 5 | 31623169+1, 19+1
    rw [show (2:ℕ) ^ 41176 = (2 ^ 200) ^ 205 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 205 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g31623169 : 31623169 ∈ P := S2 31623169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31623169 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 31623169 g31623169 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 41336) h  -- d = 41336: 19 | 398581+1, 151+1
    rw [show (2:ℕ) ^ 41336 = (2 ^ 200) ^ 206 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 206 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g330689 : 330689 ∈ P := S2 330689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 330689 (by norm_num))
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 330689 g330689 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 151 g151 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 41672) h  -- d = 41672: 17 | 398581+1, 509+1
    rw [show (2:ℕ) ^ 41672 = (2 ^ 200) ^ 208 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 208 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g4500577 : 4500577 ∈ P := S2 4500577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4500577 (by norm_num))
    have g509 : 509 ∈ P := S1 509 (by norm_num) (by norm_num) (hnz (by norm_num)) 4500577 g4500577 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 509 g509 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 41864) h  -- d = 41864: 43 | 257+1, 1004737+1
    rw [show (2:ℕ) ^ 41864 = (2 ^ 200) ^ 209 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 209 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g1004737 : 1004737 ∈ P := S2 1004737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1004737 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 1004737 g1004737 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 41896) h  -- d = 41896: 5^2 | 199+1
    rw [show (2:ℕ) ^ 41896 = (2 ^ 200) ^ 209 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 209 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25640353 : 25640353 ∈ P := S2 25640353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25640353 (by norm_num))
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 25640353 g25640353 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42088) h  -- d = 42088: 11 | 16161793+1, 43+1
    rw [show (2:ℕ) ^ 42088 = (2 ^ 200) ^ 210 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 210 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16161793 : 16161793 ∈ P := S2 16161793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16161793 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 16161793 g16161793 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42184) h  -- d = 42184: 5 | 19+1, 79+1
    rw [show (2:ℕ) ^ 42184 = (2 ^ 200) ^ 210 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 210 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g168737 : 168737 ∈ P := S2 168737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 168737 (by norm_num))
    have g28123 : 28123 ∈ P := S1 28123 (by norm_num) (by norm_num) (hnz (by norm_num)) 168737 g168737 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 28123 g28123 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42472) h  -- d = 42472: 5 | 169889+1, 809+1
    rw [show (2:ℕ) ^ 42472 = (2 ^ 200) ^ 212 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 212 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g169889 : 169889 ∈ P := S2 169889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 169889 (by norm_num))
    have g809 : 809 ∈ P := S1 809 (by norm_num) (by norm_num) (hnz (by norm_num)) 169889 g169889 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 169889 g169889 809 g809 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42632) h  -- d = 42632: 5 | 19+1, 1579+1
    rw [show (2:ℕ) ^ 42632 = (2 ^ 200) ^ 213 * 2 ^ 32 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 213 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g341057 : 341057 ∈ P := S2 341057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 341057 (by norm_num))
    have g56843 : 56843 ∈ P := S1 56843 (by norm_num) (by norm_num) (hnz (by norm_num)) 341057 g341057 (by norm_num)
    have g1579 : 1579 ∈ P := S1 1579 (by norm_num) (by norm_num) (hnz (by norm_num)) 56843 g56843 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 1579 g1579 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42664) h  -- d = 42664: 13 | 6143617+1, 103+1
    rw [show (2:ℕ) ^ 42664 = (2 ^ 200) ^ 213 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 213 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6143617 : 6143617 ∈ P := S2 6143617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6143617 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 6143617 g6143617 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42776) h  -- d = 42776: 5 | 11159+1, 19+1
    rw [show (2:ℕ) ^ 42776 = (2 ^ 200) ^ 213 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 213 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g513313 : 513313 ∈ P := S2 513313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 513313 (by norm_num))
    have g11159 : 11159 ∈ P := S1 11159 (by norm_num) (by norm_num) (hnz (by norm_num)) 513313 g513313 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11159 g11159 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42808) h  -- d = 42808: 19 | 398581+1, 151+1
    rw [show (2:ℕ) ^ 42808 = (2 ^ 200) ^ 214 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 214 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g171233 : 171233 ∈ P := S2 171233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 171233 (by norm_num))
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 171233 g171233 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 151 g151 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42824) h  -- d = 42824: 5 | 1669+1, 19+1
    rw [show (2:ℕ) ^ 42824 = (2 ^ 200) ^ 214 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 214 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g203617 : 203617 ∈ P := S2 203617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 203617 (by norm_num))
    have g1669 : 1669 ∈ P := S1 1669 (by norm_num) (by norm_num) (hnz (by norm_num)) 203617 g203617 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1669 g1669 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43096) h  -- d = 43096: 5 | 19+1, 439+1
    rw [show (2:ℕ) ^ 43096 = (2 ^ 200) ^ 215 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 215 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g5861057 : 5861057 ∈ P := S2 5861057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5861057 (by norm_num))
    have g2633 : 2633 ∈ P := S1 2633 (by norm_num) (by norm_num) (hnz (by norm_num)) 5861057 g5861057 (by norm_num)
    have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 2633 g2633 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 439 g439 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43192) h  -- d = 43192: 19 | 398581+1, 1295761+1
    rw [show (2:ℕ) ^ 43192 = (2 ^ 200) ^ 215 * 2 ^ 192 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 215 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g2591521 : 2591521 ∈ P := S2 2591521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2591521 (by norm_num))
    have g1295761 : 1295761 ∈ P := S1 1295761 (by norm_num) (by norm_num) (hnz (by norm_num)) 2591521 g2591521 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 1295761 g1295761 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43256) h  -- d = 43256: 11 | 43+1, 6269+1
    rw [show (2:ℕ) ^ 43256 = (2 ^ 200) ^ 216 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 216 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g865121 : 865121 ∈ P := S2 865121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 865121 (by norm_num))
    have g6269 : 6269 ∈ P := S1 6269 (by norm_num) (by norm_num) (hnz (by norm_num)) 865121 g865121 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 6269 g6269 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43304) h  -- d = 43304: 17 | 866081+1, 398581+1
    rw [show (2:ℕ) ^ 43304 = (2 ^ 200) ^ 216 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 216 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g866081 : 866081 ∈ P := S2 866081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 866081 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 866081 g866081 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 44056) h  -- d = 44056: 7 | 13+1, 41+1
    rw [show (2:ℕ) ^ 44056 = (2 ^ 200) ^ 220 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 220 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g528673 : 528673 ∈ P := S2 528673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 528673 (by norm_num))
    have g8527 : 8527 ∈ P := S1 8527 (by norm_num) (by norm_num) (hnz (by norm_num)) 528673 g528673 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 8527 g8527 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 8527 g8527 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 44152) h  -- d = 44152: 29^2 | 176609+1
    rw [show (2:ℕ) ^ 44152 = (2 ^ 200) ^ 220 * 2 ^ 152 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 220 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g176609 : 176609 ∈ P := S2 176609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 176609 (by norm_num))
    exact S6 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 176609 g176609 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 44504) h  -- d = 44504: 17 | 398581+1, 6221+1
    rw [show (2:ℕ) ^ 44504 = (2 ^ 200) ^ 222 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 222 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g4628417 : 4628417 ∈ P := S2 4628417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4628417 (by norm_num))
    have g771403 : 771403 ∈ P := S1 771403 (by norm_num) (by norm_num) (hnz (by norm_num)) 4628417 g4628417 (by norm_num)
    have g6221 : 6221 ∈ P := S1 6221 (by norm_num) (by norm_num) (hnz (by norm_num)) 771403 g771403 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 6221 g6221 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 44984) h  -- d = 44984: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 44984 = (2 ^ 200) ^ 224 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 224 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g899681 : 899681 ∈ P := S2 899681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 899681 (by norm_num))
    have g691 : 691 ∈ P := S1 691 (by norm_num) (by norm_num) (hnz (by norm_num)) 899681 g899681 (by norm_num)
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 691 g691 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45208) h  -- d = 45208: 13 | 58967+1, 103+1
    rw [show (2:ℕ) ^ 45208 = (2 ^ 200) ^ 226 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 226 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5424961 : 5424961 ∈ P := S2 5424961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5424961 (by norm_num))
    have g2712481 : 2712481 ∈ P := S1 2712481 (by norm_num) (by norm_num) (hnz (by norm_num)) 5424961 g5424961 (by norm_num)
    have g58967 : 58967 ∈ P := S1 58967 (by norm_num) (by norm_num) (hnz (by norm_num)) 2712481 g2712481 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 58967 g58967 103 g103 (by norm_num) (by norm_num)) (by norm_num)

theorem x53_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({45224, 45352, 45928, 46568, 46744, 46856, 46888, 47176, 47512, 47624, 47672, 47896, 47912, 48296, 48584, 48632, 49208, 49288, 49768, 49928, 49976, 50296, 50488, 50536, 50632} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45224) h  -- d = 45224: 11^2 | 241+1
    rw [show (2:ℕ) ^ 45224 = (2 ^ 200) ^ 226 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 226 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5969569 : 5969569 ∈ P := S2 5969569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5969569 (by norm_num))
    have g241 : 241 ∈ P := S1 241 (by norm_num) (by norm_num) (hnz (by norm_num)) 5969569 g5969569 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 241 g241 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45352) h  -- d = 45352: 5 | 181409+1, 19+1
    rw [show (2:ℕ) ^ 45352 = (2 ^ 200) ^ 226 * 2 ^ 152 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 226 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g181409 : 181409 ∈ P := S2 181409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 181409 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 181409 g181409 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45928) h  -- d = 45928: 17 | 398581+1, 67+1
    rw [show (2:ℕ) ^ 45928 = (2 ^ 200) ^ 229 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 229 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g183713 : 183713 ∈ P := S2 183713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 183713 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 183713 g183713 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 46568) h  -- d = 46568: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 46568 = (2 ^ 200) ^ 232 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 232 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g41724929 : 41724929 ∈ P := S2 41724929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41724929 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 41724929 g41724929 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 41724929 g41724929 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 46744) h  -- d = 46744: 5 | 560929+1, 19+1
    rw [show (2:ℕ) ^ 46744 = (2 ^ 200) ^ 233 * 2 ^ 144 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 233 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g560929 : 560929 ∈ P := S2 560929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 560929 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 560929 g560929 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 46856) h  -- d = 46856: 7 | 41+1, 13+1
    rw [show (2:ℕ) ^ 46856 = (2 ^ 200) ^ 234 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 234 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g562273 : 562273 ∈ P := S2 562273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 562273 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 562273 g562273 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 46888) h  -- d = 46888: 5 | 1687969+1, 179+1
    rw [show (2:ℕ) ^ 46888 = (2 ^ 200) ^ 234 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 234 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1687969 : 1687969 ∈ P := S2 1687969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1687969 (by norm_num))
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 1687969 g1687969 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1687969 g1687969 179 g179 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 47176) h  -- d = 47176: 5^2 | 6982049+1
    rw [show (2:ℕ) ^ 47176 = (2 ^ 200) ^ 235 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 235 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6982049 : 6982049 ∈ P := S2 6982049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6982049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6982049 g6982049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 47512) h  -- d = 47512: 13 | 2053+1, 103+1
    rw [show (2:ℕ) ^ 47512 = (2 ^ 200) ^ 237 * 2 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 237 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1330337 : 1330337 ∈ P := S2 1330337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1330337 (by norm_num))
    have g221723 : 221723 ∈ P := S1 221723 (by norm_num) (by norm_num) (hnz (by norm_num)) 1330337 g1330337 (by norm_num)
    have g2053 : 2053 ∈ P := S1 2053 (by norm_num) (by norm_num) (hnz (by norm_num)) 221723 g221723 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2053 g2053 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 47624) h  -- d = 47624: 7 | 1523969+1, 41+1
    rw [show (2:ℕ) ^ 47624 = (2 ^ 200) ^ 238 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 238 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1523969 : 1523969 ∈ P := S2 1523969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1523969 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 1523969 g1523969 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1523969 g1523969 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 47672) h  -- d = 47672: 17 | 381377+1, 398581+1
    rw [show (2:ℕ) ^ 47672 = (2 ^ 200) ^ 238 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 238 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g381377 : 381377 ∈ P := S2 381377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 381377 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 381377 g381377 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 47896) h  -- d = 47896: 11 | 43+1, 266089+1
    rw [show (2:ℕ) ^ 47896 = (2 ^ 200) ^ 239 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 239 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g4789601 : 4789601 ∈ P := S2 4789601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4789601 (by norm_num))
    have g266089 : 266089 ∈ P := S1 266089 (by norm_num) (by norm_num) (hnz (by norm_num)) 4789601 g4789601 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 266089 g266089 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 47912) h  -- d = 47912: 283 | 1697+1, 65089+1
    rw [show (2:ℕ) ^ 47912 = (2 ^ 200) ^ 239 * 2 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 239 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1697 : 1697 ∈ P := S2 1697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1697 (by norm_num))
    have g65089 : 65089 ∈ P := S2 65089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 65089 (by norm_num))
    exact absurd (S3 283 (by norm_num) (by norm_num) (hnz (by norm_num)) 1697 g1697 65089 g65089 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 48296) h  -- d = 48296: 5 | 386369+1, 19+1
    rw [show (2:ℕ) ^ 48296 = (2 ^ 200) ^ 241 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 241 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g386369 : 386369 ∈ P := S2 386369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 386369 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 386369 g386369 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 48584) h  -- d = 48584: 11 | 388673+1, 43+1
    rw [show (2:ℕ) ^ 48584 = (2 ^ 200) ^ 242 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 242 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g388673 : 388673 ∈ P := S2 388673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 388673 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 388673 g388673 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 48632) h  -- d = 48632: 19 | 398581+1, 1063+1
    rw [show (2:ℕ) ^ 48632 = (2 ^ 200) ^ 243 * 2 ^ 32 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 243 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389057 : 389057 ∈ P := S2 389057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 389057 (by norm_num))
    have g1063 : 1063 ∈ P := S1 1063 (by norm_num) (by norm_num) (hnz (by norm_num)) 389057 g389057 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 1063 g1063 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 49208) h  -- d = 49208: 11 | 37004417+1, 43+1
    rw [show (2:ℕ) ^ 49208 = (2 ^ 200) ^ 246 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 246 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g37004417 : 37004417 ∈ P := S2 37004417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37004417 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 37004417 g37004417 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 49288) h  -- d = 49288: 11 | 2562977+1, 43+1
    rw [show (2:ℕ) ^ 49288 = (2 ^ 200) ^ 246 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 246 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2562977 : 2562977 ∈ P := S2 2562977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2562977 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2562977 g2562977 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 49768) h  -- d = 49768: 11 | 43+1, 6270769+1
    rw [show (2:ℕ) ^ 49768 = (2 ^ 200) ^ 248 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 248 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g12541537 : 12541537 ∈ P := S2 12541537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12541537 (by norm_num))
    have g6270769 : 6270769 ∈ P := S1 6270769 (by norm_num) (by norm_num) (hnz (by norm_num)) 12541537 g12541537 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 6270769 g6270769 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 49928) h  -- d = 49928: 17 | 11982721+1, 398581+1
    rw [show (2:ℕ) ^ 49928 = (2 ^ 200) ^ 249 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 249 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11982721 : 11982721 ∈ P := S2 11982721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11982721 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 11982721 g11982721 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 49976) h  -- d = 49976: 13^2 | 24988001+1
    rw [show (2:ℕ) ^ 49976 = (2 ^ 200) ^ 249 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 249 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24988001 : 24988001 ∈ P := S2 24988001 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24988001 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 24988001 g24988001 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50296) h  -- d = 50296: 19 | 603553+1, 398581+1
    rw [show (2:ℕ) ^ 50296 = (2 ^ 200) ^ 251 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 251 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g603553 : 603553 ∈ P := S2 603553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 603553 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 603553 g603553 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50488) h  -- d = 50488: 7^2 | 97+1
    rw [show (2:ℕ) ^ 50488 = (2 ^ 200) ^ 252 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 252 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g201953 : 201953 ∈ P := S2 201953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 201953 (by norm_num))
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 201953 g201953 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50536) h  -- d = 50536: 5 | 1965289+1, 19+1
    rw [show (2:ℕ) ^ 50536 = (2 ^ 200) ^ 252 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 252 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35375201 : 35375201 ∈ P := S2 35375201 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35375201 (by norm_num))
    have g1965289 : 1965289 ∈ P := S1 1965289 (by norm_num) (by norm_num) (hnz (by norm_num)) 35375201 g35375201 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1965289 g1965289 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50632) h  -- d = 50632: 43 | 257+1, 202529+1
    rw [show (2:ℕ) ^ 50632 = (2 ^ 200) ^ 253 * 2 ^ 32 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 253 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g202529 : 202529 ∈ P := S2 202529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 202529 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 202529 g202529 (by norm_num) (by norm_num)) (by norm_num)

theorem x53_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({50936, 50984, 51032, 51112, 51448, 51752} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50936) h  -- d = 50936: 5^2 | 23838049+1
    rw [show (2:ℕ) ^ 50936 = (2 ^ 200) ^ 254 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 254 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23838049 : 23838049 ∈ P := S2 23838049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23838049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 23838049 g23838049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50984) h  -- d = 50984: 19 | 398581+1, 2753137+1
    rw [show (2:ℕ) ^ 50984 = (2 ^ 200) ^ 254 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 254 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g5506273 : 5506273 ∈ P := S2 5506273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5506273 (by norm_num))
    have g2753137 : 2753137 ∈ P := S1 2753137 (by norm_num) (by norm_num) (hnz (by norm_num)) 5506273 g5506273 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 2753137 g2753137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51032) h  -- d = 51032: 5^2 | 5817649+1
    rw [show (2:ℕ) ^ 51032 = (2 ^ 200) ^ 255 * 2 ^ 32 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 255 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11635297 : 11635297 ∈ P := S2 11635297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11635297 (by norm_num))
    have g5817649 : 5817649 ∈ P := S1 5817649 (by norm_num) (by norm_num) (hnz (by norm_num)) 11635297 g11635297 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5817649 g5817649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51112) h  -- d = 51112: 19 | 22284833+1, 398581+1
    rw [show (2:ℕ) ^ 51112 = (2 ^ 200) ^ 255 * 2 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 255 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22284833 : 22284833 ∈ P := S2 22284833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22284833 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 22284833 g22284833 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51448) h  -- d = 51448: 17 | 398581+1, 67+1
    rw [show (2:ℕ) ^ 51448 = (2 ^ 200) ^ 256 * (2 ^ 200) ^ 1 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 256 * (2 ^ 200) ^ 1 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g4321633 : 4321633 ∈ P := S2 4321633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4321633 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 4321633 g4321633 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51752) h  -- d = 51752: 17 | 414017+1, 398581+1
    rw [show (2:ℕ) ^ 51752 = (2 ^ 200) ^ 256 * (2 ^ 200) ^ 2 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 256 * (2 ^ 200) ^ 2 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g414017 : 414017 ∈ P := S2 414017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 414017 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 414017 g414017 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)

theorem x53_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ (({40184, 40648, 40792, 41176, 41336, 41672, 41864, 41896, 42088, 42184, 42472, 42632, 42664, 42776, 42808, 42824, 43096, 43192, 43256, 43304, 44056, 44152, 44504, 44984, 45208} : Finset ℕ) ∪
      ({45224, 45352, 45928, 46568, 46744, 46856, 46888, 47176, 47512, 47624, 47672, 47896, 47912, 48296, 48584, 48632, 49208, 49288, 49768, 49928, 49976, 50296, 50488, 50536, 50632} : Finset ℕ) ∪
      ({50936, 50984, 51032, 51112, 51448, 51752} : Finset ℕ)),
      m % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with (h | h) | h
  · exact x53_c0 hP h3P E d h
  · exact x53_c1 hP h3P E d h
  · exact x53_c2 hP h3P E d h

-- Section 2. The step.
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hall : ∀ d ∈ (({536, 712, 776, 824, 856, 1384, 1432, 1544, 1688, 1784, 1816, 1864, 1912, 2056, 2104, 2168, 2216, 2536, 2648, 2824, 3064, 3176, 3272, 3352, 3544} : Finset ℕ) ∪
      ({3592, 3704, 3832, 3896, 4024, 4184, 4376, 4568, 4856, 4904, 5128, 5384, 5608, 5752, 6008, 6056, 6152, 6296, 6568, 6856, 7016, 7048, 7096, 7256, 7528} : Finset ℕ) ∪
      ({7768, 8104, 8728, 9208, 9544, 9704, 9784, 9832, 9896, 10264, 10312, 10424, 11416, 11768, 11864, 11992, 12088, 12424, 12472, 12536, 12568, 12664, 12968, 13016, 13256} : Finset ℕ) ∪
      ({13336, 13544, 13768, 13864, 13928, 14216, 14296, 14648, 14984, 15032, 15256, 15304, 15464, 15608, 15944, 16504, 16648, 16712, 16792, 17032, 17096, 17944, 18152, 18248, 18344} : Finset ℕ) ∪
      ({18376, 18472, 18488, 18712, 18968, 19144, 19192, 19288, 19336, 19384, 19672, 19736, 19816, 20248, 20312, 20392, 20408, 20728, 21464, 21496, 21592, 21752, 21832, 21928, 22216} : Finset ℕ) ∪
      ({22312, 22552, 23032, 23272, 23336, 23752, 23992, 24088, 24664, 24872, 24952, 25016, 25336, 25624, 25864, 26008, 26504, 26584, 26648, 26872, 27128, 27304, 27656, 27688, 27736} : Finset ℕ) ∪
      ({27752, 27928, 28328, 28648, 28664, 28856, 28936, 29416, 29528, 29576, 29768, 29816, 30232, 30344, 30424, 30568, 30664, 30776, 31048, 31544, 31912, 32216, 32744, 33496, 33848} : Finset ℕ) ∪
      ({33928, 34088, 34184, 34312, 34792, 35176, 35272, 35704, 36104, 36728, 36776, 36968, 37112, 37256, 37288, 37768, 37784, 38392, 38408, 38648, 39448, 39496, 39896, 39992} : Finset ℕ)) ∪
      (({40184, 40648, 40792, 41176, 41336, 41672, 41864, 41896, 42088, 42184, 42472, 42632, 42664, 42776, 42808, 42824, 43096, 43192, 43256, 43304, 44056, 44152, 44504, 44984, 45208} : Finset ℕ) ∪
      ({45224, 45352, 45928, 46568, 46744, 46856, 46888, 47176, 47512, 47624, 47672, 47896, 47912, 48296, 48584, 48632, 49208, 49288, 49768, 49928, 49976, 50296, 50488, 50536, 50632} : Finset ℕ) ∪
      ({50936, 50984, 51032, 51112, 51448, 51752} : Finset ℕ)), padicValNat 2 n % (2 * d) ≠ d :=
    fun d hd => (Finset.mem_union.mp hd).elim (hf d) (t1 d)
  have hsub : ∀ k ∈ ({67, 89, 97, 103, 107, 173, 179, 193, 211, 223, 227, 233, 239, 257, 263, 271, 277, 317, 331, 353, 383, 397, 409, 419, 443, 449, 463, 479, 487, 503, 523, 547, 571, 607, 613, 641, 673, 701, 719, 751} ∪
      {757, 769, 787, 821, 857, 877, 881, 887, 907, 941, 971, 1013, 1091, 1151, 1193, 1213, 1223, 1229, 1237, 1283, 1289, 1303, 1427, 1471, 1483, 1499, 1511, 1553, 1559, 1567, 1571, 1583, 1621, 1627, 1657, 1667, 1693, 1721, 1733, 1741} ∪
      {1777, 1787, 1831, 1873, 1879, 1907, 1913, 1933, 1951, 1993, 2063, 2081, 2089, 2099, 2129, 2137, 2243, 2269, 2281, 2293, 2297, 2309, 2311, 2339, 2371, 2393, 2399, 2411, 2417, 2423, 2459, 2467, 2477, 2531, 2539, 2549, 2551, 2591, 2683, 2687} ∪
      {2699, 2719, 2729, 2741, 2777, 2789, 2819, 2879, 2909, 2917, 2969, 2999, 3011, 3083, 3109, 3119, 3127, 3167, 3203, 3233, 3251, 3313, 3323, 3331, 3359, 3391, 3413, 3457, 3461, 3467, 3469, 3491, 3541, 3581, 3583, 3607, 3617, 3677, 3691, 3697} ∪
      {3721, 3727, 3779, 3793, 3803, 3821, 3833, 3847, 3881, 3943, 3989, 4027, 4093, 4187, 4231, 4241, 4261, 4273, 4289, 4349, 4397, 4409, 4463, 4513, 4591, 4597, 4621, 4639, 4657, 4661, 4721, 4723, 4799, 4801, 4831, 4931, 4937, 4987, 4999, 5023} ∪
      {5081, 5099, 5147, 5167, 5209, 5233, 5237, 5261, 5273, 5309, 5329, 5333, 5347, 5351, 5353, 5387, 5399, 5407, 5413, 5507, 5519, 5563, 5623, 5651, 5653, 5669, 5741, 5821, 5843, 5857, 5861, 5897, 5939, 5953, 5959, 5987, 5989, 6037, 6073, 6079} ∪
      {6151, 6161, 6221, 6241, 6247, 6287, 6311, 6317, 6329, 6367, 6373, 6379, 6389, 6431, 6469} : Finset ℕ),
      8 * k ∈ (({536, 712, 776, 824, 856, 1384, 1432, 1544, 1688, 1784, 1816, 1864, 1912, 2056, 2104, 2168, 2216, 2536, 2648, 2824, 3064, 3176, 3272, 3352, 3544} : Finset ℕ) ∪
      ({3592, 3704, 3832, 3896, 4024, 4184, 4376, 4568, 4856, 4904, 5128, 5384, 5608, 5752, 6008, 6056, 6152, 6296, 6568, 6856, 7016, 7048, 7096, 7256, 7528} : Finset ℕ) ∪
      ({7768, 8104, 8728, 9208, 9544, 9704, 9784, 9832, 9896, 10264, 10312, 10424, 11416, 11768, 11864, 11992, 12088, 12424, 12472, 12536, 12568, 12664, 12968, 13016, 13256} : Finset ℕ) ∪
      ({13336, 13544, 13768, 13864, 13928, 14216, 14296, 14648, 14984, 15032, 15256, 15304, 15464, 15608, 15944, 16504, 16648, 16712, 16792, 17032, 17096, 17944, 18152, 18248, 18344} : Finset ℕ) ∪
      ({18376, 18472, 18488, 18712, 18968, 19144, 19192, 19288, 19336, 19384, 19672, 19736, 19816, 20248, 20312, 20392, 20408, 20728, 21464, 21496, 21592, 21752, 21832, 21928, 22216} : Finset ℕ) ∪
      ({22312, 22552, 23032, 23272, 23336, 23752, 23992, 24088, 24664, 24872, 24952, 25016, 25336, 25624, 25864, 26008, 26504, 26584, 26648, 26872, 27128, 27304, 27656, 27688, 27736} : Finset ℕ) ∪
      ({27752, 27928, 28328, 28648, 28664, 28856, 28936, 29416, 29528, 29576, 29768, 29816, 30232, 30344, 30424, 30568, 30664, 30776, 31048, 31544, 31912, 32216, 32744, 33496, 33848} : Finset ℕ) ∪
      ({33928, 34088, 34184, 34312, 34792, 35176, 35272, 35704, 36104, 36728, 36776, 36968, 37112, 37256, 37288, 37768, 37784, 38392, 38408, 38648, 39448, 39496, 39896, 39992} : Finset ℕ)) ∪
      (({40184, 40648, 40792, 41176, 41336, 41672, 41864, 41896, 42088, 42184, 42472, 42632, 42664, 42776, 42808, 42824, 43096, 43192, 43256, 43304, 44056, 44152, 44504, 44984, 45208} : Finset ℕ) ∪
      ({45224, 45352, 45928, 46568, 46744, 46856, 46888, 47176, 47512, 47624, 47672, 47896, 47912, 48296, 48584, 48632, 49208, 49288, 49768, 49928, 49976, 50296, 50488, 50536, 50632} : Finset ℕ) ∪
      ({50936, 50984, 51032, 51112, 51448, 51752} : Finset ℕ)) := by decide +kernel
  have hK : ∀ k ∈ ({67, 89, 97, 103, 107, 173, 179, 193, 211, 223, 227, 233, 239, 257, 263, 271, 277, 317, 331, 353, 383, 397, 409, 419, 443, 449, 463, 479, 487, 503, 523, 547, 571, 607, 613, 641, 673, 701, 719, 751} ∪
      {757, 769, 787, 821, 857, 877, 881, 887, 907, 941, 971, 1013, 1091, 1151, 1193, 1213, 1223, 1229, 1237, 1283, 1289, 1303, 1427, 1471, 1483, 1499, 1511, 1553, 1559, 1567, 1571, 1583, 1621, 1627, 1657, 1667, 1693, 1721, 1733, 1741} ∪
      {1777, 1787, 1831, 1873, 1879, 1907, 1913, 1933, 1951, 1993, 2063, 2081, 2089, 2099, 2129, 2137, 2243, 2269, 2281, 2293, 2297, 2309, 2311, 2339, 2371, 2393, 2399, 2411, 2417, 2423, 2459, 2467, 2477, 2531, 2539, 2549, 2551, 2591, 2683, 2687} ∪
      {2699, 2719, 2729, 2741, 2777, 2789, 2819, 2879, 2909, 2917, 2969, 2999, 3011, 3083, 3109, 3119, 3127, 3167, 3203, 3233, 3251, 3313, 3323, 3331, 3359, 3391, 3413, 3457, 3461, 3467, 3469, 3491, 3541, 3581, 3583, 3607, 3617, 3677, 3691, 3697} ∪
      {3721, 3727, 3779, 3793, 3803, 3821, 3833, 3847, 3881, 3943, 3989, 4027, 4093, 4187, 4231, 4241, 4261, 4273, 4289, 4349, 4397, 4409, 4463, 4513, 4591, 4597, 4621, 4639, 4657, 4661, 4721, 4723, 4799, 4801, 4831, 4931, 4937, 4987, 4999, 5023} ∪
      {5081, 5099, 5147, 5167, 5209, 5233, 5237, 5261, 5273, 5309, 5329, 5333, 5347, 5351, 5353, 5387, 5399, 5407, 5413, 5507, 5519, 5563, 5623, 5651, 5653, 5669, 5741, 5821, 5843, 5857, 5861, 5897, 5939, 5953, 5959, 5987, 5989, 6037, 6073, 6079} ∪
      {6151, 6161, 6221, 6241, 6247, 6287, 6311, 6317, 6329, 6367, 6373, 6379, 6389, 6431, 6469} : Finset ℕ),
      padicValNat 2 n % (16 * k) ≠ 8 * k := fun k hk => by
    have := hall _ (hsub k hk)
    rwa [show 2 * (8 * k) = 16 * k by ring] at this
  by_cases hc : padicValNat 2 n % 848 = 424
  · exact (h1 n h hiff he b2 b3 b4 b5 hc hK).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 b4 b5 hc hK).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
