import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R4

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R4.H1.R1
-- Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R4
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 11, a = padicValNat 2 n = 8 mod 16, a >= 262, and a avoids the classes excluded there)
-- by whether a = padicValNat 2 n is an odd multiple of 424 (the smallest class d = 8 mod 16 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^11 + 1) prod (p + 1) = 2^(a+1) 3^11 prod p over the simple primes p.
-- Since a = 8 mod 16, only classes d = 8 mod 16 matter. The new classes d = 8k beyond the parent's range
-- 400 are listed as k in the hypotheses below (a mod 16k <> 8k).
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   x64_sieve: a is no odd multiple of any of 247 new values d = 8 mod 16, 536 <= d <= 41896,
--   none of them an odd multiple of a class d <= 400 excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^11 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in a prime with two sources (184), a prime dividing both 2^d+1 and some p+1 (1), a square dividing 2^d+1 (1), a square dividing some p+1 (52), a prime dividing both 3^11+1 and some p+1 (9).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the new classes give every k listed (checked by decide +kernel), then the case split.
--
-- H1 (OPEN): a mod 848 = 424.   H2 (OPEN): a mod 848 <> 424.
-- Both keep all parent conditions and add the new classes.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R4_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R4 hiding H1 H2 main

-- H1: a is bounded when a mod 848 = 424.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 848 = 424 →
    (∀ k ∈ ({67, 89, 97, 101, 103, 107, 113, 131, 163, 173, 179, 191, 193, 211, 223, 227, 233, 239, 257, 263, 271, 277, 317, 331, 353, 383, 389, 397, 409, 419, 443, 449, 463, 479, 487, 503, 523, 547, 571, 607} ∪
      {613, 641, 673, 701, 719, 751, 757, 769, 787, 821, 827, 857, 877, 881, 887, 907, 941, 953, 971, 1013, 1019, 1091, 1151, 1163, 1193, 1213, 1223, 1229, 1237, 1283, 1289, 1303, 1319, 1427, 1453, 1471, 1483, 1499, 1511, 1553} ∪
      {1559, 1567, 1571, 1583, 1621, 1627, 1657, 1667, 1693, 1721, 1733, 1741, 1777, 1787, 1789, 1831, 1871, 1873, 1879, 1907, 1913, 1933, 1951, 1993, 2003, 2063, 2081, 2089, 2099, 2129, 2137, 2207, 2243, 2269, 2281, 2293, 2297, 2309, 2311, 2339} ∪
      {2347, 2371, 2381, 2393, 2399, 2411, 2417, 2423, 2459, 2467, 2473, 2477, 2531, 2539, 2549, 2551, 2591, 2621, 2677, 2683, 2687, 2699, 2719, 2729, 2741, 2753, 2777, 2789, 2791, 2801, 2819, 2879, 2909, 2917, 2969, 2999, 3011, 3023, 3083, 3109} ∪
      {3119, 3127, 3167, 3181, 3187, 3203, 3233, 3251, 3313, 3323, 3331, 3359, 3391, 3413, 3457, 3461, 3467, 3469, 3491, 3517, 3541, 3581, 3583, 3607, 3617, 3677, 3691, 3697, 3721, 3727, 3763, 3779, 3793, 3797, 3803, 3821, 3833, 3847, 3881, 3943} ∪
      {3947, 3989, 4027, 4051, 4073, 4093, 4133, 4187, 4231, 4241, 4261, 4273, 4289, 4331, 4349, 4397, 4409, 4463, 4481, 4513, 4591, 4597, 4621, 4637, 4639, 4657, 4661, 4679, 4721, 4723, 4733, 4799, 4801, 4831, 4931, 4937, 4969, 4987, 4999, 5023} ∪
      {5081, 5099, 5147, 5167, 5209, 5233, 5237} : Finset ℕ),
      padicValNat 2 n % (16 * k) ≠ 8 * k) →
    (∀ p, p.Prime → p ∣ padicValNat 2 n / 8 → 53 ≤ p) →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 848 <> 424.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 848 ≠ 424 →
    (∀ k ∈ ({67, 89, 97, 101, 103, 107, 113, 131, 163, 173, 179, 191, 193, 211, 223, 227, 233, 239, 257, 263, 271, 277, 317, 331, 353, 383, 389, 397, 409, 419, 443, 449, 463, 479, 487, 503, 523, 547, 571, 607} ∪
      {613, 641, 673, 701, 719, 751, 757, 769, 787, 821, 827, 857, 877, 881, 887, 907, 941, 953, 971, 1013, 1019, 1091, 1151, 1163, 1193, 1213, 1223, 1229, 1237, 1283, 1289, 1303, 1319, 1427, 1453, 1471, 1483, 1499, 1511, 1553} ∪
      {1559, 1567, 1571, 1583, 1621, 1627, 1657, 1667, 1693, 1721, 1733, 1741, 1777, 1787, 1789, 1831, 1871, 1873, 1879, 1907, 1913, 1933, 1951, 1993, 2003, 2063, 2081, 2089, 2099, 2129, 2137, 2207, 2243, 2269, 2281, 2293, 2297, 2309, 2311, 2339} ∪
      {2347, 2371, 2381, 2393, 2399, 2411, 2417, 2423, 2459, 2467, 2473, 2477, 2531, 2539, 2549, 2551, 2591, 2621, 2677, 2683, 2687, 2699, 2719, 2729, 2741, 2753, 2777, 2789, 2791, 2801, 2819, 2879, 2909, 2917, 2969, 2999, 3011, 3023, 3083, 3109} ∪
      {3119, 3127, 3167, 3181, 3187, 3203, 3233, 3251, 3313, 3323, 3331, 3359, 3391, 3413, 3457, 3461, 3467, 3469, 3491, 3517, 3541, 3581, 3583, 3607, 3617, 3677, 3691, 3697, 3721, 3727, 3763, 3779, 3793, 3797, 3803, 3821, 3833, 3847, 3881, 3943} ∪
      {3947, 3989, 4027, 4051, 4073, 4093, 4133, 4187, 4231, 4241, 4261, 4273, 4289, 4331, 4349, 4397, 4409, 4463, 4481, 4513, 4591, 4597, 4621, 4637, 4639, 4657, 4661, 4679, 4721, 4723, 4733, 4799, 4801, 4831, 4931, 4937, 4969, 4987, 4999, 5023} ∪
      {5081, 5099, 5147, 5167, 5209, 5233, 5237} : Finset ℕ),
      padicValNat 2 n % (16 * k) ≠ 8 * k) →
    (∀ p, p.Prime → p ∣ padicValNat 2 n / 8 → 53 ≤ p) →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem x64_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({536, 712, 776, 808, 824, 856, 904, 1048, 1304, 1384, 1432, 1528, 1544, 1688, 1784, 1816, 1864, 1912, 2056, 2104, 2168, 2216, 2536, 2648, 2824} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 536) h  -- d = 536: 11 | 4289+1, 43+1
    rw [show (2:ℕ) ^ 536 = (2 ^ 200) ^ 2 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4289 : 4289 ∈ P := S2 4289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4289 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 4289 g4289 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 712) h  -- d = 712: 19 | 37+1, 151+1
    rw [show (2:ℕ) ^ 712 = (2 ^ 200) ^ 3 * 2 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g290497 : 290497 ∈ P := S2 290497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 290497 (by norm_num))
    have g11173 : 11173 ∈ P := S1 11173 (by norm_num) (by norm_num) (hnz (by norm_num)) 290497 g290497 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 11173 g11173 (by norm_num)
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 11173 g11173 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 151 g151 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 776) h  -- d = 776: 11 | 782209+1, 43+1
    rw [show (2:ℕ) ^ 776 = (2 ^ 200) ^ 3 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g782209 : 782209 ∈ P := S2 782209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 782209 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 782209 g782209 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 808) h  -- d = 808: 7 | 167+1, 83+1
    rw [show (2:ℕ) ^ 808 = (2 ^ 200) ^ 4 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g203617 : 203617 ∈ P := S2 203617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 203617 (by norm_num))
    have g1669 : 1669 ∈ P := S1 1669 (by norm_num) (by norm_num) (hnz (by norm_num)) 203617 g203617 (by norm_num)
    have g167 : 167 ∈ P := S1 167 (by norm_num) (by norm_num) (hnz (by norm_num)) 1669 g1669 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 167 g167 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 824) h  -- d = 824: 11 | 19777+1, 43+1
    rw [show (2:ℕ) ^ 824 = (2 ^ 200) ^ 4 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19777 : 19777 ∈ P := S2 19777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19777 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 19777 g19777 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 856) h  -- d = 856: 11 | 43+1, 744721+1
    rw [show (2:ℕ) ^ 856 = (2 ^ 200) ^ 4 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g1489441 : 1489441 ∈ P := S2 1489441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1489441 (by norm_num))
    have g744721 : 744721 ∈ P := S1 744721 (by norm_num) (by norm_num) (hnz (by norm_num)) 1489441 g1489441 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 744721 g744721 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 904) h  -- d = 904: 67 | 3^11+1, 3617+1
    rw [show (2:ℕ) ^ 904 = (2 ^ 200) ^ 4 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3617 : 3617 ∈ P := S2 3617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3617 (by norm_num))
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 3617 g3617 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1048) h  -- d = 1048: 7 | 1211489+1, 83+1
    rw [show (2:ℕ) ^ 1048 = (2 ^ 200) ^ 5 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1211489 : 1211489 ∈ P := S2 1211489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1211489 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1211489 g1211489 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1304) h  -- d = 1304: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 1304 = (2 ^ 200) ^ 6 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g41729 : 41729 ∈ P := S2 41729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41729 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 41729 g41729 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1384) h  -- d = 1384: 7 | 166081+1, 1483+1
    rw [show (2:ℕ) ^ 1384 = (2 ^ 200) ^ 6 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g166081 : 166081 ∈ P := S2 166081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 166081 (by norm_num))
    have g11863 : 11863 ∈ P := S1 11863 (by norm_num) (by norm_num) (hnz (by norm_num)) 166081 g166081 (by norm_num)
    have g1483 : 1483 ∈ P := S1 1483 (by norm_num) (by norm_num) (hnz (by norm_num)) 11863 g11863 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 166081 g166081 1483 g1483 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1432) h  -- d = 1432: 17 | 6925153+1, 67+1
    rw [show (2:ℕ) ^ 1432 = (2 ^ 200) ^ 7 * 2 ^ 32 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6925153 : 6925153 ∈ P := S2 6925153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6925153 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 6925153 g6925153 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1528) h  -- d = 1528: 17 | 67+1, 1019+1
    rw [show (2:ℕ) ^ 1528 = (2 ^ 200) ^ 7 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g6113 : 6113 ∈ P := S2 6113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6113 (by norm_num))
    have g1019 : 1019 ∈ P := S1 1019 (by norm_num) (by norm_num) (hnz (by norm_num)) 6113 g6113 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 1019 g1019 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1544) h  -- d = 1544: 331 | 661+1, 2647+1
    rw [show (2:ℕ) ^ 1544 = (2 ^ 200) ^ 7 * 2 ^ 144 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g37057 : 37057 ∈ P := S2 37057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37057 (by norm_num))
    have g2647 : 2647 ∈ P := S1 2647 (by norm_num) (by norm_num) (hnz (by norm_num)) 37057 g37057 (by norm_num)
    exact absurd (S3 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 2647 g2647 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1688) h  -- d = 1688: 23 | 94529+1, 137+1
    rw [show (2:ℕ) ^ 1688 = (2 ^ 200) ^ 8 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g94529 : 94529 ∈ P := S2 94529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 94529 (by norm_num))
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 94529 g94529 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 94529 g94529 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1784) h  -- d = 1784: 7^2 | 43609+1
    rw [show (2:ℕ) ^ 1784 = (2 ^ 200) ^ 8 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g784961 : 784961 ∈ P := S2 784961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 784961 (by norm_num))
    have g43609 : 43609 ∈ P := S1 43609 (by norm_num) (by norm_num) (hnz (by norm_num)) 784961 g784961 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 43609 g43609 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1816) h  -- d = 1816: 5^2 | 50849+1
    rw [show (2:ℕ) ^ 1816 = (2 ^ 200) ^ 9 * 2 ^ 16 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g50849 : 50849 ∈ P := S2 50849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 50849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 50849 g50849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1864) h  -- d = 1864: 11 | 7457+1, 11407681+1
    rw [show (2:ℕ) ^ 1864 = (2 ^ 200) ^ 9 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7457 : 7457 ∈ P := S2 7457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7457 (by norm_num))
    have g11407681 : 11407681 ∈ P := S2 11407681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11407681 (by norm_num))
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 7457 g7457 11407681 g11407681 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1912) h  -- d = 1912: 5^2 | 7649+1
    rw [show (2:ℕ) ^ 1912 = (2 ^ 200) ^ 9 * 2 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7649 : 7649 ∈ P := S2 7649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7649 g7649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2056) h  -- d = 2056: 257^2 | 2^2056+1
    rw [show (2:ℕ) ^ 2056 = (2 ^ 200) ^ 10 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    exact S5 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R (257 * 257) (by norm_num))
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2104) h  -- d = 2104: 7 | 1091+1, 13+1
    rw [show (2:ℕ) ^ 2104 = (2 ^ 200) ^ 10 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g58913 : 58913 ∈ P := S2 58913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 58913 (by norm_num))
    have g1091 : 1091 ∈ P := S1 1091 (by norm_num) (by norm_num) (hnz (by norm_num)) 58913 g58913 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1091 g1091 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1091 g1091 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2168) h  -- d = 2168: 7 | 83+1, 13+1
    rw [show (2:ℕ) ^ 2168 = (2 ^ 200) ^ 10 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    have g24403009 : 24403009 ∈ P := S2 24403009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24403009 (by norm_num))
    have g2440301 : 2440301 ∈ P := S1 2440301 (by norm_num) (by norm_num) (hnz (by norm_num)) 24403009 g24403009 (by norm_num)
    have g406717 : 406717 ∈ P := S1 406717 (by norm_num) (by norm_num) (hnz (by norm_num)) 2440301 g2440301 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 406717 g406717 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2216) h  -- d = 2216: 43 | 257+1, 124097+1
    rw [show (2:ℕ) ^ 2216 = (2 ^ 200) ^ 11 * 2 ^ 16 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g124097 : 124097 ∈ P := S2 124097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 124097 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 124097 g124097 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2536) h  -- d = 2536: 5 | 19+1, 89+1
    rw [show (2:ℕ) ^ 2536 = (2 ^ 200) ^ 12 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g40577 : 40577 ∈ P := S2 40577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40577 (by norm_num))
    have g6763 : 6763 ∈ P := S1 6763 (by norm_num) (by norm_num) (hnz (by norm_num)) 40577 g40577 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 6763 g6763 (by norm_num)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 6763 g6763 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 89 g89 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2648) h  -- d = 2648: 7 | 275393+1, 83+1
    rw [show (2:ℕ) ^ 2648 = (2 ^ 200) ^ 13 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g275393 : 275393 ∈ P := S2 275393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 275393 (by norm_num))
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 275393 g275393 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 275393 g275393 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2824) h  -- d = 2824: 5 | 33889+1, 3389+1
    rw [show (2:ℕ) ^ 2824 = (2 ^ 200) ^ 14 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33889 : 33889 ∈ P := S2 33889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33889 (by norm_num))
    have g3389 : 3389 ∈ P := S1 3389 (by norm_num) (by norm_num) (hnz (by norm_num)) 33889 g33889 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 33889 g33889 3389 g3389 (by norm_num) (by norm_num)) (by norm_num)

theorem x64_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({3064, 3112, 3176, 3272, 3352, 3544, 3592, 3704, 3832, 3896, 4024, 4184, 4376, 4568, 4856, 4904, 5128, 5384, 5608, 5752, 6008, 6056, 6152, 6296, 6568} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3064) h  -- d = 3064: 11 | 122561+1, 43+1
    rw [show (2:ℕ) ^ 3064 = (2 ^ 200) ^ 15 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g122561 : 122561 ∈ P := S2 122561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 122561 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 122561 g122561 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3112) h  -- d = 3112: 7 | 83+1, 41+1
    rw [show (2:ℕ) ^ 3112 = (2 ^ 200) ^ 15 * 2 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    have g149377 : 149377 ∈ P := S2 149377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 149377 (by norm_num))
    have g3931 : 3931 ∈ P := S1 3931 (by norm_num) (by norm_num) (hnz (by norm_num)) 149377 g149377 (by norm_num)
    have g983 : 983 ∈ P := S1 983 (by norm_num) (by norm_num) (hnz (by norm_num)) 3931 g3931 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 983 g983 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3176) h  -- d = 3176: 17 | 38113+1, 67+1
    rw [show (2:ℕ) ^ 3176 = (2 ^ 200) ^ 15 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g38113 : 38113 ∈ P := S2 38113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38113 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 38113 g38113 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3272) h  -- d = 3272: 7 | 13+1, 839+1
    rw [show (2:ℕ) ^ 3272 = (2 ^ 200) ^ 16 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g261761 : 261761 ∈ P := S2 261761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 261761 (by norm_num))
    have g43627 : 43627 ∈ P := S1 43627 (by norm_num) (by norm_num) (hnz (by norm_num)) 261761 g261761 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 43627 g43627 (by norm_num)
    have g839 : 839 ∈ P := S1 839 (by norm_num) (by norm_num) (hnz (by norm_num)) 43627 g43627 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 839 g839 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3352) h  -- d = 3352: 5^2 | 80449+1
    rw [show (2:ℕ) ^ 3352 = (2 ^ 200) ^ 16 * 2 ^ 152 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g80449 : 80449 ∈ P := S2 80449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 80449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 80449 g80449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3544) h  -- d = 3544: 17 | 14177+1, 67+1
    rw [show (2:ℕ) ^ 3544 = (2 ^ 200) ^ 17 * 2 ^ 144 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14177 : 14177 ∈ P := S2 14177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14177 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 14177 g14177 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3592) h  -- d = 3592: 7 | 41+1, 83+1
    rw [show (2:ℕ) ^ 3592 = (2 ^ 200) ^ 17 * 2 ^ 192 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g129313 : 129313 ∈ P := S2 129313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 129313 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 129313 g129313 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 129313 g129313 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3704) h  -- d = 3704: 5 | 118529+1, 439+1
    rw [show (2:ℕ) ^ 3704 = (2 ^ 200) ^ 18 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g118529 : 118529 ∈ P := S2 118529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 118529 (by norm_num))
    have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 118529 g118529 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 118529 g118529 439 g439 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3832) h  -- d = 3832: 7 | 15329+1, 22225601+1
    rw [show (2:ℕ) ^ 3832 = (2 ^ 200) ^ 19 * 2 ^ 32 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15329 : 15329 ∈ P := S2 15329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15329 (by norm_num))
    have g22225601 : 22225601 ∈ P := S2 22225601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22225601 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 15329 g15329 22225601 g22225601 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3896) h  -- d = 3896: 43 | 257+1, 6277+1
    rw [show (2:ℕ) ^ 3896 = (2 ^ 200) ^ 19 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g451937 : 451937 ∈ P := S2 451937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 451937 (by norm_num))
    have g75323 : 75323 ∈ P := S1 75323 (by norm_num) (by norm_num) (hnz (by norm_num)) 451937 g451937 (by norm_num)
    have g6277 : 6277 ∈ P := S1 6277 (by norm_num) (by norm_num) (hnz (by norm_num)) 75323 g75323 (by norm_num)
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 6277 g6277 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4024) h  -- d = 4024: 11 | 43+1, 2683+1
    rw [show (2:ℕ) ^ 4024 = (2 ^ 200) ^ 20 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g16097 : 16097 ∈ P := S2 16097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16097 (by norm_num))
    have g2683 : 2683 ∈ P := S1 2683 (by norm_num) (by norm_num) (hnz (by norm_num)) 16097 g16097 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 2683 g2683 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4184) h  -- d = 4184: 11 | 16451489+1, 43+1
    rw [show (2:ℕ) ^ 4184 = (2 ^ 200) ^ 20 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16451489 : 16451489 ∈ P := S2 16451489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16451489 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 16451489 g16451489 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4376) h  -- d = 4376: 17 | 67+1, 40357+1
    rw [show (2:ℕ) ^ 4376 = (2 ^ 200) ^ 21 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1452833 : 1452833 ∈ P := S2 1452833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1452833 (by norm_num))
    have g80713 : 80713 ∈ P := S1 80713 (by norm_num) (by norm_num) (hnz (by norm_num)) 1452833 g1452833 (by norm_num)
    have g40357 : 40357 ∈ P := S1 40357 (by norm_num) (by norm_num) (hnz (by norm_num)) 80713 g80713 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 40357 g40357 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4568) h  -- d = 4568: 5^2 | 164449+1
    rw [show (2:ℕ) ^ 4568 = (2 ^ 200) ^ 22 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g164449 : 164449 ∈ P := S2 164449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 164449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 164449 g164449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4856) h  -- d = 4856: 5^2 | 2696699+1
    rw [show (2:ℕ) ^ 4856 = (2 ^ 200) ^ 24 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16180193 : 16180193 ∈ P := S2 16180193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16180193 (by norm_num))
    have g2696699 : 2696699 ∈ P := S1 2696699 (by norm_num) (by norm_num) (hnz (by norm_num)) 16180193 g16180193 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2696699 g2696699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4904) h  -- d = 4904: 7 | 13+1, 503+1
    rw [show (2:ℕ) ^ 4904 = (2 ^ 200) ^ 24 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39233 : 39233 ∈ P := S2 39233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39233 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 39233 g39233 (by norm_num)
    have g503 : 503 ∈ P := S1 503 (by norm_num) (by norm_num) (hnz (by norm_num)) 39233 g39233 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 503 g503 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5128) h  -- d = 5128: 17 | 67+1, 101+1
    rw [show (2:ℕ) ^ 5128 = (2 ^ 200) ^ 25 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g2522977 : 2522977 ∈ P := S2 2522977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2522977 (by norm_num))
    have g1261489 : 1261489 ∈ P := S1 1261489 (by norm_num) (by norm_num) (hnz (by norm_num)) 2522977 g2522977 (by norm_num)
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 1261489 g1261489 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5384) h  -- d = 5384: 7 | 64609+1, 13+1
    rw [show (2:ℕ) ^ 5384 = (2 ^ 200) ^ 26 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g64609 : 64609 ∈ P := S2 64609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 64609 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 64609 g64609 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 64609 g64609 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5608) h  -- d = 5608: 11 | 43+1, 3739+1
    rw [show (2:ℕ) ^ 5608 = (2 ^ 200) ^ 28 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g22433 : 22433 ∈ P := S2 22433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22433 (by norm_num))
    have g3739 : 3739 ∈ P := S1 3739 (by norm_num) (by norm_num) (hnz (by norm_num)) 22433 g22433 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 3739 g3739 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5752) h  -- d = 5752: 11 | 43+1, 6577+1
    rw [show (2:ℕ) ^ 5752 = (2 ^ 200) ^ 28 * 2 ^ 152 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g26321153 : 26321153 ∈ P := S2 26321153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26321153 (by norm_num))
    have g6577 : 6577 ∈ P := S1 6577 (by norm_num) (by norm_num) (hnz (by norm_num)) 26321153 g26321153 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 6577 g6577 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6008) h  -- d = 6008: 11 | 720961+1, 43+1
    rw [show (2:ℕ) ^ 6008 = (2 ^ 200) ^ 30 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g720961 : 720961 ∈ P := S2 720961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 720961 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 720961 g720961 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6056) h  -- d = 6056: 5 | 29+1, 179+1
    rw [show (2:ℕ) ^ 6056 = (2 ^ 200) ^ 30 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g72673 : 72673 ∈ P := S2 72673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 72673 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 72673 g72673 (by norm_num)
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 72673 g72673 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 179 g179 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6152) h  -- d = 6152: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 6152 = (2 ^ 200) ^ 30 * 2 ^ 152 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g590593 : 590593 ∈ P := S2 590593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 590593 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 590593 g590593 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    have g347 : 347 ∈ P := S1 347 (by norm_num) (by norm_num) (hnz (by norm_num)) 590593 g590593 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 347 g347 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6296) h  -- d = 6296: 5 | 1109+1, 1709+1
    rw [show (2:ℕ) ^ 6296 = (2 ^ 200) ^ 31 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22741153 : 22741153 ∈ P := S2 22741153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22741153 (by norm_num))
    have g1109 : 1109 ∈ P := S1 1109 (by norm_num) (by norm_num) (hnz (by norm_num)) 22741153 g22741153 (by norm_num)
    have g10253 : 10253 ∈ P := S1 10253 (by norm_num) (by norm_num) (hnz (by norm_num)) 22741153 g22741153 (by norm_num)
    have g1709 : 1709 ∈ P := S1 1709 (by norm_num) (by norm_num) (hnz (by norm_num)) 10253 g10253 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1109 g1109 1709 g1709 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6568) h  -- d = 6568: 11 | 1287329+1, 43+1
    rw [show (2:ℕ) ^ 6568 = (2 ^ 200) ^ 32 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1287329 : 1287329 ∈ P := S2 1287329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1287329 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1287329 g1287329 43 g43 (by norm_num) (by norm_num)) (by norm_num)

theorem x64_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({6616, 6856, 7016, 7048, 7096, 7256, 7528, 7624, 7768, 8104, 8152, 8728, 9208, 9304, 9544, 9704, 9784, 9832, 9896, 10264, 10312, 10424, 10552, 11416, 11624} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6616) h  -- d = 6616: 7 | 79393+1, 83+1
    rw [show (2:ℕ) ^ 6616 = (2 ^ 200) ^ 33 * 2 ^ 16 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g79393 : 79393 ∈ P := S2 79393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 79393 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 79393 g79393 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6856) h  -- d = 6856: 7^2 | 97+1
    rw [show (2:ℕ) ^ 6856 = (2 ^ 200) ^ 34 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3647393 : 3647393 ∈ P := S2 3647393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3647393 (by norm_num))
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 3647393 g3647393 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7016) h  -- d = 7016: 43 | 257+1, 14565217+1
    rw [show (2:ℕ) ^ 7016 = (2 ^ 200) ^ 35 * 2 ^ 16 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g14565217 : 14565217 ∈ P := S2 14565217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14565217 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 14565217 g14565217 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7048) h  -- d = 7048: 11 | 43+1, 211441+1
    rw [show (2:ℕ) ^ 7048 = (2 ^ 200) ^ 35 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g422881 : 422881 ∈ P := S2 422881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 422881 (by norm_num))
    have g211441 : 211441 ∈ P := S1 211441 (by norm_num) (by norm_num) (hnz (by norm_num)) 422881 g422881 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 211441 g211441 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7096) h  -- d = 7096: 5 | 20635169+1, 687839+1
    rw [show (2:ℕ) ^ 7096 = (2 ^ 200) ^ 35 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20635169 : 20635169 ∈ P := S2 20635169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20635169 (by norm_num))
    have g687839 : 687839 ∈ P := S1 687839 (by norm_num) (by norm_num) (hnz (by norm_num)) 20635169 g20635169 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 20635169 g20635169 687839 g687839 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7256) h  -- d = 7256: 5^2 | 58049+1
    rw [show (2:ℕ) ^ 7256 = (2 ^ 200) ^ 36 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 36 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g58049 : 58049 ∈ P := S2 58049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 58049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 58049 g58049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7528) h  -- d = 7528: 5 | 239+1, 29+1
    rw [show (2:ℕ) ^ 7528 = (2 ^ 200) ^ 37 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 37 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30113 : 30113 ∈ P := S2 30113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30113 (by norm_num))
    have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 30113 g30113 (by norm_num)
    have g35080481 : 35080481 ∈ P := S2 35080481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35080481 (by norm_num))
    have g5846747 : 5846747 ∈ P := S1 5846747 (by norm_num) (by norm_num) (hnz (by norm_num)) 35080481 g35080481 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 5846747 g5846747 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 239 g239 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7624) h  -- d = 7624: 17 | 30497+1, 67+1
    rw [show (2:ℕ) ^ 7624 = (2 ^ 200) ^ 38 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30497 : 30497 ∈ P := S2 30497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30497 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 30497 g30497 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7768) h  -- d = 7768: 5^2 | 499+1
    rw [show (2:ℕ) ^ 7768 = (2 ^ 200) ^ 38 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13329889 : 13329889 ∈ P := S2 13329889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13329889 (by norm_num))
    have g997 : 997 ∈ P := S1 997 (by norm_num) (by norm_num) (hnz (by norm_num)) 13329889 g13329889 (by norm_num)
    have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 997 g997 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8104) h  -- d = 8104: 13^2 | 10477+1
    rw [show (2:ℕ) ^ 8104 = (2 ^ 200) ^ 40 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3792673 : 3792673 ∈ P := S2 3792673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3792673 (by norm_num))
    have g10477 : 10477 ∈ P := S1 10477 (by norm_num) (by norm_num) (hnz (by norm_num)) 3792673 g3792673 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 10477 g10477 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8152) h  -- d = 8152: 17 | 67+1, 1087+1
    rw [show (2:ℕ) ^ 8152 = (2 ^ 200) ^ 40 * 2 ^ 152 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g32609 : 32609 ∈ P := S2 32609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32609 (by norm_num))
    have g1087 : 1087 ∈ P := S1 1087 (by norm_num) (by norm_num) (hnz (by norm_num)) 32609 g32609 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 1087 g1087 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8728) h  -- d = 8728: 23^2 | 34913+1
    rw [show (2:ℕ) ^ 8728 = (2 ^ 200) ^ 43 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 43 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g34913 : 34913 ∈ P := S2 34913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34913 (by norm_num))
    exact S6 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 34913 g34913 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9208) h  -- d = 9208: 5^2 | 12486049+1
    rw [show (2:ℕ) ^ 9208 = (2 ^ 200) ^ 46 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12486049 : 12486049 ∈ P := S2 12486049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12486049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12486049 g12486049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9304) h  -- d = 9304: 67 | 3^11+1, 279121+1
    rw [show (2:ℕ) ^ 9304 = (2 ^ 200) ^ 46 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g558241 : 558241 ∈ P := S2 558241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 558241 (by norm_num))
    have g279121 : 279121 ∈ P := S1 279121 (by norm_num) (by norm_num) (hnz (by norm_num)) 558241 g558241 (by norm_num)
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 279121 g279121 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9544) h  -- d = 9544: 17 | 67+1, 101+1
    rw [show (2:ℕ) ^ 9544 = (2 ^ 200) ^ 47 * 2 ^ 144 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 47 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g38177 : 38177 ∈ P := S2 38177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38177 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 38177 g38177 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9704) h  -- d = 9704: 11 | 43+1, 197+1
    rw [show (2:ℕ) ^ 9704 = (2 ^ 200) ^ 48 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 48 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g28374497 : 28374497 ∈ P := S2 28374497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28374497 (by norm_num))
    have g787 : 787 ∈ P := S1 787 (by norm_num) (by norm_num) (hnz (by norm_num)) 28374497 g28374497 (by norm_num)
    have g197 : 197 ∈ P := S1 197 (by norm_num) (by norm_num) (hnz (by norm_num)) 787 g787 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 197 g197 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9784) h  -- d = 9784: 5 | 29+1, 659+1
    rw [show (2:ℕ) ^ 9784 = (2 ^ 200) ^ 48 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 48 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18002561 : 18002561 ∈ P := S2 18002561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18002561 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 18002561 g18002561 (by norm_num)
    have g659 : 659 ∈ P := S1 659 (by norm_num) (by norm_num) (hnz (by norm_num)) 18002561 g18002561 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 659 g659 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9832) h  -- d = 9832: 11 | 43+1, 252823+1
    rw [show (2:ℕ) ^ 9832 = (2 ^ 200) ^ 49 * 2 ^ 32 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g3539521 : 3539521 ∈ P := S2 3539521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3539521 (by norm_num))
    have g252823 : 252823 ∈ P := S1 252823 (by norm_num) (by norm_num) (hnz (by norm_num)) 3539521 g3539521 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 252823 g252823 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9896) h  -- d = 9896: 17 | 67+1, 1339259+1
    rw [show (2:ℕ) ^ 9896 = (2 ^ 200) ^ 49 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g8035553 : 8035553 ∈ P := S2 8035553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8035553 (by norm_num))
    have g1339259 : 1339259 ∈ P := S1 1339259 (by norm_num) (by norm_num) (hnz (by norm_num)) 8035553 g8035553 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 1339259 g1339259 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10264) h  -- d = 10264: 7 | 2281+1, 83+1
    rw [show (2:ℕ) ^ 10264 = (2 ^ 200) ^ 51 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g41057 : 41057 ∈ P := S2 41057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41057 (by norm_num))
    have g2281 : 2281 ∈ P := S1 2281 (by norm_num) (by norm_num) (hnz (by norm_num)) 41057 g41057 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2281 g2281 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10312) h  -- d = 10312: 11 | 15014273+1, 43+1
    rw [show (2:ℕ) ^ 10312 = (2 ^ 200) ^ 51 * 2 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15014273 : 15014273 ∈ P := S2 15014273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15014273 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 15014273 g15014273 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10424) h  -- d = 10424: 7 | 83+1, 41+1
    rw [show (2:ℕ) ^ 10424 = (2 ^ 200) ^ 52 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    have g875617 : 875617 ∈ P := S2 875617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 875617 (by norm_num))
    have g437809 : 437809 ∈ P := S1 437809 (by norm_num) (by norm_num) (hnz (by norm_num)) 875617 g875617 (by norm_num)
    have g43781 : 43781 ∈ P := S1 43781 (by norm_num) (by norm_num) (hnz (by norm_num)) 437809 g437809 (by norm_num)
    have g7297 : 7297 ∈ P := S1 7297 (by norm_num) (by norm_num) (hnz (by norm_num)) 43781 g43781 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 7297 g7297 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10552) h  -- d = 10552: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 10552 = (2 ^ 200) ^ 52 * 2 ^ 152 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7892897 : 7892897 ∈ P := S2 7892897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7892897 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 7892897 g7892897 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11416) h  -- d = 11416: 17 | 67+1, 98939+1
    rw [show (2:ℕ) ^ 11416 = (2 ^ 200) ^ 57 * 2 ^ 16 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g593633 : 593633 ∈ P := S2 593633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 593633 (by norm_num))
    have g98939 : 98939 ∈ P := S1 98939 (by norm_num) (by norm_num) (hnz (by norm_num)) 593633 g593633 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 98939 g98939 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11624) h  -- d = 11624: 17 | 67+1, 101+1
    rw [show (2:ℕ) ^ 11624 = (2 ^ 200) ^ 58 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g511457 : 511457 ∈ P := S2 511457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 511457 (by norm_num))
    have g85243 : 85243 ∈ P := S1 85243 (by norm_num) (by norm_num) (hnz (by norm_num)) 511457 g511457 (by norm_num)
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 85243 g85243 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 101 g101 (by norm_num) (by norm_num)) (by norm_num)

theorem x64_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({11768, 11864, 11992, 12088, 12424, 12472, 12536, 12568, 12664, 12968, 13016, 13256, 13336, 13544, 13768, 13864, 13928, 14216, 14296, 14312, 14648, 14968, 14984, 15032, 15256} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11768) h  -- d = 11768: 5 | 479+1, 19+1
    rw [show (2:ℕ) ^ 11768 = (2 ^ 200) ^ 58 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6590081 : 6590081 ∈ P := S2 6590081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6590081 (by norm_num))
    have g479 : 479 ∈ P := S1 479 (by norm_num) (by norm_num) (hnz (by norm_num)) 6590081 g6590081 (by norm_num)
    have g2293 : 2293 ∈ P := S1 2293 (by norm_num) (by norm_num) (hnz (by norm_num)) 6590081 g6590081 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 2293 g2293 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 479 g479 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11864) h  -- d = 11864: 5^2 | 379649+1
    rw [show (2:ℕ) ^ 11864 = (2 ^ 200) ^ 59 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 59 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g379649 : 379649 ∈ P := S2 379649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 379649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 379649 g379649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11992) h  -- d = 11992: 7 | 13+1, 41+1
    rw [show (2:ℕ) ^ 11992 = (2 ^ 200) ^ 59 * 2 ^ 192 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 59 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g47969 : 47969 ∈ P := S2 47969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47969 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 47969 g47969 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 47969 g47969 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12088) h  -- d = 12088: 5 | 6237409+1, 8059+1
    rw [show (2:ℕ) ^ 12088 = (2 ^ 200) ^ 60 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6237409 : 6237409 ∈ P := S2 6237409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6237409 (by norm_num))
    have g48353 : 48353 ∈ P := S2 48353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48353 (by norm_num))
    have g8059 : 8059 ∈ P := S1 8059 (by norm_num) (by norm_num) (hnz (by norm_num)) 48353 g48353 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6237409 g6237409 8059 g8059 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12424) h  -- d = 12424: 11 | 49697+1, 43+1
    rw [show (2:ℕ) ^ 12424 = (2 ^ 200) ^ 62 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 62 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g49697 : 49697 ∈ P := S2 49697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 49697 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 49697 g49697 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12472) h  -- d = 12472: 67 | 3^11+1, 498881+1
    rw [show (2:ℕ) ^ 12472 = (2 ^ 200) ^ 62 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 62 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g498881 : 498881 ∈ P := S2 498881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 498881 (by norm_num))
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 498881 g498881 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12536) h  -- d = 12536: 43 | 257+1, 702017+1
    rw [show (2:ℕ) ^ 12536 = (2 ^ 200) ^ 62 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 62 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g702017 : 702017 ∈ P := S2 702017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 702017 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 702017 g702017 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12568) h  -- d = 12568: 7^2 | 50273+1
    rw [show (2:ℕ) ^ 12568 = (2 ^ 200) ^ 62 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 62 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g50273 : 50273 ∈ P := S2 50273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 50273 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 50273 g50273 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12664) h  -- d = 12664: 151969 | 2^12664+1, 303937+1
    rw [show (2:ℕ) ^ 12664 = (2 ^ 200) ^ 63 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g303937 : 303937 ∈ P := S2 303937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 303937 (by norm_num))
    exact S4 151969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 151969 (by norm_num)) 303937 g303937 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12968) h  -- d = 12968: 11 | 43+1, 17291+1
    rw [show (2:ℕ) ^ 12968 = (2 ^ 200) ^ 64 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 64 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g414977 : 414977 ∈ P := S2 414977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 414977 (by norm_num))
    have g69163 : 69163 ∈ P := S1 69163 (by norm_num) (by norm_num) (hnz (by norm_num)) 414977 g414977 (by norm_num)
    have g17291 : 17291 ∈ P := S1 17291 (by norm_num) (by norm_num) (hnz (by norm_num)) 69163 g69163 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 17291 g17291 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13016) h  -- d = 13016: 7 | 11714401+1, 419+1
    rw [show (2:ℕ) ^ 13016 = (2 ^ 200) ^ 65 * 2 ^ 16 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 65 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11714401 : 11714401 ∈ P := S2 11714401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11714401 (by norm_num))
    have g419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 11714401 g11714401 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 11714401 g11714401 419 g419 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13256) h  -- d = 13256: 7 | 83+1, 41+1
    rw [show (2:ℕ) ^ 13256 = (2 ^ 200) ^ 66 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 66 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    have g159073 : 159073 ∈ P := S2 159073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 159073 (by norm_num))
    have g79537 : 79537 ∈ P := S1 79537 (by norm_num) (by norm_num) (hnz (by norm_num)) 159073 g159073 (by norm_num)
    have g39769 : 39769 ∈ P := S1 39769 (by norm_num) (by norm_num) (hnz (by norm_num)) 79537 g79537 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 39769 g39769 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13336) h  -- d = 13336: 7^2 | 160033+1
    rw [show (2:ℕ) ^ 13336 = (2 ^ 200) ^ 66 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 66 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g160033 : 160033 ∈ P := S2 160033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 160033 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 160033 g160033 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13544) h  -- d = 13544: 43 | 257+1, 16253+1
    rw [show (2:ℕ) ^ 13544 = (2 ^ 200) ^ 67 * 2 ^ 144 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 67 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g162529 : 162529 ∈ P := S2 162529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 162529 (by norm_num))
    have g16253 : 16253 ∈ P := S1 16253 (by norm_num) (by norm_num) (hnz (by norm_num)) 162529 g162529 (by norm_num)
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 16253 g16253 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13768) h  -- d = 13768: 67 | 3^11+1, 55073+1
    rw [show (2:ℕ) ^ 13768 = (2 ^ 200) ^ 68 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g55073 : 55073 ∈ P := S2 55073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55073 (by norm_num))
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 55073 g55073 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13864) h  -- d = 13864: 5 | 2384609+1, 79+1
    rw [show (2:ℕ) ^ 13864 = (2 ^ 200) ^ 69 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 69 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2384609 : 2384609 ∈ P := S2 2384609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2384609 (by norm_num))
    have g55457 : 55457 ∈ P := S2 55457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55457 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 55457 g55457 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2384609 g2384609 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13928) h  -- d = 13928: 11 | 43+1, 1297+1
    rw [show (2:ℕ) ^ 13928 = (2 ^ 200) ^ 69 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 69 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g14707969 : 14707969 ∈ P := S2 14707969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14707969 (by norm_num))
    have g1470797 : 1470797 ∈ P := S1 1470797 (by norm_num) (by norm_num) (hnz (by norm_num)) 14707969 g14707969 (by norm_num)
    have g1297 : 1297 ∈ P := S1 1297 (by norm_num) (by norm_num) (hnz (by norm_num)) 1470797 g1470797 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 1297 g1297 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14216) h  -- d = 14216: 13^2 | 2160833+1
    rw [show (2:ℕ) ^ 14216 = (2 ^ 200) ^ 71 * 2 ^ 16 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 71 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2160833 : 2160833 ∈ P := S2 2160833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2160833 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2160833 g2160833 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14296) h  -- d = 14296: 5^2 | 29850049+1
    rw [show (2:ℕ) ^ 14296 = (2 ^ 200) ^ 71 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 71 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g29850049 : 29850049 ∈ P := S2 29850049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29850049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29850049 g29850049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14312) h  -- d = 14312: 17 | 2690657+1, 67+1
    rw [show (2:ℕ) ^ 14312 = (2 ^ 200) ^ 71 * 2 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 71 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2690657 : 2690657 ∈ P := S2 2690657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2690657 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2690657 g2690657 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14648) h  -- d = 14648: 11 | 43+1, 1033+1
    rw [show (2:ℕ) ^ 14648 = (2 ^ 200) ^ 73 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 73 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g644513 : 644513 ∈ P := S2 644513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 644513 (by norm_num))
    have g8263 : 8263 ∈ P := S1 8263 (by norm_num) (by norm_num) (hnz (by norm_num)) 644513 g644513 (by norm_num)
    have g1033 : 1033 ∈ P := S1 1033 (by norm_num) (by norm_num) (hnz (by norm_num)) 8263 g8263 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 1033 g1033 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14968) h  -- d = 14968: 17 | 1077697+1, 67+1
    rw [show (2:ℕ) ^ 14968 = (2 ^ 200) ^ 74 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 74 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1077697 : 1077697 ∈ P := S2 1077697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1077697 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1077697 g1077697 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14984) h  -- d = 14984: 5^2 | 1078849+1
    rw [show (2:ℕ) ^ 14984 = (2 ^ 200) ^ 74 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 74 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1078849 : 1078849 ∈ P := S2 1078849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1078849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1078849 g1078849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15032) h  -- d = 15032: 67 | 3^11+1, 27779137+1
    rw [show (2:ℕ) ^ 15032 = (2 ^ 200) ^ 75 * 2 ^ 32 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 75 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27779137 : 27779137 ∈ P := S2 27779137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27779137 (by norm_num))
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 27779137 g27779137 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15256) h  -- d = 15256: 17 | 2440961+1, 67+1
    rw [show (2:ℕ) ^ 15256 = (2 ^ 200) ^ 76 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 76 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2440961 : 2440961 ∈ P := S2 2440961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2440961 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2440961 g2440961 67 g67 (by norm_num) (by norm_num)) (by norm_num)

theorem x64_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({15304, 15464, 15608, 15944, 16024, 16504, 16648, 16712, 16792, 17032, 17096, 17656, 17944, 18152, 18248, 18344, 18376, 18472, 18488, 18712, 18776, 18968, 19048, 19144, 19192} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15304) h  -- d = 15304: 97 | 193+1, 1163+1
    rw [show (2:ℕ) ^ 15304 = (2 ^ 200) ^ 76 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 76 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1346753 : 1346753 ∈ P := S2 1346753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1346753 (by norm_num))
    have g193 : 193 ∈ P := S1 193 (by norm_num) (by norm_num) (hnz (by norm_num)) 1346753 g1346753 (by norm_num)
    have g1163 : 1163 ∈ P := S1 1163 (by norm_num) (by norm_num) (hnz (by norm_num)) 1346753 g1346753 (by norm_num)
    exact absurd (S3 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 193 g193 1163 g1163 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15464) h  -- d = 15464: 11 | 185569+1, 43+1
    rw [show (2:ℕ) ^ 15464 = (2 ^ 200) ^ 77 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 77 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g185569 : 185569 ∈ P := S2 185569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 185569 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 185569 g185569 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15608) h  -- d = 15608: 5 | 8990209+1, 229+1
    rw [show (2:ℕ) ^ 15608 = (2 ^ 200) ^ 78 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 78 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8990209 : 8990209 ∈ P := S2 8990209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8990209 (by norm_num))
    have g1831 : 1831 ∈ P := S1 1831 (by norm_num) (by norm_num) (hnz (by norm_num)) 8990209 g8990209 (by norm_num)
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 1831 g1831 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8990209 g8990209 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15944) h  -- d = 15944: 43 | 257+1, 765313+1
    rw [show (2:ℕ) ^ 15944 = (2 ^ 200) ^ 79 * 2 ^ 144 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 79 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g765313 : 765313 ∈ P := S2 765313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 765313 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 765313 g765313 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16024) h  -- d = 16024: 7 | 2897+1, 83+1
    rw [show (2:ℕ) ^ 16024 = (2 ^ 200) ^ 80 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1025537 : 1025537 ∈ P := S2 1025537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1025537 (by norm_num))
    have g2897 : 2897 ∈ P := S1 2897 (by norm_num) (by norm_num) (hnz (by norm_num)) 1025537 g1025537 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2897 g2897 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16504) h  -- d = 16504: 43 | 257+1, 859+1
    rw [show (2:ℕ) ^ 16504 = (2 ^ 200) ^ 82 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 82 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g7591841 : 7591841 ∈ P := S2 7591841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7591841 (by norm_num))
    have g859 : 859 ∈ P := S1 859 (by norm_num) (by norm_num) (hnz (by norm_num)) 7591841 g7591841 (by norm_num)
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 859 g859 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16648) h  -- d = 16648: 7 | 13384993+1, 30841+1
    rw [show (2:ℕ) ^ 16648 = (2 ^ 200) ^ 83 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 83 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13384993 : 13384993 ∈ P := S2 13384993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13384993 (by norm_num))
    have g30841 : 30841 ∈ P := S1 30841 (by norm_num) (by norm_num) (hnz (by norm_num)) 13384993 g13384993 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13384993 g13384993 30841 g30841 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16712) h  -- d = 16712: 5^2 | 33599+1
    rw [show (2:ℕ) ^ 16712 = (2 ^ 200) ^ 83 * 2 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 83 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12834817 : 12834817 ∈ P := S2 12834817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12834817 (by norm_num))
    have g33599 : 33599 ∈ P := S1 33599 (by norm_num) (by norm_num) (hnz (by norm_num)) 12834817 g12834817 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 33599 g33599 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16792) h  -- d = 16792: 5 | 67169+1, 2239+1
    rw [show (2:ℕ) ^ 16792 = (2 ^ 200) ^ 83 * 2 ^ 192 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 83 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67169 : 67169 ∈ P := S2 67169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 67169 (by norm_num))
    have g2239 : 2239 ∈ P := S1 2239 (by norm_num) (by norm_num) (hnz (by norm_num)) 67169 g67169 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 67169 g67169 2239 g2239 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17032) h  -- d = 17032: 17 | 67+1, 2957+1
    rw [show (2:ℕ) ^ 17032 = (2 ^ 200) ^ 85 * 2 ^ 32 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 85 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g37879169 : 37879169 ∈ P := S2 37879169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37879169 (by norm_num))
    have g2957 : 2957 ∈ P := S1 2957 (by norm_num) (by norm_num) (hnz (by norm_num)) 37879169 g37879169 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 2957 g2957 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17096) h  -- d = 17096: 5^2 | 449+1
    rw [show (2:ℕ) ^ 17096 = (2 ^ 200) ^ 85 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 85 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2256673 : 2256673 ∈ P := S2 2256673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2256673 (by norm_num))
    have g449 : 449 ∈ P := S1 449 (by norm_num) (by norm_num) (hnz (by norm_num)) 2256673 g2256673 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 449 g449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17656) h  -- d = 17656: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 17656 = (2 ^ 200) ^ 88 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 88 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g211873 : 211873 ∈ P := S2 211873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 211873 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 211873 g211873 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17944) h  -- d = 17944: 5 | 215329+1, 59+1
    rw [show (2:ℕ) ^ 17944 = (2 ^ 200) ^ 89 * 2 ^ 144 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 89 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g215329 : 215329 ∈ P := S2 215329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 215329 (by norm_num))
    have g353 : 353 ∈ P := S1 353 (by norm_num) (by norm_num) (hnz (by norm_num)) 215329 g215329 (by norm_num)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 353 g353 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 215329 g215329 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18152) h  -- d = 18152: 7 | 10891201+1, 4073+1
    rw [show (2:ℕ) ^ 18152 = (2 ^ 200) ^ 90 * 2 ^ 152 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 90 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21782401 : 21782401 ∈ P := S2 21782401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21782401 (by norm_num))
    have g10891201 : 10891201 ∈ P := S1 10891201 (by norm_num) (by norm_num) (hnz (by norm_num)) 21782401 g21782401 (by norm_num)
    have g4073 : 4073 ∈ P := S1 4073 (by norm_num) (by norm_num) (hnz (by norm_num)) 10891201 g10891201 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 10891201 g10891201 4073 g4073 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18248) h  -- d = 18248: 17 | 437953+1, 67+1
    rw [show (2:ℕ) ^ 18248 = (2 ^ 200) ^ 91 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 91 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g437953 : 437953 ∈ P := S2 437953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 437953 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 437953 g437953 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18344) h  -- d = 18344: 5 | 11593409+1, 1009+1
    rw [show (2:ℕ) ^ 18344 = (2 ^ 200) ^ 91 * 2 ^ 144 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 91 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11593409 : 11593409 ∈ P := S2 11593409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11593409 (by norm_num))
    have g1009 : 1009 ∈ P := S1 1009 (by norm_num) (by norm_num) (hnz (by norm_num)) 11593409 g11593409 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11593409 g11593409 1009 g1009 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18376) h  -- d = 18376: 5^2 | 3299+1
    rw [show (2:ℕ) ^ 18376 = (2 ^ 200) ^ 91 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 91 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4189729 : 4189729 ∈ P := S2 4189729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4189729 (by norm_num))
    have g3299 : 3299 ∈ P := S1 3299 (by norm_num) (by norm_num) (hnz (by norm_num)) 4189729 g4189729 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3299 g3299 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18472) h  -- d = 18472: 17 | 3324961+1, 67+1
    rw [show (2:ℕ) ^ 18472 = (2 ^ 200) ^ 92 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 92 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3324961 : 3324961 ∈ P := S2 3324961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3324961 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 3324961 g3324961 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18488) h  -- d = 18488: 11 | 43+1, 554641+1
    rw [show (2:ℕ) ^ 18488 = (2 ^ 200) ^ 92 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 92 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g2218561 : 2218561 ∈ P := S2 2218561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2218561 (by norm_num))
    have g1109281 : 1109281 ∈ P := S1 1109281 (by norm_num) (by norm_num) (hnz (by norm_num)) 2218561 g2218561 (by norm_num)
    have g554641 : 554641 ∈ P := S1 554641 (by norm_num) (by norm_num) (hnz (by norm_num)) 1109281 g1109281 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 554641 g554641 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18712) h  -- d = 18712: 11 | 3667553+1, 43+1
    rw [show (2:ℕ) ^ 18712 = (2 ^ 200) ^ 93 * 2 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 93 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3667553 : 3667553 ∈ P := S2 3667553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3667553 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3667553 g3667553 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18776) h  -- d = 18776: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 18776 = (2 ^ 200) ^ 93 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 93 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g600833 : 600833 ∈ P := S2 600833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 600833 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 600833 g600833 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18968) h  -- d = 18968: 11^2 | 3641857+1
    rw [show (2:ℕ) ^ 18968 = (2 ^ 200) ^ 94 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 94 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3641857 : 3641857 ∈ P := S2 3641857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3641857 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3641857 g3641857 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19048) h  -- d = 19048: 7 | 228577+1, 83+1
    rw [show (2:ℕ) ^ 19048 = (2 ^ 200) ^ 95 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 95 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g457153 : 457153 ∈ P := S2 457153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 457153 (by norm_num))
    have g228577 : 228577 ∈ P := S1 228577 (by norm_num) (by norm_num) (hnz (by norm_num)) 457153 g457153 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 228577 g228577 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19144) h  -- d = 19144: 17^2 | 8669+1
    rw [show (2:ℕ) ^ 19144 = (2 ^ 200) ^ 95 * 2 ^ 144 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 95 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g918913 : 918913 ∈ P := S2 918913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 918913 (by norm_num))
    have g8669 : 8669 ∈ P := S1 8669 (by norm_num) (by norm_num) (hnz (by norm_num)) 918913 g918913 (by norm_num)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 8669 g8669 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19192) h  -- d = 19192: 11 | 43+1, 659+1
    rw [show (2:ℕ) ^ 19192 = (2 ^ 200) ^ 95 * 2 ^ 192 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 95 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g18424321 : 18424321 ∈ P := S2 18424321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18424321 (by norm_num))
    have g659 : 659 ∈ P := S1 659 (by norm_num) (by norm_num) (hnz (by norm_num)) 18424321 g18424321 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 659 g659 (by norm_num) (by norm_num)) (by norm_num)

theorem x64_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({19288, 19336, 19384, 19672, 19736, 19784, 19816, 20248, 20312, 20392, 20408, 20728, 20968, 21416, 21464, 21496, 21592, 21752, 21832, 21928, 22024, 22216, 22312, 22328, 22408} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19288) h  -- d = 19288: 11 | 77153+1, 43+1
    rw [show (2:ℕ) ^ 19288 = (2 ^ 200) ^ 96 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 96 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g77153 : 77153 ∈ P := S2 77153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 77153 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 77153 g77153 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19336) h  -- d = 19336: 13 | 233+1, 6473+1
    rw [show (2:ℕ) ^ 19336 = (2 ^ 200) ^ 96 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 96 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3016417 : 3016417 ∈ P := S2 3016417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3016417 (by norm_num))
    have g233 : 233 ∈ P := S1 233 (by norm_num) (by norm_num) (hnz (by norm_num)) 3016417 g3016417 (by norm_num)
    have g6473 : 6473 ∈ P := S1 6473 (by norm_num) (by norm_num) (hnz (by norm_num)) 3016417 g3016417 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 233 g233 6473 g6473 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19384) h  -- d = 19384: 5 | 35899169+1, 19+1
    rw [show (2:ℕ) ^ 19384 = (2 ^ 200) ^ 96 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 96 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35899169 : 35899169 ∈ P := S2 35899169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35899169 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 35899169 g35899169 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 35899169 g35899169 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19672) h  -- d = 19672: 17 | 67+1, 35597+1
    rw [show (2:ℕ) ^ 19672 = (2 ^ 200) ^ 98 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 98 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1495073 : 1495073 ∈ P := S2 1495073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1495073 (by norm_num))
    have g35597 : 35597 ∈ P := S1 35597 (by norm_num) (by norm_num) (hnz (by norm_num)) 1495073 g1495073 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 35597 g35597 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19736) h  -- d = 19736: 5 | 157889+1, 19+1
    rw [show (2:ℕ) ^ 19736 = (2 ^ 200) ^ 98 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 98 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g157889 : 157889 ∈ P := S2 157889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 157889 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 157889 g157889 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 157889 g157889 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19784) h  -- d = 19784: 7 | 2057537+1, 83+1
    rw [show (2:ℕ) ^ 19784 = (2 ^ 200) ^ 98 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 98 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2057537 : 2057537 ∈ P := S2 2057537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2057537 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2057537 g2057537 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19816) h  -- d = 19816: 7 | 1021+1, 10597+1
    rw [show (2:ℕ) ^ 19816 = (2 ^ 200) ^ 99 * 2 ^ 16 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 99 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21639073 : 21639073 ∈ P := S2 21639073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21639073 (by norm_num))
    have g1021 : 1021 ∈ P := S1 1021 (by norm_num) (by norm_num) (hnz (by norm_num)) 21639073 g21639073 (by norm_num)
    have g10597 : 10597 ∈ P := S1 10597 (by norm_num) (by norm_num) (hnz (by norm_num)) 21639073 g21639073 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1021 g1021 10597 g10597 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20248) h  -- d = 20248: 43 | 257+1, 1052897+1
    rw [show (2:ℕ) ^ 20248 = (2 ^ 200) ^ 101 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 101 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g1052897 : 1052897 ∈ P := S2 1052897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1052897 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 1052897 g1052897 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20312) h  -- d = 20312: 5^2 | 2749+1
    rw [show (2:ℕ) ^ 20312 = (2 ^ 200) ^ 101 * 2 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 101 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g731233 : 731233 ∈ P := S2 731233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 731233 (by norm_num))
    have g2749 : 2749 ∈ P := S1 2749 (by norm_num) (by norm_num) (hnz (by norm_num)) 731233 g731233 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2749 g2749 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20392) h  -- d = 20392: 5 | 81569+1, 2719+1
    rw [show (2:ℕ) ^ 20392 = (2 ^ 200) ^ 101 * 2 ^ 192 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 101 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g81569 : 81569 ∈ P := S2 81569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 81569 (by norm_num))
    have g2719 : 2719 ∈ P := S1 2719 (by norm_num) (by norm_num) (hnz (by norm_num)) 81569 g81569 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 81569 g81569 2719 g2719 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20408) h  -- d = 20408: 5^2 | 122449+1
    rw [show (2:ℕ) ^ 20408 = (2 ^ 200) ^ 102 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 102 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g244897 : 244897 ∈ P := S2 244897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 244897 (by norm_num))
    have g122449 : 122449 ∈ P := S1 122449 (by norm_num) (by norm_num) (hnz (by norm_num)) 244897 g244897 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 122449 g122449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20728) h  -- d = 20728: 7 | 248737+1, 13+1
    rw [show (2:ℕ) ^ 20728 = (2 ^ 200) ^ 103 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 103 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g248737 : 248737 ∈ P := S2 248737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 248737 (by norm_num))
    have g82913 : 82913 ∈ P := S2 82913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 82913 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 82913 g82913 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 248737 g248737 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20968) h  -- d = 20968: 7 | 83873+1, 83+1
    rw [show (2:ℕ) ^ 20968 = (2 ^ 200) ^ 104 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 104 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g83873 : 83873 ∈ P := S2 83873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 83873 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83873 g83873 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21416) h  -- d = 21416: 17 | 67+1, 5711+1
    rw [show (2:ℕ) ^ 21416 = (2 ^ 200) ^ 107 * 2 ^ 16 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 107 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g171329 : 171329 ∈ P := S2 171329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 171329 (by norm_num))
    have g5711 : 5711 ∈ P := S1 5711 (by norm_num) (by norm_num) (hnz (by norm_num)) 171329 g171329 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 5711 g5711 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21464) h  -- d = 21464: 17 | 944417+1, 67+1
    rw [show (2:ℕ) ^ 21464 = (2 ^ 200) ^ 107 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 107 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g944417 : 944417 ∈ P := S2 944417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 944417 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 944417 g944417 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21496) h  -- d = 21496: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 21496 = (2 ^ 200) ^ 107 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 107 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12381697 : 12381697 ∈ P := S2 12381697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12381697 (by norm_num))
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 12381697 g12381697 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 151 g151 (by norm_num)
    have g5857 : 5857 ∈ P := S1 5857 (by norm_num) (by norm_num) (hnz (by norm_num)) 12381697 g12381697 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 5857 g5857 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21592) h  -- d = 21592: 5 | 86369+1, 2879+1
    rw [show (2:ℕ) ^ 21592 = (2 ^ 200) ^ 107 * 2 ^ 192 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 107 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g86369 : 86369 ∈ P := S2 86369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 86369 (by norm_num))
    have g2879 : 2879 ∈ P := S1 2879 (by norm_num) (by norm_num) (hnz (by norm_num)) 86369 g86369 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 86369 g86369 2879 g2879 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21752) h  -- d = 21752: 19 | 113+1, 607+1
    rw [show (2:ℕ) ^ 21752 = (2 ^ 200) ^ 108 * 2 ^ 152 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 108 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19750817 : 19750817 ∈ P := S2 19750817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19750817 (by norm_num))
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 19750817 g19750817 (by norm_num)
    have g29131 : 29131 ∈ P := S1 29131 (by norm_num) (by norm_num) (hnz (by norm_num)) 19750817 g19750817 (by norm_num)
    have g7283 : 7283 ∈ P := S1 7283 (by norm_num) (by norm_num) (hnz (by norm_num)) 29131 g29131 (by norm_num)
    have g607 : 607 ∈ P := S1 607 (by norm_num) (by norm_num) (hnz (by norm_num)) 7283 g7283 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 607 g607 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21832) h  -- d = 21832: 7 | 349313+1, 16981+1
    rw [show (2:ℕ) ^ 21832 = (2 ^ 200) ^ 109 * 2 ^ 32 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 109 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g349313 : 349313 ∈ P := S2 349313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 349313 (by norm_num))
    have g611297 : 611297 ∈ P := S2 611297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 611297 (by norm_num))
    have g33961 : 33961 ∈ P := S1 33961 (by norm_num) (by norm_num) (hnz (by norm_num)) 611297 g611297 (by norm_num)
    have g16981 : 16981 ∈ P := S1 16981 (by norm_num) (by norm_num) (hnz (by norm_num)) 33961 g33961 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 349313 g349313 16981 g16981 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21928) h  -- d = 21928: 5^2 | 1549+1
    rw [show (2:ℕ) ^ 21928 = (2 ^ 200) ^ 109 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 109 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1403393 : 1403393 ∈ P := S2 1403393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1403393 (by norm_num))
    have g1549 : 1549 ∈ P := S1 1549 (by norm_num) (by norm_num) (hnz (by norm_num)) 1403393 g1403393 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1549 g1549 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22024) h  -- d = 22024: 83 | 880961+1, 331+1
    rw [show (2:ℕ) ^ 22024 = (2 ^ 200) ^ 110 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 110 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g880961 : 880961 ∈ P := S2 880961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 880961 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    exact absurd (S3 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 880961 g880961 331 g331 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22216) h  -- d = 22216: 5 | 4620929+1, 19+1
    rw [show (2:ℕ) ^ 22216 = (2 ^ 200) ^ 111 * 2 ^ 16 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 111 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4620929 : 4620929 ∈ P := S2 4620929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4620929 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 4620929 g4620929 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4620929 g4620929 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22312) h  -- d = 22312: 11 | 3302177+1, 43+1
    rw [show (2:ℕ) ^ 22312 = (2 ^ 200) ^ 111 * 2 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 111 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3302177 : 3302177 ∈ P := S2 3302177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3302177 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3302177 g3302177 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22328) h  -- d = 22328: 67 | 3^11+1, 3617+1
    rw [show (2:ℕ) ^ 22328 = (2 ^ 200) ^ 111 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 111 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2322113 : 2322113 ∈ P := S2 2322113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2322113 (by norm_num))
    have g3617 : 3617 ∈ P := S1 3617 (by norm_num) (by norm_num) (hnz (by norm_num)) 2322113 g2322113 (by norm_num)
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 3617 g3617 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22408) h  -- d = 22408: 83 | 14939+1, 331+1
    rw [show (2:ℕ) ^ 22408 = (2 ^ 200) ^ 112 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 112 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g89633 : 89633 ∈ P := S2 89633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 89633 (by norm_num))
    have g14939 : 14939 ∈ P := S1 14939 (by norm_num) (by norm_num) (hnz (by norm_num)) 89633 g89633 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    exact absurd (S3 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 14939 g14939 331 g331 (by norm_num) (by norm_num)) (by norm_num)

theorem x64_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({22552, 23032, 23272, 23336, 23752, 23992, 24088, 24184, 24664, 24872, 24952, 25016, 25336, 25448, 25496, 25624, 25864, 26008, 26504, 26584, 26648, 26872, 27128, 27304, 27656} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22552) h  -- d = 22552: 11 | 2706241+1, 43+1
    rw [show (2:ℕ) ^ 22552 = (2 ^ 200) ^ 112 * 2 ^ 152 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 112 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2706241 : 2706241 ∈ P := S2 2706241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2706241 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2706241 g2706241 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 23032) h  -- d = 23032: 7^2 | 14648353+1
    rw [show (2:ℕ) ^ 23032 = (2 ^ 200) ^ 115 * 2 ^ 32 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 115 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14648353 : 14648353 ∈ P := S2 14648353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14648353 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 14648353 g14648353 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 23272) h  -- d = 23272: 17 | 15080257+1, 67+1
    rw [show (2:ℕ) ^ 23272 = (2 ^ 200) ^ 116 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 116 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15080257 : 15080257 ∈ P := S2 15080257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15080257 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 15080257 g15080257 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 23336) h  -- d = 23336: 7^2 | 186689+1
    rw [show (2:ℕ) ^ 23336 = (2 ^ 200) ^ 116 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 116 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g186689 : 186689 ∈ P := S2 186689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 186689 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 186689 g186689 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 23752) h  -- d = 23752: 43 | 257+1, 14678737+1
    rw [show (2:ℕ) ^ 23752 = (2 ^ 200) ^ 118 * 2 ^ 152 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 118 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g29357473 : 29357473 ∈ P := S2 29357473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29357473 (by norm_num))
    have g14678737 : 14678737 ∈ P := S1 14678737 (by norm_num) (by norm_num) (hnz (by norm_num)) 29357473 g29357473 (by norm_num)
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 14678737 g14678737 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 23992) h  -- d = 23992: 11 | 43+1, 307+1
    rw [show (2:ℕ) ^ 23992 = (2 ^ 200) ^ 119 * 2 ^ 192 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 119 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g959681 : 959681 ∈ P := S2 959681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 959681 (by norm_num))
    have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 959681 g959681 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 307 g307 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24088) h  -- d = 24088: 17 | 67+1, 101+1
    rw [show (2:ℕ) ^ 24088 = (2 ^ 200) ^ 120 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 120 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g96353 : 96353 ∈ P := S2 96353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 96353 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 96353 g96353 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24184) h  -- d = 24184: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 24184 = (2 ^ 200) ^ 120 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 120 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g96737 : 96737 ∈ P := S2 96737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 96737 (by norm_num))
    have g701 : 701 ∈ P := S1 701 (by norm_num) (by norm_num) (hnz (by norm_num)) 96737 g96737 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 701 g701 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24664) h  -- d = 24664: 43 | 257+1, 591937+1
    rw [show (2:ℕ) ^ 24664 = (2 ^ 200) ^ 123 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 123 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g591937 : 591937 ∈ P := S2 591937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 591937 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 591937 g591937 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24872) h  -- d = 24872: 11 | 10346753+1, 43+1
    rw [show (2:ℕ) ^ 24872 = (2 ^ 200) ^ 124 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 124 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10346753 : 10346753 ∈ P := S2 10346753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10346753 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 10346753 g10346753 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24952) h  -- d = 24952: 17 | 35431841+1, 67+1
    rw [show (2:ℕ) ^ 24952 = (2 ^ 200) ^ 124 * 2 ^ 152 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 124 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35431841 : 35431841 ∈ P := S2 35431841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35431841 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 35431841 g35431841 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25016) h  -- d = 25016: 7 | 41+1, 461+1
    rw [show (2:ℕ) ^ 25016 = (2 ^ 200) ^ 125 * 2 ^ 16 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 125 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6804353 : 6804353 ∈ P := S2 6804353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6804353 (by norm_num))
    have g1134059 : 1134059 ∈ P := S1 1134059 (by norm_num) (by norm_num) (hnz (by norm_num)) 6804353 g6804353 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 1134059 g1134059 (by norm_num)
    have g461 : 461 ∈ P := S1 461 (by norm_num) (by norm_num) (hnz (by norm_num)) 1134059 g1134059 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 461 g461 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25336) h  -- d = 25336: 11 | 43+1, 102233+1
    rw [show (2:ℕ) ^ 25336 = (2 ^ 200) ^ 126 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 126 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11654561 : 11654561 ∈ P := S2 11654561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11654561 (by norm_num))
    have g102233 : 102233 ∈ P := S1 102233 (by norm_num) (by norm_num) (hnz (by norm_num)) 11654561 g11654561 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 102233 g102233 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25448) h  -- d = 25448: 17 | 67+1, 1427+1
    rw [show (2:ℕ) ^ 25448 = (2 ^ 200) ^ 127 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 127 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g305377 : 305377 ∈ P := S2 305377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 305377 (by norm_num))
    have g1427 : 1427 ∈ P := S1 1427 (by norm_num) (by norm_num) (hnz (by norm_num)) 305377 g305377 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 1427 g1427 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25496) h  -- d = 25496: 7 | 509921+1, 83+1
    rw [show (2:ℕ) ^ 25496 = (2 ^ 200) ^ 127 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 127 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g509921 : 509921 ∈ P := S2 509921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 509921 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 509921 g509921 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25624) h  -- d = 25624: 11 | 102497+1, 43+1
    rw [show (2:ℕ) ^ 25624 = (2 ^ 200) ^ 128 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 128 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g102497 : 102497 ∈ P := S2 102497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 102497 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 102497 g102497 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25864) h  -- d = 25864: 43 | 257+1, 103457+1
    rw [show (2:ℕ) ^ 25864 = (2 ^ 200) ^ 129 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 129 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g103457 : 103457 ∈ P := S2 103457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 103457 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 103457 g103457 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 26008) h  -- d = 26008: 7 | 104033+1, 2477+1
    rw [show (2:ℕ) ^ 26008 = (2 ^ 200) ^ 130 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 130 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g104033 : 104033 ∈ P := S2 104033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 104033 (by norm_num))
    have g2477 : 2477 ∈ P := S1 2477 (by norm_num) (by norm_num) (hnz (by norm_num)) 104033 g104033 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 104033 g104033 2477 g2477 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 26504) h  -- d = 26504: 11 | 43+1, 1187+1
    rw [show (2:ℕ) ^ 26504 = (2 ^ 200) ^ 132 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 132 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g3710561 : 3710561 ∈ P := S2 3710561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3710561 (by norm_num))
    have g1187 : 1187 ∈ P := S1 1187 (by norm_num) (by norm_num) (hnz (by norm_num)) 3710561 g3710561 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 1187 g1187 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 26584) h  -- d = 26584: 17 | 7018177+1, 67+1
    rw [show (2:ℕ) ^ 26584 = (2 ^ 200) ^ 132 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 132 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7018177 : 7018177 ∈ P := S2 7018177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7018177 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 7018177 g7018177 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 26648) h  -- d = 26648: 5^2 | 81299+1
    rw [show (2:ℕ) ^ 26648 = (2 ^ 200) ^ 133 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 133 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9593281 : 9593281 ∈ P := S2 9593281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9593281 (by norm_num))
    have g81299 : 81299 ∈ P := S1 81299 (by norm_num) (by norm_num) (hnz (by norm_num)) 9593281 g9593281 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 81299 g81299 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 26872) h  -- d = 26872: 11 | 4192033+1, 43+1
    rw [show (2:ℕ) ^ 26872 = (2 ^ 200) ^ 134 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 134 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4192033 : 4192033 ∈ P := S2 4192033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4192033 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 4192033 g4192033 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27128) h  -- d = 27128: 5 | 120569+1, 4019+1
    rw [show (2:ℕ) ^ 27128 = (2 ^ 200) ^ 135 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 135 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2170241 : 2170241 ∈ P := S2 2170241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2170241 (by norm_num))
    have g120569 : 120569 ∈ P := S1 120569 (by norm_num) (by norm_num) (hnz (by norm_num)) 2170241 g2170241 (by norm_num)
    have g4019 : 4019 ∈ P := S1 4019 (by norm_num) (by norm_num) (hnz (by norm_num)) 120569 g120569 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 120569 g120569 4019 g4019 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27304) h  -- d = 27304: 7^2 | 6761+1
    rw [show (2:ℕ) ^ 27304 = (2 ^ 200) ^ 136 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 136 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1419809 : 1419809 ∈ P := S2 1419809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1419809 (by norm_num))
    have g6761 : 6761 ∈ P := S1 6761 (by norm_num) (by norm_num) (hnz (by norm_num)) 1419809 g1419809 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 6761 g6761 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27656) h  -- d = 27656: 11 | 43+1, 2441+1
    rw [show (2:ℕ) ^ 27656 = (2 ^ 200) ^ 138 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 138 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g5199329 : 5199329 ∈ P := S2 5199329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5199329 (by norm_num))
    have g2441 : 2441 ∈ P := S1 2441 (by norm_num) (by norm_num) (hnz (by norm_num)) 5199329 g5199329 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 2441 g2441 (by norm_num) (by norm_num)) (by norm_num)

theorem x64_c7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({27688, 27736, 27752, 27928, 28136, 28328, 28648, 28664, 28856, 28936, 29416, 29528, 29576, 29768, 29816, 30104, 30232, 30344, 30376, 30424, 30568, 30664, 30776, 31048, 31544} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27688) h  -- d = 27688: 7^2 | 293+1
    rw [show (2:ℕ) ^ 27688 = (2 ^ 200) ^ 138 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 138 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g110753 : 110753 ∈ P := S2 110753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 110753 (by norm_num))
    have g293 : 293 ∈ P := S1 293 (by norm_num) (by norm_num) (hnz (by norm_num)) 110753 g110753 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 293 g293 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27736) h  -- d = 27736: 67 | 3^11+1, 36313+1
    rw [show (2:ℕ) ^ 27736 = (2 ^ 200) ^ 138 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 138 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18083873 : 18083873 ∈ P := S2 18083873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18083873 (by norm_num))
    have g36313 : 36313 ∈ P := S1 36313 (by norm_num) (by norm_num) (hnz (by norm_num)) 18083873 g18083873 (by norm_num)
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 36313 g36313 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27752) h  -- d = 27752: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 27752 = (2 ^ 200) ^ 138 * 2 ^ 152 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 138 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1665121 : 1665121 ∈ P := S2 1665121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1665121 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1665121 g1665121 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 1665121 g1665121 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27928) h  -- d = 27928: 11 | 15416257+1, 43+1
    rw [show (2:ℕ) ^ 27928 = (2 ^ 200) ^ 139 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 139 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15416257 : 15416257 ∈ P := S2 15416257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15416257 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 15416257 g15416257 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 28136) h  -- d = 28136: 7 | 41+1, 83+1
    rw [show (2:ℕ) ^ 28136 = (2 ^ 200) ^ 140 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 140 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g225089 : 225089 ∈ P := S2 225089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 225089 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 225089 g225089 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 28328) h  -- d = 28328: 7 | 1246433+1, 503+1
    rw [show (2:ℕ) ^ 28328 = (2 ^ 200) ^ 141 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 141 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1246433 : 1246433 ∈ P := S2 1246433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1246433 (by norm_num))
    have g503 : 503 ∈ P := S1 503 (by norm_num) (by norm_num) (hnz (by norm_num)) 1246433 g1246433 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1246433 g1246433 503 g503 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 28648) h  -- d = 28648: 11 | 11802977+1, 43+1
    rw [show (2:ℕ) ^ 28648 = (2 ^ 200) ^ 143 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 143 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11802977 : 11802977 ∈ P := S2 11802977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11802977 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 11802977 g11802977 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 28664) h  -- d = 28664: 7 | 1261217+1, 30029+1
    rw [show (2:ℕ) ^ 28664 = (2 ^ 200) ^ 143 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 143 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1261217 : 1261217 ∈ P := S2 1261217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1261217 (by norm_num))
    have g30029 : 30029 ∈ P := S1 30029 (by norm_num) (by norm_num) (hnz (by norm_num)) 1261217 g1261217 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1261217 g1261217 30029 g30029 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 28856) h  -- d = 28856: 5^2 | 230849+1
    rw [show (2:ℕ) ^ 28856 = (2 ^ 200) ^ 144 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 144 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g230849 : 230849 ∈ P := S2 230849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 230849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 230849 g230849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 28936) h  -- d = 28936: 5 | 810209+1, 239+1
    rw [show (2:ℕ) ^ 28936 = (2 ^ 200) ^ 144 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 144 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g810209 : 810209 ∈ P := S2 810209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 810209 (by norm_num))
    have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 810209 g810209 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 810209 g810209 239 g239 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 29416) h  -- d = 29416: 31 | 991+1, 61+1
    rw [show (2:ℕ) ^ 29416 = (2 ^ 200) ^ 147 * 2 ^ 16 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 147 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g32122273 : 32122273 ∈ P := S2 32122273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32122273 (by norm_num))
    have g991 : 991 ∈ P := S1 991 (by norm_num) (by norm_num) (hnz (by norm_num)) 32122273 g32122273 (by norm_num)
    have g853 : 853 ∈ P := S1 853 (by norm_num) (by norm_num) (hnz (by norm_num)) 32122273 g32122273 (by norm_num)
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 853 g853 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 991 g991 61 g61 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 29528) h  -- d = 29528: 7^2 | 97+1
    rw [show (2:ℕ) ^ 29528 = (2 ^ 200) ^ 147 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 147 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15472673 : 15472673 ∈ P := S2 15472673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15472673 (by norm_num))
    have g40933 : 40933 ∈ P := S1 40933 (by norm_num) (by norm_num) (hnz (by norm_num)) 15472673 g15472673 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 40933 g40933 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 29576) h  -- d = 29576: 5 | 29+1, 139+1
    rw [show (2:ℕ) ^ 29576 = (2 ^ 200) ^ 147 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 147 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5205377 : 5205377 ∈ P := S2 5205377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5205377 (by norm_num))
    have g867563 : 867563 ∈ P := S1 867563 (by norm_num) (by norm_num) (hnz (by norm_num)) 5205377 g5205377 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 867563 g867563 (by norm_num)
    have g277 : 277 ∈ P := S1 277 (by norm_num) (by norm_num) (hnz (by norm_num)) 867563 g867563 (by norm_num)
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 277 g277 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 139 g139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 29768) h  -- d = 29768: 7 | 16603+1, 83+1
    rw [show (2:ℕ) ^ 29768 = (2 ^ 200) ^ 148 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 148 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23576257 : 23576257 ∈ P := S2 23576257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23576257 (by norm_num))
    have g11788129 : 11788129 ∈ P := S1 11788129 (by norm_num) (by norm_num) (hnz (by norm_num)) 23576257 g23576257 (by norm_num)
    have g16603 : 16603 ∈ P := S1 16603 (by norm_num) (by norm_num) (hnz (by norm_num)) 11788129 g11788129 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 16603 g16603 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 29816) h  -- d = 29816: 7^2 | 293+1
    rw [show (2:ℕ) ^ 29816 = (2 ^ 200) ^ 149 * 2 ^ 16 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 149 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10733761 : 10733761 ∈ P := S2 10733761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10733761 (by norm_num))
    have g293 : 293 ∈ P := S1 293 (by norm_num) (by norm_num) (hnz (by norm_num)) 10733761 g10733761 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 293 g293 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30104) h  -- d = 30104: 7 | 28538593+1, 83+1
    rw [show (2:ℕ) ^ 30104 = (2 ^ 200) ^ 150 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 150 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28538593 : 28538593 ∈ P := S2 28538593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28538593 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 28538593 g28538593 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30232) h  -- d = 30232: 5 | 120929+1, 29+1
    rw [show (2:ℕ) ^ 30232 = (2 ^ 200) ^ 151 * 2 ^ 32 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 151 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g120929 : 120929 ∈ P := S2 120929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 120929 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 120929 g120929 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 120929 g120929 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30344) h  -- d = 30344: 7^2 | 6761+1
    rw [show (2:ℕ) ^ 30344 = (2 ^ 200) ^ 151 * 2 ^ 144 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 151 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5097793 : 5097793 ∈ P := S2 5097793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5097793 (by norm_num))
    have g6761 : 6761 ∈ P := S1 6761 (by norm_num) (by norm_num) (hnz (by norm_num)) 5097793 g5097793 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 6761 g6761 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30376) h  -- d = 30376: 17 | 364513+1, 67+1
    rw [show (2:ℕ) ^ 30376 = (2 ^ 200) ^ 151 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 151 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g364513 : 364513 ∈ P := S2 364513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 364513 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 364513 g364513 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30424) h  -- d = 30424: 7^2 | 6761+1
    rw [show (2:ℕ) ^ 30424 = (2 ^ 200) ^ 152 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 152 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g121697 : 121697 ∈ P := S2 121697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 121697 (by norm_num))
    have g6761 : 6761 ∈ P := S1 6761 (by norm_num) (by norm_num) (hnz (by norm_num)) 121697 g121697 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 6761 g6761 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30568) h  -- d = 30568: 43 | 257+1, 6793+1
    rw [show (2:ℕ) ^ 30568 = (2 ^ 200) ^ 152 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 152 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g122273 : 122273 ∈ P := S2 122273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 122273 (by norm_num))
    have g6793 : 6793 ∈ P := S1 6793 (by norm_num) (by norm_num) (hnz (by norm_num)) 122273 g122273 (by norm_num)
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 6793 g6793 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30664) h  -- d = 30664: 5^2 | 9049+1
    rw [show (2:ℕ) ^ 30664 = (2 ^ 200) ^ 153 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 153 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30296033 : 30296033 ∈ P := S2 30296033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30296033 (by norm_num))
    have g1683113 : 1683113 ∈ P := S1 1683113 (by norm_num) (by norm_num) (hnz (by norm_num)) 30296033 g30296033 (by norm_num)
    have g9049 : 9049 ∈ P := S1 9049 (by norm_num) (by norm_num) (hnz (by norm_num)) 1683113 g1683113 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 9049 g9049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30776) h  -- d = 30776: 83 | 102587+1, 331+1
    rw [show (2:ℕ) ^ 30776 = (2 ^ 200) ^ 153 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 153 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g615521 : 615521 ∈ P := S2 615521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 615521 (by norm_num))
    have g102587 : 102587 ∈ P := S1 102587 (by norm_num) (by norm_num) (hnz (by norm_num)) 615521 g615521 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    exact absurd (S3 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 102587 g102587 331 g331 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 31048) h  -- d = 31048: 11 | 1241921+1, 43+1
    rw [show (2:ℕ) ^ 31048 = (2 ^ 200) ^ 155 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 155 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1241921 : 1241921 ∈ P := S2 1241921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1241921 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1241921 g1241921 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 31544) h  -- d = 31544: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 31544 = (2 ^ 200) ^ 157 * 2 ^ 144 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 157 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g2144993 : 2144993 ∈ P := S2 2144993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2144993 (by norm_num))
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 2144993 g2144993 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)

theorem x64_c8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({31576, 31912, 32216, 32408, 32584, 32744, 33064, 33496, 33848, 33928, 34088, 34184, 34312, 34648, 34792, 35176, 35272, 35704, 35848, 36104, 36728, 36776, 36968, 37096, 37112} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 31576) h  -- d = 31576: 7 | 92623+1, 83+1
    rw [show (2:ℕ) ^ 31576 = (2 ^ 200) ^ 157 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 157 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2778689 : 2778689 ∈ P := S2 2778689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2778689 (by norm_num))
    have g92623 : 92623 ∈ P := S1 92623 (by norm_num) (by norm_num) (hnz (by norm_num)) 2778689 g2778689 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 92623 g92623 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 31912) h  -- d = 31912: 5^2 | 127649+1
    rw [show (2:ℕ) ^ 31912 = (2 ^ 200) ^ 159 * 2 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 159 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g127649 : 127649 ∈ P := S2 127649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 127649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 127649 g127649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 32216) h  -- d = 32216: 7 | 20489377+1, 13+1
    rw [show (2:ℕ) ^ 32216 = (2 ^ 200) ^ 161 * 2 ^ 16 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 161 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20489377 : 20489377 ∈ P := S2 20489377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20489377 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 20489377 g20489377 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 20489377 g20489377 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 32408) h  -- d = 32408: 17 | 67+1, 5167+1
    rw [show (2:ℕ) ^ 32408 = (2 ^ 200) ^ 162 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 162 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1425953 : 1425953 ∈ P := S2 1425953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1425953 (by norm_num))
    have g10333 : 10333 ∈ P := S1 10333 (by norm_num) (by norm_num) (hnz (by norm_num)) 1425953 g1425953 (by norm_num)
    have g5167 : 5167 ∈ P := S1 5167 (by norm_num) (by norm_num) (hnz (by norm_num)) 10333 g10333 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 5167 g5167 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 32584) h  -- d = 32584: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 32584 = (2 ^ 200) ^ 162 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 162 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g130337 : 130337 ∈ P := S2 130337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 130337 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 130337 g130337 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 32744) h  -- d = 32744: 7 | 83+1, 13+1
    rw [show (2:ℕ) ^ 32744 = (2 ^ 200) ^ 163 * 2 ^ 144 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 163 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    have g5500993 : 5500993 ∈ P := S2 5500993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5500993 (by norm_num))
    have g144763 : 144763 ∈ P := S1 144763 (by norm_num) (by norm_num) (hnz (by norm_num)) 5500993 g5500993 (by norm_num)
    have g36191 : 36191 ∈ P := S1 36191 (by norm_num) (by norm_num) (hnz (by norm_num)) 144763 g144763 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 36191 g36191 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 33064) h  -- d = 33064: 67 | 3^11+1, 132257+1
    rw [show (2:ℕ) ^ 33064 = (2 ^ 200) ^ 165 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 165 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g132257 : 132257 ∈ P := S2 132257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 132257 (by norm_num))
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 132257 g132257 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 33496) h  -- d = 33496: 7^2 | 97+1
    rw [show (2:ℕ) ^ 33496 = (2 ^ 200) ^ 167 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 167 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g401953 : 401953 ∈ P := S2 401953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 401953 (by norm_num))
    have g28711 : 28711 ∈ P := S1 28711 (by norm_num) (by norm_num) (hnz (by norm_num)) 401953 g401953 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 28711 g28711 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 33848) h  -- d = 33848: 43 | 257+1, 406177+1
    rw [show (2:ℕ) ^ 33848 = (2 ^ 200) ^ 169 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 169 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g406177 : 406177 ∈ P := S2 406177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 406177 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 406177 g406177 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 33928) h  -- d = 33928: 83 | 6971+1, 331+1
    rw [show (2:ℕ) ^ 33928 = (2 ^ 200) ^ 169 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 169 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12756929 : 12756929 ∈ P := S2 12756929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12756929 (by norm_num))
    have g6971 : 6971 ∈ P := S1 6971 (by norm_num) (by norm_num) (hnz (by norm_num)) 12756929 g12756929 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    exact absurd (S3 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 6971 g6971 331 g331 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34088) h  -- d = 34088: 7^2 | 97+1
    rw [show (2:ℕ) ^ 34088 = (2 ^ 200) ^ 170 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 170 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14998721 : 14998721 ∈ P := S2 14998721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14998721 (by norm_num))
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 14998721 g14998721 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34184) h  -- d = 34184: 5 | 1093889+1, 5209+1
    rw [show (2:ℕ) ^ 34184 = (2 ^ 200) ^ 170 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 170 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1093889 : 1093889 ∈ P := S2 1093889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1093889 (by norm_num))
    have g5209 : 5209 ∈ P := S1 5209 (by norm_num) (by norm_num) (hnz (by norm_num)) 1093889 g1093889 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1093889 g1093889 5209 g5209 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34312) h  -- d = 34312: 5 | 22783169+1, 109+1
    rw [show (2:ℕ) ^ 34312 = (2 ^ 200) ^ 171 * 2 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 171 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22783169 : 22783169 ∈ P := S2 22783169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22783169 (by norm_num))
    have g653 : 653 ∈ P := S1 653 (by norm_num) (by norm_num) (hnz (by norm_num)) 22783169 g22783169 (by norm_num)
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 653 g653 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 22783169 g22783169 109 g109 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34648) h  -- d = 34648: 7 | 41+1, 83+1
    rw [show (2:ℕ) ^ 34648 = (2 ^ 200) ^ 173 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 173 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4296353 : 4296353 ∈ P := S2 4296353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4296353 (by norm_num))
    have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 4296353 g4296353 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34792) h  -- d = 34792: 7^2 | 1670017+1
    rw [show (2:ℕ) ^ 34792 = (2 ^ 200) ^ 173 * 2 ^ 192 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 173 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1670017 : 1670017 ∈ P := S2 1670017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1670017 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1670017 g1670017 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35176) h  -- d = 35176: 17 | 67+1, 31687+1
    rw [show (2:ℕ) ^ 35176 = (2 ^ 200) ^ 175 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 175 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g38975009 : 38975009 ∈ P := S2 38975009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38975009 (by norm_num))
    have g31687 : 31687 ∈ P := S1 31687 (by norm_num) (by norm_num) (hnz (by norm_num)) 38975009 g38975009 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 31687 g31687 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35272) h  -- d = 35272: 5^2 | 639599+1
    rw [show (2:ℕ) ^ 35272 = (2 ^ 200) ^ 176 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 176 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19187969 : 19187969 ∈ P := S2 19187969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19187969 (by norm_num))
    have g639599 : 639599 ∈ P := S1 639599 (by norm_num) (by norm_num) (hnz (by norm_num)) 19187969 g19187969 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 639599 g639599 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35704) h  -- d = 35704: 17 | 19708609+1, 67+1
    rw [show (2:ℕ) ^ 35704 = (2 ^ 200) ^ 178 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 178 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19708609 : 19708609 ∈ P := S2 19708609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19708609 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 19708609 g19708609 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35848) h  -- d = 35848: 7 | 41+1, 83+1
    rw [show (2:ℕ) ^ 35848 = (2 ^ 200) ^ 179 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 179 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7026209 : 7026209 ∈ P := S2 7026209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7026209 (by norm_num))
    have g491 : 491 ∈ P := S1 491 (by norm_num) (by norm_num) (hnz (by norm_num)) 7026209 g7026209 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 491 g491 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 36104) h  -- d = 36104: 23^2 | 288833+1
    rw [show (2:ℕ) ^ 36104 = (2 ^ 200) ^ 180 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 180 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g288833 : 288833 ∈ P := S2 288833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 288833 (by norm_num))
    exact S6 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 288833 g288833 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 36728) h  -- d = 36728: 5^2 | 695899+1
    rw [show (2:ℕ) ^ 36728 = (2 ^ 200) ^ 183 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 183 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26444161 : 26444161 ∈ P := S2 26444161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26444161 (by norm_num))
    have g695899 : 695899 ∈ P := S1 695899 (by norm_num) (by norm_num) (hnz (by norm_num)) 26444161 g26444161 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 695899 g695899 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 36776) h  -- d = 36776: 31^2 | 29862113+1
    rw [show (2:ℕ) ^ 36776 = (2 ^ 200) ^ 183 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 183 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g29862113 : 29862113 ∈ P := S2 29862113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29862113 (by norm_num))
    exact S6 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 29862113 g29862113 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 36968) h  -- d = 36968: 7 | 9759553+1, 13+1
    rw [show (2:ℕ) ^ 36968 = (2 ^ 200) ^ 184 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 184 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9759553 : 9759553 ∈ P := S2 9759553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9759553 (by norm_num))
    have g697111 : 697111 ∈ P := S1 697111 (by norm_num) (by norm_num) (hnz (by norm_num)) 9759553 g9759553 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 697111 g697111 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 9759553 g9759553 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37096) h  -- d = 37096: 17 | 38431457+1, 67+1
    rw [show (2:ℕ) ^ 37096 = (2 ^ 200) ^ 185 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 185 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g38431457 : 38431457 ∈ P := S2 38431457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38431457 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 38431457 g38431457 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37112) h  -- d = 37112: 5^2 | 3859649+1
    rw [show (2:ℕ) ^ 37112 = (2 ^ 200) ^ 185 * 2 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 185 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3859649 : 3859649 ∈ P := S2 3859649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3859649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3859649 g3859649 (by norm_num)

theorem x64_c9 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({37256, 37288, 37432, 37768, 37784, 37864, 38392, 38408, 38648, 39448, 39496, 39752, 39896, 39992, 40184, 40648, 40792, 41176, 41336, 41672, 41864, 41896} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37256) h  -- d = 37256: 19 | 5215841+1, 12653+1
    rw [show (2:ℕ) ^ 37256 = (2 ^ 200) ^ 186 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 186 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5215841 : 5215841 ∈ P := S2 5215841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5215841 (by norm_num))
    have g1341217 : 1341217 ∈ P := S2 1341217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1341217 (by norm_num))
    have g12653 : 12653 ∈ P := S1 12653 (by norm_num) (by norm_num) (hnz (by norm_num)) 1341217 g1341217 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 5215841 g5215841 12653 g12653 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37288) h  -- d = 37288: 11 | 43+1, 24859+1
    rw [show (2:ℕ) ^ 37288 = (2 ^ 200) ^ 186 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 186 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g149153 : 149153 ∈ P := S2 149153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 149153 (by norm_num))
    have g24859 : 24859 ∈ P := S1 24859 (by norm_num) (by norm_num) (hnz (by norm_num)) 149153 g149153 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 24859 g24859 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37432) h  -- d = 37432: 7 | 149729+1, 83+1
    rw [show (2:ℕ) ^ 37432 = (2 ^ 200) ^ 187 * 2 ^ 32 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 187 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g149729 : 149729 ∈ P := S2 149729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 149729 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 149729 g149729 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37768) h  -- d = 37768: 5^2 | 12690049+1
    rw [show (2:ℕ) ^ 37768 = (2 ^ 200) ^ 188 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 188 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12690049 : 12690049 ∈ P := S2 12690049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12690049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12690049 g12690049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37784) h  -- d = 37784: 5^2 | 10277249+1
    rw [show (2:ℕ) ^ 37784 = (2 ^ 200) ^ 188 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 188 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10277249 : 10277249 ∈ P := S2 10277249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10277249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 10277249 g10277249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37864) h  -- d = 37864: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 37864 = (2 ^ 200) ^ 189 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 189 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3786401 : 3786401 ∈ P := S2 3786401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3786401 (by norm_num))
    have g20357 : 20357 ∈ P := S1 20357 (by norm_num) (by norm_num) (hnz (by norm_num)) 3786401 g3786401 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 20357 g20357 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 38392) h  -- d = 38392: 11 | 43+1, 307+1
    rw [show (2:ℕ) ^ 38392 = (2 ^ 200) ^ 191 * 2 ^ 192 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 191 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g1382113 : 1382113 ∈ P := S2 1382113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1382113 (by norm_num))
    have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 1382113 g1382113 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 307 g307 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 38408) h  -- d = 38408: 17^2 | 768161+1
    rw [show (2:ℕ) ^ 38408 = (2 ^ 200) ^ 192 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 192 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g768161 : 768161 ∈ P := S2 768161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 768161 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 768161 g768161 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 38648) h  -- d = 38648: 7 | 13+1, 9883+1
    rw [show (2:ℕ) ^ 38648 = (2 ^ 200) ^ 193 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 193 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19014817 : 19014817 ∈ P := S2 19014817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19014817 (by norm_num))
    have g256957 : 256957 ∈ P := S1 256957 (by norm_num) (by norm_num) (hnz (by norm_num)) 19014817 g19014817 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 256957 g256957 (by norm_num)
    have g9883 : 9883 ∈ P := S1 9883 (by norm_num) (by norm_num) (hnz (by norm_num)) 256957 g256957 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 9883 g9883 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39448) h  -- d = 39448: 7 | 6397+1, 83+1
    rw [show (2:ℕ) ^ 39448 = (2 ^ 200) ^ 197 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 197 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g473377 : 473377 ∈ P := S2 473377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 473377 (by norm_num))
    have g6397 : 6397 ∈ P := S1 6397 (by norm_num) (by norm_num) (hnz (by norm_num)) 473377 g473377 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 6397 g6397 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39496) h  -- d = 39496: 5 | 29+1, 659+1
    rw [show (2:ℕ) ^ 39496 = (2 ^ 200) ^ 197 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 197 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2369761 : 2369761 ∈ P := S2 2369761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2369761 (by norm_num))
    have g1184881 : 1184881 ∈ P := S1 1184881 (by norm_num) (by norm_num) (hnz (by norm_num)) 2369761 g2369761 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 1184881 g1184881 (by norm_num)
    have g659 : 659 ∈ P := S1 659 (by norm_num) (by norm_num) (hnz (by norm_num)) 1184881 g1184881 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 659 g659 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39752) h  -- d = 39752: 7 | 1973+1, 83+1
    rw [show (2:ℕ) ^ 39752 = (2 ^ 200) ^ 198 * 2 ^ 152 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 198 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19876001 : 19876001 ∈ P := S2 19876001 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19876001 (by norm_num))
    have g1973 : 1973 ∈ P := S1 1973 (by norm_num) (by norm_num) (hnz (by norm_num)) 19876001 g19876001 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1973 g1973 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39896) h  -- d = 39896: 7 | 7979201+1, 21384257+1
    rw [show (2:ℕ) ^ 39896 = (2 ^ 200) ^ 199 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 199 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7979201 : 7979201 ∈ P := S2 7979201 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7979201 (by norm_num))
    have g21384257 : 21384257 ∈ P := S2 21384257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21384257 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 7979201 g7979201 21384257 g21384257 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39992) h  -- d = 39992: 11 | 43+1, 13331+1
    rw [show (2:ℕ) ^ 39992 = (2 ^ 200) ^ 199 * 2 ^ 192 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 199 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g319937 : 319937 ∈ P := S2 319937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 319937 (by norm_num))
    have g53323 : 53323 ∈ P := S1 53323 (by norm_num) (by norm_num) (hnz (by norm_num)) 319937 g319937 (by norm_num)
    have g13331 : 13331 ∈ P := S1 13331 (by norm_num) (by norm_num) (hnz (by norm_num)) 53323 g53323 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 13331 g13331 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 40184) h  -- d = 40184: 7^2 | 964417+1
    rw [show (2:ℕ) ^ 40184 = (2 ^ 200) ^ 200 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 200 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g964417 : 964417 ∈ P := S2 964417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 964417 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 964417 g964417 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 40648) h  -- d = 40648: 67 | 3^11+1, 401+1
    rw [show (2:ℕ) ^ 40648 = (2 ^ 200) ^ 203 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 203 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2438881 : 2438881 ∈ P := S2 2438881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2438881 (by norm_num))
    have g401 : 401 ∈ P := S1 401 (by norm_num) (by norm_num) (hnz (by norm_num)) 2438881 g2438881 (by norm_num)
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 401 g401 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 40792) h  -- d = 40792: 7^2 | 163169+1
    rw [show (2:ℕ) ^ 40792 = (2 ^ 200) ^ 203 * 2 ^ 192 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 203 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g163169 : 163169 ∈ P := S2 163169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 163169 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 163169 g163169 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 41176) h  -- d = 41176: 11 | 43+1, 527053+1
    rw [show (2:ℕ) ^ 41176 = (2 ^ 200) ^ 205 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 205 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g31623169 : 31623169 ∈ P := S2 31623169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31623169 (by norm_num))
    have g3162317 : 3162317 ∈ P := S1 3162317 (by norm_num) (by norm_num) (hnz (by norm_num)) 31623169 g31623169 (by norm_num)
    have g527053 : 527053 ∈ P := S1 527053 (by norm_num) (by norm_num) (hnz (by norm_num)) 3162317 g3162317 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 527053 g527053 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 41336) h  -- d = 41336: 19 | 151+1, 37+1
    rw [show (2:ℕ) ^ 41336 = (2 ^ 200) ^ 206 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 206 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g330689 : 330689 ∈ P := S2 330689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 330689 (by norm_num))
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 330689 g330689 (by norm_num)
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 330689 g330689 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 151 g151 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 41672) h  -- d = 41672: 17 | 67+1, 509+1
    rw [show (2:ℕ) ^ 41672 = (2 ^ 200) ^ 208 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 208 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g4500577 : 4500577 ∈ P := S2 4500577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4500577 (by norm_num))
    have g509 : 509 ∈ P := S1 509 (by norm_num) (by norm_num) (hnz (by norm_num)) 4500577 g4500577 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 509 g509 (by norm_num) (by norm_num)) (by norm_num)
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

theorem x64_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ (({536, 712, 776, 808, 824, 856, 904, 1048, 1304, 1384, 1432, 1528, 1544, 1688, 1784, 1816, 1864, 1912, 2056, 2104, 2168, 2216, 2536, 2648, 2824} : Finset ℕ) ∪
      ({3064, 3112, 3176, 3272, 3352, 3544, 3592, 3704, 3832, 3896, 4024, 4184, 4376, 4568, 4856, 4904, 5128, 5384, 5608, 5752, 6008, 6056, 6152, 6296, 6568} : Finset ℕ) ∪
      ({6616, 6856, 7016, 7048, 7096, 7256, 7528, 7624, 7768, 8104, 8152, 8728, 9208, 9304, 9544, 9704, 9784, 9832, 9896, 10264, 10312, 10424, 10552, 11416, 11624} : Finset ℕ) ∪
      ({11768, 11864, 11992, 12088, 12424, 12472, 12536, 12568, 12664, 12968, 13016, 13256, 13336, 13544, 13768, 13864, 13928, 14216, 14296, 14312, 14648, 14968, 14984, 15032, 15256} : Finset ℕ) ∪
      ({15304, 15464, 15608, 15944, 16024, 16504, 16648, 16712, 16792, 17032, 17096, 17656, 17944, 18152, 18248, 18344, 18376, 18472, 18488, 18712, 18776, 18968, 19048, 19144, 19192} : Finset ℕ) ∪
      ({19288, 19336, 19384, 19672, 19736, 19784, 19816, 20248, 20312, 20392, 20408, 20728, 20968, 21416, 21464, 21496, 21592, 21752, 21832, 21928, 22024, 22216, 22312, 22328, 22408} : Finset ℕ) ∪
      ({22552, 23032, 23272, 23336, 23752, 23992, 24088, 24184, 24664, 24872, 24952, 25016, 25336, 25448, 25496, 25624, 25864, 26008, 26504, 26584, 26648, 26872, 27128, 27304, 27656} : Finset ℕ) ∪
      ({27688, 27736, 27752, 27928, 28136, 28328, 28648, 28664, 28856, 28936, 29416, 29528, 29576, 29768, 29816, 30104, 30232, 30344, 30376, 30424, 30568, 30664, 30776, 31048, 31544} : Finset ℕ) ∪
      ({31576, 31912, 32216, 32408, 32584, 32744, 33064, 33496, 33848, 33928, 34088, 34184, 34312, 34648, 34792, 35176, 35272, 35704, 35848, 36104, 36728, 36776, 36968, 37096, 37112} : Finset ℕ) ∪
      ({37256, 37288, 37432, 37768, 37784, 37864, 38392, 38408, 38648, 39448, 39496, 39752, 39896, 39992, 40184, 40648, 40792, 41176, 41336, 41672, 41864, 41896} : Finset ℕ)),
      m % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact x64_c0 hP h3P E d h
  · exact x64_c1 hP h3P E d h
  · exact x64_c2 hP h3P E d h
  · exact x64_c3 hP h3P E d h
  · exact x64_c4 hP h3P E d h
  · exact x64_c5 hP h3P E d h
  · exact x64_c6 hP h3P E d h
  · exact x64_c7 hP h3P E d h
  · exact x64_c8 hP h3P E d h
  · exact x64_c9 hP h3P E d h

-- Section 2. The step.
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R4.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he b2 b3 hf b5 => ?_⟩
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
  have t1 := x64_sieve hP h3P E
  rw [ha] at t1
  have hsub : ∀ k ∈ ({67, 89, 97, 101, 103, 107, 113, 131, 163, 173, 179, 191, 193, 211, 223, 227, 233, 239, 257, 263, 271, 277, 317, 331, 353, 383, 389, 397, 409, 419, 443, 449, 463, 479, 487, 503, 523, 547, 571, 607} ∪
      {613, 641, 673, 701, 719, 751, 757, 769, 787, 821, 827, 857, 877, 881, 887, 907, 941, 953, 971, 1013, 1019, 1091, 1151, 1163, 1193, 1213, 1223, 1229, 1237, 1283, 1289, 1303, 1319, 1427, 1453, 1471, 1483, 1499, 1511, 1553} ∪
      {1559, 1567, 1571, 1583, 1621, 1627, 1657, 1667, 1693, 1721, 1733, 1741, 1777, 1787, 1789, 1831, 1871, 1873, 1879, 1907, 1913, 1933, 1951, 1993, 2003, 2063, 2081, 2089, 2099, 2129, 2137, 2207, 2243, 2269, 2281, 2293, 2297, 2309, 2311, 2339} ∪
      {2347, 2371, 2381, 2393, 2399, 2411, 2417, 2423, 2459, 2467, 2473, 2477, 2531, 2539, 2549, 2551, 2591, 2621, 2677, 2683, 2687, 2699, 2719, 2729, 2741, 2753, 2777, 2789, 2791, 2801, 2819, 2879, 2909, 2917, 2969, 2999, 3011, 3023, 3083, 3109} ∪
      {3119, 3127, 3167, 3181, 3187, 3203, 3233, 3251, 3313, 3323, 3331, 3359, 3391, 3413, 3457, 3461, 3467, 3469, 3491, 3517, 3541, 3581, 3583, 3607, 3617, 3677, 3691, 3697, 3721, 3727, 3763, 3779, 3793, 3797, 3803, 3821, 3833, 3847, 3881, 3943} ∪
      {3947, 3989, 4027, 4051, 4073, 4093, 4133, 4187, 4231, 4241, 4261, 4273, 4289, 4331, 4349, 4397, 4409, 4463, 4481, 4513, 4591, 4597, 4621, 4637, 4639, 4657, 4661, 4679, 4721, 4723, 4733, 4799, 4801, 4831, 4931, 4937, 4969, 4987, 4999, 5023} ∪
      {5081, 5099, 5147, 5167, 5209, 5233, 5237} : Finset ℕ),
      8 * k ∈ (({536, 712, 776, 808, 824, 856, 904, 1048, 1304, 1384, 1432, 1528, 1544, 1688, 1784, 1816, 1864, 1912, 2056, 2104, 2168, 2216, 2536, 2648, 2824} : Finset ℕ) ∪
      ({3064, 3112, 3176, 3272, 3352, 3544, 3592, 3704, 3832, 3896, 4024, 4184, 4376, 4568, 4856, 4904, 5128, 5384, 5608, 5752, 6008, 6056, 6152, 6296, 6568} : Finset ℕ) ∪
      ({6616, 6856, 7016, 7048, 7096, 7256, 7528, 7624, 7768, 8104, 8152, 8728, 9208, 9304, 9544, 9704, 9784, 9832, 9896, 10264, 10312, 10424, 10552, 11416, 11624} : Finset ℕ) ∪
      ({11768, 11864, 11992, 12088, 12424, 12472, 12536, 12568, 12664, 12968, 13016, 13256, 13336, 13544, 13768, 13864, 13928, 14216, 14296, 14312, 14648, 14968, 14984, 15032, 15256} : Finset ℕ) ∪
      ({15304, 15464, 15608, 15944, 16024, 16504, 16648, 16712, 16792, 17032, 17096, 17656, 17944, 18152, 18248, 18344, 18376, 18472, 18488, 18712, 18776, 18968, 19048, 19144, 19192} : Finset ℕ) ∪
      ({19288, 19336, 19384, 19672, 19736, 19784, 19816, 20248, 20312, 20392, 20408, 20728, 20968, 21416, 21464, 21496, 21592, 21752, 21832, 21928, 22024, 22216, 22312, 22328, 22408} : Finset ℕ) ∪
      ({22552, 23032, 23272, 23336, 23752, 23992, 24088, 24184, 24664, 24872, 24952, 25016, 25336, 25448, 25496, 25624, 25864, 26008, 26504, 26584, 26648, 26872, 27128, 27304, 27656} : Finset ℕ) ∪
      ({27688, 27736, 27752, 27928, 28136, 28328, 28648, 28664, 28856, 28936, 29416, 29528, 29576, 29768, 29816, 30104, 30232, 30344, 30376, 30424, 30568, 30664, 30776, 31048, 31544} : Finset ℕ) ∪
      ({31576, 31912, 32216, 32408, 32584, 32744, 33064, 33496, 33848, 33928, 34088, 34184, 34312, 34648, 34792, 35176, 35272, 35704, 35848, 36104, 36728, 36776, 36968, 37096, 37112} : Finset ℕ) ∪
      ({37256, 37288, 37432, 37768, 37784, 37864, 38392, 38408, 38648, 39448, 39496, 39752, 39896, 39992, 40184, 40648, 40792, 41176, 41336, 41672, 41864, 41896} : Finset ℕ)) := by decide +kernel
  have hK : ∀ k ∈ ({67, 89, 97, 101, 103, 107, 113, 131, 163, 173, 179, 191, 193, 211, 223, 227, 233, 239, 257, 263, 271, 277, 317, 331, 353, 383, 389, 397, 409, 419, 443, 449, 463, 479, 487, 503, 523, 547, 571, 607} ∪
      {613, 641, 673, 701, 719, 751, 757, 769, 787, 821, 827, 857, 877, 881, 887, 907, 941, 953, 971, 1013, 1019, 1091, 1151, 1163, 1193, 1213, 1223, 1229, 1237, 1283, 1289, 1303, 1319, 1427, 1453, 1471, 1483, 1499, 1511, 1553} ∪
      {1559, 1567, 1571, 1583, 1621, 1627, 1657, 1667, 1693, 1721, 1733, 1741, 1777, 1787, 1789, 1831, 1871, 1873, 1879, 1907, 1913, 1933, 1951, 1993, 2003, 2063, 2081, 2089, 2099, 2129, 2137, 2207, 2243, 2269, 2281, 2293, 2297, 2309, 2311, 2339} ∪
      {2347, 2371, 2381, 2393, 2399, 2411, 2417, 2423, 2459, 2467, 2473, 2477, 2531, 2539, 2549, 2551, 2591, 2621, 2677, 2683, 2687, 2699, 2719, 2729, 2741, 2753, 2777, 2789, 2791, 2801, 2819, 2879, 2909, 2917, 2969, 2999, 3011, 3023, 3083, 3109} ∪
      {3119, 3127, 3167, 3181, 3187, 3203, 3233, 3251, 3313, 3323, 3331, 3359, 3391, 3413, 3457, 3461, 3467, 3469, 3491, 3517, 3541, 3581, 3583, 3607, 3617, 3677, 3691, 3697, 3721, 3727, 3763, 3779, 3793, 3797, 3803, 3821, 3833, 3847, 3881, 3943} ∪
      {3947, 3989, 4027, 4051, 4073, 4093, 4133, 4187, 4231, 4241, 4261, 4273, 4289, 4331, 4349, 4397, 4409, 4463, 4481, 4513, 4591, 4597, 4621, 4637, 4639, 4657, 4661, 4679, 4721, 4723, 4733, 4799, 4801, 4831, 4931, 4937, 4969, 4987, 4999, 5023} ∪
      {5081, 5099, 5147, 5167, 5209, 5233, 5237} : Finset ℕ),
      padicValNat 2 n % (16 * k) ≠ 8 * k := fun k hk => by
    have := t1 _ (hsub k hk)
    rwa [show 2 * (8 * k) = 16 * k by ring] at this
  by_cases hc : padicValNat 2 n % 848 = 424
  · exact (h1 n h hiff he b2 b3 hf hc hK b5).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 hf hc hK b5).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R4_H1_R1
