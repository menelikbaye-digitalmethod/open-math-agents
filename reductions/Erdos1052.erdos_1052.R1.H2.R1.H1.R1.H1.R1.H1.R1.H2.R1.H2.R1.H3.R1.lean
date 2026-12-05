import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1
-- Splits step H3 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 7, a = padicValNat 2 n >= 262, a = 8 mod 16, and a avoids the classes excluded there)
-- by whether a = padicValNat 2 n is an odd multiple of 424 (the smallest class d = 8 mod 16 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^7 + 1) prod (p + 1) = 2^(a+1) 3^7 prod p over the simple primes p.
-- Since a = 8 mod 16, only classes d = 8 mod 16 matter. Writing d = 8k, the parent's list of excluded d
-- becomes the list of k in the hypotheses below (a mod 16k <> 8k), which leaves room for the new classes.
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   x53_sieve: a is no odd multiple of any of 159 new values d = 8 mod 16, 16024 <= d <= 45224,
--   none of them an odd multiple of a class excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^7 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in more than 7 factors of 3 on the left (30), a prime with two sources (91), a square dividing some p+1 (37), a prime dividing both 3^7+1 and some p+1 (1).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the parent's list and the new classes give every k listed (checked by decide +kernel), then the case split.
--
-- H1 (OPEN): a mod 848 = 424.   H2 (OPEN): a mod 848 <> 424.
-- Both keep all parent conditions (the parent's list in the shorter form) and add the new classes.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1 hiding H1 H2 H3 main

-- H1: a is bounded when a mod 848 = 424.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n →
    padicValNat 2 n % 16 = 8 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 848 = 424 →
    (∀ k ∈ ({37, 41, 43, 47, 67, 71, 79, 89, 97, 103, 107, 113, 131, 163, 173, 179, 191, 193, 211, 223, 227, 229, 233, 239, 257, 263, 271, 277, 317, 331, 353, 383, 397, 409, 419, 443, 449, 463, 479, 487} ∪
      {503, 523, 547, 571, 607, 613, 641, 673, 701, 719, 751, 757, 769, 787, 821, 827, 857, 877, 881, 887, 907, 941, 971, 1013, 1091, 1151, 1163, 1193, 1213, 1223, 1229, 1237, 1283, 1289, 1303, 1319, 1321, 1427, 1453, 1471} ∪
      {1483, 1499, 1511, 1553, 1559, 1567, 1571, 1583, 1621, 1627, 1657, 1667, 1693, 1721, 1733, 1741, 1759, 1777, 1787, 1789, 1831, 1871, 1873, 1879, 1907, 1913, 1933, 1951, 1993, 2003, 2063, 2081, 2089, 2099, 2129, 2137, 2207, 2243, 2269, 2281} ∪
      {2293, 2297, 2309, 2311, 2339, 2347, 2371, 2381, 2393, 2399, 2411, 2417, 2423, 2459, 2467, 2473, 2477, 2531, 2539, 2549, 2551, 2591, 2621, 2677, 2683, 2687, 2699, 2719, 2729, 2741, 2753, 2777, 2789, 2791, 2801, 2819, 2879, 2909, 2917, 2969} ∪
      {2999, 3011, 3023, 3083, 3109, 3119, 3127, 3167, 3181, 3187, 3203, 3233, 3251, 3313, 3323, 3331, 3359, 3391, 3413, 3457, 3461, 3467, 3469, 3491, 3517, 3539, 3541, 3581, 3583, 3607, 3617, 3677, 3691, 3697, 3721, 3727, 3779, 3793, 3797, 3803} ∪
      {3821, 3833, 3847, 3881, 3943, 3947, 3989, 4027, 4051, 4073, 4093, 4133, 4231, 4241, 4261, 4273, 4289, 4349, 4397, 4409, 4463, 4481, 4513, 4591, 4597, 4621, 4637, 4639, 4657, 4679, 4721, 4723, 4733, 4799, 4801, 4831, 4931, 4937, 4969, 4973} ∪
      {4987, 4999, 5023, 5081, 5099, 5147, 5167, 5209, 5233, 5237, 5261, 5273, 5309, 5329, 5333, 5347, 5351, 5353, 5387, 5399, 5407, 5413, 5507, 5519, 5563, 5623, 5651, 5653} : Finset ℕ),
      padicValNat 2 n % (16 * k) ≠ 8 * k) →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 848 <> 424.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n →
    padicValNat 2 n % 16 = 8 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 848 ≠ 424 →
    (∀ k ∈ ({37, 41, 43, 47, 67, 71, 79, 89, 97, 103, 107, 113, 131, 163, 173, 179, 191, 193, 211, 223, 227, 229, 233, 239, 257, 263, 271, 277, 317, 331, 353, 383, 397, 409, 419, 443, 449, 463, 479, 487} ∪
      {503, 523, 547, 571, 607, 613, 641, 673, 701, 719, 751, 757, 769, 787, 821, 827, 857, 877, 881, 887, 907, 941, 971, 1013, 1091, 1151, 1163, 1193, 1213, 1223, 1229, 1237, 1283, 1289, 1303, 1319, 1321, 1427, 1453, 1471} ∪
      {1483, 1499, 1511, 1553, 1559, 1567, 1571, 1583, 1621, 1627, 1657, 1667, 1693, 1721, 1733, 1741, 1759, 1777, 1787, 1789, 1831, 1871, 1873, 1879, 1907, 1913, 1933, 1951, 1993, 2003, 2063, 2081, 2089, 2099, 2129, 2137, 2207, 2243, 2269, 2281} ∪
      {2293, 2297, 2309, 2311, 2339, 2347, 2371, 2381, 2393, 2399, 2411, 2417, 2423, 2459, 2467, 2473, 2477, 2531, 2539, 2549, 2551, 2591, 2621, 2677, 2683, 2687, 2699, 2719, 2729, 2741, 2753, 2777, 2789, 2791, 2801, 2819, 2879, 2909, 2917, 2969} ∪
      {2999, 3011, 3023, 3083, 3109, 3119, 3127, 3167, 3181, 3187, 3203, 3233, 3251, 3313, 3323, 3331, 3359, 3391, 3413, 3457, 3461, 3467, 3469, 3491, 3517, 3539, 3541, 3581, 3583, 3607, 3617, 3677, 3691, 3697, 3721, 3727, 3779, 3793, 3797, 3803} ∪
      {3821, 3833, 3847, 3881, 3943, 3947, 3989, 4027, 4051, 4073, 4093, 4133, 4231, 4241, 4261, 4273, 4289, 4349, 4397, 4409, 4463, 4481, 4513, 4591, 4597, 4621, 4637, 4639, 4657, 4679, 4721, 4723, 4733, 4799, 4801, 4831, 4931, 4937, 4969, 4973} ∪
      {4987, 4999, 5023, 5081, 5099, 5147, 5167, 5209, 5233, 5237, 5261, 5273, 5309, 5329, 5333, 5347, 5351, 5353, 5387, 5399, 5407, 5413, 5507, 5519, 5563, 5623, 5651, 5653} : Finset ℕ),
      padicValNat 2 n % (16 * k) ≠ 8 * k) →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem x53_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({16024, 16504, 16648, 16712, 16792, 17032, 17096, 17656, 17944, 18152, 18248, 18344, 18376, 18472, 18488, 18712, 18776, 18968, 19048, 19144, 19192, 19288, 19336, 19384, 19672} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16024) h  -- d = 16024: 23 | 2897+1, 137+1
    rw [show (2:ℕ) ^ 16024 = (2 ^ 200) ^ 80 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1025537 : 1025537 ∈ P := S2 1025537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1025537 (by norm_num))
    have g2897 : 2897 ∈ P := S1 2897 (by norm_num) (by norm_num) (hnz (by norm_num)) 1025537 g1025537 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2897 g2897 137 g137 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17032) h  -- d = 17032: 3^8 | (2^17032+1) prod (p+1), p in {257, 37879169, 5, 2957, 137, 11, 17}
    rw [show (2:ℕ) ^ 17032 = (2 ^ 200) ^ 85 * 2 ^ 32 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 85 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g37879169 : 37879169 ∈ P := S2 37879169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37879169 (by norm_num))
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 37879169 g37879169 (by norm_num)
    have g2957 : 2957 ∈ P := S1 2957 (by norm_num) (by norm_num) (hnz (by norm_num)) 37879169 g37879169 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2957 g2957 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g37879169 (by simp) (by norm_num : 3 ^ 1 ∣ 37879169 + 1)
    have b3 := bud_cons b2 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b4 := bud_cons b3 g2957 (by simp) (by norm_num : 3 ^ 1 ∣ 2957 + 1)
    have b5 := bud_cons b4 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b6 := bud_cons b5 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b7 := bud_cons b6 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17096) h  -- d = 17096: 5^2 | 449+1
    rw [show (2:ℕ) ^ 17096 = (2 ^ 200) ^ 85 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 85 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2256673 : 2256673 ∈ P := S2 2256673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2256673 (by norm_num))
    have g449 : 449 ∈ P := S1 449 (by norm_num) (by norm_num) (hnz (by norm_num)) 2256673 g2256673 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 449 g449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17656) h  -- d = 17656: 3^8 | (2^17656+1) prod (p+1), p in {257, 29, 281, 137, 11, 5, 47, 23}
    rw [show (2:ℕ) ^ 17656 = (2 ^ 200) ^ 88 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 88 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g211873 : 211873 ∈ P := S2 211873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 211873 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 211873 g211873 (by norm_num)
    have g281 : 281 ∈ P := S1 281 (by norm_num) (by norm_num) (hnz (by norm_num)) 211873 g211873 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 (by norm_num)
    have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 281 g281 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g29 (by simp) (by norm_num : 3 ^ 1 ∣ 29 + 1)
    have b3 := bud_cons b2 g281 (by simp) (by norm_num : 3 ^ 1 ∣ 281 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b6 := bud_cons b5 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b7 := bud_cons b6 g47 (by simp) (by norm_num : 3 ^ 1 ∣ 47 + 1)
    have b8 := bud_cons b7 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    exact budget_kernel3 hP h3P E b8.1 ((pow_dvd_pow 3 (by norm_num)).trans b8.2)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18248) h  -- d = 18248: 11 | 437953+1, 43+1
    rw [show (2:ℕ) ^ 18248 = (2 ^ 200) ^ 91 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 91 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g437953 : 437953 ∈ P := S2 437953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 437953 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 437953 g437953 43 g43 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18472) h  -- d = 18472: 11 | 43+1, 5147+1
    rw [show (2:ℕ) ^ 18472 = (2 ^ 200) ^ 92 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 92 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g3324961 : 3324961 ∈ P := S2 3324961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3324961 (by norm_num))
    have g5147 : 5147 ∈ P := S1 5147 (by norm_num) (by norm_num) (hnz (by norm_num)) 3324961 g3324961 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 5147 g5147 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18776) h  -- d = 18776: 3^8 | (2^18776+1) prod (p+1), p in {257, 600833, 7703, 137, 11, 107}
    rw [show (2:ℕ) ^ 18776 = (2 ^ 200) ^ 93 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 93 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g600833 : 600833 ∈ P := S2 600833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 600833 (by norm_num))
    have g7703 : 7703 ∈ P := S1 7703 (by norm_num) (by norm_num) (hnz (by norm_num)) 600833 g600833 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have g107 : 107 ∈ P := S1 107 (by norm_num) (by norm_num) (hnz (by norm_num)) 7703 g7703 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g600833 (by simp) (by norm_num : 3 ^ 1 ∣ 600833 + 1)
    have b3 := bud_cons b2 g7703 (by simp) (by norm_num : 3 ^ 2 ∣ 7703 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b6 := bud_cons b5 g107 (by simp) (by norm_num : 3 ^ 3 ∣ 107 + 1)
    exact budget_kernel3 hP h3P E b6.1 ((pow_dvd_pow 3 (by norm_num)).trans b6.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18968) h  -- d = 18968: 11^2 | 3641857+1
    rw [show (2:ℕ) ^ 18968 = (2 ^ 200) ^ 94 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 94 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3641857 : 3641857 ∈ P := S2 3641857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3641857 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3641857 g3641857 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19048) h  -- d = 19048: 3^8 | (2^19048+1) prod (p+1), p in {257, 137, 11, 29, 563, 23, 5, 47}
    rw [show (2:ℕ) ^ 19048 = (2 ^ 200) ^ 95 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 95 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have g457153 : 457153 ∈ P := S2 457153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 457153 (by norm_num))
    have g228577 : 228577 ∈ P := S1 228577 (by norm_num) (by norm_num) (hnz (by norm_num)) 457153 g457153 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 228577 g228577 (by norm_num)
    have g563 : 563 ∈ P := S1 563 (by norm_num) (by norm_num) (hnz (by norm_num)) 228577 g228577 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 (by norm_num)
    have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 563 g563 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b3 := bud_cons b2 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b4 := bud_cons b3 g29 (by simp) (by norm_num : 3 ^ 1 ∣ 29 + 1)
    have b5 := bud_cons b4 g563 (by simp) (by norm_num : 3 ^ 1 ∣ 563 + 1)
    have b6 := bud_cons b5 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    have b7 := bud_cons b6 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b8 := bud_cons b7 g47 (by simp) (by norm_num : 3 ^ 1 ∣ 47 + 1)
    exact budget_kernel3 hP h3P E b8.1 ((pow_dvd_pow 3 (by norm_num)).trans b8.2)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19672) h  -- d = 19672: 5^2 | 349+1
    rw [show (2:ℕ) ^ 19672 = (2 ^ 200) ^ 98 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 98 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1495073 : 1495073 ∈ P := S2 1495073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1495073 (by norm_num))
    have g35597 : 35597 ∈ P := S1 35597 (by norm_num) (by norm_num) (hnz (by norm_num)) 1495073 g1495073 (by norm_num)
    have g349 : 349 ∈ P := S1 349 (by norm_num) (by norm_num) (hnz (by norm_num)) 35597 g35597 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 349 g349 (by norm_num)

theorem x53_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({19736, 19784, 19816, 20248, 20312, 20392, 20408, 20728, 20968, 21416, 21464, 21496, 21592, 21752, 21832, 21928, 22024, 22216, 22312, 22328, 22408, 22552, 23032, 23272, 23336} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19736) h  -- d = 19736: 5 | 157889+1, 19+1
    rw [show (2:ℕ) ^ 19736 = (2 ^ 200) ^ 98 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 98 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g157889 : 157889 ∈ P := S2 157889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 157889 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 157889 g157889 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 157889 g157889 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19784) h  -- d = 19784: 23 | 48989+1, 137+1
    rw [show (2:ℕ) ^ 19784 = (2 ^ 200) ^ 98 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 98 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2057537 : 2057537 ∈ P := S2 2057537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2057537 (by norm_num))
    have g48989 : 48989 ∈ P := S1 48989 (by norm_num) (by norm_num) (hnz (by norm_num)) 2057537 g2057537 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 48989 g48989 137 g137 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20968) h  -- d = 20968: 3^8 | (2^20968+1) prod (p+1), p in {257, 83873, 1997, 137, 11, 23}
    rw [show (2:ℕ) ^ 20968 = (2 ^ 200) ^ 104 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 104 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g83873 : 83873 ∈ P := S2 83873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 83873 (by norm_num))
    have g1997 : 1997 ∈ P := S1 1997 (by norm_num) (by norm_num) (hnz (by norm_num)) 83873 g83873 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g83873 (by simp) (by norm_num : 3 ^ 1 ∣ 83873 + 1)
    have b3 := bud_cons b2 g1997 (by simp) (by norm_num : 3 ^ 3 ∣ 1997 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b6 := bud_cons b5 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    exact budget_kernel3 hP h3P E b6.1 ((pow_dvd_pow 3 (by norm_num)).trans b6.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21416) h  -- d = 21416: 3^8 | (2^21416+1) prod (p+1), p in {257, 171329, 5, 5711, 137, 11, 17}
    rw [show (2:ℕ) ^ 21416 = (2 ^ 200) ^ 107 * 2 ^ 16 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 107 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g171329 : 171329 ∈ P := S2 171329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 171329 (by norm_num))
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 171329 g171329 (by norm_num)
    have g5711 : 5711 ∈ P := S1 5711 (by norm_num) (by norm_num) (hnz (by norm_num)) 171329 g171329 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 5711 g5711 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g171329 (by simp) (by norm_num : 3 ^ 1 ∣ 171329 + 1)
    have b3 := bud_cons b2 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b4 := bud_cons b3 g5711 (by simp) (by norm_num : 3 ^ 1 ∣ 5711 + 1)
    have b5 := bud_cons b4 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b6 := bud_cons b5 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b7 := bud_cons b6 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21464) h  -- d = 21464: 11 | 43+1, 197+1
    rw [show (2:ℕ) ^ 21464 = (2 ^ 200) ^ 107 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 107 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g944417 : 944417 ∈ P := S2 944417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 944417 (by norm_num))
    have g197 : 197 ∈ P := S1 197 (by norm_num) (by norm_num) (hnz (by norm_num)) 944417 g944417 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 197 g197 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21752) h  -- d = 21752: 3^8 | (2^21752+1) prod (p+1), p in {257, 19750817, 113, 137, 11, 7283, 23, 5}
    rw [show (2:ℕ) ^ 21752 = (2 ^ 200) ^ 108 * 2 ^ 152 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 108 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g19750817 : 19750817 ∈ P := S2 19750817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19750817 (by norm_num))
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 19750817 g19750817 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have g29131 : 29131 ∈ P := S1 29131 (by norm_num) (by norm_num) (hnz (by norm_num)) 19750817 g19750817 (by norm_num)
    have g7283 : 7283 ∈ P := S1 7283 (by norm_num) (by norm_num) (hnz (by norm_num)) 29131 g29131 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 (by norm_num)
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g19750817 (by simp) (by norm_num : 3 ^ 1 ∣ 19750817 + 1)
    have b3 := bud_cons b2 g113 (by simp) (by norm_num : 3 ^ 1 ∣ 113 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b6 := bud_cons b5 g7283 (by simp) (by norm_num : 3 ^ 1 ∣ 7283 + 1)
    have b7 := bud_cons b6 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    have b8 := bud_cons b7 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    exact budget_kernel3 hP h3P E b8.1 ((pow_dvd_pow 3 (by norm_num)).trans b8.2)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22024) h  -- d = 22024: 3^8 | (2^22024+1) prod (p+1), p in {257, 880961, 29, 83, 137, 11, 5, 23}
    rw [show (2:ℕ) ^ 22024 = (2 ^ 200) ^ 110 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 110 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g880961 : 880961 ∈ P := S2 880961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 880961 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 880961 g880961 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 880961 g880961 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g880961 (by simp) (by norm_num : 3 ^ 1 ∣ 880961 + 1)
    have b3 := bud_cons b2 g29 (by simp) (by norm_num : 3 ^ 1 ∣ 29 + 1)
    have b4 := bud_cons b3 g83 (by simp) (by norm_num : 3 ^ 1 ∣ 83 + 1)
    have b5 := bud_cons b4 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b6 := bud_cons b5 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b7 := bud_cons b6 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b8 := bud_cons b7 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    exact budget_kernel3 hP h3P E b8.1 ((pow_dvd_pow 3 (by norm_num)).trans b8.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22216) h  -- d = 22216: 23 | 4620929+1, 137+1
    rw [show (2:ℕ) ^ 22216 = (2 ^ 200) ^ 111 * 2 ^ 16 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 111 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4620929 : 4620929 ∈ P := S2 4620929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4620929 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 4620929 g4620929 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22312) h  -- d = 22312: 11 | 3302177+1, 43+1
    rw [show (2:ℕ) ^ 22312 = (2 ^ 200) ^ 111 * 2 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 111 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3302177 : 3302177 ∈ P := S2 3302177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3302177 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3302177 g3302177 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22328) h  -- d = 22328: 3^8 | (2^22328+1) prod (p+1), p in {257, 446561, 2322113, 24809, 107}
    rw [show (2:ℕ) ^ 22328 = (2 ^ 200) ^ 111 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 111 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g446561 : 446561 ∈ P := S2 446561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 446561 (by norm_num))
    have g2322113 : 2322113 ∈ P := S2 2322113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2322113 (by norm_num))
    have g24809 : 24809 ∈ P := S1 24809 (by norm_num) (by norm_num) (hnz (by norm_num)) 446561 g446561 (by norm_num)
    have g107 : 107 ∈ P := S1 107 (by norm_num) (by norm_num) (hnz (by norm_num)) 2322113 g2322113 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g446561 (by simp) (by norm_num : 3 ^ 2 ∣ 446561 + 1)
    have b3 := bud_cons b2 g2322113 (by simp) (by norm_num : 3 ^ 1 ∣ 2322113 + 1)
    have b4 := bud_cons b3 g24809 (by simp) (by norm_num : 3 ^ 1 ∣ 24809 + 1)
    have b5 := bud_cons b4 g107 (by simp) (by norm_num : 3 ^ 3 ∣ 107 + 1)
    exact budget_kernel3 hP h3P E b5.1 ((pow_dvd_pow 3 (by norm_num)).trans b5.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22408) h  -- d = 22408: 3^8 | (2^22408+1) prod (p+1), p in {257, 89633, 14939, 137, 11, 5, 83}
    rw [show (2:ℕ) ^ 22408 = (2 ^ 200) ^ 112 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 112 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g89633 : 89633 ∈ P := S2 89633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 89633 (by norm_num))
    have g14939 : 14939 ∈ P := S1 14939 (by norm_num) (by norm_num) (hnz (by norm_num)) 89633 g89633 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 14939 g14939 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 14939 g14939 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g89633 (by simp) (by norm_num : 3 ^ 1 ∣ 89633 + 1)
    have b3 := bud_cons b2 g14939 (by simp) (by norm_num : 3 ^ 2 ∣ 14939 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b6 := bud_cons b5 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b7 := bud_cons b6 g83 (by simp) (by norm_num : 3 ^ 1 ∣ 83 + 1)
    exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 23272) h  -- d = 23272: 11 | 43+1, 6247+1
    rw [show (2:ℕ) ^ 23272 = (2 ^ 200) ^ 116 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 116 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g15080257 : 15080257 ∈ P := S2 15080257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15080257 (by norm_num))
    have g6247 : 6247 ∈ P := S1 6247 (by norm_num) (by norm_num) (hnz (by norm_num)) 15080257 g15080257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 6247 g6247 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 23336) h  -- d = 23336: 7^2 | 186689+1
    rw [show (2:ℕ) ^ 23336 = (2 ^ 200) ^ 116 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 116 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g186689 : 186689 ∈ P := S2 186689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 186689 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 186689 g186689 (by norm_num)

theorem x53_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({23752, 23992, 24088, 24184, 24664, 24872, 24952, 25016, 25336, 25448, 25496, 25624, 25864, 26008, 26504, 26584, 26648, 26872, 27128, 27304, 27656, 27688, 27736, 27752, 27928} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24088) h  -- d = 24088: 3^8 | (2^24088+1) prod (p+1), p in {257, 96353, 14838209, 53}
    rw [show (2:ℕ) ^ 24088 = (2 ^ 200) ^ 120 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 120 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g96353 : 96353 ∈ P := S2 96353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 96353 (by norm_num))
    have g14838209 : 14838209 ∈ P := S2 14838209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14838209 (by norm_num))
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 96353 g96353 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g96353 (by simp) (by norm_num : 3 ^ 2 ∣ 96353 + 1)
    have b3 := bud_cons b2 g14838209 (by simp) (by norm_num : 3 ^ 2 ∣ 14838209 + 1)
    have b4 := bud_cons b3 g53 (by simp) (by norm_num : 3 ^ 3 ∣ 53 + 1)
    exact budget_kernel3 hP h3P E b4.1 ((pow_dvd_pow 3 (by norm_num)).trans b4.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24184) h  -- d = 24184: 23 | 96737+1, 137+1
    rw [show (2:ℕ) ^ 24184 = (2 ^ 200) ^ 120 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 120 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g96737 : 96737 ∈ P := S2 96737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 96737 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 96737 g96737 137 g137 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24952) h  -- d = 24952: 5 | 99809+1, 1109+1
    rw [show (2:ℕ) ^ 24952 = (2 ^ 200) ^ 124 * 2 ^ 152 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 124 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g99809 : 99809 ∈ P := S2 99809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 99809 (by norm_num))
    have g1109 : 1109 ∈ P := S1 1109 (by norm_num) (by norm_num) (hnz (by norm_num)) 99809 g99809 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 99809 g99809 1109 g1109 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25016) h  -- d = 25016: 3^8 | (2^25016+1) prod (p+1), p in {257, 1697, 6804353, 1134059, 137, 11, 71}
    rw [show (2:ℕ) ^ 25016 = (2 ^ 200) ^ 125 * 2 ^ 16 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 125 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g1697 : 1697 ∈ P := S2 1697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1697 (by norm_num))
    have g6804353 : 6804353 ∈ P := S2 6804353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6804353 (by norm_num))
    have g1134059 : 1134059 ∈ P := S1 1134059 (by norm_num) (by norm_num) (hnz (by norm_num)) 6804353 g6804353 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have g283 : 283 ∈ P := S1 283 (by norm_num) (by norm_num) (hnz (by norm_num)) 1697 g1697 (by norm_num)
    have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 283 g283 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g1697 (by simp) (by norm_num : 3 ^ 1 ∣ 1697 + 1)
    have b3 := bud_cons b2 g6804353 (by simp) (by norm_num : 3 ^ 1 ∣ 6804353 + 1)
    have b4 := bud_cons b3 g1134059 (by simp) (by norm_num : 3 ^ 1 ∣ 1134059 + 1)
    have b5 := bud_cons b4 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b6 := bud_cons b5 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b7 := bud_cons b6 g71 (by simp) (by norm_num : 3 ^ 2 ∣ 71 + 1)
    exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25336) h  -- d = 25336: 11 | 43+1, 102233+1
    rw [show (2:ℕ) ^ 25336 = (2 ^ 200) ^ 126 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 126 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11654561 : 11654561 ∈ P := S2 11654561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11654561 (by norm_num))
    have g102233 : 102233 ∈ P := S1 102233 (by norm_num) (by norm_num) (hnz (by norm_num)) 11654561 g11654561 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 102233 g102233 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25448) h  -- d = 25448: 3^8 | (2^25448+1) prod (p+1), p in {257, 6616481, 107, 1427, 137, 11}
    rw [show (2:ℕ) ^ 25448 = (2 ^ 200) ^ 127 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 127 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g6616481 : 6616481 ∈ P := S2 6616481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6616481 (by norm_num))
    have g305377 : 305377 ∈ P := S2 305377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 305377 (by norm_num))
    have g107 : 107 ∈ P := S1 107 (by norm_num) (by norm_num) (hnz (by norm_num)) 305377 g305377 (by norm_num)
    have g1427 : 1427 ∈ P := S1 1427 (by norm_num) (by norm_num) (hnz (by norm_num)) 305377 g305377 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g6616481 (by simp) (by norm_num : 3 ^ 1 ∣ 6616481 + 1)
    have b3 := bud_cons b2 g107 (by simp) (by norm_num : 3 ^ 3 ∣ 107 + 1)
    have b4 := bud_cons b3 g1427 (by simp) (by norm_num : 3 ^ 1 ∣ 1427 + 1)
    have b5 := bud_cons b4 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b6 := bud_cons b5 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    exact budget_kernel3 hP h3P E b6.1 ((pow_dvd_pow 3 (by norm_num)).trans b6.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25496) h  -- d = 25496: 3^8 | (2^25496+1) prod (p+1), p in {257, 509921, 71, 137, 11}
    rw [show (2:ℕ) ^ 25496 = (2 ^ 200) ^ 127 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 127 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g509921 : 509921 ∈ P := S2 509921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 509921 (by norm_num))
    have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 509921 g509921 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g509921 (by simp) (by norm_num : 3 ^ 3 ∣ 509921 + 1)
    have b3 := bud_cons b2 g71 (by simp) (by norm_num : 3 ^ 2 ∣ 71 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    exact budget_kernel3 hP h3P E b5.1 ((pow_dvd_pow 3 (by norm_num)).trans b5.2)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 26584) h  -- d = 26584: 19 | 151+1, 1367+1
    rw [show (2:ℕ) ^ 26584 = (2 ^ 200) ^ 132 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 132 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7018177 : 7018177 ∈ P := S2 7018177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7018177 (by norm_num))
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 7018177 g7018177 (by norm_num)
    have g1367 : 1367 ∈ P := S1 1367 (by norm_num) (by norm_num) (hnz (by norm_num)) 7018177 g7018177 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 151 g151 1367 g1367 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27688) h  -- d = 27688: 7^2 | 293+1
    rw [show (2:ℕ) ^ 27688 = (2 ^ 200) ^ 138 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 138 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g110753 : 110753 ∈ P := S2 110753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 110753 (by norm_num))
    have g293 : 293 ∈ P := S1 293 (by norm_num) (by norm_num) (hnz (by norm_num)) 110753 g110753 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 293 g293 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27736) h  -- d = 27736: 17 | 67+1, 271+1
    rw [show (2:ℕ) ^ 27736 = (2 ^ 200) ^ 138 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 138 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18083873 : 18083873 ∈ P := S2 18083873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18083873 (by norm_num))
    have g36313 : 36313 ∈ P := S1 36313 (by norm_num) (by norm_num) (hnz (by norm_num)) 18083873 g18083873 (by norm_num)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 36313 g36313 (by norm_num)
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 36313 g36313 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 271 g271 (by norm_num) (by norm_num)) (by norm_num)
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

theorem x53_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({28136, 28312, 28328, 28648, 28664, 28856, 28936, 29416, 29528, 29576, 29768, 29816, 30232, 30344, 30376, 30424, 30568, 30664, 30776, 31048, 31544, 31576, 31912, 32216, 32408} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 28136) h  -- d = 28136: 3^8 | (2^28136+1) prod (p+1), p in {257, 225089, 5, 41, 137, 11, 23}
    rw [show (2:ℕ) ^ 28136 = (2 ^ 200) ^ 140 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 140 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g225089 : 225089 ∈ P := S2 225089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 225089 (by norm_num))
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 225089 g225089 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 225089 g225089 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g225089 (by simp) (by norm_num : 3 ^ 2 ∣ 225089 + 1)
    have b3 := bud_cons b2 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b4 := bud_cons b3 g41 (by simp) (by norm_num : 3 ^ 1 ∣ 41 + 1)
    have b5 := bud_cons b4 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b6 := bud_cons b5 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b7 := bud_cons b6 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 28312) h  -- d = 28312: 23 | 1358977+1, 137+1
    rw [show (2:ℕ) ^ 28312 = (2 ^ 200) ^ 141 * 2 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 141 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1358977 : 1358977 ∈ P := S2 1358977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1358977 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 1358977 g1358977 137 g137 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 29528) h  -- d = 29528: 23 | 354337+1, 137+1
    rw [show (2:ℕ) ^ 29528 = (2 ^ 200) ^ 147 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 147 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g354337 : 354337 ∈ P := S2 354337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 354337 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 354337 g354337 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 29576) h  -- d = 29576: 3^8 | (2^29576+1) prod (p+1), p in {257, 5205377, 867563, 137, 11, 29}
    rw [show (2:ℕ) ^ 29576 = (2 ^ 200) ^ 147 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 147 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g5205377 : 5205377 ∈ P := S2 5205377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5205377 (by norm_num))
    have g867563 : 867563 ∈ P := S1 867563 (by norm_num) (by norm_num) (hnz (by norm_num)) 5205377 g5205377 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 867563 g867563 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g5205377 (by simp) (by norm_num : 3 ^ 1 ∣ 5205377 + 1)
    have b3 := bud_cons b2 g867563 (by simp) (by norm_num : 3 ^ 3 ∣ 867563 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b6 := bud_cons b5 g29 (by simp) (by norm_num : 3 ^ 1 ∣ 29 + 1)
    exact budget_kernel3 hP h3P E b6.1 ((pow_dvd_pow 3 (by norm_num)).trans b6.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 29768) h  -- d = 29768: 11 | 43+1, 593+1
    rw [show (2:ℕ) ^ 29768 = (2 ^ 200) ^ 148 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 148 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g23576257 : 23576257 ∈ P := S2 23576257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23576257 (by norm_num))
    have g11788129 : 11788129 ∈ P := S1 11788129 (by norm_num) (by norm_num) (hnz (by norm_num)) 23576257 g23576257 (by norm_num)
    have g16603 : 16603 ∈ P := S1 16603 (by norm_num) (by norm_num) (hnz (by norm_num)) 11788129 g11788129 (by norm_num)
    have g593 : 593 ∈ P := S1 593 (by norm_num) (by norm_num) (hnz (by norm_num)) 16603 g16603 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 593 g593 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 29816) h  -- d = 29816: 7^2 | 293+1
    rw [show (2:ℕ) ^ 29816 = (2 ^ 200) ^ 149 * 2 ^ 16 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 149 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10733761 : 10733761 ∈ P := S2 10733761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10733761 (by norm_num))
    have g293 : 293 ∈ P := S1 293 (by norm_num) (by norm_num) (hnz (by norm_num)) 10733761 g10733761 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 293 g293 (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30376) h  -- d = 30376: 3^8 | (2^30376+1) prod (p+1), p in {257, 17, 71, 137, 11, 23}
    rw [show (2:ℕ) ^ 30376 = (2 ^ 200) ^ 151 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 151 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g364513 : 364513 ∈ P := S2 364513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 364513 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 364513 g364513 (by norm_num)
    have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 364513 g364513 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b3 := bud_cons b2 g71 (by simp) (by norm_num : 3 ^ 2 ∣ 71 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b6 := bud_cons b5 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    exact budget_kernel3 hP h3P E b6.1 ((pow_dvd_pow 3 (by norm_num)).trans b6.2)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30776) h  -- d = 30776: 7 | 83+1, 13+1
    rw [show (2:ℕ) ^ 30776 = (2 ^ 200) ^ 153 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 153 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g615521 : 615521 ∈ P := S2 615521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 615521 (by norm_num))
    have g102587 : 102587 ∈ P := S1 102587 (by norm_num) (by norm_num) (hnz (by norm_num)) 615521 g615521 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 102587 g102587 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 102587 g102587 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 13 g13 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 31576) h  -- d = 31576: 23 | 137+1, 827+1
    rw [show (2:ℕ) ^ 31576 = (2 ^ 200) ^ 157 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 157 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g2778689 : 2778689 ∈ P := S2 2778689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2778689 (by norm_num))
    have g92623 : 92623 ∈ P := S1 92623 (by norm_num) (by norm_num) (hnz (by norm_num)) 2778689 g2778689 (by norm_num)
    have g827 : 827 ∈ P := S1 827 (by norm_num) (by norm_num) (hnz (by norm_num)) 92623 g92623 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 827 g827 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 32408) h  -- d = 32408: 23 | 1425953+1, 137+1
    rw [show (2:ℕ) ^ 32408 = (2 ^ 200) ^ 162 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 162 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1425953 : 1425953 ∈ P := S2 1425953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1425953 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 1425953 g1425953 137 g137 (by norm_num) (by norm_num)) (by norm_num)

theorem x53_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({32584, 32744, 33064, 33848, 33928, 34088, 34184, 34312, 34792, 35176, 35272, 35704, 35848, 36104, 36728, 36776, 36968, 37096, 37112, 37256, 37432, 37768, 37784, 37864, 38392} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 32584) h  -- d = 32584: 3^8 | (2^32584+1) prod (p+1), p in {257, 130337, 557, 137, 11, 23}
    rw [show (2:ℕ) ^ 32584 = (2 ^ 200) ^ 162 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 162 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g130337 : 130337 ∈ P := S2 130337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 130337 (by norm_num))
    have g557 : 557 ∈ P := S1 557 (by norm_num) (by norm_num) (hnz (by norm_num)) 130337 g130337 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g130337 (by simp) (by norm_num : 3 ^ 2 ∣ 130337 + 1)
    have b3 := bud_cons b2 g557 (by simp) (by norm_num : 3 ^ 2 ∣ 557 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b6 := bud_cons b5 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    exact budget_kernel3 hP h3P E b6.1 ((pow_dvd_pow 3 (by norm_num)).trans b6.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 32744) h  -- d = 32744: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 32744 = (2 ^ 200) ^ 163 * 2 ^ 144 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 163 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5500993 : 5500993 ∈ P := S2 5500993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5500993 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 5500993 g5500993 (by norm_num)
    have g144763 : 144763 ∈ P := S1 144763 (by norm_num) (by norm_num) (hnz (by norm_num)) 5500993 g5500993 (by norm_num)
    have g36191 : 36191 ∈ P := S1 36191 (by norm_num) (by norm_num) (hnz (by norm_num)) 144763 g144763 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 36191 g36191 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 33064) h  -- d = 33064: 3^8 | (2^33064+1) prod (p+1), p in {257, 132257, 47, 137, 11, 17, 23}
    rw [show (2:ℕ) ^ 33064 = (2 ^ 200) ^ 165 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 165 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g132257 : 132257 ∈ P := S2 132257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 132257 (by norm_num))
    have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 132257 g132257 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 132257 g132257 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g132257 (by simp) (by norm_num : 3 ^ 1 ∣ 132257 + 1)
    have b3 := bud_cons b2 g47 (by simp) (by norm_num : 3 ^ 1 ∣ 47 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b6 := bud_cons b5 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b7 := bud_cons b6 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 33848) h  -- d = 33848: 43 | 257+1, 406177+1
    rw [show (2:ℕ) ^ 33848 = (2 ^ 200) ^ 169 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 169 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g406177 : 406177 ∈ P := S2 406177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 406177 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 406177 g406177 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 33928) h  -- d = 33928: 7 | 6971+1, 83+1
    rw [show (2:ℕ) ^ 33928 = (2 ^ 200) ^ 169 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 169 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12756929 : 12756929 ∈ P := S2 12756929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12756929 (by norm_num))
    have g6971 : 6971 ∈ P := S1 6971 (by norm_num) (by norm_num) (hnz (by norm_num)) 12756929 g12756929 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 6971 g6971 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 6971 g6971 83 g83 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34792) h  -- d = 34792: 7^2 | 1670017+1
    rw [show (2:ℕ) ^ 34792 = (2 ^ 200) ^ 173 * 2 ^ 192 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 173 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1670017 : 1670017 ∈ P := S2 1670017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1670017 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1670017 g1670017 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35176) h  -- d = 35176: 3^8 | (2^35176+1) prod (p+1), p in {257, 35598113, 38975009, 5, 41, 137, 11}
    rw [show (2:ℕ) ^ 35176 = (2 ^ 200) ^ 175 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 175 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g35598113 : 35598113 ∈ P := S2 35598113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35598113 (by norm_num))
    have g38975009 : 38975009 ∈ P := S2 38975009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38975009 (by norm_num))
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 38975009 g38975009 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 38975009 g38975009 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g35598113 (by simp) (by norm_num : 3 ^ 2 ∣ 35598113 + 1)
    have b3 := bud_cons b2 g38975009 (by simp) (by norm_num : 3 ^ 1 ∣ 38975009 + 1)
    have b4 := bud_cons b3 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b5 := bud_cons b4 g41 (by simp) (by norm_num : 3 ^ 1 ∣ 41 + 1)
    have b6 := bud_cons b5 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b7 := bud_cons b6 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35272) h  -- d = 35272: 5^2 | 639599+1
    rw [show (2:ℕ) ^ 35272 = (2 ^ 200) ^ 176 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 176 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19187969 : 19187969 ∈ P := S2 19187969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19187969 (by norm_num))
    have g639599 : 639599 ∈ P := S1 639599 (by norm_num) (by norm_num) (hnz (by norm_num)) 19187969 g19187969 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 639599 g639599 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35704) h  -- d = 35704: 7^2 | 115933+1
    rw [show (2:ℕ) ^ 35704 = (2 ^ 200) ^ 178 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 178 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19708609 : 19708609 ∈ P := S2 19708609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19708609 (by norm_num))
    have g115933 : 115933 ∈ P := S1 115933 (by norm_num) (by norm_num) (hnz (by norm_num)) 19708609 g19708609 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 115933 g115933 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35848) h  -- d = 35848: 3^8 | (2^35848+1) prod (p+1), p in {257, 7026209, 5, 53}
    rw [show (2:ℕ) ^ 35848 = (2 ^ 200) ^ 179 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 179 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g7026209 : 7026209 ∈ P := S2 7026209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7026209 (by norm_num))
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7026209 g7026209 (by norm_num)
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 7026209 g7026209 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g7026209 (by simp) (by norm_num : 3 ^ 3 ∣ 7026209 + 1)
    have b3 := bud_cons b2 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b4 := bud_cons b3 g53 (by simp) (by norm_num : 3 ^ 3 ∣ 53 + 1)
    exact budget_kernel3 hP h3P E b4.1 ((pow_dvd_pow 3 (by norm_num)).trans b4.2)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37096) h  -- d = 37096: 3^8 | (2^37096+1) prod (p+1), p in {257, 38431457, 17, 137, 11, 23}
    rw [show (2:ℕ) ^ 37096 = (2 ^ 200) ^ 185 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 185 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g38431457 : 38431457 ∈ P := S2 38431457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38431457 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 38431457 g38431457 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g38431457 (by simp) (by norm_num : 3 ^ 2 ∣ 38431457 + 1)
    have b3 := bud_cons b2 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b6 := bud_cons b5 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    exact budget_kernel3 hP h3P E b6.1 ((pow_dvd_pow 3 (by norm_num)).trans b6.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37112) h  -- d = 37112: 5^2 | 3859649+1
    rw [show (2:ℕ) ^ 37112 = (2 ^ 200) ^ 185 * 2 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 185 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3859649 : 3859649 ∈ P := S2 3859649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3859649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3859649 g3859649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37256) h  -- d = 37256: 19 | 5215841+1, 12653+1
    rw [show (2:ℕ) ^ 37256 = (2 ^ 200) ^ 186 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 186 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5215841 : 5215841 ∈ P := S2 5215841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5215841 (by norm_num))
    have g1341217 : 1341217 ∈ P := S2 1341217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1341217 (by norm_num))
    have g12653 : 12653 ∈ P := S1 12653 (by norm_num) (by norm_num) (hnz (by norm_num)) 1341217 g1341217 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 5215841 g5215841 12653 g12653 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37432) h  -- d = 37432: 23 | 149729+1, 137+1
    rw [show (2:ℕ) ^ 37432 = (2 ^ 200) ^ 187 * 2 ^ 32 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 187 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g149729 : 149729 ∈ P := S2 149729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 149729 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 149729 g149729 137 g137 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37864) h  -- d = 37864: 3^8 | (2^37864+1) prod (p+1), p in {257, 3786401, 20357, 137, 11, 29}
    rw [show (2:ℕ) ^ 37864 = (2 ^ 200) ^ 189 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 189 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g3786401 : 3786401 ∈ P := S2 3786401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3786401 (by norm_num))
    have g20357 : 20357 ∈ P := S1 20357 (by norm_num) (by norm_num) (hnz (by norm_num)) 3786401 g3786401 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 20357 g20357 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g3786401 (by simp) (by norm_num : 3 ^ 1 ∣ 3786401 + 1)
    have b3 := bud_cons b2 g20357 (by simp) (by norm_num : 3 ^ 3 ∣ 20357 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b6 := bud_cons b5 g29 (by simp) (by norm_num : 3 ^ 1 ∣ 29 + 1)
    exact budget_kernel3 hP h3P E b6.1 ((pow_dvd_pow 3 (by norm_num)).trans b6.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 38392) h  -- d = 38392: 11 | 43+1, 307+1
    rw [show (2:ℕ) ^ 38392 = (2 ^ 200) ^ 191 * 2 ^ 192 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 191 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g1382113 : 1382113 ∈ P := S2 1382113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1382113 (by norm_num))
    have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 1382113 g1382113 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 307 g307 (by norm_num) (by norm_num)) (by norm_num)

theorem x53_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({38408, 38648, 39448, 39496, 39752, 39784, 39896, 39992, 40184, 40648, 40792, 41176, 41336, 41672, 41864, 41896, 42088, 42184, 42472, 42632, 42664, 42776, 42808, 42824, 43096} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39448) h  -- d = 39448: 5 | 19+1, 229+1
    rw [show (2:ℕ) ^ 39448 = (2 ^ 200) ^ 197 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 197 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g473377 : 473377 ∈ P := S2 473377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 473377 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 473377 g473377 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    have g6397 : 6397 ∈ P := S1 6397 (by norm_num) (by norm_num) (hnz (by norm_num)) 473377 g473377 (by norm_num)
    have g457 : 457 ∈ P := S1 457 (by norm_num) (by norm_num) (hnz (by norm_num)) 6397 g6397 (by norm_num)
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 457 g457 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39496) h  -- d = 39496: 5 | 29+1, 659+1
    rw [show (2:ℕ) ^ 39496 = (2 ^ 200) ^ 197 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 197 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2369761 : 2369761 ∈ P := S2 2369761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2369761 (by norm_num))
    have g1184881 : 1184881 ∈ P := S1 1184881 (by norm_num) (by norm_num) (hnz (by norm_num)) 2369761 g2369761 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 1184881 g1184881 (by norm_num)
    have g659 : 659 ∈ P := S1 659 (by norm_num) (by norm_num) (hnz (by norm_num)) 1184881 g1184881 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 659 g659 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39752) h  -- d = 39752: 23 | 19876001+1, 137+1
    rw [show (2:ℕ) ^ 39752 = (2 ^ 200) ^ 198 * 2 ^ 152 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 198 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19876001 : 19876001 ∈ P := S2 19876001 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19876001 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 19876001 g19876001 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39784) h  -- d = 39784: 3^8 | (2^39784+1) prod (p+1), p in {257, 9707297, 137, 11, 641, 23, 107}
    rw [show (2:ℕ) ^ 39784 = (2 ^ 200) ^ 198 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 198 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g9707297 : 9707297 ∈ P := S2 9707297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9707297 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have g1617883 : 1617883 ∈ P := S1 1617883 (by norm_num) (by norm_num) (hnz (by norm_num)) 9707297 g9707297 (by norm_num)
    have g641 : 641 ∈ P := S1 641 (by norm_num) (by norm_num) (hnz (by norm_num)) 1617883 g1617883 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have g107 : 107 ∈ P := S1 107 (by norm_num) (by norm_num) (hnz (by norm_num)) 641 g641 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g9707297 (by simp) (by norm_num : 3 ^ 1 ∣ 9707297 + 1)
    have b3 := bud_cons b2 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b4 := bud_cons b3 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b5 := bud_cons b4 g641 (by simp) (by norm_num : 3 ^ 1 ∣ 641 + 1)
    have b6 := bud_cons b5 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    have b7 := bud_cons b6 g107 (by simp) (by norm_num : 3 ^ 3 ∣ 107 + 1)
    exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 41672) h  -- d = 41672: 11 | 43+1, 4421+1
    rw [show (2:ℕ) ^ 41672 = (2 ^ 200) ^ 208 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 208 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g4500577 : 4500577 ∈ P := S2 4500577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4500577 (by norm_num))
    have g4421 : 4421 ∈ P := S1 4421 (by norm_num) (by norm_num) (hnz (by norm_num)) 4500577 g4500577 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 4421 g4421 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42184) h  -- d = 42184: 5 | 79+1, 89+1
    rw [show (2:ℕ) ^ 42184 = (2 ^ 200) ^ 210 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 210 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g168737 : 168737 ∈ P := S2 168737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 168737 (by norm_num))
    have g28123 : 28123 ∈ P := S1 28123 (by norm_num) (by norm_num) (hnz (by norm_num)) 168737 g168737 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 28123 g28123 (by norm_num)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 28123 g28123 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 89 g89 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42472) h  -- d = 42472: 5 | 169889+1, 809+1
    rw [show (2:ℕ) ^ 42472 = (2 ^ 200) ^ 212 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 212 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g169889 : 169889 ∈ P := S2 169889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 169889 (by norm_num))
    have g809 : 809 ∈ P := S1 809 (by norm_num) (by norm_num) (hnz (by norm_num)) 169889 g169889 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 169889 g169889 809 g809 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42632) h  -- d = 42632: 3^8 | (2^42632+1) prod (p+1), p in {257, 341057, 56843, 137, 11, 23, 5}
    rw [show (2:ℕ) ^ 42632 = (2 ^ 200) ^ 213 * 2 ^ 32 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 213 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g341057 : 341057 ∈ P := S2 341057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 341057 (by norm_num))
    have g56843 : 56843 ∈ P := S1 56843 (by norm_num) (by norm_num) (hnz (by norm_num)) 341057 g341057 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have g1579 : 1579 ∈ P := S1 1579 (by norm_num) (by norm_num) (hnz (by norm_num)) 56843 g56843 (by norm_num)
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1579 g1579 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g341057 (by simp) (by norm_num : 3 ^ 1 ∣ 341057 + 1)
    have b3 := bud_cons b2 g56843 (by simp) (by norm_num : 3 ^ 2 ∣ 56843 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b6 := bud_cons b5 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    have b7 := bud_cons b6 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42664) h  -- d = 42664: 547 | 3^7+1, 29537+1
    rw [show (2:ℕ) ^ 42664 = (2 ^ 200) ^ 213 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 213 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6143617 : 6143617 ∈ P := S2 6143617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6143617 (by norm_num))
    have g236293 : 236293 ∈ P := S1 236293 (by norm_num) (by norm_num) (hnz (by norm_num)) 6143617 g6143617 (by norm_num)
    have g118147 : 118147 ∈ P := S1 118147 (by norm_num) (by norm_num) (hnz (by norm_num)) 236293 g236293 (by norm_num)
    have g29537 : 29537 ∈ P := S1 29537 (by norm_num) (by norm_num) (hnz (by norm_num)) 118147 g118147 (by norm_num)
    exact S8 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 29537 g29537 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42776) h  -- d = 42776: 23 | 513313+1, 137+1
    rw [show (2:ℕ) ^ 42776 = (2 ^ 200) ^ 213 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 213 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g513313 : 513313 ∈ P := S2 513313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 513313 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 513313 g513313 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42808) h  -- d = 42808: 19 | 151+1, 113+1
    rw [show (2:ℕ) ^ 42808 = (2 ^ 200) ^ 214 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 214 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g171233 : 171233 ∈ P := S2 171233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 171233 (by norm_num))
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 171233 g171233 (by norm_num)
    have g513697 : 513697 ∈ P := S2 513697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 513697 (by norm_num))
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 513697 g513697 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 151 g151 113 g113 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42824) h  -- d = 42824: 3^8 | (2^42824+1) prod (p+1), p in {257, 1697, 137, 11, 71, 5, 167}
    rw [show (2:ℕ) ^ 42824 = (2 ^ 200) ^ 214 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 214 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g1697 : 1697 ∈ P := S2 1697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1697 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have g283 : 283 ∈ P := S1 283 (by norm_num) (by norm_num) (hnz (by norm_num)) 1697 g1697 (by norm_num)
    have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 283 g283 (by norm_num)
    have g203617 : 203617 ∈ P := S2 203617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 203617 (by norm_num))
    have g1669 : 1669 ∈ P := S1 1669 (by norm_num) (by norm_num) (hnz (by norm_num)) 203617 g203617 (by norm_num)
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1669 g1669 (by norm_num)
    have g167 : 167 ∈ P := S1 167 (by norm_num) (by norm_num) (hnz (by norm_num)) 1669 g1669 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g1697 (by simp) (by norm_num : 3 ^ 1 ∣ 1697 + 1)
    have b3 := bud_cons b2 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b4 := bud_cons b3 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b5 := bud_cons b4 g71 (by simp) (by norm_num : 3 ^ 2 ∣ 71 + 1)
    have b6 := bud_cons b5 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b7 := bud_cons b6 g167 (by simp) (by norm_num : 3 ^ 1 ∣ 167 + 1)
    exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43096) h  -- d = 43096: 3^8 | (2^43096+1) prod (p+1), p in {257, 5861057, 53, 2633, 137, 11}
    rw [show (2:ℕ) ^ 43096 = (2 ^ 200) ^ 215 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 215 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g5861057 : 5861057 ∈ P := S2 5861057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5861057 (by norm_num))
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 5861057 g5861057 (by norm_num)
    have g2633 : 2633 ∈ P := S1 2633 (by norm_num) (by norm_num) (hnz (by norm_num)) 5861057 g5861057 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g5861057 (by simp) (by norm_num : 3 ^ 1 ∣ 5861057 + 1)
    have b3 := bud_cons b2 g53 (by simp) (by norm_num : 3 ^ 3 ∣ 53 + 1)
    have b4 := bud_cons b3 g2633 (by simp) (by norm_num : 3 ^ 1 ∣ 2633 + 1)
    have b5 := bud_cons b4 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b6 := bud_cons b5 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    exact budget_kernel3 hP h3P E b6.1 ((pow_dvd_pow 3 (by norm_num)).trans b6.2)

theorem x53_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({43192, 43256, 43304, 44056, 44152, 44504, 44984, 45208, 45224} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43192) h  -- d = 43192: 43 | 257+1, 1295761+1
    rw [show (2:ℕ) ^ 43192 = (2 ^ 200) ^ 215 * 2 ^ 192 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 215 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g2591521 : 2591521 ∈ P := S2 2591521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2591521 (by norm_num))
    have g1295761 : 1295761 ∈ P := S1 1295761 (by norm_num) (by norm_num) (hnz (by norm_num)) 2591521 g2591521 (by norm_num)
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 1295761 g1295761 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43256) h  -- d = 43256: 11 | 43+1, 6269+1
    rw [show (2:ℕ) ^ 43256 = (2 ^ 200) ^ 216 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 216 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g865121 : 865121 ∈ P := S2 865121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 865121 (by norm_num))
    have g6269 : 6269 ∈ P := S1 6269 (by norm_num) (by norm_num) (hnz (by norm_num)) 865121 g865121 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 6269 g6269 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43304) h  -- d = 43304: 3^8 | (2^43304+1) prod (p+1), p in {257, 866081, 17, 137, 11, 23, 5}
    rw [show (2:ℕ) ^ 43304 = (2 ^ 200) ^ 216 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 216 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g866081 : 866081 ∈ P := S2 866081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 866081 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 866081 g866081 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have g1213 : 1213 ∈ P := S1 1213 (by norm_num) (by norm_num) (hnz (by norm_num)) 866081 g866081 (by norm_num)
    have g607 : 607 ∈ P := S1 607 (by norm_num) (by norm_num) (hnz (by norm_num)) 1213 g1213 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 607 g607 (by norm_num)
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g866081 (by simp) (by norm_num : 3 ^ 1 ∣ 866081 + 1)
    have b3 := bud_cons b2 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b6 := bud_cons b5 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    have b7 := bud_cons b6 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 44504) h  -- d = 44504: 3^8 | (2^44504+1) prod (p+1), p in {257, 4628417, 137, 11, 6221, 23, 17}
    rw [show (2:ℕ) ^ 44504 = (2 ^ 200) ^ 222 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 222 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g4628417 : 4628417 ∈ P := S2 4628417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4628417 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have g771403 : 771403 ∈ P := S1 771403 (by norm_num) (by norm_num) (hnz (by norm_num)) 4628417 g4628417 (by norm_num)
    have g6221 : 6221 ∈ P := S1 6221 (by norm_num) (by norm_num) (hnz (by norm_num)) 771403 g771403 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 6221 g6221 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g4628417 (by simp) (by norm_num : 3 ^ 1 ∣ 4628417 + 1)
    have b3 := bud_cons b2 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b4 := bud_cons b3 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b5 := bud_cons b4 g6221 (by simp) (by norm_num : 3 ^ 1 ∣ 6221 + 1)
    have b6 := bud_cons b5 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    have b7 := bud_cons b6 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 44984) h  -- d = 44984: 3^8 | (2^44984+1) prod (p+1), p in {257, 899681, 137, 11, 173, 23, 29, 5}
    rw [show (2:ℕ) ^ 44984 = (2 ^ 200) ^ 224 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 224 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g899681 : 899681 ∈ P := S2 899681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 899681 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have g691 : 691 ∈ P := S1 691 (by norm_num) (by norm_num) (hnz (by norm_num)) 899681 g899681 (by norm_num)
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 691 g691 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b2 := bud_cons b1 g899681 (by simp) (by norm_num : 3 ^ 1 ∣ 899681 + 1)
    have b3 := bud_cons b2 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b4 := bud_cons b3 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b5 := bud_cons b4 g173 (by simp) (by norm_num : 3 ^ 1 ∣ 173 + 1)
    have b6 := bud_cons b5 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    have b7 := bud_cons b6 g29 (by simp) (by norm_num : 3 ^ 1 ∣ 29 + 1)
    have b8 := bud_cons b7 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    exact budget_kernel3 hP h3P E b8.1 ((pow_dvd_pow 3 (by norm_num)).trans b8.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45208) h  -- d = 45208: 23 | 2712481+1, 137+1
    rw [show (2:ℕ) ^ 45208 = (2 ^ 200) ^ 226 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 226 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5424961 : 5424961 ∈ P := S2 5424961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5424961 (by norm_num))
    have g2712481 : 2712481 ∈ P := S1 2712481 (by norm_num) (by norm_num) (hnz (by norm_num)) 5424961 g5424961 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2712481 g2712481 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45224) h  -- d = 45224: 11^2 | 241+1
    rw [show (2:ℕ) ^ 45224 = (2 ^ 200) ^ 226 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 226 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5969569 : 5969569 ∈ P := S2 5969569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5969569 (by norm_num))
    have g241 : 241 ∈ P := S1 241 (by norm_num) (by norm_num) (hnz (by norm_num)) 5969569 g5969569 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 241 g241 (by norm_num)

theorem x53_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ (({16024, 16504, 16648, 16712, 16792, 17032, 17096, 17656, 17944, 18152, 18248, 18344, 18376, 18472, 18488, 18712, 18776, 18968, 19048, 19144, 19192, 19288, 19336, 19384, 19672} : Finset ℕ) ∪
      ({19736, 19784, 19816, 20248, 20312, 20392, 20408, 20728, 20968, 21416, 21464, 21496, 21592, 21752, 21832, 21928, 22024, 22216, 22312, 22328, 22408, 22552, 23032, 23272, 23336} : Finset ℕ) ∪
      ({23752, 23992, 24088, 24184, 24664, 24872, 24952, 25016, 25336, 25448, 25496, 25624, 25864, 26008, 26504, 26584, 26648, 26872, 27128, 27304, 27656, 27688, 27736, 27752, 27928} : Finset ℕ) ∪
      ({28136, 28312, 28328, 28648, 28664, 28856, 28936, 29416, 29528, 29576, 29768, 29816, 30232, 30344, 30376, 30424, 30568, 30664, 30776, 31048, 31544, 31576, 31912, 32216, 32408} : Finset ℕ) ∪
      ({32584, 32744, 33064, 33848, 33928, 34088, 34184, 34312, 34792, 35176, 35272, 35704, 35848, 36104, 36728, 36776, 36968, 37096, 37112, 37256, 37432, 37768, 37784, 37864, 38392} : Finset ℕ) ∪
      ({38408, 38648, 39448, 39496, 39752, 39784, 39896, 39992, 40184, 40648, 40792, 41176, 41336, 41672, 41864, 41896, 42088, 42184, 42472, 42632, 42664, 42776, 42808, 42824, 43096} : Finset ℕ) ∪
      ({43192, 43256, 43304, 44056, 44152, 44504, 44984, 45208, 45224} : Finset ℕ)),
      m % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with (((((h | h) | h) | h) | h) | h) | h
  · exact x53_c0 hP h3P E d h
  · exact x53_c1 hP h3P E d h
  · exact x53_c2 hP h3P E d h
  · exact x53_c3 hP h3P E d h
  · exact x53_c4 hP h3P E d h
  · exact x53_c5 hP h3P E d h
  · exact x53_c6 hP h3P E d h

-- Section 2. The step.
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he b2 b3 b4 hf => ?_⟩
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
  have hall : ∀ d ∈ ((({296, 328, 344, 376, 536, 568, 632, 712, 776, 824, 856, 904, 1048, 1304, 1384, 1432, 1528, 1544, 1688, 1784, 1816, 1832, 1864, 1912, 2056} : Finset ℕ) ∪
      ({2104, 2168, 2216, 2536, 2648, 2824} : Finset ℕ)) ∪
      (({3064, 3176, 3272, 3352, 3544, 3592, 3704, 3832, 3896, 4024, 4184, 4376, 4568, 4856, 4904, 5128, 5384, 5608, 5752, 6008, 6056, 6152, 6296, 6568, 6616} : Finset ℕ) ∪
      ({6856, 7016, 7048, 7096, 7256, 7528, 7768, 8104, 8728, 9208, 9304, 9544, 9704, 9784, 9832, 9896, 10264, 10312, 10424, 10552, 10568, 11416, 11624, 11768, 11864} : Finset ℕ) ∪
      ({11992, 12088, 12424, 12472, 12536, 12568, 12664, 12968, 13016, 13256, 13336, 13544, 13768, 13864, 13928, 14072, 14216, 14296, 14312, 14648, 14968, 14984, 15032, 15256, 15304} : Finset ℕ) ∪
      ({15464, 15608, 15944} : Finset ℕ))) ∪
      (({16024, 16504, 16648, 16712, 16792, 17032, 17096, 17656, 17944, 18152, 18248, 18344, 18376, 18472, 18488, 18712, 18776, 18968, 19048, 19144, 19192, 19288, 19336, 19384, 19672} : Finset ℕ) ∪
      ({19736, 19784, 19816, 20248, 20312, 20392, 20408, 20728, 20968, 21416, 21464, 21496, 21592, 21752, 21832, 21928, 22024, 22216, 22312, 22328, 22408, 22552, 23032, 23272, 23336} : Finset ℕ) ∪
      ({23752, 23992, 24088, 24184, 24664, 24872, 24952, 25016, 25336, 25448, 25496, 25624, 25864, 26008, 26504, 26584, 26648, 26872, 27128, 27304, 27656, 27688, 27736, 27752, 27928} : Finset ℕ) ∪
      ({28136, 28312, 28328, 28648, 28664, 28856, 28936, 29416, 29528, 29576, 29768, 29816, 30232, 30344, 30376, 30424, 30568, 30664, 30776, 31048, 31544, 31576, 31912, 32216, 32408} : Finset ℕ) ∪
      ({32584, 32744, 33064, 33848, 33928, 34088, 34184, 34312, 34792, 35176, 35272, 35704, 35848, 36104, 36728, 36776, 36968, 37096, 37112, 37256, 37432, 37768, 37784, 37864, 38392} : Finset ℕ) ∪
      ({38408, 38648, 39448, 39496, 39752, 39784, 39896, 39992, 40184, 40648, 40792, 41176, 41336, 41672, 41864, 41896, 42088, 42184, 42472, 42632, 42664, 42776, 42808, 42824, 43096} : Finset ℕ) ∪
      ({43192, 43256, 43304, 44056, 44152, 44504, 44984, 45208, 45224} : Finset ℕ)), padicValNat 2 n % (2 * d) ≠ d :=
    fun d hd => (Finset.mem_union.mp hd).elim (hf d) (t1 d)
  have hsub : ∀ k ∈ ({37, 41, 43, 47, 67, 71, 79, 89, 97, 103, 107, 113, 131, 163, 173, 179, 191, 193, 211, 223, 227, 229, 233, 239, 257, 263, 271, 277, 317, 331, 353, 383, 397, 409, 419, 443, 449, 463, 479, 487} ∪
      {503, 523, 547, 571, 607, 613, 641, 673, 701, 719, 751, 757, 769, 787, 821, 827, 857, 877, 881, 887, 907, 941, 971, 1013, 1091, 1151, 1163, 1193, 1213, 1223, 1229, 1237, 1283, 1289, 1303, 1319, 1321, 1427, 1453, 1471} ∪
      {1483, 1499, 1511, 1553, 1559, 1567, 1571, 1583, 1621, 1627, 1657, 1667, 1693, 1721, 1733, 1741, 1759, 1777, 1787, 1789, 1831, 1871, 1873, 1879, 1907, 1913, 1933, 1951, 1993, 2003, 2063, 2081, 2089, 2099, 2129, 2137, 2207, 2243, 2269, 2281} ∪
      {2293, 2297, 2309, 2311, 2339, 2347, 2371, 2381, 2393, 2399, 2411, 2417, 2423, 2459, 2467, 2473, 2477, 2531, 2539, 2549, 2551, 2591, 2621, 2677, 2683, 2687, 2699, 2719, 2729, 2741, 2753, 2777, 2789, 2791, 2801, 2819, 2879, 2909, 2917, 2969} ∪
      {2999, 3011, 3023, 3083, 3109, 3119, 3127, 3167, 3181, 3187, 3203, 3233, 3251, 3313, 3323, 3331, 3359, 3391, 3413, 3457, 3461, 3467, 3469, 3491, 3517, 3539, 3541, 3581, 3583, 3607, 3617, 3677, 3691, 3697, 3721, 3727, 3779, 3793, 3797, 3803} ∪
      {3821, 3833, 3847, 3881, 3943, 3947, 3989, 4027, 4051, 4073, 4093, 4133, 4231, 4241, 4261, 4273, 4289, 4349, 4397, 4409, 4463, 4481, 4513, 4591, 4597, 4621, 4637, 4639, 4657, 4679, 4721, 4723, 4733, 4799, 4801, 4831, 4931, 4937, 4969, 4973} ∪
      {4987, 4999, 5023, 5081, 5099, 5147, 5167, 5209, 5233, 5237, 5261, 5273, 5309, 5329, 5333, 5347, 5351, 5353, 5387, 5399, 5407, 5413, 5507, 5519, 5563, 5623, 5651, 5653} : Finset ℕ),
      8 * k ∈ ((({296, 328, 344, 376, 536, 568, 632, 712, 776, 824, 856, 904, 1048, 1304, 1384, 1432, 1528, 1544, 1688, 1784, 1816, 1832, 1864, 1912, 2056} : Finset ℕ) ∪
      ({2104, 2168, 2216, 2536, 2648, 2824} : Finset ℕ)) ∪
      (({3064, 3176, 3272, 3352, 3544, 3592, 3704, 3832, 3896, 4024, 4184, 4376, 4568, 4856, 4904, 5128, 5384, 5608, 5752, 6008, 6056, 6152, 6296, 6568, 6616} : Finset ℕ) ∪
      ({6856, 7016, 7048, 7096, 7256, 7528, 7768, 8104, 8728, 9208, 9304, 9544, 9704, 9784, 9832, 9896, 10264, 10312, 10424, 10552, 10568, 11416, 11624, 11768, 11864} : Finset ℕ) ∪
      ({11992, 12088, 12424, 12472, 12536, 12568, 12664, 12968, 13016, 13256, 13336, 13544, 13768, 13864, 13928, 14072, 14216, 14296, 14312, 14648, 14968, 14984, 15032, 15256, 15304} : Finset ℕ) ∪
      ({15464, 15608, 15944} : Finset ℕ))) ∪
      (({16024, 16504, 16648, 16712, 16792, 17032, 17096, 17656, 17944, 18152, 18248, 18344, 18376, 18472, 18488, 18712, 18776, 18968, 19048, 19144, 19192, 19288, 19336, 19384, 19672} : Finset ℕ) ∪
      ({19736, 19784, 19816, 20248, 20312, 20392, 20408, 20728, 20968, 21416, 21464, 21496, 21592, 21752, 21832, 21928, 22024, 22216, 22312, 22328, 22408, 22552, 23032, 23272, 23336} : Finset ℕ) ∪
      ({23752, 23992, 24088, 24184, 24664, 24872, 24952, 25016, 25336, 25448, 25496, 25624, 25864, 26008, 26504, 26584, 26648, 26872, 27128, 27304, 27656, 27688, 27736, 27752, 27928} : Finset ℕ) ∪
      ({28136, 28312, 28328, 28648, 28664, 28856, 28936, 29416, 29528, 29576, 29768, 29816, 30232, 30344, 30376, 30424, 30568, 30664, 30776, 31048, 31544, 31576, 31912, 32216, 32408} : Finset ℕ) ∪
      ({32584, 32744, 33064, 33848, 33928, 34088, 34184, 34312, 34792, 35176, 35272, 35704, 35848, 36104, 36728, 36776, 36968, 37096, 37112, 37256, 37432, 37768, 37784, 37864, 38392} : Finset ℕ) ∪
      ({38408, 38648, 39448, 39496, 39752, 39784, 39896, 39992, 40184, 40648, 40792, 41176, 41336, 41672, 41864, 41896, 42088, 42184, 42472, 42632, 42664, 42776, 42808, 42824, 43096} : Finset ℕ) ∪
      ({43192, 43256, 43304, 44056, 44152, 44504, 44984, 45208, 45224} : Finset ℕ)) := by decide +kernel
  have hK : ∀ k ∈ ({37, 41, 43, 47, 67, 71, 79, 89, 97, 103, 107, 113, 131, 163, 173, 179, 191, 193, 211, 223, 227, 229, 233, 239, 257, 263, 271, 277, 317, 331, 353, 383, 397, 409, 419, 443, 449, 463, 479, 487} ∪
      {503, 523, 547, 571, 607, 613, 641, 673, 701, 719, 751, 757, 769, 787, 821, 827, 857, 877, 881, 887, 907, 941, 971, 1013, 1091, 1151, 1163, 1193, 1213, 1223, 1229, 1237, 1283, 1289, 1303, 1319, 1321, 1427, 1453, 1471} ∪
      {1483, 1499, 1511, 1553, 1559, 1567, 1571, 1583, 1621, 1627, 1657, 1667, 1693, 1721, 1733, 1741, 1759, 1777, 1787, 1789, 1831, 1871, 1873, 1879, 1907, 1913, 1933, 1951, 1993, 2003, 2063, 2081, 2089, 2099, 2129, 2137, 2207, 2243, 2269, 2281} ∪
      {2293, 2297, 2309, 2311, 2339, 2347, 2371, 2381, 2393, 2399, 2411, 2417, 2423, 2459, 2467, 2473, 2477, 2531, 2539, 2549, 2551, 2591, 2621, 2677, 2683, 2687, 2699, 2719, 2729, 2741, 2753, 2777, 2789, 2791, 2801, 2819, 2879, 2909, 2917, 2969} ∪
      {2999, 3011, 3023, 3083, 3109, 3119, 3127, 3167, 3181, 3187, 3203, 3233, 3251, 3313, 3323, 3331, 3359, 3391, 3413, 3457, 3461, 3467, 3469, 3491, 3517, 3539, 3541, 3581, 3583, 3607, 3617, 3677, 3691, 3697, 3721, 3727, 3779, 3793, 3797, 3803} ∪
      {3821, 3833, 3847, 3881, 3943, 3947, 3989, 4027, 4051, 4073, 4093, 4133, 4231, 4241, 4261, 4273, 4289, 4349, 4397, 4409, 4463, 4481, 4513, 4591, 4597, 4621, 4637, 4639, 4657, 4679, 4721, 4723, 4733, 4799, 4801, 4831, 4931, 4937, 4969, 4973} ∪
      {4987, 4999, 5023, 5081, 5099, 5147, 5167, 5209, 5233, 5237, 5261, 5273, 5309, 5329, 5333, 5347, 5351, 5353, 5387, 5399, 5407, 5413, 5507, 5519, 5563, 5623, 5651, 5653} : Finset ℕ),
      padicValNat 2 n % (16 * k) ≠ 8 * k := fun k hk => by
    have := hall _ (hsub k hk)
    rwa [show 2 * (8 * k) = 16 * k by ring] at this
  by_cases hc : padicValNat 2 n % 848 = 424
  · exact (h1 n h hiff he b2 b3 b4 hc hK).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 b4 hc hK).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
