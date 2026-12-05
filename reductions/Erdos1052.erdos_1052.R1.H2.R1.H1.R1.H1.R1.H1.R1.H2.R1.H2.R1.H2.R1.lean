import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 7, a = padicValNat 2 n >= 262, a = 4 mod 8, and a avoids the classes excluded there)
-- by whether a = padicValNat 2 n is an odd multiple of 292 (the smallest class d = 4 mod 8 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^7 + 1) prod (p + 1) = 2^(a+1) 3^7 prod p over the simple primes p.
-- Since a = 4 mod 8, only classes d = 4 mod 8 matter. Writing d = 4k, the parent's list of excluded d
-- becomes the list of k in the hypotheses below (a mod 8k <> 4k), which leaves room for the new classes.
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   x53_sieve: a is no odd multiple of any of 67 new values d = 4 mod 8, 16004 <= d <= 24268,
--   none of them an odd multiple of a class excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^7 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in more than 7 factors of 3 on the left (15), a prime with two sources (23), a prime dividing both 2^d+1 and some p+1 (8), a square dividing some p+1 (20), a prime dividing both 3^7+1 and some p+1 (1).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the parent's list and the new classes give every k listed (checked by decide +kernel), then the case split.
--
-- H1 (OPEN): a mod 584 = 292.   H2 (OPEN): a mod 584 <> 292.
-- Both keep all parent conditions (the parent's list in the shorter form) and add the new classes.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1 hiding H1 H2 H3 main

-- H1: a is bounded when a mod 584 = 292.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n →
    padicValNat 2 n % 8 = 4 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 584 = 292 →
    (∀ k ∈ ({67, 71, 79, 97, 103, 107, 109, 113, 127, 137, 151, 157, 163, 181, 197, 223, 227, 233, 269, 271, 293, 331, 347, 349, 367, 373, 401, 409, 439, 449, 461, 467, 547, 571, 577, 587, 593, 599, 607, 617} ∪
      {631, 641, 643, 653, 659, 661, 673, 691, 727, 733, 743, 757, 769, 773, 811, 821, 823, 829, 853, 857, 907, 911, 937, 1021, 1033, 1051, 1087, 1091, 1093, 1103, 1109, 1123, 1129, 1171, 1217, 1231, 1249, 1259, 1277, 1279} ∪
      {1297, 1301, 1303, 1319, 1327, 1373, 1381, 1429, 1433, 1451, 1459, 1483, 1487, 1499, 1531, 1567, 1597, 1601, 1607, 1663, 1669, 1721, 1733, 1777, 1783, 1831, 1861, 1879, 1889, 1949, 1951, 1973, 1979, 1987, 1997, 1999, 2053, 2069, 2081, 2083} ∪
      {2099, 2113, 2131, 2153, 2161, 2203, 2213, 2267, 2281, 2293, 2347, 2393, 2423, 2437, 2447, 2473, 2477, 2503, 2521, 2543, 2551, 2557, 2633, 2647, 2671, 2683, 2699, 2719, 2729, 2731, 2789, 2791, 2797, 2819, 2879, 2887, 2903, 2909, 2917, 2953} ∪
      {3001, 3011, 3019, 3037, 3089, 3121, 3167, 3181, 3187, 3217, 3251, 3301, 3307, 3329, 3361, 3371, 3391, 3449, 3463, 3499, 3517, 3527, 3557, 3571, 3607, 3613, 3631, 3691, 3701, 3709, 3719, 3733, 3769, 3823, 3847, 3851, 3863, 3907, 3923, 3931} ∪
      {3943, 4001, 4003, 4007, 4013, 4027, 4049, 4073, 4093, 4111, 4133, 4153, 4157, 4201, 4211, 4229, 4243, 4271, 4357, 4363, 4373, 4391, 4441, 4447, 4451, 4457, 4523, 4547, 4591, 4597, 4643, 4729, 4759, 4817, 4861, 4889, 4931, 4951, 4967, 4969} ∪
      {5023, 5113, 5119, 5209, 5231, 5273, 5323, 5333, 5407, 5437, 5483, 5501, 5581, 5653, 5657, 5683, 5689, 5693, 5701, 5711, 5783, 5849, 5857, 5861, 5881, 5953, 6037, 6067} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k) →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 584 <> 292.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n →
    padicValNat 2 n % 8 = 4 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 584 ≠ 292 →
    (∀ k ∈ ({67, 71, 79, 97, 103, 107, 109, 113, 127, 137, 151, 157, 163, 181, 197, 223, 227, 233, 269, 271, 293, 331, 347, 349, 367, 373, 401, 409, 439, 449, 461, 467, 547, 571, 577, 587, 593, 599, 607, 617} ∪
      {631, 641, 643, 653, 659, 661, 673, 691, 727, 733, 743, 757, 769, 773, 811, 821, 823, 829, 853, 857, 907, 911, 937, 1021, 1033, 1051, 1087, 1091, 1093, 1103, 1109, 1123, 1129, 1171, 1217, 1231, 1249, 1259, 1277, 1279} ∪
      {1297, 1301, 1303, 1319, 1327, 1373, 1381, 1429, 1433, 1451, 1459, 1483, 1487, 1499, 1531, 1567, 1597, 1601, 1607, 1663, 1669, 1721, 1733, 1777, 1783, 1831, 1861, 1879, 1889, 1949, 1951, 1973, 1979, 1987, 1997, 1999, 2053, 2069, 2081, 2083} ∪
      {2099, 2113, 2131, 2153, 2161, 2203, 2213, 2267, 2281, 2293, 2347, 2393, 2423, 2437, 2447, 2473, 2477, 2503, 2521, 2543, 2551, 2557, 2633, 2647, 2671, 2683, 2699, 2719, 2729, 2731, 2789, 2791, 2797, 2819, 2879, 2887, 2903, 2909, 2917, 2953} ∪
      {3001, 3011, 3019, 3037, 3089, 3121, 3167, 3181, 3187, 3217, 3251, 3301, 3307, 3329, 3361, 3371, 3391, 3449, 3463, 3499, 3517, 3527, 3557, 3571, 3607, 3613, 3631, 3691, 3701, 3709, 3719, 3733, 3769, 3823, 3847, 3851, 3863, 3907, 3923, 3931} ∪
      {3943, 4001, 4003, 4007, 4013, 4027, 4049, 4073, 4093, 4111, 4133, 4153, 4157, 4201, 4211, 4229, 4243, 4271, 4357, 4363, 4373, 4391, 4441, 4447, 4451, 4457, 4523, 4547, 4591, 4597, 4643, 4729, 4759, 4817, 4861, 4889, 4931, 4951, 4967, 4969} ∪
      {5023, 5113, 5119, 5209, 5231, 5273, 5323, 5333, 5407, 5437, 5483, 5501, 5581, 5653, 5657, 5683, 5689, 5693, 5701, 5711, 5783, 5849, 5857, 5861, 5881, 5953, 6037, 6067} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k) →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem x53_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({16004, 16012, 16028, 16052, 16108, 16196, 16292, 16372, 16444, 16532, 16612, 16628, 16804, 16844, 16916, 16972, 17084, 17428, 17452, 17492, 17564, 17764, 17788, 17804, 17828} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16004) h  -- d = 16004: 3^8 | (2^16004+1) prod (p+1), p in {17, 128033, 137, 593}
    rw [show (2:ℕ) ^ 16004 = (2 ^ 200) ^ 80 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g128033 : 128033 ∈ P := S2 128033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 128033 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g2371 : 2371 ∈ P := S1 2371 (by norm_num) (by norm_num) (hnz (by norm_num)) 128033 g128033 (by norm_num)
    have g593 : 593 ∈ P := S1 593 (by norm_num) (by norm_num) (hnz (by norm_num)) 2371 g2371 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g128033 (by simp) (by norm_num : 3 ^ 3 ∣ 128033 + 1)
    have b3 := bud_cons b2 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b4 := bud_cons b3 g593 (by simp) (by norm_num : 3 ^ 3 ∣ 593 + 1)
    exact budget_kernel3 hP h3P E b4.1 ((pow_dvd_pow 3 (by norm_num)).trans b4.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16012) h  -- d = 16012: 3^8 | (2^16012+1) prod (p+1), p in {17, 19854881, 122561}
    rw [show (2:ℕ) ^ 16012 = (2 ^ 200) ^ 80 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g19854881 : 19854881 ∈ P := S2 19854881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19854881 (by norm_num))
    have g122561 : 122561 ∈ P := S1 122561 (by norm_num) (by norm_num) (hnz (by norm_num)) 19854881 g19854881 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g19854881 (by simp) (by norm_num : 3 ^ 4 ∣ 19854881 + 1)
    have b3 := bud_cons b2 g122561 (by simp) (by norm_num : 3 ^ 2 ∣ 122561 + 1)
    exact budget_kernel3 hP h3P E b3.1 ((pow_dvd_pow 3 (by norm_num)).trans b3.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16028) h  -- d = 16028: 5 | 577009+1, 229+1
    rw [show (2:ℕ) ^ 16028 = (2 ^ 200) ^ 80 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1154017 : 1154017 ∈ P := S2 1154017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1154017 (by norm_num))
    have g577009 : 577009 ∈ P := S1 577009 (by norm_num) (by norm_num) (hnz (by norm_num)) 1154017 g1154017 (by norm_num)
    have g8243 : 8243 ∈ P := S1 8243 (by norm_num) (by norm_num) (hnz (by norm_num)) 577009 g577009 (by norm_num)
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 8243 g8243 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 577009 g577009 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16052) h  -- d = 16052: 3^8 | (2^16052+1) prod (p+1), p in {17, 37882721, 6313787, 137}
    rw [show (2:ℕ) ^ 16052 = (2 ^ 200) ^ 80 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g37882721 : 37882721 ∈ P := S2 37882721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37882721 (by norm_num))
    have g6313787 : 6313787 ∈ P := S1 6313787 (by norm_num) (by norm_num) (hnz (by norm_num)) 37882721 g37882721 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g37882721 (by simp) (by norm_num : 3 ^ 1 ∣ 37882721 + 1)
    have b3 := bud_cons b2 g6313787 (by simp) (by norm_num : 3 ^ 4 ∣ 6313787 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    exact budget_kernel3 hP h3P E b4.1 ((pow_dvd_pow 3 (by norm_num)).trans b4.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16108) h  -- d = 16108: 5^2 | 7345249+1
    rw [show (2:ℕ) ^ 16108 = (2 ^ 200) ^ 80 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7345249 : 7345249 ∈ P := S2 7345249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7345249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7345249 g7345249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16196) h  -- d = 16196: 23 | 1295681+1, 229+1
    rw [show (2:ℕ) ^ 16196 = (2 ^ 200) ^ 80 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1295681 : 1295681 ∈ P := S2 1295681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1295681 (by norm_num))
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 1295681 g1295681 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 1295681 g1295681 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16292) h  -- d = 16292: 5 | 1368529+1, 1279+1
    rw [show (2:ℕ) ^ 16292 = (2 ^ 200) ^ 81 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 81 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1368529 : 1368529 ∈ P := S2 1368529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1368529 (by norm_num))
    have g1279 : 1279 ∈ P := S1 1279 (by norm_num) (by norm_num) (hnz (by norm_num)) 1368529 g1368529 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1368529 g1368529 1279 g1279 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16372) h  -- d = 16372: 5^2 | 1496149+1
    rw [show (2:ℕ) ^ 16372 = (2 ^ 200) ^ 81 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 81 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g38899873 : 38899873 ∈ P := S2 38899873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38899873 (by norm_num))
    have g1496149 : 1496149 ∈ P := S1 1496149 (by norm_num) (by norm_num) (hnz (by norm_num)) 38899873 g38899873 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1496149 g1496149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16444) h  -- d = 16444: 5 | 855089+1, 19+1
    rw [show (2:ℕ) ^ 16444 = (2 ^ 200) ^ 82 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 82 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g855089 : 855089 ∈ P := S2 855089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 855089 (by norm_num))
    have g65777 : 65777 ∈ P := S2 65777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 65777 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 65777 g65777 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 855089 g855089 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16532) h  -- d = 16532: 3^8 | (2^16532+1) prod (p+1), p in {17, 330641, 137, 23}
    rw [show (2:ℕ) ^ 16532 = (2 ^ 200) ^ 82 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 82 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g330641 : 330641 ∈ P := S2 330641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 330641 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g330641 (by simp) (by norm_num : 3 ^ 4 ∣ 330641 + 1)
    have b3 := bud_cons b2 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b4 := bud_cons b3 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    exact budget_kernel3 hP h3P E b4.1 ((pow_dvd_pow 3 (by norm_num)).trans b4.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16612) h  -- d = 16612: 5^2 | 66449+1
    rw [show (2:ℕ) ^ 16612 = (2 ^ 200) ^ 83 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 83 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g66449 : 66449 ∈ P := S2 66449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 66449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 66449 g66449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16628) h  -- d = 16628: 43 | 332561+1, 1289+1
    rw [show (2:ℕ) ^ 16628 = (2 ^ 200) ^ 83 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 83 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g332561 : 332561 ∈ P := S2 332561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 332561 (by norm_num))
    have g1289 : 1289 ∈ P := S1 1289 (by norm_num) (by norm_num) (hnz (by norm_num)) 332561 g332561 (by norm_num)
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 332561 g332561 1289 g1289 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16804) h  -- d = 16804: 5^2 | 5242849+1
    rw [show (2:ℕ) ^ 16804 = (2 ^ 200) ^ 84 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 84 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5242849 : 5242849 ∈ P := S2 5242849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5242849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5242849 g5242849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16844) h  -- d = 16844: 19 | 37+1, 607+1
    rw [show (2:ℕ) ^ 16844 = (2 ^ 200) ^ 84 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 84 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g134753 : 134753 ∈ P := S2 134753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 134753 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 134753 g134753 (by norm_num)
    have g607 : 607 ∈ P := S1 607 (by norm_num) (by norm_num) (hnz (by norm_num)) 134753 g134753 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 607 g607 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16916) h  -- d = 16916: 5 | 135329+1, 19+1
    rw [show (2:ℕ) ^ 16916 = (2 ^ 200) ^ 84 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 84 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g135329 : 135329 ∈ P := S2 135329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 135329 (by norm_num))
    have g2029921 : 2029921 ∈ P := S2 2029921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2029921 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2029921 g2029921 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 135329 g135329 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16972) h  -- d = 16972: 5 | 45259+1, 19+1
    rw [show (2:ℕ) ^ 16972 = (2 ^ 200) ^ 84 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 84 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g271553 : 271553 ∈ P := S2 271553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 271553 (by norm_num))
    have g45259 : 45259 ∈ P := S1 45259 (by norm_num) (by norm_num) (hnz (by norm_num)) 271553 g271553 (by norm_num)
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 45259 g45259 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 45259 g45259 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17084) h  -- d = 17084: 31 | 2460097+1, 39679+1
    rw [show (2:ℕ) ^ 17084 = (2 ^ 200) ^ 85 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 85 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2460097 : 2460097 ∈ P := S2 2460097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2460097 (by norm_num))
    have g39679 : 39679 ∈ P := S1 39679 (by norm_num) (by norm_num) (hnz (by norm_num)) 2460097 g2460097 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2460097 g2460097 39679 g39679 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17428) h  -- d = 17428: 5 | 739+1, 19+1
    rw [show (2:ℕ) ^ 17428 = (2 ^ 200) ^ 87 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 87 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g418273 : 418273 ∈ P := S2 418273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 418273 (by norm_num))
    have g739 : 739 ∈ P := S1 739 (by norm_num) (by norm_num) (hnz (by norm_num)) 418273 g418273 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 739 g739 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 739 g739 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17452) h  -- d = 17452: 5 | 69809+1, 179+1
    rw [show (2:ℕ) ^ 17452 = (2 ^ 200) ^ 87 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 87 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g69809 : 69809 ∈ P := S2 69809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 69809 (by norm_num))
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 69809 g69809 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 69809 g69809 179 g179 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17492) h  -- d = 17492: 3^8 | (2^17492+1) prod (p+1), p in {17, 8326193, 53, 26183, 137}
    rw [show (2:ℕ) ^ 17492 = (2 ^ 200) ^ 87 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 87 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g8326193 : 8326193 ∈ P := S2 8326193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8326193 (by norm_num))
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 8326193 g8326193 (by norm_num)
    have g26183 : 26183 ∈ P := S1 26183 (by norm_num) (by norm_num) (hnz (by norm_num)) 8326193 g8326193 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g8326193 (by simp) (by norm_num : 3 ^ 1 ∣ 8326193 + 1)
    have b3 := bud_cons b2 g53 (by simp) (by norm_num : 3 ^ 3 ∣ 53 + 1)
    have b4 := bud_cons b3 g26183 (by simp) (by norm_num : 3 ^ 1 ∣ 26183 + 1)
    have b5 := bud_cons b4 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    exact budget_kernel3 hP h3P E b5.1 ((pow_dvd_pow 3 (by norm_num)).trans b5.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17564) h  -- d = 17564: 5^2 | 499+1
    rw [show (2:ℕ) ^ 17564 = (2 ^ 200) ^ 87 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 87 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4426129 : 4426129 ∈ P := S2 4426129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4426129 (by norm_num))
    have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 4426129 g4426129 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17764) h  -- d = 17764: 17 | 2^17764+1, 271+1
    rw [show (2:ℕ) ^ 17764 = (2 ^ 200) ^ 88 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 88 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g710561 : 710561 ∈ P := S2 710561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 710561 (by norm_num))
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 710561 g710561 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 271 g271 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17788) h  -- d = 17788: 3^8 | (2^17788+1) prod (p+1), p in {17, 2205713, 52517, 137, 8753, 23, 5}
    rw [show (2:ℕ) ^ 17788 = (2 ^ 200) ^ 88 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 88 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g2205713 : 2205713 ∈ P := S2 2205713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2205713 (by norm_num))
    have g52517 : 52517 ∈ P := S1 52517 (by norm_num) (by norm_num) (hnz (by norm_num)) 2205713 g2205713 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g8753 : 8753 ∈ P := S1 8753 (by norm_num) (by norm_num) (hnz (by norm_num)) 52517 g52517 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have g1459 : 1459 ∈ P := S1 1459 (by norm_num) (by norm_num) (hnz (by norm_num)) 8753 g8753 (by norm_num)
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1459 g1459 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g2205713 (by simp) (by norm_num : 3 ^ 1 ∣ 2205713 + 1)
    have b3 := bud_cons b2 g52517 (by simp) (by norm_num : 3 ^ 1 ∣ 52517 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g8753 (by simp) (by norm_num : 3 ^ 1 ∣ 8753 + 1)
    have b6 := bud_cons b5 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    have b7 := bud_cons b6 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17804) h  -- d = 17804: 7 | 569729+1, 41+1
    rw [show (2:ℕ) ^ 17804 = (2 ^ 200) ^ 89 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 89 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g569729 : 569729 ∈ P := S2 569729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 569729 (by norm_num))
    have g142433 : 142433 ∈ P := S2 142433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 142433 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 142433 g142433 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 569729 g569729 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17828) h  -- d = 17828: 547 | 3^7+1, 122527+1
    rw [show (2:ℕ) ^ 17828 = (2 ^ 200) ^ 89 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 89 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13477969 : 13477969 ∈ P := S2 13477969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13477969 (by norm_num))
    have g122527 : 122527 ∈ P := S1 122527 (by norm_num) (by norm_num) (hnz (by norm_num)) 13477969 g13477969 (by norm_num)
    exact S8 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 122527 g122527 (by norm_num)

theorem x53_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({18092, 18188, 18364, 18388, 18572, 18916, 19036, 19268, 19444, 19556, 19724, 19804, 19868, 19876, 20092, 20452, 20476, 20836, 20924, 21092, 21292, 21332, 21628, 21748, 21932} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18092) h  -- d = 18092: 17 | 2^18092+1, 144737+1
    rw [show (2:ℕ) ^ 18092 = (2 ^ 200) ^ 90 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 90 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g144737 : 144737 ∈ P := S2 144737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 144737 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 144737 g144737 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18188) h  -- d = 18188: 5^2 | 5383649+1
    rw [show (2:ℕ) ^ 18188 = (2 ^ 200) ^ 90 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 90 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5383649 : 5383649 ∈ P := S2 5383649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5383649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5383649 g5383649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18364) h  -- d = 18364: 3^8 | (2^18364+1) prod (p+1), p in {17, 5, 22037, 137, 23, 11, 167}
    rw [show (2:ℕ) ^ 18364 = (2 ^ 200) ^ 91 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 91 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g220369 : 220369 ∈ P := S2 220369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 220369 (by norm_num))
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 220369 g220369 (by norm_num)
    have g22037 : 22037 ∈ P := S1 22037 (by norm_num) (by norm_num) (hnz (by norm_num)) 220369 g220369 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have g3673 : 3673 ∈ P := S1 3673 (by norm_num) (by norm_num) (hnz (by norm_num)) 22037 g22037 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3673 g3673 (by norm_num)
    have g167 : 167 ∈ P := S1 167 (by norm_num) (by norm_num) (hnz (by norm_num)) 3673 g3673 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b3 := bud_cons b2 g22037 (by simp) (by norm_num : 3 ^ 1 ∣ 22037 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    have b6 := bud_cons b5 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b7 := bud_cons b6 g167 (by simp) (by norm_num : 3 ^ 1 ∣ 167 + 1)
    exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18388) h  -- d = 18388: 3^8 | (2^18388+1) prod (p+1), p in {17, 131, 4211, 137}
    rw [show (2:ℕ) ^ 18388 = (2 ^ 200) ^ 91 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 91 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g1103281 : 1103281 ∈ P := S2 1103281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1103281 (by norm_num))
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 1103281 g1103281 (by norm_num)
    have g4211 : 4211 ∈ P := S1 4211 (by norm_num) (by norm_num) (hnz (by norm_num)) 1103281 g1103281 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g131 (by simp) (by norm_num : 3 ^ 1 ∣ 131 + 1)
    have b3 := bud_cons b2 g4211 (by simp) (by norm_num : 3 ^ 4 ∣ 4211 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    exact budget_kernel3 hP h3P E b4.1 ((pow_dvd_pow 3 (by norm_num)).trans b4.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18572) h  -- d = 18572: 7^2 | 13033+1
    rw [show (2:ℕ) ^ 18572 = (2 ^ 200) ^ 92 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 92 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1485761 : 1485761 ∈ P := S2 1485761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1485761 (by norm_num))
    have g13033 : 13033 ∈ P := S1 13033 (by norm_num) (by norm_num) (hnz (by norm_num)) 1485761 g1485761 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13033 g13033 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18916) h  -- d = 18916: 5^2 | 162749+1
    rw [show (2:ℕ) ^ 18916 = (2 ^ 200) ^ 94 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 94 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17251393 : 17251393 ∈ P := S2 17251393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17251393 (by norm_num))
    have g162749 : 162749 ∈ P := S1 162749 (by norm_num) (by norm_num) (hnz (by norm_num)) 17251393 g17251393 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 162749 g162749 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19036) h  -- d = 19036: 3^8 | (2^19036+1) prod (p+1), p in {17, 3045761}
    rw [show (2:ℕ) ^ 19036 = (2 ^ 200) ^ 95 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 95 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g3045761 : 3045761 ∈ P := S2 3045761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3045761 (by norm_num))
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g3045761 (by simp) (by norm_num : 3 ^ 6 ∣ 3045761 + 1)
    exact budget_kernel3 hP h3P E b2.1 ((pow_dvd_pow 3 (by norm_num)).trans b2.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19268) h  -- d = 19268: 17 | 2^19268+1, 2427769+1
    rw [show (2:ℕ) ^ 19268 = (2 ^ 200) ^ 96 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 96 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4855537 : 4855537 ∈ P := S2 4855537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4855537 (by norm_num))
    have g2427769 : 2427769 ∈ P := S1 2427769 (by norm_num) (by norm_num) (hnz (by norm_num)) 4855537 g4855537 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 2427769 g2427769 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19444) h  -- d = 19444: 3^8 | (2^19444+1) prod (p+1), p in {17, 777761, 5, 23333}
    rw [show (2:ℕ) ^ 19444 = (2 ^ 200) ^ 97 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 97 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g777761 : 777761 ∈ P := S2 777761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 777761 (by norm_num))
    have g233329 : 233329 ∈ P := S2 233329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 233329 (by norm_num))
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 233329 g233329 (by norm_num)
    have g23333 : 23333 ∈ P := S1 23333 (by norm_num) (by norm_num) (hnz (by norm_num)) 233329 g233329 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g777761 (by simp) (by norm_num : 3 ^ 4 ∣ 777761 + 1)
    have b3 := bud_cons b2 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b4 := bud_cons b3 g23333 (by simp) (by norm_num : 3 ^ 1 ∣ 23333 + 1)
    exact budget_kernel3 hP h3P E b4.1 ((pow_dvd_pow 3 (by norm_num)).trans b4.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19556) h  -- d = 19556: 5^2 | 199+1
    rw [show (2:ℕ) ^ 19556 = (2 ^ 200) ^ 97 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 97 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2737841 : 2737841 ∈ P := S2 2737841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2737841 (by norm_num))
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 2737841 g2737841 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19724) h  -- d = 19724: 17^2 | 157793+1
    rw [show (2:ℕ) ^ 19724 = (2 ^ 200) ^ 98 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 98 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g157793 : 157793 ∈ P := S2 157793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 157793 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 157793 g157793 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19804) h  -- d = 19804: 17 | 2^19804+1, 67+1
    rw [show (2:ℕ) ^ 19804 = (2 ^ 200) ^ 99 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 99 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g475297 : 475297 ∈ P := S2 475297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 475297 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 475297 g475297 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19868) h  -- d = 19868: 23 | 238417+1, 137+1
    rw [show (2:ℕ) ^ 19868 = (2 ^ 200) ^ 99 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 99 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g238417 : 238417 ∈ P := S2 238417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 238417 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 238417 g238417 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19876) h  -- d = 19876: 17 | 2^19876+1, 6519329+1
    rw [show (2:ℕ) ^ 19876 = (2 ^ 200) ^ 99 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 99 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6519329 : 6519329 ∈ P := S2 6519329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6519329 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 6519329 g6519329 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20092) h  -- d = 20092: 5 | 80369+1, 19+1
    rw [show (2:ℕ) ^ 20092 = (2 ^ 200) ^ 100 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 100 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g80369 : 80369 ∈ P := S2 80369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 80369 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 80369 g80369 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 80369 g80369 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20452) h  -- d = 20452: 7 | 13+1, 660757+1
    rw [show (2:ℕ) ^ 20452 = (2 ^ 200) ^ 102 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 102 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17179681 : 17179681 ∈ P := S2 17179681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17179681 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 17179681 g17179681 (by norm_num)
    have g660757 : 660757 ∈ P := S1 660757 (by norm_num) (by norm_num) (hnz (by norm_num)) 17179681 g17179681 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 660757 g660757 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20476) h  -- d = 20476: 5 | 573329+1, 29+1
    rw [show (2:ℕ) ^ 20476 = (2 ^ 200) ^ 102 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 102 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g573329 : 573329 ∈ P := S2 573329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 573329 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 573329 g573329 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 573329 g573329 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20836) h  -- d = 20836: 5^2 | 375049+1
    rw [show (2:ℕ) ^ 20836 = (2 ^ 200) ^ 104 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 104 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g750097 : 750097 ∈ P := S2 750097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 750097 (by norm_num))
    have g375049 : 375049 ∈ P := S1 375049 (by norm_num) (by norm_num) (hnz (by norm_num)) 750097 g750097 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 375049 g375049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20924) h  -- d = 20924: 23 | 167393+1, 137+1
    rw [show (2:ℕ) ^ 20924 = (2 ^ 200) ^ 104 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 104 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g167393 : 167393 ∈ P := S2 167393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 167393 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 167393 g167393 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21092) h  -- d = 21092: 3^8 | (2^21092+1) prod (p+1), p in {17, 12317729, 5, 53, 11}
    rw [show (2:ℕ) ^ 21092 = (2 ^ 200) ^ 105 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 105 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g12317729 : 12317729 ∈ P := S2 12317729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12317729 (by norm_num))
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12317729 g12317729 (by norm_num)
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 12317729 g12317729 (by norm_num)
    have g31638001 : 31638001 ∈ P := S2 31638001 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31638001 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 31638001 g31638001 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g12317729 (by simp) (by norm_num : 3 ^ 1 ∣ 12317729 + 1)
    have b3 := bud_cons b2 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b4 := bud_cons b3 g53 (by simp) (by norm_num : 3 ^ 3 ∣ 53 + 1)
    have b5 := bud_cons b4 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    exact budget_kernel3 hP h3P E b5.1 ((pow_dvd_pow 3 (by norm_num)).trans b5.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21292) h  -- d = 21292: 7^2 | 1362689+1
    rw [show (2:ℕ) ^ 21292 = (2 ^ 200) ^ 106 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 106 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1362689 : 1362689 ∈ P := S2 1362689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1362689 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1362689 g1362689 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21332) h  -- d = 21332: 17 | 2^21332+1, 13311169+1
    rw [show (2:ℕ) ^ 21332 = (2 ^ 200) ^ 106 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 106 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13311169 : 13311169 ∈ P := S2 13311169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13311169 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 13311169 g13311169 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21628) h  -- d = 21628: 5 | 129769+1, 19+1
    rw [show (2:ℕ) ^ 21628 = (2 ^ 200) ^ 108 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 108 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g259537 : 259537 ∈ P := S2 259537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 259537 (by norm_num))
    have g129769 : 129769 ∈ P := S1 129769 (by norm_num) (by norm_num) (hnz (by norm_num)) 259537 g259537 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 129769 g129769 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 129769 g129769 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21748) h  -- d = 21748: 3^8 | (2^21748+1) prod (p+1), p in {17, 86993, 179}
    rw [show (2:ℕ) ^ 21748 = (2 ^ 200) ^ 108 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 108 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g86993 : 86993 ∈ P := S2 86993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 86993 (by norm_num))
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 86993 g86993 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g86993 (by simp) (by norm_num : 3 ^ 5 ∣ 86993 + 1)
    have b3 := bud_cons b2 g179 (by simp) (by norm_num : 3 ^ 2 ∣ 179 + 1)
    exact budget_kernel3 hP h3P E b3.1 ((pow_dvd_pow 3 (by norm_num)).trans b3.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21932) h  -- d = 21932: 5 | 33863009+1, 29+1
    rw [show (2:ℕ) ^ 21932 = (2 ^ 200) ^ 109 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 109 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33863009 : 33863009 ∈ P := S2 33863009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33863009 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 33863009 g33863009 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 33863009 g33863009 29 g29 (by norm_num) (by norm_num)) (by norm_num)

theorem x53_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({22004, 22324, 22612, 22628, 22732, 22756, 22772, 22804, 22844, 23132, 23396, 23428, 23444, 23524, 23812, 24148, 24268} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22004) h  -- d = 22004: 3^8 | (2^22004+1) prod (p+1), p in {17, 4400801, 71, 3719, 53}
    rw [show (2:ℕ) ^ 22004 = (2 ^ 200) ^ 110 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 110 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g4400801 : 4400801 ∈ P := S2 4400801 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4400801 (by norm_num))
    have g528097 : 528097 ∈ P := S2 528097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 528097 (by norm_num))
    have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 528097 g528097 (by norm_num)
    have g3719 : 3719 ∈ P := S1 3719 (by norm_num) (by norm_num) (hnz (by norm_num)) 528097 g528097 (by norm_num)
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 4400801 g4400801 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g4400801 (by simp) (by norm_num : 3 ^ 2 ∣ 4400801 + 1)
    have b3 := bud_cons b2 g71 (by simp) (by norm_num : 3 ^ 2 ∣ 71 + 1)
    have b4 := bud_cons b3 g3719 (by simp) (by norm_num : 3 ^ 1 ∣ 3719 + 1)
    have b5 := bud_cons b4 g53 (by simp) (by norm_num : 3 ^ 3 ∣ 53 + 1)
    exact budget_kernel3 hP h3P E b5.1 ((pow_dvd_pow 3 (by norm_num)).trans b5.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22324) h  -- d = 22324: 13^2 | 26878097+1
    rw [show (2:ℕ) ^ 22324 = (2 ^ 200) ^ 111 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 111 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26878097 : 26878097 ∈ P := S2 26878097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26878097 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 26878097 g26878097 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22612) h  -- d = 22612: 3^8 | (2^22612+1) prod (p+1), p in {17, 137, 23, 5, 41, 107}
    rw [show (2:ℕ) ^ 22612 = (2 ^ 200) ^ 113 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 113 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have g29305153 : 29305153 ∈ P := S2 29305153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29305153 (by norm_num))
    have g14652577 : 14652577 ∈ P := S1 14652577 (by norm_num) (by norm_num) (hnz (by norm_num)) 29305153 g29305153 (by norm_num)
    have g7326289 : 7326289 ∈ P := S1 7326289 (by norm_num) (by norm_num) (hnz (by norm_num)) 14652577 g14652577 (by norm_num)
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7326289 g7326289 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 7326289 g7326289 (by norm_num)
    have g107 : 107 ∈ P := S1 107 (by norm_num) (by norm_num) (hnz (by norm_num)) 7326289 g7326289 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b3 := bud_cons b2 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    have b4 := bud_cons b3 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b5 := bud_cons b4 g41 (by simp) (by norm_num : 3 ^ 1 ∣ 41 + 1)
    have b6 := bud_cons b5 g107 (by simp) (by norm_num : 3 ^ 3 ∣ 107 + 1)
    exact budget_kernel3 hP h3P E b6.1 ((pow_dvd_pow 3 (by norm_num)).trans b6.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22628) h  -- d = 22628: 11^2 | 5430721+1
    rw [show (2:ℕ) ^ 22628 = (2 ^ 200) ^ 113 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 113 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10861441 : 10861441 ∈ P := S2 10861441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10861441 (by norm_num))
    have g5430721 : 5430721 ∈ P := S1 5430721 (by norm_num) (by norm_num) (hnz (by norm_num)) 10861441 g10861441 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 5430721 g5430721 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22732) h  -- d = 22732: 5^2 | 6001249+1
    rw [show (2:ℕ) ^ 22732 = (2 ^ 200) ^ 113 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 113 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6001249 : 6001249 ∈ P := S2 6001249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6001249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6001249 g6001249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22756) h  -- d = 22756: 7^2 | 587+1
    rw [show (2:ℕ) ^ 22756 = (2 ^ 200) ^ 113 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 113 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1365361 : 1365361 ∈ P := S2 1365361 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1365361 (by norm_num))
    have g587 : 587 ∈ P := S1 587 (by norm_num) (by norm_num) (hnz (by norm_num)) 1365361 g1365361 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 587 g587 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22772) h  -- d = 22772: 7^2 | 1548497+1
    rw [show (2:ℕ) ^ 22772 = (2 ^ 200) ^ 113 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 113 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1548497 : 1548497 ∈ P := S2 1548497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1548497 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1548497 g1548497 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22804) h  -- d = 22804: 5 | 839+1, 19+1
    rw [show (2:ℕ) ^ 22804 = (2 ^ 200) ^ 114 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 114 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2280401 : 2280401 ∈ P := S2 2280401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2280401 (by norm_num))
    have g839 : 839 ∈ P := S1 839 (by norm_num) (by norm_num) (hnz (by norm_num)) 2280401 g2280401 (by norm_num)
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 2280401 g2280401 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 151 g151 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 839 g839 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22844) h  -- d = 22844: 11 | 3198161+1, 43+1
    rw [show (2:ℕ) ^ 22844 = (2 ^ 200) ^ 114 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 114 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3198161 : 3198161 ∈ P := S2 3198161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3198161 (by norm_num))
    have g1031 : 1031 ∈ P := S1 1031 (by norm_num) (by norm_num) (hnz (by norm_num)) 3198161 g3198161 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 1031 g1031 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3198161 g3198161 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 23132) h  -- d = 23132: 5^2 | 149+1
    rw [show (2:ℕ) ^ 23132 = (2 ^ 200) ^ 115 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 115 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g185057 : 185057 ∈ P := S2 185057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 185057 (by norm_num))
    have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 185057 g185057 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 23396) h  -- d = 23396: 5 | 19+1, 79+1
    rw [show (2:ℕ) ^ 23396 = (2 ^ 200) ^ 116 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 116 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2152433 : 2152433 ∈ P := S2 2152433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2152433 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2152433 g2152433 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 2152433 g2152433 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 23428) h  -- d = 23428: 5^2 | 374849+1
    rw [show (2:ℕ) ^ 23428 = (2 ^ 200) ^ 117 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 117 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g374849 : 374849 ∈ P := S2 374849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 374849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 374849 g374849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 23444) h  -- d = 23444: 3^8 | (2^23444+1) prod (p+1), p in {17, 7783409, 5, 401, 647}
    rw [show (2:ℕ) ^ 23444 = (2 ^ 200) ^ 117 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 117 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g7783409 : 7783409 ∈ P := S2 7783409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7783409 (by norm_num))
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7783409 g7783409 (by norm_num)
    have g401 : 401 ∈ P := S1 401 (by norm_num) (by norm_num) (hnz (by norm_num)) 7783409 g7783409 (by norm_num)
    have g647 : 647 ∈ P := S1 647 (by norm_num) (by norm_num) (hnz (by norm_num)) 7783409 g7783409 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g7783409 (by simp) (by norm_num : 3 ^ 1 ∣ 7783409 + 1)
    have b3 := bud_cons b2 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b4 := bud_cons b3 g401 (by simp) (by norm_num : 3 ^ 1 ∣ 401 + 1)
    have b5 := bud_cons b4 g647 (by simp) (by norm_num : 3 ^ 4 ∣ 647 + 1)
    exact budget_kernel3 hP h3P E b5.1 ((pow_dvd_pow 3 (by norm_num)).trans b5.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 23524) h  -- d = 23524: 17 | 2^23524+1, 67+1
    rw [show (2:ℕ) ^ 23524 = (2 ^ 200) ^ 117 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 117 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4046129 : 4046129 ∈ P := S2 4046129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4046129 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 4046129 g4046129 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 23812) h  -- d = 23812: 5 | 2000209+1, 139+1
    rw [show (2:ℕ) ^ 23812 = (2 ^ 200) ^ 119 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 119 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2000209 : 2000209 ∈ P := S2 2000209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2000209 (by norm_num))
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 2000209 g2000209 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2000209 g2000209 139 g139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24148) h  -- d = 24148: 11^2 | 29557153+1
    rw [show (2:ℕ) ^ 24148 = (2 ^ 200) ^ 120 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 120 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g29557153 : 29557153 ∈ P := S2 29557153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29557153 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 29557153 g29557153 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24268) h  -- d = 24268: 291217 | 2^24268+1, 582433+1
    rw [show (2:ℕ) ^ 24268 = (2 ^ 200) ^ 121 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 121 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g582433 : 582433 ∈ P := S2 582433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 582433 (by norm_num))
    exact S4 291217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 291217 (by norm_num)) 582433 g582433 (by norm_num)

theorem x53_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ (({16004, 16012, 16028, 16052, 16108, 16196, 16292, 16372, 16444, 16532, 16612, 16628, 16804, 16844, 16916, 16972, 17084, 17428, 17452, 17492, 17564, 17764, 17788, 17804, 17828} : Finset ℕ) ∪
      ({18092, 18188, 18364, 18388, 18572, 18916, 19036, 19268, 19444, 19556, 19724, 19804, 19868, 19876, 20092, 20452, 20476, 20836, 20924, 21092, 21292, 21332, 21628, 21748, 21932} : Finset ℕ) ∪
      ({22004, 22324, 22612, 22628, 22732, 22756, 22772, 22804, 22844, 23132, 23396, 23428, 23444, 23524, 23812, 24148, 24268} : Finset ℕ)),
      m % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with (h | h) | h
  · exact x53_c0 hP h3P E d h
  · exact x53_c1 hP h3P E d h
  · exact x53_c2 hP h3P E d h

-- Section 2. The step.
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hall : ∀ d ∈ ((({268, 284, 316, 388, 412, 428, 436, 452, 508, 548, 604, 628, 652, 724, 788, 892, 908, 932, 1076, 1084, 1172, 1324, 1388, 1396, 1468} : Finset ℕ) ∪
      ({1492, 1604, 1636, 1756, 1796, 1844, 1868, 2188, 2284, 2308, 2348, 2372, 2396, 2428, 2468, 2524, 2564, 2572, 2612, 2636, 2644, 2692, 2764, 2908, 2932} : Finset ℕ) ∪
      ({2972} : Finset ℕ)) ∪
      (({3028, 3076, 3092, 3244, 3284, 3292, 3316, 3412, 3428, 3628, 3644, 3748, 4084, 4132, 4204, 4348, 4364, 4372, 4412, 4436, 4492, 4516, 4684, 4868, 4924} : Finset ℕ) ∪
      ({4996, 5036, 5108, 5116, 5188, 5204, 5212, 5276, 5308, 5492, 5524, 5716, 5732, 5804, 5836, 5932, 5948, 5996, 6124, 6268, 6388, 6404, 6428, 6652, 6676} : Finset ℕ) ∪
      ({6884, 6932, 7108, 7132, 7324, 7444, 7516, 7556, 7796, 7804, 7892, 7916, 7948, 7988, 7996, 8212, 8276, 8324, 8332, 8396, 8452, 8524, 8612, 8644, 8812} : Finset ℕ) ∪
      ({8852, 9068, 9124, 9172, 9388, 9572, 9692, 9748, 9788, 9892, 9908, 10012, 10084, 10172, 10204, 10228, 10532, 10588, 10684, 10732, 10796, 10876, 10916, 10924, 11156} : Finset ℕ) ∪
      ({11164, 11188, 11276, 11516, 11548, 11612, 11636, 11668, 11812, 12004, 12044, 12076, 12148, 12356, 12484, 12668, 12724, 12748, 12868, 13004, 13204, 13228, 13316, 13444, 13484} : Finset ℕ) ∪
      ({13564, 13796, 13852, 13996, 14068, 14108, 14228, 14284, 14428, 14452, 14524, 14764, 14804, 14836, 14876, 14932, 15076, 15292, 15388, 15404, 15452, 15628, 15692, 15724, 15772} : Finset ℕ))) ∪
      (({16004, 16012, 16028, 16052, 16108, 16196, 16292, 16372, 16444, 16532, 16612, 16628, 16804, 16844, 16916, 16972, 17084, 17428, 17452, 17492, 17564, 17764, 17788, 17804, 17828} : Finset ℕ) ∪
      ({18092, 18188, 18364, 18388, 18572, 18916, 19036, 19268, 19444, 19556, 19724, 19804, 19868, 19876, 20092, 20452, 20476, 20836, 20924, 21092, 21292, 21332, 21628, 21748, 21932} : Finset ℕ) ∪
      ({22004, 22324, 22612, 22628, 22732, 22756, 22772, 22804, 22844, 23132, 23396, 23428, 23444, 23524, 23812, 24148, 24268} : Finset ℕ)), padicValNat 2 n % (2 * d) ≠ d :=
    fun d hd => (Finset.mem_union.mp hd).elim (hf d) (t1 d)
  have hsub : ∀ k ∈ ({67, 71, 79, 97, 103, 107, 109, 113, 127, 137, 151, 157, 163, 181, 197, 223, 227, 233, 269, 271, 293, 331, 347, 349, 367, 373, 401, 409, 439, 449, 461, 467, 547, 571, 577, 587, 593, 599, 607, 617} ∪
      {631, 641, 643, 653, 659, 661, 673, 691, 727, 733, 743, 757, 769, 773, 811, 821, 823, 829, 853, 857, 907, 911, 937, 1021, 1033, 1051, 1087, 1091, 1093, 1103, 1109, 1123, 1129, 1171, 1217, 1231, 1249, 1259, 1277, 1279} ∪
      {1297, 1301, 1303, 1319, 1327, 1373, 1381, 1429, 1433, 1451, 1459, 1483, 1487, 1499, 1531, 1567, 1597, 1601, 1607, 1663, 1669, 1721, 1733, 1777, 1783, 1831, 1861, 1879, 1889, 1949, 1951, 1973, 1979, 1987, 1997, 1999, 2053, 2069, 2081, 2083} ∪
      {2099, 2113, 2131, 2153, 2161, 2203, 2213, 2267, 2281, 2293, 2347, 2393, 2423, 2437, 2447, 2473, 2477, 2503, 2521, 2543, 2551, 2557, 2633, 2647, 2671, 2683, 2699, 2719, 2729, 2731, 2789, 2791, 2797, 2819, 2879, 2887, 2903, 2909, 2917, 2953} ∪
      {3001, 3011, 3019, 3037, 3089, 3121, 3167, 3181, 3187, 3217, 3251, 3301, 3307, 3329, 3361, 3371, 3391, 3449, 3463, 3499, 3517, 3527, 3557, 3571, 3607, 3613, 3631, 3691, 3701, 3709, 3719, 3733, 3769, 3823, 3847, 3851, 3863, 3907, 3923, 3931} ∪
      {3943, 4001, 4003, 4007, 4013, 4027, 4049, 4073, 4093, 4111, 4133, 4153, 4157, 4201, 4211, 4229, 4243, 4271, 4357, 4363, 4373, 4391, 4441, 4447, 4451, 4457, 4523, 4547, 4591, 4597, 4643, 4729, 4759, 4817, 4861, 4889, 4931, 4951, 4967, 4969} ∪
      {5023, 5113, 5119, 5209, 5231, 5273, 5323, 5333, 5407, 5437, 5483, 5501, 5581, 5653, 5657, 5683, 5689, 5693, 5701, 5711, 5783, 5849, 5857, 5861, 5881, 5953, 6037, 6067} : Finset ℕ),
      4 * k ∈ ((({268, 284, 316, 388, 412, 428, 436, 452, 508, 548, 604, 628, 652, 724, 788, 892, 908, 932, 1076, 1084, 1172, 1324, 1388, 1396, 1468} : Finset ℕ) ∪
      ({1492, 1604, 1636, 1756, 1796, 1844, 1868, 2188, 2284, 2308, 2348, 2372, 2396, 2428, 2468, 2524, 2564, 2572, 2612, 2636, 2644, 2692, 2764, 2908, 2932} : Finset ℕ) ∪
      ({2972} : Finset ℕ)) ∪
      (({3028, 3076, 3092, 3244, 3284, 3292, 3316, 3412, 3428, 3628, 3644, 3748, 4084, 4132, 4204, 4348, 4364, 4372, 4412, 4436, 4492, 4516, 4684, 4868, 4924} : Finset ℕ) ∪
      ({4996, 5036, 5108, 5116, 5188, 5204, 5212, 5276, 5308, 5492, 5524, 5716, 5732, 5804, 5836, 5932, 5948, 5996, 6124, 6268, 6388, 6404, 6428, 6652, 6676} : Finset ℕ) ∪
      ({6884, 6932, 7108, 7132, 7324, 7444, 7516, 7556, 7796, 7804, 7892, 7916, 7948, 7988, 7996, 8212, 8276, 8324, 8332, 8396, 8452, 8524, 8612, 8644, 8812} : Finset ℕ) ∪
      ({8852, 9068, 9124, 9172, 9388, 9572, 9692, 9748, 9788, 9892, 9908, 10012, 10084, 10172, 10204, 10228, 10532, 10588, 10684, 10732, 10796, 10876, 10916, 10924, 11156} : Finset ℕ) ∪
      ({11164, 11188, 11276, 11516, 11548, 11612, 11636, 11668, 11812, 12004, 12044, 12076, 12148, 12356, 12484, 12668, 12724, 12748, 12868, 13004, 13204, 13228, 13316, 13444, 13484} : Finset ℕ) ∪
      ({13564, 13796, 13852, 13996, 14068, 14108, 14228, 14284, 14428, 14452, 14524, 14764, 14804, 14836, 14876, 14932, 15076, 15292, 15388, 15404, 15452, 15628, 15692, 15724, 15772} : Finset ℕ))) ∪
      (({16004, 16012, 16028, 16052, 16108, 16196, 16292, 16372, 16444, 16532, 16612, 16628, 16804, 16844, 16916, 16972, 17084, 17428, 17452, 17492, 17564, 17764, 17788, 17804, 17828} : Finset ℕ) ∪
      ({18092, 18188, 18364, 18388, 18572, 18916, 19036, 19268, 19444, 19556, 19724, 19804, 19868, 19876, 20092, 20452, 20476, 20836, 20924, 21092, 21292, 21332, 21628, 21748, 21932} : Finset ℕ) ∪
      ({22004, 22324, 22612, 22628, 22732, 22756, 22772, 22804, 22844, 23132, 23396, 23428, 23444, 23524, 23812, 24148, 24268} : Finset ℕ)) := by decide +kernel
  have hK : ∀ k ∈ ({67, 71, 79, 97, 103, 107, 109, 113, 127, 137, 151, 157, 163, 181, 197, 223, 227, 233, 269, 271, 293, 331, 347, 349, 367, 373, 401, 409, 439, 449, 461, 467, 547, 571, 577, 587, 593, 599, 607, 617} ∪
      {631, 641, 643, 653, 659, 661, 673, 691, 727, 733, 743, 757, 769, 773, 811, 821, 823, 829, 853, 857, 907, 911, 937, 1021, 1033, 1051, 1087, 1091, 1093, 1103, 1109, 1123, 1129, 1171, 1217, 1231, 1249, 1259, 1277, 1279} ∪
      {1297, 1301, 1303, 1319, 1327, 1373, 1381, 1429, 1433, 1451, 1459, 1483, 1487, 1499, 1531, 1567, 1597, 1601, 1607, 1663, 1669, 1721, 1733, 1777, 1783, 1831, 1861, 1879, 1889, 1949, 1951, 1973, 1979, 1987, 1997, 1999, 2053, 2069, 2081, 2083} ∪
      {2099, 2113, 2131, 2153, 2161, 2203, 2213, 2267, 2281, 2293, 2347, 2393, 2423, 2437, 2447, 2473, 2477, 2503, 2521, 2543, 2551, 2557, 2633, 2647, 2671, 2683, 2699, 2719, 2729, 2731, 2789, 2791, 2797, 2819, 2879, 2887, 2903, 2909, 2917, 2953} ∪
      {3001, 3011, 3019, 3037, 3089, 3121, 3167, 3181, 3187, 3217, 3251, 3301, 3307, 3329, 3361, 3371, 3391, 3449, 3463, 3499, 3517, 3527, 3557, 3571, 3607, 3613, 3631, 3691, 3701, 3709, 3719, 3733, 3769, 3823, 3847, 3851, 3863, 3907, 3923, 3931} ∪
      {3943, 4001, 4003, 4007, 4013, 4027, 4049, 4073, 4093, 4111, 4133, 4153, 4157, 4201, 4211, 4229, 4243, 4271, 4357, 4363, 4373, 4391, 4441, 4447, 4451, 4457, 4523, 4547, 4591, 4597, 4643, 4729, 4759, 4817, 4861, 4889, 4931, 4951, 4967, 4969} ∪
      {5023, 5113, 5119, 5209, 5231, 5273, 5323, 5333, 5407, 5437, 5483, 5501, 5581, 5653, 5657, 5683, 5689, 5693, 5701, 5711, 5783, 5849, 5857, 5861, 5881, 5953, 6037, 6067} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k := fun k hk => by
    have := hall _ (hsub k hk)
    rwa [show 2 * (4 * k) = 8 * k by ring] at this
  by_cases hc : padicValNat 2 n % 584 = 292
  · exact (h1 n h hiff he b2 b3 b4 hc hK).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 b4 hc hK).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
