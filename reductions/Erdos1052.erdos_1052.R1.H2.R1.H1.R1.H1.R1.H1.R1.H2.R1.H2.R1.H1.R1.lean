import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1
-- Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 7, a = padicValNat 2 n >= 262, a = 2 mod 4, and a avoids the classes excluded there)
-- by whether a = padicValNat 2 n is an odd multiple of 6 (the smallest class d = 2 mod 4 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^7 + 1) prod (p + 1) = 2^(a+1) 3^7 prod p over the simple primes p.
-- Since a = 2 mod 4, only classes d = 2k with k odd matter, and a is an odd multiple of 2k exactly when it is
-- an odd multiple of 2j for every divisor j of k. The hypotheses state the excluded classes by their SURVIVORS:
-- for odd k <= 6937, a mod 4k = 2k only for k in the listed set (the k with no excluded divisor). This contains
-- the parent's list (all its k are at most 6937 and not listed) and leaves room for many more classes.
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   x53_sieve: a is no odd multiple of any of 436 new values d = 2 mod 4, 4478 <= d <= 13834,
--   none of them an odd multiple of a class excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^7 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in more than 7 factors of 3 on the left (16), a prime with two sources (63), a prime dividing both 2^d+1 and some p+1 (284), a square dividing some p+1 (71), a prime dividing both 3^7+1 and some p+1 (2).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   x53_v*: a kernel computation that every odd k <= 6937 outside the survivor list has an excluded divisor.
--   main: survivor form of the conditions, then the case split.
--
-- H1 (OPEN): a mod 12 = 6.   H2 (OPEN): a mod 12 <> 6.
-- Both keep all parent conditions (the parent's list is implied by the survivor form) and add the new classes.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1 hiding H1 H2 H3 main

-- H1: a is bounded when a mod 12 = 6.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n →
    padicValNat 2 n % 4 = 2 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 12 = 6 →
    (∀ k, k ≤ 6937 → k % 2 = 1 → k ∉ ([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ) →
      padicValNat 2 n % (4 * k) ≠ 2 * k) →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 12 <> 6.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n →
    padicValNat 2 n % 4 = 2 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 12 ≠ 6 →
    (∀ k, k ≤ 6937 → k % 2 = 1 → k ∉ ([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ) →
      padicValNat 2 n % (4 * k) ≠ 2 * k) →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem x53_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([4478, 4486, 4502, 4538, 4546, 4562, 4586, 4614, 4618, 4622, 4666, 4678, 4682, 4694, 4702, 4742, 4754, 4766, 4778, 4782, 4786, 4798,
      4834, 4846, 4874] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4478) h  -- d = 4478: 5 | 2^4478+1, 29+1
    rw [show (2:ℕ) ^ 4478 = (2 ^ 200) ^ 22 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g626921 : 626921 ∈ P := S2 626921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 626921 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 626921 g626921 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 29 g29 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4486) h  -- d = 4486: 5 | 2^4486+1, 1709+1
    rw [show (2:ℕ) ^ 4486 = (2 ^ 200) ^ 22 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g71777 : 71777 ∈ P := S2 71777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 71777 (by norm_num))
    have g1709 : 1709 ∈ P := S1 1709 (by norm_num) (by norm_num) (hnz (by norm_num)) 71777 g71777 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 1709 g1709 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4502) h  -- d = 4502: 3^8 | (2^4502+1) prod (p+1), p in {5, 71, 5897, 137, 983, 23, 41}
    rw [show (2:ℕ) ^ 4502 = (2 ^ 200) ^ 22 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g837373 : 837373 ∈ P := S2 837373 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 837373 (by norm_num))
    have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 837373 g837373 (by norm_num)
    have g5897 : 5897 ∈ P := S1 5897 (by norm_num) (by norm_num) (hnz (by norm_num)) 837373 g837373 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g983 : 983 ∈ P := S1 983 (by norm_num) (by norm_num) (hnz (by norm_num)) 5897 g5897 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 983 g983 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g71 (by simp) (by norm_num : 3 ^ 2 ∣ 71 + 1)
    have b3 := bud_cons b2 g5897 (by simp) (by norm_num : 3 ^ 1 ∣ 5897 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g983 (by simp) (by norm_num : 3 ^ 1 ∣ 983 + 1)
    have b6 := bud_cons b5 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    have b7 := bud_cons b6 g41 (by simp) (by norm_num : 3 ^ 1 ∣ 41 + 1)
    exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4538) h  -- d = 4538: 5 | 2^4538+1, 10589+1
    rw [show (2:ℕ) ^ 4538 = (2 ^ 200) ^ 22 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g63533 : 63533 ∈ P := S2 63533 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 63533 (by norm_num))
    have g10589 : 10589 ∈ P := S1 10589 (by norm_num) (by norm_num) (hnz (by norm_num)) 63533 g63533 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 10589 g10589 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4546) h  -- d = 4546: 23 | 27277+1, 137+1
    rw [show (2:ℕ) ^ 4546 = (2 ^ 200) ^ 22 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27277 : 27277 ∈ P := S2 27277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27277 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 27277 g27277 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4562) h  -- d = 4562: 7 | 164233+1, 11731+1
    rw [show (2:ℕ) ^ 4562 = (2 ^ 200) ^ 22 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g164233 : 164233 ∈ P := S2 164233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 164233 (by norm_num))
    have g11731 : 11731 ∈ P := S1 11731 (by norm_num) (by norm_num) (hnz (by norm_num)) 164233 g164233 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 164233 g164233 11731 g11731 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4586) h  -- d = 4586: 5 | 2^4586+1, 139+1
    rw [show (2:ℕ) ^ 4586 = (2 ^ 200) ^ 22 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9173 : 9173 ∈ P := S2 9173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9173 (by norm_num))
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 9173 g9173 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 139 g139 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4614) h  -- d = 4614: 5 | 2^4614+1, 32307229+1
    rw [show (2:ℕ) ^ 4614 = (2 ^ 200) ^ 23 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g32307229 : 32307229 ∈ P := S2 32307229 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32307229 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 32307229 g32307229 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4618) h  -- d = 4618: 5 | 2^4618+1, 464879+1
    rw [show (2:ℕ) ^ 4618 = (2 ^ 200) ^ 23 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2789273 : 2789273 ∈ P := S2 2789273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2789273 (by norm_num))
    have g464879 : 464879 ∈ P := S1 464879 (by norm_num) (by norm_num) (hnz (by norm_num)) 2789273 g2789273 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 464879 g464879 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4622) h  -- d = 4622: 5 | 2^4622+1, 64709+1
    rw [show (2:ℕ) ^ 4622 = (2 ^ 200) ^ 23 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g64709 : 64709 ∈ P := S2 64709 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 64709 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 64709 g64709 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4666) h  -- d = 4666: 5^2 | 363949+1
    rw [show (2:ℕ) ^ 4666 = (2 ^ 200) ^ 23 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g363949 : 363949 ∈ P := S2 363949 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 363949 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 363949 g363949 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4678) h  -- d = 4678: 5 | 2^4678+1, 28069+1
    rw [show (2:ℕ) ^ 4678 = (2 ^ 200) ^ 23 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28069 : 28069 ∈ P := S2 28069 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28069 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 28069 g28069 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4682) h  -- d = 4682: 11^2 | 241+1
    rw [show (2:ℕ) ^ 4682 = (2 ^ 200) ^ 23 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1161137 : 1161137 ∈ P := S2 1161137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1161137 (by norm_num))
    have g241 : 241 ∈ P := S1 241 (by norm_num) (by norm_num) (hnz (by norm_num)) 1161137 g1161137 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 241 g241 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4694) h  -- d = 4694: 79 | 628997+1, 4337257+1
    rw [show (2:ℕ) ^ 4694 = (2 ^ 200) ^ 23 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g628997 : 628997 ∈ P := S2 628997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 628997 (by norm_num))
    have g4337257 : 4337257 ∈ P := S2 4337257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4337257 (by norm_num))
    exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 628997 g628997 4337257 g4337257 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4702) h  -- d = 4702: 5 | 2^4702+1, 253909+1
    rw [show (2:ℕ) ^ 4702 = (2 ^ 200) ^ 23 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g253909 : 253909 ∈ P := S2 253909 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 253909 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 253909 g253909 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4742) h  -- d = 4742: 5 | 2^4742+1, 493169+1
    rw [show (2:ℕ) ^ 4742 = (2 ^ 200) ^ 23 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g493169 : 493169 ∈ P := S2 493169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 493169 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 493169 g493169 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4754) h  -- d = 4754: 5 | 2^4754+1, 229+1
    rw [show (2:ℕ) ^ 4754 = (2 ^ 200) ^ 23 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g237701 : 237701 ∈ P := S2 237701 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 237701 (by norm_num))
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 237701 g237701 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 229 g229 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4766) h  -- d = 4766: 5 | 2^4766+1, 19+1
    rw [show (2:ℕ) ^ 4766 = (2 ^ 200) ^ 23 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9533 : 9533 ∈ P := S2 9533 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9533 (by norm_num))
    have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 9533 g9533 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 227 g227 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4778) h  -- d = 4778: 5 | 2^4778+1, 28669+1
    rw [show (2:ℕ) ^ 4778 = (2 ^ 200) ^ 23 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28669 : 28669 ∈ P := S2 28669 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28669 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 28669 g28669 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4782) h  -- d = 4782: 7 | 13+1, 223+1
    rw [show (2:ℕ) ^ 4782 = (2 ^ 200) ^ 23 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g86077 : 86077 ∈ P := S2 86077 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 86077 (by norm_num))
    have g223 : 223 ∈ P := S1 223 (by norm_num) (by norm_num) (hnz (by norm_num)) 86077 g86077 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 223 g223 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4786) h  -- d = 4786: 5 | 2^4786+1, 19+1
    rw [show (2:ℕ) ^ 4786 = (2 ^ 200) ^ 23 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20464937 : 20464937 ∈ P := S2 20464937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20464937 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 20464937 g20464937 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4798) h  -- d = 4798: 5 | 2^4798+1, 28789+1
    rw [show (2:ℕ) ^ 4798 = (2 ^ 200) ^ 23 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28789 : 28789 ∈ P := S2 28789 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28789 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 28789 g28789 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4834) h  -- d = 4834: 5 | 2^4834+1, 139+1
    rw [show (2:ℕ) ^ 4834 = (2 ^ 200) ^ 24 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g87013 : 87013 ∈ P := S2 87013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 87013 (by norm_num))
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 87013 g87013 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 139 g139 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4846) h  -- d = 4846: 5 | 2^4846+1, 19+1
    rw [show (2:ℕ) ^ 4846 = (2 ^ 200) ^ 24 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g174457 : 174457 ∈ P := S2 174457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 174457 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 174457 g174457 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4874) h  -- d = 4874: 5^2 | 9749+1
    rw [show (2:ℕ) ^ 4874 = (2 ^ 200) ^ 24 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9749 : 9749 ∈ P := S2 9749 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9749 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 9749 g9749 (by norm_num)

theorem x53_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([4882, 4894, 4918, 4926, 4934, 4946, 4974, 5006, 5062, 5078, 5098, 5102, 5158, 5186, 5218, 5234, 5266, 5294, 5322, 5326, 5342, 5354,
      5366, 5374, 5378] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4882) h  -- d = 4882: 5 | 2^4882+1, 19+1
    rw [show (2:ℕ) ^ 4882 = (2 ^ 200) ^ 24 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g380797 : 380797 ∈ P := S2 380797 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 380797 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 380797 g380797 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4894) h  -- d = 4894: 5 | 2^4894+1, 254489+1
    rw [show (2:ℕ) ^ 4894 = (2 ^ 200) ^ 24 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g254489 : 254489 ∈ P := S2 254489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 254489 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 254489 g254489 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4918) h  -- d = 4918: 147541 | 2^4918+1, 295081+1
    rw [show (2:ℕ) ^ 4918 = (2 ^ 200) ^ 24 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g295081 : 295081 ∈ P := S2 295081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 295081 (by norm_num))
    exact S4 147541 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 147541 (by norm_num)) 295081 g295081 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4926) h  -- d = 4926: 5 | 2^4926+1, 39409+1
    rw [show (2:ℕ) ^ 4926 = (2 ^ 200) ^ 24 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39409 : 39409 ∈ P := S2 39409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39409 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 39409 g39409 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4934) h  -- d = 4934: 11^2 | 88813+1
    rw [show (2:ℕ) ^ 4934 = (2 ^ 200) ^ 24 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g88813 : 88813 ∈ P := S2 88813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 88813 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 88813 g88813 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4946) h  -- d = 4946: 5 | 2^4946+1, 4540429+1
    rw [show (2:ℕ) ^ 4946 = (2 ^ 200) ^ 24 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4540429 : 4540429 ∈ P := S2 4540429 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4540429 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 4540429 g4540429 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4974) h  -- d = 4974: 5^2 | 9949+1
    rw [show (2:ℕ) ^ 4974 = (2 ^ 200) ^ 24 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9949 : 9949 ∈ P := S2 9949 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9949 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 9949 g9949 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5006) h  -- d = 5006: 5 | 2^5006+1, 219809+1
    rw [show (2:ℕ) ^ 5006 = (2 ^ 200) ^ 25 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4835797 : 4835797 ∈ P := S2 4835797 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4835797 (by norm_num))
    have g219809 : 219809 ∈ P := S1 219809 (by norm_num) (by norm_num) (hnz (by norm_num)) 4835797 g4835797 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 219809 g219809 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5062) h  -- d = 5062: 5^2 | 20249+1
    rw [show (2:ℕ) ^ 5062 = (2 ^ 200) ^ 25 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20249 : 20249 ∈ P := S2 20249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 20249 g20249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5078) h  -- d = 5078: 5 | 2^5078+1, 284369+1
    rw [show (2:ℕ) ^ 5078 = (2 ^ 200) ^ 25 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g284369 : 284369 ∈ P := S2 284369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 284369 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 284369 g284369 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5098) h  -- d = 5098: 13 | 103+1, 84967+1
    rw [show (2:ℕ) ^ 5098 = (2 ^ 200) ^ 25 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20393 : 20393 ∈ P := S2 20393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20393 (by norm_num))
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 20393 g20393 (by norm_num)
    have g509801 : 509801 ∈ P := S2 509801 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 509801 (by norm_num))
    have g84967 : 84967 ∈ P := S1 84967 (by norm_num) (by norm_num) (hnz (by norm_num)) 509801 g509801 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 84967 g84967 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5102) h  -- d = 5102: 5 | 2^5102+1, 530609+1
    rw [show (2:ℕ) ^ 5102 = (2 ^ 200) ^ 25 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g530609 : 530609 ∈ P := S2 530609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 530609 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 530609 g530609 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5158) h  -- d = 5158: 5^2 | 30949+1
    rw [show (2:ℕ) ^ 5158 = (2 ^ 200) ^ 25 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30949 : 30949 ∈ P := S2 30949 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30949 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 30949 g30949 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5186) h  -- d = 5186: 5 | 2^5186+1, 89+1
    rw [show (2:ℕ) ^ 5186 = (2 ^ 200) ^ 25 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19115597 : 19115597 ∈ P := S2 19115597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19115597 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 19115597 g19115597 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 89 g89 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5218) h  -- d = 5218: 7 | 13+1, 223+1
    rw [show (2:ℕ) ^ 5218 = (2 ^ 200) ^ 26 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g52181 : 52181 ∈ P := S2 52181 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 52181 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 52181 g52181 (by norm_num)
    have g223 : 223 ∈ P := S1 223 (by norm_num) (by norm_num) (hnz (by norm_num)) 52181 g52181 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 223 g223 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5234) h  -- d = 5234: 125617 | 2^5234+1, 251233+1
    rw [show (2:ℕ) ^ 5234 = (2 ^ 200) ^ 26 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g251233 : 251233 ∈ P := S2 251233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 251233 (by norm_num))
    exact S4 125617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 125617 (by norm_num)) 251233 g251233 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5266) h  -- d = 5266: 5 | 2^5266+1, 4202269+1
    rw [show (2:ℕ) ^ 5266 = (2 ^ 200) ^ 26 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4202269 : 4202269 ∈ P := S2 4202269 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4202269 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 4202269 g4202269 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5294) h  -- d = 5294: 5 | 2^5294+1, 10589+1
    rw [show (2:ℕ) ^ 5294 = (2 ^ 200) ^ 26 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10589 : 10589 ∈ P := S2 10589 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10589 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 10589 g10589 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5322) h  -- d = 5322: 3^8 | (2^5322+1) prod (p+1), p in {5, 101, 4637, 137, 17, 773}
    rw [show (2:ℕ) ^ 5322 = (2 ^ 200) ^ 26 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g936673 : 936673 ∈ P := S2 936673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 936673 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 936673 g936673 (by norm_num)
    have g4637 : 4637 ∈ P := S1 4637 (by norm_num) (by norm_num) (hnz (by norm_num)) 936673 g936673 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 101 g101 (by norm_num)
    have g773 : 773 ∈ P := S1 773 (by norm_num) (by norm_num) (hnz (by norm_num)) 4637 g4637 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g101 (by simp) (by norm_num : 3 ^ 1 ∣ 101 + 1)
    have b3 := bud_cons b2 g4637 (by simp) (by norm_num : 3 ^ 1 ∣ 4637 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b6 := bud_cons b5 g773 (by simp) (by norm_num : 3 ^ 2 ∣ 773 + 1)
    exact budget_kernel3 hP h3P E b6.1 ((pow_dvd_pow 3 (by norm_num)).trans b6.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5326) h  -- d = 5326: 5 | 2^5326+1, 95869+1
    rw [show (2:ℕ) ^ 5326 = (2 ^ 200) ^ 26 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g95869 : 95869 ∈ P := S2 95869 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 95869 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 95869 g95869 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5342) h  -- d = 5342: 5 | 2^5342+1, 419+1
    rw [show (2:ℕ) ^ 5342 = (2 ^ 200) ^ 26 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g42737 : 42737 ∈ P := S2 42737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42737 (by norm_num))
    have g419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 42737 g42737 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 419 g419 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5354) h  -- d = 5354: 5 | 2^5354+1, 10709+1
    rw [show (2:ℕ) ^ 5354 = (2 ^ 200) ^ 26 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10709 : 10709 ∈ P := S2 10709 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10709 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 10709 g10709 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5366) h  -- d = 5366: 5^2 | 30468149+1
    rw [show (2:ℕ) ^ 5366 = (2 ^ 200) ^ 26 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30468149 : 30468149 ∈ P := S2 30468149 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30468149 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 30468149 g30468149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5374) h  -- d = 5374: 5 | 2^5374+1, 9468989+1
    rw [show (2:ℕ) ^ 5374 = (2 ^ 200) ^ 26 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9468989 : 9468989 ∈ P := S2 9468989 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9468989 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 9468989 g9468989 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5378) h  -- d = 5378: 23 | 1747+1, 137+1
    rw [show (2:ℕ) ^ 5378 = (2 ^ 200) ^ 26 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g548557 : 548557 ∈ P := S2 548557 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 548557 (by norm_num))
    have g1747 : 1747 ∈ P := S1 1747 (by norm_num) (by norm_num) (hnz (by norm_num)) 548557 g548557 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 1747 g1747 137 g137 (by norm_num) (by norm_num)) (by norm_num)

theorem x53_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([5414, 5422, 5426, 5442, 5458, 5462, 5482, 5506, 5534, 5554, 5582, 5602, 5606, 5638, 5666, 5702, 5714, 5718, 5722, 5758, 5774, 5806,
      5818, 5834, 5854] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5414) h  -- d = 5414: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 5414 = (2 ^ 200) ^ 27 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g584713 : 584713 ∈ P := S2 584713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 584713 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 584713 g584713 (by norm_num)
    have g523 : 523 ∈ P := S1 523 (by norm_num) (by norm_num) (hnz (by norm_num)) 584713 g584713 (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 523 g523 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5422) h  -- d = 5422: 61^2 | 379541+1
    rw [show (2:ℕ) ^ 5422 = (2 ^ 200) ^ 27 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g379541 : 379541 ∈ P := S2 379541 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 379541 (by norm_num))
    exact S6 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 379541 g379541 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5426) h  -- d = 5426: 5 | 2^5426+1, 586009+1
    rw [show (2:ℕ) ^ 5426 = (2 ^ 200) ^ 27 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g586009 : 586009 ∈ P := S2 586009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 586009 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 586009 g586009 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5442) h  -- d = 5442: 13 | 2^5442+1, 370057+1
    rw [show (2:ℕ) ^ 5442 = (2 ^ 200) ^ 27 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g370057 : 370057 ∈ P := S2 370057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 370057 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 370057 g370057 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5458) h  -- d = 5458: 5^2 | 32749+1
    rw [show (2:ℕ) ^ 5458 = (2 ^ 200) ^ 27 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g65497 : 65497 ∈ P := S2 65497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 65497 (by norm_num))
    have g32749 : 32749 ∈ P := S1 32749 (by norm_num) (by norm_num) (hnz (by norm_num)) 65497 g65497 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 32749 g32749 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5462) h  -- d = 5462: 5 | 2^5462+1, 29+1
    rw [show (2:ℕ) ^ 5462 = (2 ^ 200) ^ 27 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g305873 : 305873 ∈ P := S2 305873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 305873 (by norm_num))
    have g16993 : 16993 ∈ P := S1 16993 (by norm_num) (by norm_num) (hnz (by norm_num)) 305873 g305873 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 16993 g16993 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 29 g29 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5482) h  -- d = 5482: 5 | 2^5482+1, 21929+1
    rw [show (2:ℕ) ^ 5482 = (2 ^ 200) ^ 27 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21929 : 21929 ∈ P := S2 21929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21929 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 21929 g21929 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5506) h  -- d = 5506: 5 | 2^5506+1, 99109+1
    rw [show (2:ℕ) ^ 5506 = (2 ^ 200) ^ 27 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g99109 : 99109 ∈ P := S2 99109 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 99109 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 99109 g99109 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5534) h  -- d = 5534: 5 | 2^5534+1, 11069+1
    rw [show (2:ℕ) ^ 5534 = (2 ^ 200) ^ 27 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11069 : 11069 ∈ P := S2 11069 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11069 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 11069 g11069 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5554) h  -- d = 5554: 5^2 | 2288249+1
    rw [show (2:ℕ) ^ 5554 = (2 ^ 200) ^ 27 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2288249 : 2288249 ∈ P := S2 2288249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2288249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2288249 g2288249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5582) h  -- d = 5582: 5 | 2^5582+1, 14647169+1
    rw [show (2:ℕ) ^ 5582 = (2 ^ 200) ^ 27 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14647169 : 14647169 ∈ P := S2 14647169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14647169 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 14647169 g14647169 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5602) h  -- d = 5602: 5 | 2^5602+1, 22409+1
    rw [show (2:ℕ) ^ 5602 = (2 ^ 200) ^ 28 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22409 : 22409 ∈ P := S2 22409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22409 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 22409 g22409 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5606) h  -- d = 5606: 5 | 2^5606+1, 89+1
    rw [show (2:ℕ) ^ 5606 = (2 ^ 200) ^ 28 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11213 : 11213 ∈ P := S2 11213 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11213 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 11213 g11213 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 89 g89 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5638) h  -- d = 5638: 11 | 131+1, 373+1
    rw [show (2:ℕ) ^ 5638 = (2 ^ 200) ^ 28 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g293177 : 293177 ∈ P := S2 293177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 293177 (by norm_num))
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 293177 g293177 (by norm_num)
    have g373 : 373 ∈ P := S1 373 (by norm_num) (by norm_num) (hnz (by norm_num)) 293177 g293177 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 373 g373 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5666) h  -- d = 5666: 5 | 2^5666+1, 45329+1
    rw [show (2:ℕ) ^ 5666 = (2 ^ 200) ^ 28 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g45329 : 45329 ∈ P := S2 45329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 45329 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 45329 g45329 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5702) h  -- d = 5702: 5 | 2^5702+1, 250889+1
    rw [show (2:ℕ) ^ 5702 = (2 ^ 200) ^ 28 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g250889 : 250889 ∈ P := S2 250889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 250889 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 250889 g250889 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5714) h  -- d = 5714: 11^2 | 1279937+1
    rw [show (2:ℕ) ^ 5714 = (2 ^ 200) ^ 28 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1279937 : 1279937 ∈ P := S2 1279937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1279937 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1279937 g1279937 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5718) h  -- d = 5718: 7 | 13+1, 11437+1
    rw [show (2:ℕ) ^ 5718 = (2 ^ 200) ^ 28 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g11437 : 11437 ∈ P := S2 11437 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11437 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 11437 g11437 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5722) h  -- d = 5722: 23 | 160217+1, 137+1
    rw [show (2:ℕ) ^ 5722 = (2 ^ 200) ^ 28 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g160217 : 160217 ∈ P := S2 160217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 160217 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 160217 g160217 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5758) h  -- d = 5758: 5 | 2^5758+1, 3834829+1
    rw [show (2:ℕ) ^ 5758 = (2 ^ 200) ^ 28 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3834829 : 3834829 ∈ P := S2 3834829 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3834829 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 3834829 g3834829 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5774) h  -- d = 5774: 5^2 | 11549+1
    rw [show (2:ℕ) ^ 5774 = (2 ^ 200) ^ 28 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11549 : 11549 ∈ P := S2 11549 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11549 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11549 g11549 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5806) h  -- d = 5806: 5 | 2^5806+1, 269+1
    rw [show (2:ℕ) ^ 5806 = (2 ^ 200) ^ 29 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g58061 : 58061 ∈ P := S2 58061 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 58061 (by norm_num))
    have g9677 : 9677 ∈ P := S1 9677 (by norm_num) (by norm_num) (hnz (by norm_num)) 58061 g58061 (by norm_num)
    have g1613 : 1613 ∈ P := S1 1613 (by norm_num) (by norm_num) (hnz (by norm_num)) 9677 g9677 (by norm_num)
    have g269 : 269 ∈ P := S1 269 (by norm_num) (by norm_num) (hnz (by norm_num)) 1613 g1613 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 269 g269 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5818) h  -- d = 5818: 5^2 | 209449+1
    rw [show (2:ℕ) ^ 5818 = (2 ^ 200) ^ 29 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g209449 : 209449 ∈ P := S2 209449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 209449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 209449 g209449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5834) h  -- d = 5834: 5 | 2^5834+1, 70009+1
    rw [show (2:ℕ) ^ 5834 = (2 ^ 200) ^ 29 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g70009 : 70009 ∈ P := S2 70009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 70009 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 70009 g70009 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5854) h  -- d = 5854: 5 | 2^5854+1, 6743809+1
    rw [show (2:ℕ) ^ 5854 = (2 ^ 200) ^ 29 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6743809 : 6743809 ∈ P := S2 6743809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6743809 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 6743809 g6743809 (by norm_num)

theorem x53_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([5862, 5878, 5898, 5906, 5914, 5926, 5938, 5998, 6002, 6046, 6074, 6098, 6122, 6126, 6134, 6158, 6178, 6218, 6234, 6238, 6242, 6274,
      6326, 6334, 6338] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5862) h  -- d = 5862: 31^2 | 117241+1
    rw [show (2:ℕ) ^ 5862 = (2 ^ 200) ^ 29 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g117241 : 117241 ∈ P := S2 117241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 117241 (by norm_num))
    exact S6 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 117241 g117241 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5878) h  -- d = 5878: 3^8 | (2^5878+1) prod (p+1), p in {5, 199853, 3701, 137, 617, 23}
    rw [show (2:ℕ) ^ 5878 = (2 ^ 200) ^ 29 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g199853 : 199853 ∈ P := S2 199853 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 199853 (by norm_num))
    have g3701 : 3701 ∈ P := S1 3701 (by norm_num) (by norm_num) (hnz (by norm_num)) 199853 g199853 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 3701 g3701 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g199853 (by simp) (by norm_num : 3 ^ 3 ∣ 199853 + 1)
    have b3 := bud_cons b2 g3701 (by simp) (by norm_num : 3 ^ 1 ∣ 3701 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g617 (by simp) (by norm_num : 3 ^ 1 ∣ 617 + 1)
    have b6 := bud_cons b5 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    exact budget_kernel3 hP h3P E b6.1 ((pow_dvd_pow 3 (by norm_num)).trans b6.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5898) h  -- d = 5898: 7 | 13+1, 251+1
    rw [show (2:ℕ) ^ 5898 = (2 ^ 200) ^ 29 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g23593 : 23593 ∈ P := S2 23593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23593 (by norm_num))
    have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 23593 g23593 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 251 g251 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5906) h  -- d = 5906: 5 | 2^5906+1, 16170629+1
    rw [show (2:ℕ) ^ 5906 = (2 ^ 200) ^ 29 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16170629 : 16170629 ∈ P := S2 16170629 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16170629 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 16170629 g16170629 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5914) h  -- d = 5914: 5 | 2^5914+1, 8054869+1
    rw [show (2:ℕ) ^ 5914 = (2 ^ 200) ^ 29 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8054869 : 8054869 ∈ P := S2 8054869 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8054869 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 8054869 g8054869 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5926) h  -- d = 5926: 5 | 2^5926+1, 106669+1
    rw [show (2:ℕ) ^ 5926 = (2 ^ 200) ^ 29 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g106669 : 106669 ∈ P := S2 106669 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 106669 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 106669 g106669 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5938) h  -- d = 5938: 5 | 2^5938+1, 95009+1
    rw [show (2:ℕ) ^ 5938 = (2 ^ 200) ^ 29 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g95009 : 95009 ∈ P := S2 95009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 95009 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 95009 g95009 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5998) h  -- d = 5998: 5 | 2^5998+1, 15510829+1
    rw [show (2:ℕ) ^ 5998 = (2 ^ 200) ^ 29 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15510829 : 15510829 ∈ P := S2 15510829 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15510829 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 15510829 g15510829 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6002) h  -- d = 6002: 3^8 | (2^6002+1) prod (p+1), p in {5, 48017, 120041, 336113}
    rw [show (2:ℕ) ^ 6002 = (2 ^ 200) ^ 30 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g48017 : 48017 ∈ P := S2 48017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48017 (by norm_num))
    have g120041 : 120041 ∈ P := S2 120041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 120041 (by norm_num))
    have g336113 : 336113 ∈ P := S2 336113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 336113 (by norm_num))
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g48017 (by simp) (by norm_num : 3 ^ 1 ∣ 48017 + 1)
    have b3 := bud_cons b2 g120041 (by simp) (by norm_num : 3 ^ 5 ∣ 120041 + 1)
    have b4 := bud_cons b3 g336113 (by simp) (by norm_num : 3 ^ 2 ∣ 336113 + 1)
    exact budget_kernel3 hP h3P E b4.1 ((pow_dvd_pow 3 (by norm_num)).trans b4.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6046) h  -- d = 6046: 5 | 2^6046+1, 290209+1
    rw [show (2:ℕ) ^ 6046 = (2 ^ 200) ^ 30 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g290209 : 290209 ∈ P := S2 290209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 290209 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 290209 g290209 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6074) h  -- d = 6074: 5^2 | 12149+1
    rw [show (2:ℕ) ^ 6074 = (2 ^ 200) ^ 30 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12149 : 12149 ∈ P := S2 12149 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12149 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12149 g12149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6098) h  -- d = 6098: 5 | 2^6098+1, 19+1
    rw [show (2:ℕ) ^ 6098 = (2 ^ 200) ^ 30 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12197 : 12197 ∈ P := S2 12197 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12197 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 12197 g12197 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6122) h  -- d = 6122: 5 | 2^6122+1, 19063909+1
    rw [show (2:ℕ) ^ 6122 = (2 ^ 200) ^ 30 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19063909 : 19063909 ∈ P := S2 19063909 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19063909 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19063909 g19063909 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6126) h  -- d = 6126: 5 | 2^6126+1, 171529+1
    rw [show (2:ℕ) ^ 6126 = (2 ^ 200) ^ 30 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g171529 : 171529 ∈ P := S2 171529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 171529 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 171529 g171529 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6134) h  -- d = 6134: 5 | 2^6134+1, 12269+1
    rw [show (2:ℕ) ^ 6134 = (2 ^ 200) ^ 30 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12269 : 12269 ∈ P := S2 12269 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12269 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 12269 g12269 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6158) h  -- d = 6158: 19^2 | 12279053+1
    rw [show (2:ℕ) ^ 6158 = (2 ^ 200) ^ 30 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12279053 : 12279053 ∈ P := S2 12279053 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12279053 (by norm_num))
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 12279053 g12279053 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6178) h  -- d = 6178: 5 | 2^6178+1, 17273689+1
    rw [show (2:ℕ) ^ 6178 = (2 ^ 200) ^ 30 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17273689 : 17273689 ∈ P := S2 17273689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17273689 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 17273689 g17273689 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6218) h  -- d = 6218: 5 | 2^6218+1, 37309+1
    rw [show (2:ℕ) ^ 6218 = (2 ^ 200) ^ 31 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g37309 : 37309 ∈ P := S2 37309 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37309 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 37309 g37309 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6234) h  -- d = 6234: 7 | 13+1, 4157+1
    rw [show (2:ℕ) ^ 6234 = (2 ^ 200) ^ 31 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g4157 : 4157 ∈ P := S2 4157 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4157 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 4157 g4157 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6238) h  -- d = 6238: 5 | 2^6238+1, 224569+1
    rw [show (2:ℕ) ^ 6238 = (2 ^ 200) ^ 31 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g224569 : 224569 ∈ P := S2 224569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 224569 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 224569 g224569 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6242) h  -- d = 6242: 5 | 2^6242+1, 2459+1
    rw [show (2:ℕ) ^ 6242 = (2 ^ 200) ^ 31 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g162293 : 162293 ∈ P := S2 162293 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 162293 (by norm_num))
    have g2459 : 2459 ∈ P := S1 2459 (by norm_num) (by norm_num) (hnz (by norm_num)) 162293 g162293 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 2459 g2459 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6274) h  -- d = 6274: 5 | 2^6274+1, 89+1
    rw [show (2:ℕ) ^ 6274 = (2 ^ 200) ^ 31 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25097 : 25097 ∈ P := S2 25097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25097 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 25097 g25097 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 89 g89 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6326) h  -- d = 6326: 5^2 | 21179449+1
    rw [show (2:ℕ) ^ 6326 = (2 ^ 200) ^ 31 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21179449 : 21179449 ∈ P := S2 21179449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21179449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 21179449 g21179449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6334) h  -- d = 6334: 5 | 2^6334+1, 266029+1
    rw [show (2:ℕ) ^ 6334 = (2 ^ 200) ^ 31 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g266029 : 266029 ∈ P := S2 266029 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 266029 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 266029 g266029 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6338) h  -- d = 6338: 5 | 2^6338+1, 19+1
    rw [show (2:ℕ) ^ 6338 = (2 ^ 200) ^ 31 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g126761 : 126761 ∈ P := S2 126761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 126761 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 126761 g126761 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)

theorem x53_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([6374, 6382, 6406, 6418, 6442, 6458, 6518, 6598, 6614, 6626, 6638, 6658, 6662, 6686, 6694, 6718, 6742, 6774, 6782, 6814, 6826, 6898,
      6914, 6922, 6926] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6374) h  -- d = 6374: 5 | 2^6374+1, 109+1
    rw [show (2:ℕ) ^ 6374 = (2 ^ 200) ^ 31 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g50993 : 50993 ∈ P := S2 50993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 50993 (by norm_num))
    have g2833 : 2833 ∈ P := S1 2833 (by norm_num) (by norm_num) (hnz (by norm_num)) 50993 g50993 (by norm_num)
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 2833 g2833 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 109 g109 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6382) h  -- d = 6382: 5 | 2^6382+1, 19+1
    rw [show (2:ℕ) ^ 6382 = (2 ^ 200) ^ 31 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1952893 : 1952893 ∈ P := S2 1952893 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1952893 (by norm_num))
    have g976447 : 976447 ∈ P := S1 976447 (by norm_num) (by norm_num) (hnz (by norm_num)) 1952893 g1952893 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 976447 g976447 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6406) h  -- d = 6406: 5^2 | 149+1
    rw [show (2:ℕ) ^ 6406 = (2 ^ 200) ^ 32 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9557753 : 9557753 ∈ P := S2 9557753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9557753 (by norm_num))
    have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 9557753 g9557753 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6418) h  -- d = 6418: 7^2 | 97+1
    rw [show (2:ℕ) ^ 6418 = (2 ^ 200) ^ 32 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g77017 : 77017 ∈ P := S2 77017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 77017 (by norm_num))
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 77017 g77017 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6442) h  -- d = 6442: 5 | 2^6442+1, 1185329+1
    rw [show (2:ℕ) ^ 6442 = (2 ^ 200) ^ 32 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1185329 : 1185329 ∈ P := S2 1185329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1185329 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 1185329 g1185329 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6458) h  -- d = 6458: 5 | 2^6458+1, 359+1
    rw [show (2:ℕ) ^ 6458 = (2 ^ 200) ^ 32 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12917 : 12917 ∈ P := S2 12917 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12917 (by norm_num))
    have g2153 : 2153 ∈ P := S1 2153 (by norm_num) (by norm_num) (hnz (by norm_num)) 12917 g12917 (by norm_num)
    have g359 : 359 ∈ P := S1 359 (by norm_num) (by norm_num) (hnz (by norm_num)) 2153 g2153 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 359 g359 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6518) h  -- d = 6518: 3^8 | (2^6518+1) prod (p+1), p in {5, 13037, 2555057, 41, 53, 11}
    rw [show (2:ℕ) ^ 6518 = (2 ^ 200) ^ 32 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g13037 : 13037 ∈ P := S2 13037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13037 (by norm_num))
    have g2555057 : 2555057 ∈ P := S2 2555057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2555057 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 13037 g13037 (by norm_num)
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 13037 g13037 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2555057 g2555057 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g13037 (by simp) (by norm_num : 3 ^ 1 ∣ 13037 + 1)
    have b3 := bud_cons b2 g2555057 (by simp) (by norm_num : 3 ^ 1 ∣ 2555057 + 1)
    have b4 := bud_cons b3 g41 (by simp) (by norm_num : 3 ^ 1 ∣ 41 + 1)
    have b5 := bud_cons b4 g53 (by simp) (by norm_num : 3 ^ 3 ∣ 53 + 1)
    have b6 := bud_cons b5 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    exact budget_kernel3 hP h3P E b6.1 ((pow_dvd_pow 3 (by norm_num)).trans b6.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6598) h  -- d = 6598: 7 | 83+1, 41+1
    rw [show (2:ℕ) ^ 6598 = (2 ^ 200) ^ 32 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26393 : 26393 ∈ P := S2 26393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26393 (by norm_num))
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 26393 g26393 (by norm_num)
    have g33728977 : 33728977 ∈ P := S2 33728977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33728977 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 33728977 g33728977 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6614) h  -- d = 6614: 5 | 2^6614+1, 13229+1
    rw [show (2:ℕ) ^ 6614 = (2 ^ 200) ^ 33 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13229 : 13229 ∈ P := S2 13229 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13229 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 13229 g13229 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6626) h  -- d = 6626: 5 | 2^6626+1, 7672909+1
    rw [show (2:ℕ) ^ 6626 = (2 ^ 200) ^ 33 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7672909 : 7672909 ∈ P := S2 7672909 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7672909 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 7672909 g7672909 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6638) h  -- d = 6638: 5 | 2^6638+1, 39829+1
    rw [show (2:ℕ) ^ 6638 = (2 ^ 200) ^ 33 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39829 : 39829 ∈ P := S2 39829 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39829 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 39829 g39829 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6658) h  -- d = 6658: 7 | 3121+1, 13+1
    rw [show (2:ℕ) ^ 6658 = (2 ^ 200) ^ 33 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g199741 : 199741 ∈ P := S2 199741 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 199741 (by norm_num))
    have g99871 : 99871 ∈ P := S1 99871 (by norm_num) (by norm_num) (hnz (by norm_num)) 199741 g199741 (by norm_num)
    have g3121 : 3121 ∈ P := S1 3121 (by norm_num) (by norm_num) (hnz (by norm_num)) 99871 g99871 (by norm_num)
    have g25846357 : 25846357 ∈ P := S2 25846357 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25846357 (by norm_num))
    have g760187 : 760187 ∈ P := S1 760187 (by norm_num) (by norm_num) (hnz (by norm_num)) 25846357 g25846357 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 760187 g760187 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3121 g3121 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6662) h  -- d = 6662: 23 | 4093+1, 137+1
    rw [show (2:ℕ) ^ 6662 = (2 ^ 200) ^ 33 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1252457 : 1252457 ∈ P := S2 1252457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1252457 (by norm_num))
    have g4093 : 4093 ∈ P := S1 4093 (by norm_num) (by norm_num) (hnz (by norm_num)) 1252457 g1252457 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 4093 g4093 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6686) h  -- d = 6686: 5 | 2^6686+1, 29+1
    rw [show (2:ℕ) ^ 6686 = (2 ^ 200) ^ 33 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g80233 : 80233 ∈ P := S2 80233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 80233 (by norm_num))
    have g521 : 521 ∈ P := S1 521 (by norm_num) (by norm_num) (hnz (by norm_num)) 80233 g80233 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 521 g521 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 29 g29 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6694) h  -- d = 6694: 5 | 2^6694+1, 59+1
    rw [show (2:ℕ) ^ 6694 = (2 ^ 200) ^ 33 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g321313 : 321313 ∈ P := S2 321313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 321313 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 321313 g321313 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 59 g59 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6718) h  -- d = 6718: 5 | 2^6718+1, 16230689+1
    rw [show (2:ℕ) ^ 6718 = (2 ^ 200) ^ 33 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16230689 : 16230689 ∈ P := S2 16230689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16230689 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 16230689 g16230689 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6742) h  -- d = 6742: 5 | 2^6742+1, 59+1
    rw [show (2:ℕ) ^ 6742 = (2 ^ 200) ^ 33 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2534993 : 2534993 ∈ P := S2 2534993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2534993 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 2534993 g2534993 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 59 g59 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6774) h  -- d = 6774: 7 | 13+1, 251+1
    rw [show (2:ℕ) ^ 6774 = (2 ^ 200) ^ 33 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g4517 : 4517 ∈ P := S2 4517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4517 (by norm_num))
    have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 4517 g4517 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 251 g251 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6782) h  -- d = 6782: 7 | 1057993+1, 75571+1
    rw [show (2:ℕ) ^ 6782 = (2 ^ 200) ^ 33 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1057993 : 1057993 ∈ P := S2 1057993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1057993 (by norm_num))
    have g75571 : 75571 ∈ P := S1 75571 (by norm_num) (by norm_num) (hnz (by norm_num)) 1057993 g1057993 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1057993 g1057993 75571 g75571 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6814) h  -- d = 6814: 5 | 2^6814+1, 139+1
    rw [show (2:ℕ) ^ 6814 = (2 ^ 200) ^ 34 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g68141 : 68141 ∈ P := S2 68141 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 68141 (by norm_num))
    have g277 : 277 ∈ P := S1 277 (by norm_num) (by norm_num) (hnz (by norm_num)) 68141 g68141 (by norm_num)
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 277 g277 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 139 g139 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6826) h  -- d = 6826: 5 | 2^6826+1, 122869+1
    rw [show (2:ℕ) ^ 6826 = (2 ^ 200) ^ 34 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g122869 : 122869 ∈ P := S2 122869 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 122869 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 122869 g122869 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6898) h  -- d = 6898: 5 | 2^6898+1, 41389+1
    rw [show (2:ℕ) ^ 6898 = (2 ^ 200) ^ 34 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g41389 : 41389 ∈ P := S2 41389 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41389 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 41389 g41389 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6914) h  -- d = 6914: 5 | 2^6914+1, 13829+1
    rw [show (2:ℕ) ^ 6914 = (2 ^ 200) ^ 34 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13829 : 13829 ∈ P := S2 13829 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13829 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 13829 g13829 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6922) h  -- d = 6922: 5 | 2^6922+1, 27689+1
    rw [show (2:ℕ) ^ 6922 = (2 ^ 200) ^ 34 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27689 : 27689 ∈ P := S2 27689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27689 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 27689 g27689 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6926) h  -- d = 6926: 5^2 | 349+1
    rw [show (2:ℕ) ^ 6926 = (2 ^ 200) ^ 34 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g180077 : 180077 ∈ P := S2 180077 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 180077 (by norm_num))
    have g30013 : 30013 ∈ P := S1 30013 (by norm_num) (by norm_num) (hnz (by norm_num)) 180077 g180077 (by norm_num)
    have g349 : 349 ∈ P := S1 349 (by norm_num) (by norm_num) (hnz (by norm_num)) 30013 g30013 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 349 g349 (by norm_num)

theorem x53_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([6934, 6938, 6982, 6998, 7034, 7054, 7058, 7078, 7082, 7094, 7118, 7158, 7162, 7166, 7186, 7214, 7246, 7262, 7274, 7278, 7286, 7318,
      7382, 7394, 7402] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6934) h  -- d = 6934: 7 | 69341+1, 13+1
    rw [show (2:ℕ) ^ 6934 = (2 ^ 200) ^ 34 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g69341 : 69341 ∈ P := S2 69341 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 69341 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 69341 g69341 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 69341 g69341 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6938) h  -- d = 6938: 3^8 | (2^6938+1) prod (p+1), p in {5, 13877, 257, 137, 23, 11}
    rw [show (2:ℕ) ^ 6938 = (2 ^ 200) ^ 34 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g13877 : 13877 ∈ P := S2 13877 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13877 (by norm_num))
    have g257 : 257 ∈ P := S1 257 (by norm_num) (by norm_num) (hnz (by norm_num)) 13877 g13877 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g13877 (by simp) (by norm_num : 3 ^ 3 ∣ 13877 + 1)
    have b3 := bud_cons b2 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    have b6 := bud_cons b5 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    exact budget_kernel3 hP h3P E b6.1 ((pow_dvd_pow 3 (by norm_num)).trans b6.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6982) h  -- d = 6982: 3^8 | (2^6982+1) prod (p+1), p in {5, 69821, 431}
    rw [show (2:ℕ) ^ 6982 = (2 ^ 200) ^ 34 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g69821 : 69821 ∈ P := S2 69821 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 69821 (by norm_num))
    have g431 : 431 ∈ P := S1 431 (by norm_num) (by norm_num) (hnz (by norm_num)) 69821 g69821 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g69821 (by simp) (by norm_num : 3 ^ 4 ∣ 69821 + 1)
    have b3 := bud_cons b2 g431 (by simp) (by norm_num : 3 ^ 3 ∣ 431 + 1)
    exact budget_kernel3 hP h3P E b3.1 ((pow_dvd_pow 3 (by norm_num)).trans b3.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6998) h  -- d = 6998: 11 | 5458441+1, 38097113+1
    rw [show (2:ℕ) ^ 6998 = (2 ^ 200) ^ 34 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5458441 : 5458441 ∈ P := S2 5458441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5458441 (by norm_num))
    have g38097113 : 38097113 ∈ P := S2 38097113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38097113 (by norm_num))
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 5458441 g5458441 38097113 g38097113 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7034) h  -- d = 7034: 5 | 2^7034+1, 89+1
    rw [show (2:ℕ) ^ 7034 = (2 ^ 200) ^ 35 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1997657 : 1997657 ∈ P := S2 1997657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1997657 (by norm_num))
    have g8537 : 8537 ∈ P := S1 8537 (by norm_num) (by norm_num) (hnz (by norm_num)) 1997657 g1997657 (by norm_num)
    have g1423 : 1423 ∈ P := S1 1423 (by norm_num) (by norm_num) (hnz (by norm_num)) 8537 g8537 (by norm_num)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 1423 g1423 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 89 g89 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7054) h  -- d = 7054: 5 | 2^7054+1, 10736189+1
    rw [show (2:ℕ) ^ 7054 = (2 ^ 200) ^ 35 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10736189 : 10736189 ∈ P := S2 10736189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10736189 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 10736189 g10736189 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7058) h  -- d = 7058: 5 | 2^7058+1, 183509+1
    rw [show (2:ℕ) ^ 7058 = (2 ^ 200) ^ 35 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g183509 : 183509 ∈ P := S2 183509 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 183509 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 183509 g183509 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7078) h  -- d = 7078: 5 | 2^7078+1, 5209409+1
    rw [show (2:ℕ) ^ 7078 = (2 ^ 200) ^ 35 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5209409 : 5209409 ∈ P := S2 5209409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5209409 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 5209409 g5209409 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7082) h  -- d = 7082: 7 | 14951+1, 13+1
    rw [show (2:ℕ) ^ 7082 = (2 ^ 200) ^ 35 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g269117 : 269117 ∈ P := S2 269117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 269117 (by norm_num))
    have g14951 : 14951 ∈ P := S1 14951 (by norm_num) (by norm_num) (hnz (by norm_num)) 269117 g269117 (by norm_num)
    have g2889457 : 2889457 ∈ P := S2 2889457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2889457 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2889457 g2889457 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 14951 g14951 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7094) h  -- d = 7094: 5 | 2^7094+1, 18955169+1
    rw [show (2:ℕ) ^ 7094 = (2 ^ 200) ^ 35 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18955169 : 18955169 ∈ P := S2 18955169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18955169 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 18955169 g18955169 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7118) h  -- d = 7118: 5 | 2^7118+1, 42709+1
    rw [show (2:ℕ) ^ 7118 = (2 ^ 200) ^ 35 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g42709 : 42709 ∈ P := S2 42709 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42709 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 42709 g42709 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7158) h  -- d = 7158: 11 | 214741+1, 43+1
    rw [show (2:ℕ) ^ 7158 = (2 ^ 200) ^ 35 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g214741 : 214741 ∈ P := S2 214741 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 214741 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 214741 g214741 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 214741 g214741 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7162) h  -- d = 7162: 5^2 | 28649+1
    rw [show (2:ℕ) ^ 7162 = (2 ^ 200) ^ 35 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28649 : 28649 ∈ P := S2 28649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 28649 g28649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7166) h  -- d = 7166: 5 | 2^7166+1, 57329+1
    rw [show (2:ℕ) ^ 7166 = (2 ^ 200) ^ 35 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g57329 : 57329 ∈ P := S2 57329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 57329 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 57329 g57329 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7186) h  -- d = 7186: 5 | 2^7186+1, 1063529+1
    rw [show (2:ℕ) ^ 7186 = (2 ^ 200) ^ 35 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1063529 : 1063529 ∈ P := S2 1063529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1063529 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 1063529 g1063529 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7214) h  -- d = 7214: 5 | 2^7214+1, 302989+1
    rw [show (2:ℕ) ^ 7214 = (2 ^ 200) ^ 36 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 36 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g302989 : 302989 ∈ P := S2 302989 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 302989 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 302989 g302989 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7246) h  -- d = 7246: 5 | 2^7246+1, 39719+1
    rw [show (2:ℕ) ^ 7246 = (2 ^ 200) ^ 36 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 36 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4289633 : 4289633 ∈ P := S2 4289633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4289633 (by norm_num))
    have g238313 : 238313 ∈ P := S1 238313 (by norm_num) (by norm_num) (hnz (by norm_num)) 4289633 g4289633 (by norm_num)
    have g39719 : 39719 ∈ P := S1 39719 (by norm_num) (by norm_num) (hnz (by norm_num)) 238313 g238313 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 39719 g39719 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7262) h  -- d = 7262: 5 | 2^7262+1, 59+1
    rw [show (2:ℕ) ^ 7262 = (2 ^ 200) ^ 36 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 36 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16964033 : 16964033 ∈ P := S2 16964033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16964033 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 16964033 g16964033 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 59 g59 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7274) h  -- d = 7274: 5^2 | 14549+1
    rw [show (2:ℕ) ^ 7274 = (2 ^ 200) ^ 36 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 36 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14549 : 14549 ∈ P := S2 14549 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14549 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 14549 g14549 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7278) h  -- d = 7278: 5 | 2^7278+1, 29+1
    rw [show (2:ℕ) ^ 7278 = (2 ^ 200) ^ 36 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 36 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14557 : 14557 ∈ P := S2 14557 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14557 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 14557 g14557 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 29 g29 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7286) h  -- d = 7286: 5 | 2^7286+1, 21859+1
    rw [show (2:ℕ) ^ 7286 = (2 ^ 200) ^ 36 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 36 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43717 : 43717 ∈ P := S2 43717 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43717 (by norm_num))
    have g21859 : 21859 ∈ P := S1 21859 (by norm_num) (by norm_num) (hnz (by norm_num)) 43717 g43717 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 21859 g21859 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7318) h  -- d = 7318: 5 | 2^7318+1, 18265729+1
    rw [show (2:ℕ) ^ 7318 = (2 ^ 200) ^ 36 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 36 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18265729 : 18265729 ∈ P := S2 18265729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18265729 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 18265729 g18265729 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7382) h  -- d = 7382: 5^2 | 103349+1
    rw [show (2:ℕ) ^ 7382 = (2 ^ 200) ^ 36 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 36 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g103349 : 103349 ∈ P := S2 103349 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 103349 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 103349 g103349 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7394) h  -- d = 7394: 5 | 2^7394+1, 79+1
    rw [show (2:ℕ) ^ 7394 = (2 ^ 200) ^ 36 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 36 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g621097 : 621097 ∈ P := S2 621097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 621097 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 621097 g621097 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 79 g79 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7402) h  -- d = 7402: 547 | 3^7+1, 19896577+1
    rw [show (2:ℕ) ^ 7402 = (2 ^ 200) ^ 37 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 37 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39793153 : 39793153 ∈ P := S2 39793153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39793153 (by norm_num))
    have g19896577 : 19896577 ∈ P := S1 19896577 (by norm_num) (by norm_num) (hnz (by norm_num)) 39793153 g39793153 (by norm_num)
    exact S8 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 19896577 g19896577 (by norm_num)

theorem x53_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([7418, 7438, 7478, 7534, 7538, 7558, 7586, 7606, 7642, 7666, 7674, 7694, 7702, 7706, 7746, 7754, 7762, 7778, 7814, 7822, 7846, 7862,
      7886, 7926, 7934] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7418) h  -- d = 7418: 5 | 2^7418+1, 5756369+1
    rw [show (2:ℕ) ^ 7418 = (2 ^ 200) ^ 37 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 37 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5756369 : 5756369 ∈ P := S2 5756369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5756369 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 5756369 g5756369 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7438) h  -- d = 7438: 5 | 2^7438+1, 19+1
    rw [show (2:ℕ) ^ 7438 = (2 ^ 200) ^ 37 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 37 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g29753 : 29753 ∈ P := S2 29753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29753 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 29753 g29753 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7478) h  -- d = 7478: 3^8 | (2^7478+1) prod (p+1), p in {5, 14957, 104693, 2034017}
    rw [show (2:ℕ) ^ 7478 = (2 ^ 200) ^ 37 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 37 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g14957 : 14957 ∈ P := S2 14957 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14957 (by norm_num))
    have g104693 : 104693 ∈ P := S2 104693 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 104693 (by norm_num))
    have g2034017 : 2034017 ∈ P := S2 2034017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2034017 (by norm_num))
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g14957 (by simp) (by norm_num : 3 ^ 3 ∣ 14957 + 1)
    have b3 := bud_cons b2 g104693 (by simp) (by norm_num : 3 ^ 1 ∣ 104693 + 1)
    have b4 := bud_cons b3 g2034017 (by simp) (by norm_num : 3 ^ 3 ∣ 2034017 + 1)
    exact budget_kernel3 hP h3P E b4.1 ((pow_dvd_pow 3 (by norm_num)).trans b4.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7534) h  -- d = 7534: 7 | 13+1, 41+1
    rw [show (2:ℕ) ^ 7534 = (2 ^ 200) ^ 37 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 37 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g135613 : 135613 ∈ P := S2 135613 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 135613 (by norm_num))
    have g67807 : 67807 ∈ P := S1 67807 (by norm_num) (by norm_num) (hnz (by norm_num)) 135613 g135613 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 67807 g67807 (by norm_num)
    have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 67807 g67807 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7538) h  -- d = 7538: 5 | 2^7538+1, 12181409+1
    rw [show (2:ℕ) ^ 7538 = (2 ^ 200) ^ 37 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 37 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12181409 : 12181409 ∈ P := S2 12181409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12181409 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 12181409 g12181409 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7558) h  -- d = 7558: 5^2 | 449+1
    rw [show (2:ℕ) ^ 7558 = (2 ^ 200) ^ 37 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 37 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g90697 : 90697 ∈ P := S2 90697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 90697 (by norm_num))
    have g449 : 449 ∈ P := S1 449 (by norm_num) (by norm_num) (hnz (by norm_num)) 90697 g90697 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 449 g449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7586) h  -- d = 7586: 3^8 | (2^7586+1) prod (p+1), p in {5, 15173, 281, 137, 47, 17}
    rw [show (2:ℕ) ^ 7586 = (2 ^ 200) ^ 37 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 37 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g15173 : 15173 ∈ P := S2 15173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15173 (by norm_num))
    have g281 : 281 ∈ P := S1 281 (by norm_num) (by norm_num) (hnz (by norm_num)) 15173 g15173 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 281 g281 (by norm_num)
    have g22621453 : 22621453 ∈ P := S2 22621453 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22621453 (by norm_num))
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 22621453 g22621453 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 271 g271 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g15173 (by simp) (by norm_num : 3 ^ 3 ∣ 15173 + 1)
    have b3 := bud_cons b2 g281 (by simp) (by norm_num : 3 ^ 1 ∣ 281 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g47 (by simp) (by norm_num : 3 ^ 1 ∣ 47 + 1)
    have b6 := bud_cons b5 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    exact budget_kernel3 hP h3P E b6.1 ((pow_dvd_pow 3 (by norm_num)).trans b6.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7606) h  -- d = 7606: 5 | 2^7606+1, 365089+1
    rw [show (2:ℕ) ^ 7606 = (2 ^ 200) ^ 38 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g365089 : 365089 ∈ P := S2 365089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 365089 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 365089 g365089 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7642) h  -- d = 7642: 17 | 101+1, 271+1
    rw [show (2:ℕ) ^ 7642 = (2 ^ 200) ^ 38 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g45853 : 45853 ∈ P := S2 45853 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 45853 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 45853 g45853 (by norm_num)
    have g76421 : 76421 ∈ P := S2 76421 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 76421 (by norm_num))
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 76421 g76421 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 101 g101 271 g271 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7666) h  -- d = 7666: 67 | 20360897+1, 16883+1
    rw [show (2:ℕ) ^ 7666 = (2 ^ 200) ^ 38 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20360897 : 20360897 ∈ P := S2 20360897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20360897 (by norm_num))
    have g16883 : 16883 ∈ P := S1 16883 (by norm_num) (by norm_num) (hnz (by norm_num)) 20360897 g20360897 (by norm_num)
    exact absurd (S3 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 20360897 g20360897 16883 g16883 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7674) h  -- d = 7674: 5^2 | 15349+1
    rw [show (2:ℕ) ^ 7674 = (2 ^ 200) ^ 38 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15349 : 15349 ∈ P := S2 15349 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15349 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 15349 g15349 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7694) h  -- d = 7694: 5 | 2^7694+1, 24482309+1
    rw [show (2:ℕ) ^ 7694 = (2 ^ 200) ^ 38 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24482309 : 24482309 ∈ P := S2 24482309 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24482309 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 24482309 g24482309 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7702) h  -- d = 7702: 5 | 2^7702+1, 30809+1
    rw [show (2:ℕ) ^ 7702 = (2 ^ 200) ^ 38 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30809 : 30809 ∈ P := S2 30809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30809 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 30809 g30809 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7706) h  -- d = 7706: 5 | 2^7706+1, 29+1
    rw [show (2:ℕ) ^ 7706 = (2 ^ 200) ^ 38 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g616481 : 616481 ∈ P := S2 616481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 616481 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 616481 g616481 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 29 g29 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7746) h  -- d = 7746: 107 | 433777+1, 641+1
    rw [show (2:ℕ) ^ 7746 = (2 ^ 200) ^ 38 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g867553 : 867553 ∈ P := S2 867553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 867553 (by norm_num))
    have g433777 : 433777 ∈ P := S1 433777 (by norm_num) (by norm_num) (hnz (by norm_num)) 867553 g867553 (by norm_num)
    have g4229317 : 4229317 ∈ P := S2 4229317 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4229317 (by norm_num))
    have g641 : 641 ∈ P := S1 641 (by norm_num) (by norm_num) (hnz (by norm_num)) 4229317 g4229317 (by norm_num)
    exact absurd (S3 107 (by norm_num) (by norm_num) (hnz (by norm_num)) 433777 g433777 641 g641 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7754) h  -- d = 7754: 23 | 2207+1, 137+1
    rw [show (2:ℕ) ^ 7754 = (2 ^ 200) ^ 38 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2899997 : 2899997 ∈ P := S2 2899997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2899997 (by norm_num))
    have g2207 : 2207 ∈ P := S1 2207 (by norm_num) (by norm_num) (hnz (by norm_num)) 2899997 g2899997 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2207 g2207 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7762) h  -- d = 7762: 5 | 2^7762+1, 1893929+1
    rw [show (2:ℕ) ^ 7762 = (2 ^ 200) ^ 38 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1893929 : 1893929 ∈ P := S2 1893929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1893929 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 1893929 g1893929 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7778) h  -- d = 7778: 5^2 | 18149+1
    rw [show (2:ℕ) ^ 7778 = (2 ^ 200) ^ 38 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g108893 : 108893 ∈ P := S2 108893 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 108893 (by norm_num))
    have g18149 : 18149 ∈ P := S1 18149 (by norm_num) (by norm_num) (hnz (by norm_num)) 108893 g108893 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 18149 g18149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7814) h  -- d = 7814: 5 | 2^7814+1, 15629+1
    rw [show (2:ℕ) ^ 7814 = (2 ^ 200) ^ 39 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 39 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15629 : 15629 ∈ P := S2 15629 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15629 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 15629 g15629 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7822) h  -- d = 7822: 5 | 2^7822+1, 19+1
    rw [show (2:ℕ) ^ 7822 = (2 ^ 200) ^ 39 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 39 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2330957 : 2330957 ∈ P := S2 2330957 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2330957 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2330957 g2330957 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7846) h  -- d = 7846: 5 | 2^7846+1, 509+1
    rw [show (2:ℕ) ^ 7846 = (2 ^ 200) ^ 39 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 39 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4315301 : 4315301 ∈ P := S2 4315301 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4315301 (by norm_num))
    have g509 : 509 ∈ P := S1 509 (by norm_num) (by norm_num) (hnz (by norm_num)) 4315301 g4315301 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 509 g509 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7862) h  -- d = 7862: 5 | 2^7862+1, 29+1
    rw [show (2:ℕ) ^ 7862 = (2 ^ 200) ^ 39 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 39 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g298757 : 298757 ∈ P := S2 298757 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 298757 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 298757 g298757 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 29 g29 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7886) h  -- d = 7886: 5 | 2^7886+1, 851689+1
    rw [show (2:ℕ) ^ 7886 = (2 ^ 200) ^ 39 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 39 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g851689 : 851689 ∈ P := S2 851689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 851689 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 851689 g851689 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7926) h  -- d = 7926: 5 | 2^7926+1, 63409+1
    rw [show (2:ℕ) ^ 7926 = (2 ^ 200) ^ 39 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 39 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g63409 : 63409 ∈ P := S2 63409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 63409 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 63409 g63409 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7934) h  -- d = 7934: 3^8 | (2^7934+1) prod (p+1), p in {5, 13487801, 197, 11411, 137, 11}
    rw [show (2:ℕ) ^ 7934 = (2 ^ 200) ^ 39 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 39 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g13487801 : 13487801 ∈ P := S2 13487801 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13487801 (by norm_num))
    have g197 : 197 ∈ P := S1 197 (by norm_num) (by norm_num) (hnz (by norm_num)) 13487801 g13487801 (by norm_num)
    have g11411 : 11411 ∈ P := S1 11411 (by norm_num) (by norm_num) (hnz (by norm_num)) 13487801 g13487801 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 197 g197 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g13487801 (by simp) (by norm_num : 3 ^ 1 ∣ 13487801 + 1)
    have b3 := bud_cons b2 g197 (by simp) (by norm_num : 3 ^ 2 ∣ 197 + 1)
    have b4 := bud_cons b3 g11411 (by simp) (by norm_num : 3 ^ 2 ∣ 11411 + 1)
    have b5 := bud_cons b4 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b6 := bud_cons b5 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    exact budget_kernel3 hP h3P E b6.1 ((pow_dvd_pow 3 (by norm_num)).trans b6.2)

theorem x53_c7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([8002, 8006, 8014, 8026, 8054, 8098, 8102, 8114, 8146, 8158, 8182, 8222, 8238, 8254, 8258, 8266, 8278, 8318, 8402, 8434, 8438, 8462,
      8506, 8518, 8522] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8002) h  -- d = 8002: 5 | 2^8002+1, 4113029+1
    rw [show (2:ℕ) ^ 8002 = (2 ^ 200) ^ 40 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4113029 : 4113029 ∈ P := S2 4113029 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4113029 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 4113029 g4113029 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8006) h  -- d = 8006: 5 | 2^8006+1, 624469+1
    rw [show (2:ℕ) ^ 8006 = (2 ^ 200) ^ 40 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g624469 : 624469 ∈ P := S2 624469 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 624469 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 624469 g624469 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8014) h  -- d = 8014: 137 | 32057+1, 547+1
    rw [show (2:ℕ) ^ 8014 = (2 ^ 200) ^ 40 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g32057 : 32057 ∈ P := S2 32057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32057 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 32057 g32057 547 g547 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8026) h  -- d = 8026: 11^2 | 48157+1
    rw [show (2:ℕ) ^ 8026 = (2 ^ 200) ^ 40 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g48157 : 48157 ∈ P := S2 48157 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48157 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 48157 g48157 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8054) h  -- d = 8054: 5 | 2^8054+1, 11130629+1
    rw [show (2:ℕ) ^ 8054 = (2 ^ 200) ^ 40 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11130629 : 11130629 ∈ P := S2 11130629 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11130629 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 11130629 g11130629 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8098) h  -- d = 8098: 5 | 2^8098+1, 48589+1
    rw [show (2:ℕ) ^ 8098 = (2 ^ 200) ^ 40 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g48589 : 48589 ∈ P := S2 48589 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48589 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 48589 g48589 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8102) h  -- d = 8102: 7^2 | 41257+1
    rw [show (2:ℕ) ^ 8102 = (2 ^ 200) ^ 40 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11634473 : 11634473 ∈ P := S2 11634473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11634473 (by norm_num))
    have g41257 : 41257 ∈ P := S1 41257 (by norm_num) (by norm_num) (hnz (by norm_num)) 11634473 g11634473 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41257 g41257 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8114) h  -- d = 8114: 5 | 2^8114+1, 16229+1
    rw [show (2:ℕ) ^ 8114 = (2 ^ 200) ^ 40 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16229 : 16229 ∈ P := S2 16229 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16229 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 16229 g16229 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8146) h  -- d = 8146: 5 | 2^8146+1, 391009+1
    rw [show (2:ℕ) ^ 8146 = (2 ^ 200) ^ 40 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g391009 : 391009 ∈ P := S2 391009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 391009 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 391009 g391009 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8158) h  -- d = 8158: 7^2 | 32633+1
    rw [show (2:ℕ) ^ 8158 = (2 ^ 200) ^ 40 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g32633 : 32633 ∈ P := S2 32633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32633 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 32633 g32633 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8182) h  -- d = 8182: 5^2 | 32842549+1
    rw [show (2:ℕ) ^ 8182 = (2 ^ 200) ^ 40 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g32842549 : 32842549 ∈ P := S2 32842549 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32842549 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 32842549 g32842549 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8222) h  -- d = 8222: 13^2 | 7301137+1
    rw [show (2:ℕ) ^ 8222 = (2 ^ 200) ^ 41 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 41 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7301137 : 7301137 ∈ P := S2 7301137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7301137 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 7301137 g7301137 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8238) h  -- d = 8238: 7 | 13+1, 16477+1
    rw [show (2:ℕ) ^ 8238 = (2 ^ 200) ^ 41 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 41 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g16477 : 16477 ∈ P := S2 16477 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16477 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 16477 g16477 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8254) h  -- d = 8254: 5 | 2^8254+1, 346669+1
    rw [show (2:ℕ) ^ 8254 = (2 ^ 200) ^ 41 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 41 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g346669 : 346669 ∈ P := S2 346669 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 346669 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 346669 g346669 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8258) h  -- d = 8258: 5^2 | 49549+1
    rw [show (2:ℕ) ^ 8258 = (2 ^ 200) ^ 41 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 41 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g49549 : 49549 ∈ P := S2 49549 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 49549 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 49549 g49549 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8266) h  -- d = 8266: 5 | 2^8266+1, 479429+1
    rw [show (2:ℕ) ^ 8266 = (2 ^ 200) ^ 41 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 41 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g479429 : 479429 ∈ P := S2 479429 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 479429 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 479429 g479429 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8278) h  -- d = 8278: 5 | 2^8278+1, 4768129+1
    rw [show (2:ℕ) ^ 8278 = (2 ^ 200) ^ 41 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 41 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4768129 : 4768129 ∈ P := S2 4768129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4768129 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 4768129 g4768129 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8318) h  -- d = 8318: 13^2 | 337+1
    rw [show (2:ℕ) ^ 8318 = (2 ^ 200) ^ 41 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 41 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1164521 : 1164521 ∈ P := S2 1164521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1164521 (by norm_num))
    have g194087 : 194087 ∈ P := S1 194087 (by norm_num) (by norm_num) (hnz (by norm_num)) 1164521 g1164521 (by norm_num)
    have g8087 : 8087 ∈ P := S1 8087 (by norm_num) (by norm_num) (hnz (by norm_num)) 194087 g194087 (by norm_num)
    have g337 : 337 ∈ P := S1 337 (by norm_num) (by norm_num) (hnz (by norm_num)) 8087 g8087 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 337 g337 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8402) h  -- d = 8402: 5 | 2^8402+1, 2659+1
    rw [show (2:ℕ) ^ 8402 = (2 ^ 200) ^ 42 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4100177 : 4100177 ∈ P := S2 4100177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4100177 (by norm_num))
    have g2659 : 2659 ∈ P := S1 2659 (by norm_num) (by norm_num) (hnz (by norm_num)) 4100177 g4100177 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 2659 g2659 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8434) h  -- d = 8434: 5 | 2^8434+1, 379+1
    rw [show (2:ℕ) ^ 8434 = (2 ^ 200) ^ 42 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1265101 : 1265101 ∈ P := S2 1265101 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1265101 (by norm_num))
    have g379 : 379 ∈ P := S1 379 (by norm_num) (by norm_num) (hnz (by norm_num)) 1265101 g1265101 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 379 g379 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8438) h  -- d = 8438: 5^2 | 4618399+1
    rw [show (2:ℕ) ^ 8438 = (2 ^ 200) ^ 42 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27710393 : 27710393 ∈ P := S2 27710393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27710393 (by norm_num))
    have g4618399 : 4618399 ∈ P := S1 4618399 (by norm_num) (by norm_num) (hnz (by norm_num)) 27710393 g27710393 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4618399 g4618399 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8462) h  -- d = 8462: 5 | 2^8462+1, 479+1
    rw [show (2:ℕ) ^ 8462 = (2 ^ 200) ^ 42 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g50773 : 50773 ∈ P := S2 50773 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 50773 (by norm_num))
    have g479 : 479 ∈ P := S1 479 (by norm_num) (by norm_num) (hnz (by norm_num)) 50773 g50773 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 479 g479 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8506) h  -- d = 8506: 5 | 2^8506+1, 31189+1
    rw [show (2:ℕ) ^ 8506 = (2 ^ 200) ^ 42 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g187133 : 187133 ∈ P := S2 187133 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 187133 (by norm_num))
    have g31189 : 31189 ∈ P := S1 31189 (by norm_num) (by norm_num) (hnz (by norm_num)) 187133 g187133 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 31189 g31189 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8518) h  -- d = 8518: 5 | 2^8518+1, 51109+1
    rw [show (2:ℕ) ^ 8518 = (2 ^ 200) ^ 42 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g51109 : 51109 ∈ P := S2 51109 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 51109 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 51109 g51109 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8522) h  -- d = 8522: 7^2 | 3037+1
    rw [show (2:ℕ) ^ 8522 = (2 ^ 200) ^ 42 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2812261 : 2812261 ∈ P := S2 2812261 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2812261 (by norm_num))
    have g3037 : 3037 ∈ P := S1 3037 (by norm_num) (by norm_num) (hnz (by norm_num)) 2812261 g2812261 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3037 g3037 (by norm_num)

theorem x53_c8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([8542, 8546, 8578, 8594, 8598, 8654, 8674, 8682, 8698, 8726, 8754, 8782, 8794, 8818, 8846, 8882, 8894, 8914, 8962, 8966, 8986, 8994,
      9014, 9026, 9038] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8542) h  -- d = 8542: 137 | 4339337+1, 547+1
    rw [show (2:ℕ) ^ 8542 = (2 ^ 200) ^ 42 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4339337 : 4339337 ∈ P := S2 4339337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4339337 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 4339337 g4339337 547 g547 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8546) h  -- d = 8546: 5 | 2^8546+1, 163019+1
    rw [show (2:ℕ) ^ 8546 = (2 ^ 200) ^ 42 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17280013 : 17280013 ∈ P := S2 17280013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17280013 (by norm_num))
    have g163019 : 163019 ∈ P := S1 163019 (by norm_num) (by norm_num) (hnz (by norm_num)) 17280013 g17280013 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 163019 g163019 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8578) h  -- d = 8578: 5 | 2^8578+1, 308809+1
    rw [show (2:ℕ) ^ 8578 = (2 ^ 200) ^ 42 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g308809 : 308809 ∈ P := S2 308809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 308809 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 308809 g308809 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8594) h  -- d = 8594: 5 | 2^8594+1, 17189+1
    rw [show (2:ℕ) ^ 8594 = (2 ^ 200) ^ 42 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17189 : 17189 ∈ P := S2 17189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17189 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 17189 g17189 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8598) h  -- d = 8598: 5 | 2^8598+1, 379+1
    rw [show (2:ℕ) ^ 8598 = (2 ^ 200) ^ 42 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1478857 : 1478857 ∈ P := S2 1478857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1478857 (by norm_num))
    have g379 : 379 ∈ P := S1 379 (by norm_num) (by norm_num) (hnz (by norm_num)) 1478857 g1478857 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 379 g379 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8654) h  -- d = 8654: 5^2 | 1049+1
    rw [show (2:ℕ) ^ 8654 = (2 ^ 200) ^ 43 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 43 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g69233 : 69233 ∈ P := S2 69233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 69233 (by norm_num))
    have g1049 : 1049 ∈ P := S1 1049 (by norm_num) (by norm_num) (hnz (by norm_num)) 69233 g69233 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1049 g1049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8674) h  -- d = 8674: 5 | 2^8674+1, 104089+1
    rw [show (2:ℕ) ^ 8674 = (2 ^ 200) ^ 43 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 43 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g104089 : 104089 ∈ P := S2 104089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 104089 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 104089 g104089 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8682) h  -- d = 8682: 5 | 2^8682+1, 34729+1
    rw [show (2:ℕ) ^ 8682 = (2 ^ 200) ^ 43 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 43 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g34729 : 34729 ∈ P := S2 34729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34729 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 34729 g34729 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8698) h  -- d = 8698: 5 | 2^8698+1, 52189+1
    rw [show (2:ℕ) ^ 8698 = (2 ^ 200) ^ 43 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 43 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g52189 : 52189 ∈ P := S2 52189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 52189 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 52189 g52189 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8726) h  -- d = 8726: 5 | 2^8726+1, 210359+1
    rw [show (2:ℕ) ^ 8726 = (2 ^ 200) ^ 43 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 43 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11780101 : 11780101 ∈ P := S2 11780101 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11780101 (by norm_num))
    have g5890051 : 5890051 ∈ P := S1 5890051 (by norm_num) (by norm_num) (hnz (by norm_num)) 11780101 g11780101 (by norm_num)
    have g210359 : 210359 ∈ P := S1 210359 (by norm_num) (by norm_num) (hnz (by norm_num)) 5890051 g5890051 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 210359 g210359 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8754) h  -- d = 8754: 5 | 2^8754+1, 17509+1
    rw [show (2:ℕ) ^ 8754 = (2 ^ 200) ^ 43 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 43 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17509 : 17509 ∈ P := S2 17509 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17509 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 17509 g17509 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8782) h  -- d = 8782: 5 | 2^8782+1, 35129+1
    rw [show (2:ℕ) ^ 8782 = (2 ^ 200) ^ 43 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 43 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35129 : 35129 ∈ P := S2 35129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35129 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 35129 g35129 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8794) h  -- d = 8794: 5 | 2^8794+1, 139+1
    rw [show (2:ℕ) ^ 8794 = (2 ^ 200) ^ 43 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 43 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g263821 : 263821 ∈ P := S2 263821 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 263821 (by norm_num))
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 263821 g263821 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 139 g139 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8818) h  -- d = 8818: 5 | 2^8818+1, 8782729+1
    rw [show (2:ℕ) ^ 8818 = (2 ^ 200) ^ 44 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 44 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8782729 : 8782729 ∈ P := S2 8782729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8782729 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 8782729 g8782729 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8846) h  -- d = 8846: 5 | 2^8846+1, 70769+1
    rw [show (2:ℕ) ^ 8846 = (2 ^ 200) ^ 44 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 44 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g70769 : 70769 ∈ P := S2 70769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 70769 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 70769 g70769 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8882) h  -- d = 8882: 23 | 6021997+1, 137+1
    rw [show (2:ℕ) ^ 8882 = (2 ^ 200) ^ 44 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 44 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6021997 : 6021997 ∈ P := S2 6021997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6021997 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 6021997 g6021997 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8894) h  -- d = 8894: 5 | 2^8894+1, 17789+1
    rw [show (2:ℕ) ^ 8894 = (2 ^ 200) ^ 44 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 44 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17789 : 17789 ∈ P := S2 17789 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17789 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 17789 g17789 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8914) h  -- d = 8914: 5 | 2^8914+1, 19+1
    rw [show (2:ℕ) ^ 8914 = (2 ^ 200) ^ 44 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 44 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27045077 : 27045077 ∈ P := S2 27045077 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27045077 (by norm_num))
    have g14401 : 14401 ∈ P := S1 14401 (by norm_num) (by norm_num) (hnz (by norm_num)) 27045077 g27045077 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 14401 g14401 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8962) h  -- d = 8962: 11^2 | 268861+1
    rw [show (2:ℕ) ^ 8962 = (2 ^ 200) ^ 44 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 44 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g268861 : 268861 ∈ P := S2 268861 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 268861 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 268861 g268861 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8966) h  -- d = 8966: 5 | 2^8966+1, 1439+1
    rw [show (2:ℕ) ^ 8966 = (2 ^ 200) ^ 44 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 44 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g233117 : 233117 ∈ P := S2 233117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 233117 (by norm_num))
    have g1439 : 1439 ∈ P := S1 1439 (by norm_num) (by norm_num) (hnz (by norm_num)) 233117 g233117 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 1439 g1439 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8986) h  -- d = 8986: 5 | 2^8986+1, 431329+1
    rw [show (2:ℕ) ^ 8986 = (2 ^ 200) ^ 44 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 44 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g431329 : 431329 ∈ P := S2 431329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 431329 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 431329 g431329 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8994) h  -- d = 8994: 5 | 2^8994+1, 17989+1
    rw [show (2:ℕ) ^ 8994 = (2 ^ 200) ^ 44 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 44 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17989 : 17989 ∈ P := S2 17989 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17989 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 17989 g17989 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9014) h  -- d = 9014: 3^8 | (2^9014+1) prod (p+1), p in {5, 5534597, 101, 137, 17, 23, 11}
    rw [show (2:ℕ) ^ 9014 = (2 ^ 200) ^ 45 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g5534597 : 5534597 ∈ P := S2 5534597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5534597 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 5534597 g5534597 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 101 g101 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have g9133 : 9133 ∈ P := S1 9133 (by norm_num) (by norm_num) (hnz (by norm_num)) 5534597 g5534597 (by norm_num)
    have g4567 : 4567 ∈ P := S1 4567 (by norm_num) (by norm_num) (hnz (by norm_num)) 9133 g9133 (by norm_num)
    have g571 : 571 ∈ P := S1 571 (by norm_num) (by norm_num) (hnz (by norm_num)) 4567 g4567 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 571 g571 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g5534597 (by simp) (by norm_num : 3 ^ 1 ∣ 5534597 + 1)
    have b3 := bud_cons b2 g101 (by simp) (by norm_num : 3 ^ 1 ∣ 101 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b6 := bud_cons b5 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    have b7 := bud_cons b6 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9026) h  -- d = 9026: 7^2 | 28215277+1
    rw [show (2:ℕ) ^ 9026 = (2 ^ 200) ^ 45 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28215277 : 28215277 ∈ P := S2 28215277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28215277 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 28215277 g28215277 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9038) h  -- d = 9038: 5 | 2^9038+1, 79+1
    rw [show (2:ℕ) ^ 9038 = (2 ^ 200) ^ 45 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g668813 : 668813 ∈ P := S2 668813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 668813 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 668813 g668813 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 79 g79 (by norm_num)

theorem x53_c9 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([9046, 9098, 9134, 9138, 9166, 9182, 9186, 9274, 9278, 9286, 9294, 9298, 9318, 9346, 9354, 9358, 9382, 9406, 9442, 9446, 9458, 9502,
      9518, 9566, 9574] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9046) h  -- d = 9046: 5 | 2^9046+1, 524669+1
    rw [show (2:ℕ) ^ 9046 = (2 ^ 200) ^ 45 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g524669 : 524669 ∈ P := S2 524669 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 524669 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 524669 g524669 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9098) h  -- d = 9098: 5 | 2^9098+1, 17795689+1
    rw [show (2:ℕ) ^ 9098 = (2 ^ 200) ^ 45 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17795689 : 17795689 ∈ P := S2 17795689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17795689 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 17795689 g17795689 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9134) h  -- d = 9134: 5 | 2^9134+1, 18269+1
    rw [show (2:ℕ) ^ 9134 = (2 ^ 200) ^ 45 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18269 : 18269 ∈ P := S2 18269 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18269 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 18269 g18269 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9138) h  -- d = 9138: 5 | 2^9138+1, 100519+1
    rw [show (2:ℕ) ^ 9138 = (2 ^ 200) ^ 45 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g201037 : 201037 ∈ P := S2 201037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 201037 (by norm_num))
    have g100519 : 100519 ∈ P := S1 100519 (by norm_num) (by norm_num) (hnz (by norm_num)) 201037 g201037 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 100519 g100519 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9166) h  -- d = 9166: 5 | 2^9166+1, 8369+1
    rw [show (2:ℕ) ^ 9166 = (2 ^ 200) ^ 45 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g384973 : 384973 ∈ P := S2 384973 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 384973 (by norm_num))
    have g8369 : 8369 ∈ P := S1 8369 (by norm_num) (by norm_num) (hnz (by norm_num)) 384973 g384973 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 8369 g8369 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9182) h  -- d = 9182: 5 | 2^9182+1, 771289+1
    rw [show (2:ℕ) ^ 9182 = (2 ^ 200) ^ 45 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g771289 : 771289 ∈ P := S2 771289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 771289 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 771289 g771289 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9186) h  -- d = 9186: 7 | 13+1, 55117+1
    rw [show (2:ℕ) ^ 9186 = (2 ^ 200) ^ 45 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g55117 : 55117 ∈ P := S2 55117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55117 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 55117 g55117 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9274) h  -- d = 9274: 5 | 2^9274+1, 2986229+1
    rw [show (2:ℕ) ^ 9274 = (2 ^ 200) ^ 46 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2986229 : 2986229 ∈ P := S2 2986229 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2986229 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 2986229 g2986229 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9278) h  -- d = 9278: 5^2 | 2004049+1
    rw [show (2:ℕ) ^ 9278 = (2 ^ 200) ^ 46 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4008097 : 4008097 ∈ P := S2 4008097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4008097 (by norm_num))
    have g2004049 : 2004049 ∈ P := S1 2004049 (by norm_num) (by norm_num) (hnz (by norm_num)) 4008097 g4008097 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2004049 g2004049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9286) h  -- d = 9286: 5 | 2^9286+1, 724309+1
    rw [show (2:ℕ) ^ 9286 = (2 ^ 200) ^ 46 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g724309 : 724309 ∈ P := S2 724309 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 724309 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 724309 g724309 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9294) h  -- d = 9294: 7 | 13+1, 74353+1
    rw [show (2:ℕ) ^ 9294 = (2 ^ 200) ^ 46 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g74353 : 74353 ∈ P := S2 74353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 74353 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 74353 g74353 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9298) h  -- d = 9298: 5 | 2^9298+1, 19+1
    rw [show (2:ℕ) ^ 9298 = (2 ^ 200) ^ 46 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6638773 : 6638773 ∈ P := S2 6638773 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6638773 (by norm_num))
    have g107077 : 107077 ∈ P := S1 107077 (by norm_num) (by norm_num) (hnz (by norm_num)) 6638773 g6638773 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 107077 g107077 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9318) h  -- d = 9318: 5 | 2^9318+1, 9319+1
    rw [show (2:ℕ) ^ 9318 = (2 ^ 200) ^ 46 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18637 : 18637 ∈ P := S2 18637 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18637 (by norm_num))
    have g9319 : 9319 ∈ P := S1 9319 (by norm_num) (by norm_num) (hnz (by norm_num)) 18637 g18637 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 9319 g9319 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9346) h  -- d = 9346: 5 | 2^9346+1, 419+1
    rw [show (2:ℕ) ^ 9346 = (2 ^ 200) ^ 46 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g672913 : 672913 ∈ P := S2 672913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 672913 (by norm_num))
    have g419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 672913 g672913 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 419 g419 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9354) h  -- d = 9354: 5 | 2^9354+1, 299329+1
    rw [show (2:ℕ) ^ 9354 = (2 ^ 200) ^ 46 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g299329 : 299329 ∈ P := S2 299329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 299329 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 299329 g299329 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9358) h  -- d = 9358: 5^2 | 56149+1
    rw [show (2:ℕ) ^ 9358 = (2 ^ 200) ^ 46 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g56149 : 56149 ∈ P := S2 56149 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 56149 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 56149 g56149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9382) h  -- d = 9382: 5 | 2^9382+1, 37529+1
    rw [show (2:ℕ) ^ 9382 = (2 ^ 200) ^ 46 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g37529 : 37529 ∈ P := S2 37529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37529 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 37529 g37529 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9406) h  -- d = 9406: 5 | 2^9406+1, 929+1
    rw [show (2:ℕ) ^ 9406 = (2 ^ 200) ^ 47 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 47 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g150497 : 150497 ∈ P := S2 150497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 150497 (by norm_num))
    have g929 : 929 ∈ P := S1 929 (by norm_num) (by norm_num) (hnz (by norm_num)) 150497 g150497 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 929 g929 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9442) h  -- d = 9442: 5 | 2^9442+1, 226609+1
    rw [show (2:ℕ) ^ 9442 = (2 ^ 200) ^ 47 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 47 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g226609 : 226609 ∈ P := S2 226609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 226609 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 226609 g226609 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9446) h  -- d = 9446: 5 | 2^9446+1, 5459789+1
    rw [show (2:ℕ) ^ 9446 = (2 ^ 200) ^ 47 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 47 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5459789 : 5459789 ∈ P := S2 5459789 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5459789 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 5459789 g5459789 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9458) h  -- d = 9458: 5^2 | 529649+1
    rw [show (2:ℕ) ^ 9458 = (2 ^ 200) ^ 47 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 47 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g529649 : 529649 ∈ P := S2 529649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 529649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 529649 g529649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9502) h  -- d = 9502: 7^2 | 293+1
    rw [show (2:ℕ) ^ 9502 = (2 ^ 200) ^ 47 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 47 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14804117 : 14804117 ∈ P := S2 14804117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14804117 (by norm_num))
    have g293 : 293 ∈ P := S1 293 (by norm_num) (by norm_num) (hnz (by norm_num)) 14804117 g14804117 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 293 g293 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9518) h  -- d = 9518: 5 | 2^9518+1, 19+1
    rw [show (2:ℕ) ^ 9518 = (2 ^ 200) ^ 47 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 47 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19037 : 19037 ∈ P := S2 19037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19037 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 19037 g19037 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9566) h  -- d = 9566: 5 | 2^9566+1, 1044289+1
    rw [show (2:ℕ) ^ 9566 = (2 ^ 200) ^ 47 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 47 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12531461 : 12531461 ∈ P := S2 12531461 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12531461 (by norm_num))
    have g2088577 : 2088577 ∈ P := S1 2088577 (by norm_num) (by norm_num) (hnz (by norm_num)) 12531461 g12531461 (by norm_num)
    have g1044289 : 1044289 ∈ P := S1 1044289 (by norm_num) (by norm_num) (hnz (by norm_num)) 2088577 g2088577 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 1044289 g1044289 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9574) h  -- d = 9574: 5 | 2^9574+1, 239+1
    rw [show (2:ℕ) ^ 9574 = (2 ^ 200) ^ 47 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 47 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g325517 : 325517 ∈ P := S2 325517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 325517 (by norm_num))
    have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 325517 g325517 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 239 g239 (by norm_num)

theorem x53_c10 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([9598, 9602, 9634, 9662, 9678, 9754, 9778, 9818, 9838, 9862, 9866, 9874, 9886, 9902, 9938, 9942, 9946, 9974, 9986, 9998, 10006, 10014,
      10018, 10022, 10078] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9598) h  -- d = 9598: 5 | 2^9598+1, 79+1
    rw [show (2:ℕ) ^ 9598 = (2 ^ 200) ^ 47 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 47 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g38393 : 38393 ∈ P := S2 38393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38393 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 38393 g38393 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 79 g79 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9602) h  -- d = 9602: 5 | 2^9602+1, 518509+1
    rw [show (2:ℕ) ^ 9602 = (2 ^ 200) ^ 48 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 48 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g518509 : 518509 ∈ P := S2 518509 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 518509 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 518509 g518509 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9634) h  -- d = 9634: 23 | 1483637+1, 827+1
    rw [show (2:ℕ) ^ 9634 = (2 ^ 200) ^ 48 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 48 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1483637 : 1483637 ∈ P := S2 1483637 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1483637 (by norm_num))
    have g827 : 827 ∈ P := S1 827 (by norm_num) (by norm_num) (hnz (by norm_num)) 1483637 g1483637 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 1483637 g1483637 827 g827 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9662) h  -- d = 9662: 7 | 57973+1, 41+1
    rw [show (2:ℕ) ^ 9662 = (2 ^ 200) ^ 48 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 48 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g57973 : 57973 ∈ P := S2 57973 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 57973 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 57973 g57973 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 57973 g57973 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9678) h  -- d = 9678: 3^8 | (2^9678+1) prod (p+1), p in {5, 17, 63761, 137, 23, 2657, 443}
    rw [show (2:ℕ) ^ 9678 = (2 ^ 200) ^ 48 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 48 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g2167873 : 2167873 ∈ P := S2 2167873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2167873 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2167873 g2167873 (by norm_num)
    have g63761 : 63761 ∈ P := S1 63761 (by norm_num) (by norm_num) (hnz (by norm_num)) 2167873 g2167873 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have g10627 : 10627 ∈ P := S1 10627 (by norm_num) (by norm_num) (hnz (by norm_num)) 63761 g63761 (by norm_num)
    have g2657 : 2657 ∈ P := S1 2657 (by norm_num) (by norm_num) (hnz (by norm_num)) 10627 g10627 (by norm_num)
    have g443 : 443 ∈ P := S1 443 (by norm_num) (by norm_num) (hnz (by norm_num)) 2657 g2657 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b3 := bud_cons b2 g63761 (by simp) (by norm_num : 3 ^ 1 ∣ 63761 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    have b6 := bud_cons b5 g2657 (by simp) (by norm_num : 3 ^ 1 ∣ 2657 + 1)
    have b7 := bud_cons b6 g443 (by simp) (by norm_num : 3 ^ 1 ∣ 443 + 1)
    exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9754) h  -- d = 9754: 23 | 827+1, 137+1
    rw [show (2:ℕ) ^ 9754 = (2 ^ 200) ^ 48 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 48 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3511441 : 3511441 ∈ P := S2 3511441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3511441 (by norm_num))
    have g827 : 827 ∈ P := S1 827 (by norm_num) (by norm_num) (hnz (by norm_num)) 3511441 g3511441 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 827 g827 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9778) h  -- d = 9778: 5 | 2^9778+1, 109+1
    rw [show (2:ℕ) ^ 9778 = (2 ^ 200) ^ 48 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 48 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1799153 : 1799153 ∈ P := S2 1799153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1799153 (by norm_num))
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 1799153 g1799153 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 109 g109 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9818) h  -- d = 9818: 5 | 2^9818+1, 739+1
    rw [show (2:ℕ) ^ 9818 = (2 ^ 200) ^ 49 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g137453 : 137453 ∈ P := S2 137453 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 137453 (by norm_num))
    have g739 : 739 ∈ P := S1 739 (by norm_num) (by norm_num) (hnz (by norm_num)) 137453 g137453 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 739 g739 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9838) h  -- d = 9838: 5 | 2^9838+1, 31737389+1
    rw [show (2:ℕ) ^ 9838 = (2 ^ 200) ^ 49 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g31737389 : 31737389 ∈ P := S2 31737389 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31737389 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 31737389 g31737389 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9862) h  -- d = 9862: 5 | 2^9862+1, 5479+1
    rw [show (2:ℕ) ^ 9862 = (2 ^ 200) ^ 49 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g98621 : 98621 ∈ P := S2 98621 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 98621 (by norm_num))
    have g5479 : 5479 ∈ P := S1 5479 (by norm_num) (by norm_num) (hnz (by norm_num)) 98621 g98621 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 5479 g5479 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9866) h  -- d = 9866: 5 | 2^9866+1, 78929+1
    rw [show (2:ℕ) ^ 9866 = (2 ^ 200) ^ 49 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g78929 : 78929 ∈ P := S2 78929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 78929 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 78929 g78929 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9874) h  -- d = 9874: 5 | 2^9874+1, 17891689+1
    rw [show (2:ℕ) ^ 9874 = (2 ^ 200) ^ 49 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17891689 : 17891689 ∈ P := S2 17891689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17891689 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 17891689 g17891689 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9886) h  -- d = 9886: 5 | 2^9886+1, 29+1
    rw [show (2:ℕ) ^ 9886 = (2 ^ 200) ^ 49 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1641077 : 1641077 ∈ P := S2 1641077 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1641077 (by norm_num))
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 1641077 g1641077 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 29 g29 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9902) h  -- d = 9902: 5 | 2^9902+1, 509+1
    rw [show (2:ℕ) ^ 9902 = (2 ^ 200) ^ 49 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2574521 : 2574521 ∈ P := S2 2574521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2574521 (by norm_num))
    have g509 : 509 ∈ P := S1 509 (by norm_num) (by norm_num) (hnz (by norm_num)) 2574521 g2574521 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 509 g509 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9938) h  -- d = 9938: 5 | 2^9938+1, 1749089+1
    rw [show (2:ℕ) ^ 9938 = (2 ^ 200) ^ 49 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1749089 : 1749089 ∈ P := S2 1749089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1749089 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 1749089 g1749089 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9942) h  -- d = 9942: 5 | 2^9942+1, 39769+1
    rw [show (2:ℕ) ^ 9942 = (2 ^ 200) ^ 49 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g79537 : 79537 ∈ P := S2 79537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 79537 (by norm_num))
    have g39769 : 39769 ∈ P := S1 39769 (by norm_num) (by norm_num) (hnz (by norm_num)) 79537 g79537 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 39769 g39769 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9946) h  -- d = 9946: 13^2 | 19603+1
    rw [show (2:ℕ) ^ 9946 = (2 ^ 200) ^ 49 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13486777 : 13486777 ∈ P := S2 13486777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13486777 (by norm_num))
    have g156823 : 156823 ∈ P := S1 156823 (by norm_num) (by norm_num) (hnz (by norm_num)) 13486777 g13486777 (by norm_num)
    have g19603 : 19603 ∈ P := S1 19603 (by norm_num) (by norm_num) (hnz (by norm_num)) 156823 g156823 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 19603 g19603 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9974) h  -- d = 9974: 5^2 | 19949+1
    rw [show (2:ℕ) ^ 9974 = (2 ^ 200) ^ 49 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19949 : 19949 ∈ P := S2 19949 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19949 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19949 g19949 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9986) h  -- d = 9986: 5 | 2^9986+1, 3329+1
    rw [show (2:ℕ) ^ 9986 = (2 ^ 200) ^ 49 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19973 : 19973 ∈ P := S2 19973 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19973 (by norm_num))
    have g3329 : 3329 ∈ P := S1 3329 (by norm_num) (by norm_num) (hnz (by norm_num)) 19973 g19973 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 3329 g3329 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9998) h  -- d = 9998: 5 | 2^9998+1, 13457309+1
    rw [show (2:ℕ) ^ 9998 = (2 ^ 200) ^ 49 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13457309 : 13457309 ∈ P := S2 13457309 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13457309 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 13457309 g13457309 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10006) h  -- d = 10006: 5 | 2^10006+1, 19991989+1
    rw [show (2:ℕ) ^ 10006 = (2 ^ 200) ^ 50 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 50 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19991989 : 19991989 ∈ P := S2 19991989 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19991989 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19991989 g19991989 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10014) h  -- d = 10014: 5 | 2^10014+1, 20029+1
    rw [show (2:ℕ) ^ 10014 = (2 ^ 200) ^ 50 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 50 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20029 : 20029 ∈ P := S2 20029 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20029 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 20029 g20029 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10018) h  -- d = 10018: 7^2 | 400721+1
    rw [show (2:ℕ) ^ 10018 = (2 ^ 200) ^ 50 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 50 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g400721 : 400721 ∈ P := S2 400721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 400721 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 400721 g400721 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10022) h  -- d = 10022: 5 | 2^10022+1, 19+1
    rw [show (2:ℕ) ^ 10022 = (2 ^ 200) ^ 50 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 50 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6975313 : 6975313 ∈ P := S2 6975313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6975313 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 6975313 g6975313 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10078) h  -- d = 10078: 5 | 2^10078+1, 19+1
    rw [show (2:ℕ) ^ 10078 = (2 ^ 200) ^ 50 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 50 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g524057 : 524057 ∈ P := S2 524057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 524057 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 524057 g524057 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)

theorem x53_c11 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([10102, 10118, 10174, 10214, 10226, 10238, 10306, 10326, 10334, 10342, 10358, 10378, 10394, 10418, 10462, 10466, 10474, 10546, 10554, 10562, 10594, 10618,
      10694, 10702, 10774] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10102) h  -- d = 10102: 5 | 2^10102+1, 59+1
    rw [show (2:ℕ) ^ 10102 = (2 ^ 200) ^ 50 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 50 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g181837 : 181837 ∈ P := S2 181837 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 181837 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 181837 g181837 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 59 g59 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10118) h  -- d = 10118: 5 | 2^10118+1, 29+1
    rw [show (2:ℕ) ^ 10118 = (2 ^ 200) ^ 50 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 50 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g202361 : 202361 ∈ P := S2 202361 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 202361 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 202361 g202361 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 29 g29 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10174) h  -- d = 10174: 5 | 2^10174+1, 19757909+1
    rw [show (2:ℕ) ^ 10174 = (2 ^ 200) ^ 50 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 50 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19757909 : 19757909 ∈ P := S2 19757909 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19757909 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19757909 g19757909 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10214) h  -- d = 10214: 5 | 2^10214+1, 7680929+1
    rw [show (2:ℕ) ^ 10214 = (2 ^ 200) ^ 51 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7680929 : 7680929 ∈ P := S2 7680929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7680929 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 7680929 g7680929 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10226) h  -- d = 10226: 7 | 306781+1, 6033341+1
    rw [show (2:ℕ) ^ 10226 = (2 ^ 200) ^ 51 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g306781 : 306781 ∈ P := S2 306781 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 306781 (by norm_num))
    have g6033341 : 6033341 ∈ P := S2 6033341 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6033341 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 306781 g306781 6033341 g6033341 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10238) h  -- d = 10238: 3^8 | (2^10238+1) prod (p+1), p in {5, 20477, 1740461, 3413, 107, 2711}
    rw [show (2:ℕ) ^ 10238 = (2 ^ 200) ^ 51 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g20477 : 20477 ∈ P := S2 20477 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20477 (by norm_num))
    have g1740461 : 1740461 ∈ P := S2 1740461 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1740461 (by norm_num))
    have g3413 : 3413 ∈ P := S1 3413 (by norm_num) (by norm_num) (hnz (by norm_num)) 20477 g20477 (by norm_num)
    have g107 : 107 ∈ P := S1 107 (by norm_num) (by norm_num) (hnz (by norm_num)) 1740461 g1740461 (by norm_num)
    have g2711 : 2711 ∈ P := S1 2711 (by norm_num) (by norm_num) (hnz (by norm_num)) 1740461 g1740461 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g20477 (by simp) (by norm_num : 3 ^ 1 ∣ 20477 + 1)
    have b3 := bud_cons b2 g1740461 (by simp) (by norm_num : 3 ^ 1 ∣ 1740461 + 1)
    have b4 := bud_cons b3 g3413 (by simp) (by norm_num : 3 ^ 1 ∣ 3413 + 1)
    have b5 := bud_cons b4 g107 (by simp) (by norm_num : 3 ^ 3 ∣ 107 + 1)
    have b6 := bud_cons b5 g2711 (by simp) (by norm_num : 3 ^ 1 ∣ 2711 + 1)
    exact budget_kernel3 hP h3P E b6.1 ((pow_dvd_pow 3 (by norm_num)).trans b6.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10306) h  -- d = 10306: 7^2 | 61837+1
    rw [show (2:ℕ) ^ 10306 = (2 ^ 200) ^ 51 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g61837 : 61837 ∈ P := S2 61837 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 61837 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 61837 g61837 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10326) h  -- d = 10326: 7 | 13+1, 251+1
    rw [show (2:ℕ) ^ 10326 = (2 ^ 200) ^ 51 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g96377 : 96377 ∈ P := S2 96377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 96377 (by norm_num))
    have g16063 : 16063 ∈ P := S1 16063 (by norm_num) (by norm_num) (hnz (by norm_num)) 96377 g96377 (by norm_num)
    have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 16063 g16063 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 251 g251 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10334) h  -- d = 10334: 5^2 | 1519099+1
    rw [show (2:ℕ) ^ 10334 = (2 ^ 200) ^ 51 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3038197 : 3038197 ∈ P := S2 3038197 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3038197 (by norm_num))
    have g1519099 : 1519099 ∈ P := S1 1519099 (by norm_num) (by norm_num) (hnz (by norm_num)) 3038197 g3038197 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1519099 g1519099 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10342) h  -- d = 10342: 7 | 186157+1, 1923613+1
    rw [show (2:ℕ) ^ 10342 = (2 ^ 200) ^ 51 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g186157 : 186157 ∈ P := S2 186157 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 186157 (by norm_num))
    have g1923613 : 1923613 ∈ P := S2 1923613 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1923613 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 186157 g186157 1923613 g1923613 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10358) h  -- d = 10358: 5 | 2^10358+1, 19+1
    rw [show (2:ℕ) ^ 10358 = (2 ^ 200) ^ 51 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g124297 : 124297 ∈ P := S2 124297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 124297 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 124297 g124297 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10378) h  -- d = 10378: 5 | 2^10378+1, 19+1
    rw [show (2:ℕ) ^ 10378 = (2 ^ 200) ^ 51 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g41513 : 41513 ∈ P := S2 41513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41513 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 41513 g41513 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10394) h  -- d = 10394: 5 | 2^10394+1, 20789+1
    rw [show (2:ℕ) ^ 10394 = (2 ^ 200) ^ 51 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20789 : 20789 ∈ P := S2 20789 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20789 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 20789 g20789 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10418) h  -- d = 10418: 3^8 | (2^10418+1) prod (p+1), p in {5, 17, 3677, 641, 11897, 137}
    rw [show (2:ℕ) ^ 10418 = (2 ^ 200) ^ 52 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g125017 : 125017 ∈ P := S2 125017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 125017 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 125017 g125017 (by norm_num)
    have g3677 : 3677 ∈ P := S1 3677 (by norm_num) (by norm_num) (hnz (by norm_num)) 125017 g125017 (by norm_num)
    have g15251953 : 15251953 ∈ P := S2 15251953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15251953 (by norm_num))
    have g641 : 641 ∈ P := S1 641 (by norm_num) (by norm_num) (hnz (by norm_num)) 15251953 g15251953 (by norm_num)
    have g11897 : 11897 ∈ P := S1 11897 (by norm_num) (by norm_num) (hnz (by norm_num)) 15251953 g15251953 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b3 := bud_cons b2 g3677 (by simp) (by norm_num : 3 ^ 1 ∣ 3677 + 1)
    have b4 := bud_cons b3 g641 (by simp) (by norm_num : 3 ^ 1 ∣ 641 + 1)
    have b5 := bud_cons b4 g11897 (by simp) (by norm_num : 3 ^ 2 ∣ 11897 + 1)
    have b6 := bud_cons b5 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    exact budget_kernel3 hP h3P E b6.1 ((pow_dvd_pow 3 (by norm_num)).trans b6.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10462) h  -- d = 10462: 5 | 2^10462+1, 19+1
    rw [show (2:ℕ) ^ 10462 = (2 ^ 200) ^ 52 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g62773 : 62773 ∈ P := S2 62773 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 62773 (by norm_num))
    have g31387 : 31387 ∈ P := S1 31387 (by norm_num) (by norm_num) (hnz (by norm_num)) 62773 g62773 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 31387 g31387 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10466) h  -- d = 10466: 5 | 2^10466+1, 19+1
    rw [show (2:ℕ) ^ 10466 = (2 ^ 200) ^ 52 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g313981 : 313981 ∈ P := S2 313981 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 313981 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 313981 g313981 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10474) h  -- d = 10474: 7^2 | 24551057+1
    rw [show (2:ℕ) ^ 10474 = (2 ^ 200) ^ 52 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24551057 : 24551057 ∈ P := S2 24551057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24551057 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 24551057 g24551057 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10546) h  -- d = 10546: 5 | 2^10546+1, 2088109+1
    rw [show (2:ℕ) ^ 10546 = (2 ^ 200) ^ 52 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4176217 : 4176217 ∈ P := S2 4176217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4176217 (by norm_num))
    have g2088109 : 2088109 ∈ P := S1 2088109 (by norm_num) (by norm_num) (hnz (by norm_num)) 4176217 g4176217 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 2088109 g2088109 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10554) h  -- d = 10554: 13 | 2^10554+1, 1794181+1
    rw [show (2:ℕ) ^ 10554 = (2 ^ 200) ^ 52 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1794181 : 1794181 ∈ P := S2 1794181 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1794181 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 1794181 g1794181 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10562) h  -- d = 10562: 5 | 2^10562+1, 19+1
    rw [show (2:ℕ) ^ 10562 = (2 ^ 200) ^ 52 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g211241 : 211241 ∈ P := S2 211241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 211241 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 211241 g211241 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10594) h  -- d = 10594: 5 | 2^10594+1, 28095289+1
    rw [show (2:ℕ) ^ 10594 = (2 ^ 200) ^ 52 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28095289 : 28095289 ∈ P := S2 28095289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28095289 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 28095289 g28095289 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10618) h  -- d = 10618: 5 | 2^10618+1, 63709+1
    rw [show (2:ℕ) ^ 10618 = (2 ^ 200) ^ 53 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 53 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g63709 : 63709 ∈ P := S2 63709 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 63709 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 63709 g63709 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10694) h  -- d = 10694: 5 | 2^10694+1, 4159+1
    rw [show (2:ℕ) ^ 10694 = (2 ^ 200) ^ 53 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 53 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g149717 : 149717 ∈ P := S2 149717 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 149717 (by norm_num))
    have g24953 : 24953 ∈ P := S1 24953 (by norm_num) (by norm_num) (hnz (by norm_num)) 149717 g149717 (by norm_num)
    have g4159 : 4159 ∈ P := S1 4159 (by norm_num) (by norm_num) (hnz (by norm_num)) 24953 g24953 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 4159 g4159 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10702) h  -- d = 10702: 5 | 2^10702+1, 10209709+1
    rw [show (2:ℕ) ^ 10702 = (2 ^ 200) ^ 53 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 53 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10209709 : 10209709 ∈ P := S2 10209709 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10209709 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 10209709 g10209709 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10774) h  -- d = 10774: 5 | 2^10774+1, 129289+1
    rw [show (2:ℕ) ^ 10774 = (2 ^ 200) ^ 53 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 53 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g129289 : 129289 ∈ P := S2 129289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 129289 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 129289 g129289 (by norm_num)

theorem x53_c12 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([10806, 10814, 10834, 10862, 10882, 10886, 10898, 10954, 10966, 11002, 11006, 11014, 11042, 11054, 11062, 11114, 11126, 11138, 11146, 11162, 11182, 11262,
      11278, 11302, 11306] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10806) h  -- d = 10806: 5 | 2^10806+1, 518689+1
    rw [show (2:ℕ) ^ 10806 = (2 ^ 200) ^ 54 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g518689 : 518689 ∈ P := S2 518689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 518689 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 518689 g518689 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10814) h  -- d = 10814: 5 | 2^10814+1, 10186789+1
    rw [show (2:ℕ) ^ 10814 = (2 ^ 200) ^ 54 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10186789 : 10186789 ∈ P := S2 10186789 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10186789 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 10186789 g10186789 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10834) h  -- d = 10834: 23 | 16007+1, 137+1
    rw [show (2:ℕ) ^ 10834 = (2 ^ 200) ^ 54 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3553553 : 3553553 ∈ P := S2 3553553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3553553 (by norm_num))
    have g16007 : 16007 ∈ P := S1 16007 (by norm_num) (by norm_num) (hnz (by norm_num)) 3553553 g3553553 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 16007 g16007 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10862) h  -- d = 10862: 5 | 2^10862+1, 1619+1
    rw [show (2:ℕ) ^ 10862 = (2 ^ 200) ^ 54 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1194821 : 1194821 ∈ P := S2 1194821 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1194821 (by norm_num))
    have g1619 : 1619 ∈ P := S1 1619 (by norm_num) (by norm_num) (hnz (by norm_num)) 1194821 g1194821 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 1619 g1619 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10882) h  -- d = 10882: 7 | 12144313+1, 13+1
    rw [show (2:ℕ) ^ 10882 = (2 ^ 200) ^ 54 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12144313 : 12144313 ∈ P := S2 12144313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12144313 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 12144313 g12144313 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 12144313 g12144313 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10886) h  -- d = 10886: 5 | 2^10886+1, 19+1
    rw [show (2:ℕ) ^ 10886 = (2 ^ 200) ^ 54 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21773 : 21773 ∈ P := S2 21773 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21773 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 21773 g21773 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10898) h  -- d = 10898: 5 | 2^10898+1, 610289+1
    rw [show (2:ℕ) ^ 10898 = (2 ^ 200) ^ 54 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g610289 : 610289 ∈ P := S2 610289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 610289 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 610289 g610289 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10954) h  -- d = 10954: 11^2 | 23473+1
    rw [show (2:ℕ) ^ 10954 = (2 ^ 200) ^ 54 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g328621 : 328621 ∈ P := S2 328621 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 328621 (by norm_num))
    have g23473 : 23473 ∈ P := S1 23473 (by norm_num) (by norm_num) (hnz (by norm_num)) 328621 g328621 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 23473 g23473 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10966) h  -- d = 10966: 7^2 | 109661+1
    rw [show (2:ℕ) ^ 10966 = (2 ^ 200) ^ 54 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g109661 : 109661 ∈ P := S2 109661 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 109661 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 109661 g109661 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11002) h  -- d = 11002: 23 | 4488817+1, 137+1
    rw [show (2:ℕ) ^ 11002 = (2 ^ 200) ^ 55 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4488817 : 4488817 ∈ P := S2 4488817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4488817 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 4488817 g4488817 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11006) h  -- d = 11006: 3^8 | (2^11006+1) prod (p+1), p in {5, 22013, 1223, 137, 17}
    rw [show (2:ℕ) ^ 11006 = (2 ^ 200) ^ 55 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g22013 : 22013 ∈ P := S2 22013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22013 (by norm_num))
    have g1223 : 1223 ∈ P := S1 1223 (by norm_num) (by norm_num) (hnz (by norm_num)) 22013 g22013 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1223 g1223 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g22013 (by simp) (by norm_num : 3 ^ 2 ∣ 22013 + 1)
    have b3 := bud_cons b2 g1223 (by simp) (by norm_num : 3 ^ 2 ∣ 1223 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    exact budget_kernel3 hP h3P E b5.1 ((pow_dvd_pow 3 (by norm_num)).trans b5.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11014) h  -- d = 11014: 5 | 2^11014+1, 132169+1
    rw [show (2:ℕ) ^ 11014 = (2 ^ 200) ^ 55 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g132169 : 132169 ∈ P := S2 132169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 132169 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 132169 g132169 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11042) h  -- d = 11042: 23 | 6163+1, 137+1
    rw [show (2:ℕ) ^ 11042 = (2 ^ 200) ^ 55 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g530017 : 530017 ∈ P := S2 530017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 530017 (by norm_num))
    have g6163 : 6163 ∈ P := S1 6163 (by norm_num) (by norm_num) (hnz (by norm_num)) 530017 g530017 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 6163 g6163 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11054) h  -- d = 11054: 5 | 2^11054+1, 22109+1
    rw [show (2:ℕ) ^ 11054 = (2 ^ 200) ^ 55 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22109 : 22109 ∈ P := S2 22109 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22109 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 22109 g22109 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11062) h  -- d = 11062: 5^2 | 44249+1
    rw [show (2:ℕ) ^ 11062 = (2 ^ 200) ^ 55 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g44249 : 44249 ∈ P := S2 44249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 44249 g44249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11114) h  -- d = 11114: 5 | 2^11114+1, 22229+1
    rw [show (2:ℕ) ^ 11114 = (2 ^ 200) ^ 55 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22229 : 22229 ∈ P := S2 22229 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22229 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 22229 g22229 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11126) h  -- d = 11126: 5 | 2^11126+1, 89009+1
    rw [show (2:ℕ) ^ 11126 = (2 ^ 200) ^ 55 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g89009 : 89009 ∈ P := S2 89009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 89009 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 89009 g89009 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11138) h  -- d = 11138: 5 | 2^11138+1, 79+1
    rw [show (2:ℕ) ^ 11138 = (2 ^ 200) ^ 55 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22277 : 22277 ∈ P := S2 22277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22277 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 22277 g22277 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 79 g79 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11146) h  -- d = 11146: 5 | 2^11146+1, 8671589+1
    rw [show (2:ℕ) ^ 11146 = (2 ^ 200) ^ 55 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8671589 : 8671589 ∈ P := S2 8671589 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8671589 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 8671589 g8671589 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11162) h  -- d = 11162: 5 | 2^11162+1, 491129+1
    rw [show (2:ℕ) ^ 11162 = (2 ^ 200) ^ 55 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g491129 : 491129 ∈ P := S2 491129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 491129 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 491129 g491129 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11182) h  -- d = 11182: 5 | 2^11182+1, 44729+1
    rw [show (2:ℕ) ^ 11182 = (2 ^ 200) ^ 55 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g44729 : 44729 ∈ P := S2 44729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44729 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 44729 g44729 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11262) h  -- d = 11262: 5 | 2^11262+1, 157669+1
    rw [show (2:ℕ) ^ 11262 = (2 ^ 200) ^ 56 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 56 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g157669 : 157669 ∈ P := S2 157669 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 157669 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 157669 g157669 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11278) h  -- d = 11278: 13^2 | 1013+1
    rw [show (2:ℕ) ^ 11278 = (2 ^ 200) ^ 56 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 56 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g338341 : 338341 ∈ P := S2 338341 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 338341 (by norm_num))
    have g1013 : 1013 ∈ P := S1 1013 (by norm_num) (by norm_num) (hnz (by norm_num)) 338341 g338341 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1013 g1013 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11302) h  -- d = 11302: 5 | 2^11302+1, 5809229+1
    rw [show (2:ℕ) ^ 11302 = (2 ^ 200) ^ 56 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 56 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5809229 : 5809229 ∈ P := S2 5809229 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5809229 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 5809229 g5809229 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11306) h  -- d = 11306: 5 | 2^11306+1, 7326289+1
    rw [show (2:ℕ) ^ 11306 = (2 ^ 200) ^ 56 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 56 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7326289 : 7326289 ∈ P := S2 7326289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7326289 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 7326289 g7326289 (by norm_num)

theorem x53_c13 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([11314, 11318, 11338, 11366, 11386, 11402, 11422, 11434, 11474, 11478, 11486, 11498, 11558, 11566, 11582, 11614, 11642, 11678, 11686, 11698, 11702, 11714,
      11722, 11738, 11758] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11314) h  -- d = 11314: 5 | 2^11314+1, 305479+1
    rw [show (2:ℕ) ^ 11314 = (2 ^ 200) ^ 56 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 56 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g610957 : 610957 ∈ P := S2 610957 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 610957 (by norm_num))
    have g305479 : 305479 ∈ P := S1 305479 (by norm_num) (by norm_num) (hnz (by norm_num)) 610957 g610957 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 305479 g305479 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11318) h  -- d = 11318: 7^2 | 22637+1
    rw [show (2:ℕ) ^ 11318 = (2 ^ 200) ^ 56 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 56 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22637 : 22637 ∈ P := S2 22637 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22637 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 22637 g22637 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11338) h  -- d = 11338: 5^2 | 2222249+1
    rw [show (2:ℕ) ^ 11338 = (2 ^ 200) ^ 56 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 56 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2222249 : 2222249 ∈ P := S2 2222249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2222249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2222249 g2222249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11366) h  -- d = 11366: 5 | 2^11366+1, 79+1
    rw [show (2:ℕ) ^ 11366 = (2 ^ 200) ^ 56 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 56 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12752653 : 12752653 ∈ P := S2 12752653 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12752653 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 12752653 g12752653 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 79 g79 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11386) h  -- d = 11386: 5 | 2^11386+1, 318809+1
    rw [show (2:ℕ) ^ 11386 = (2 ^ 200) ^ 56 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 56 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g318809 : 318809 ∈ P := S2 318809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 318809 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 318809 g318809 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11402) h  -- d = 11402: 5 | 2^11402+1, 159629+1
    rw [show (2:ℕ) ^ 11402 = (2 ^ 200) ^ 57 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g159629 : 159629 ∈ P := S2 159629 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 159629 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 159629 g159629 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11422) h  -- d = 11422: 7 | 411193+1, 2809813+1
    rw [show (2:ℕ) ^ 11422 = (2 ^ 200) ^ 57 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g411193 : 411193 ∈ P := S2 411193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 411193 (by norm_num))
    have g2809813 : 2809813 ∈ P := S2 2809813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2809813 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 411193 g411193 2809813 g2809813 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11434) h  -- d = 11434: 5 | 2^11434+1, 137209+1
    rw [show (2:ℕ) ^ 11434 = (2 ^ 200) ^ 57 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g137209 : 137209 ∈ P := S2 137209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 137209 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 137209 g137209 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11474) h  -- d = 11474: 5 | 2^11474+1, 481909+1
    rw [show (2:ℕ) ^ 11474 = (2 ^ 200) ^ 57 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g481909 : 481909 ∈ P := S2 481909 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 481909 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 481909 g481909 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11478) h  -- d = 11478: 13 | 2^11478+1, 619813+1
    rw [show (2:ℕ) ^ 11478 = (2 ^ 200) ^ 57 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g619813 : 619813 ∈ P := S2 619813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 619813 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 619813 g619813 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11486) h  -- d = 11486: 547 | 3^7+1, 22973+1
    rw [show (2:ℕ) ^ 11486 = (2 ^ 200) ^ 57 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22973 : 22973 ∈ P := S2 22973 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22973 (by norm_num))
    exact S8 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 22973 g22973 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11498) h  -- d = 11498: 3^8 | (2^11498+1) prod (p+1), p in {5, 229961, 38327, 137, 23, 17, 47}
    rw [show (2:ℕ) ^ 11498 = (2 ^ 200) ^ 57 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g229961 : 229961 ∈ P := S2 229961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 229961 (by norm_num))
    have g38327 : 38327 ∈ P := S1 38327 (by norm_num) (by norm_num) (hnz (by norm_num)) 229961 g229961 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have g1597 : 1597 ∈ P := S1 1597 (by norm_num) (by norm_num) (hnz (by norm_num)) 38327 g38327 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1597 g1597 (by norm_num)
    have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 1597 g1597 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g229961 (by simp) (by norm_num : 3 ^ 1 ∣ 229961 + 1)
    have b3 := bud_cons b2 g38327 (by simp) (by norm_num : 3 ^ 1 ∣ 38327 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    have b6 := bud_cons b5 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b7 := bud_cons b6 g47 (by simp) (by norm_num : 3 ^ 1 ∣ 47 + 1)
    exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11558) h  -- d = 11558: 5^2 | 449+1
    rw [show (2:ℕ) ^ 11558 = (2 ^ 200) ^ 57 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2773921 : 2773921 ∈ P := S2 2773921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2773921 (by norm_num))
    have g449 : 449 ∈ P := S1 449 (by norm_num) (by norm_num) (hnz (by norm_num)) 2773921 g2773921 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 449 g449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11566) h  -- d = 11566: 5 | 2^11566+1, 269+1
    rw [show (2:ℕ) ^ 11566 = (2 ^ 200) ^ 57 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g31135673 : 31135673 ∈ P := S2 31135673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31135673 (by norm_num))
    have g269 : 269 ∈ P := S1 269 (by norm_num) (by norm_num) (hnz (by norm_num)) 31135673 g31135673 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 269 g269 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11582) h  -- d = 11582: 5 | 2^11582+1, 8964469+1
    rw [show (2:ℕ) ^ 11582 = (2 ^ 200) ^ 57 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8964469 : 8964469 ∈ P := S2 8964469 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8964469 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 8964469 g8964469 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11614) h  -- d = 11614: 43^2 | 743297+1
    rw [show (2:ℕ) ^ 11614 = (2 ^ 200) ^ 58 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g743297 : 743297 ∈ P := S2 743297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 743297 (by norm_num))
    exact S6 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 743297 g743297 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11642) h  -- d = 11642: 7 | 791657+1, 13+1
    rw [show (2:ℕ) ^ 11642 = (2 ^ 200) ^ 58 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g791657 : 791657 ∈ P := S2 791657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 791657 (by norm_num))
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 791657 g791657 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 791657 g791657 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11678) h  -- d = 11678: 5 | 2^11678+1, 229+1
    rw [show (2:ℕ) ^ 11678 = (2 ^ 200) ^ 58 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23357 : 23357 ∈ P := S2 23357 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23357 (by norm_num))
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 23357 g23357 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 229 g229 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11686) h  -- d = 11686: 5^2 | 499+1
    rw [show (2:ℕ) ^ 11686 = (2 ^ 200) ^ 58 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20871197 : 20871197 ∈ P := S2 20871197 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20871197 (by norm_num))
    have g997 : 997 ∈ P := S1 997 (by norm_num) (by norm_num) (hnz (by norm_num)) 20871197 g20871197 (by norm_num)
    have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 997 g997 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11698) h  -- d = 11698: 23 | 101383+1, 137+1
    rw [show (2:ℕ) ^ 11698 = (2 ^ 200) ^ 58 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g608297 : 608297 ∈ P := S2 608297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 608297 (by norm_num))
    have g101383 : 101383 ∈ P := S1 101383 (by norm_num) (by norm_num) (hnz (by norm_num)) 608297 g608297 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 101383 g101383 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11702) h  -- d = 11702: 5 | 2^11702+1, 19+1
    rw [show (2:ℕ) ^ 11702 = (2 ^ 200) ^ 58 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g351061 : 351061 ∈ P := S2 351061 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 351061 (by norm_num))
    have g683 : 683 ∈ P := S1 683 (by norm_num) (by norm_num) (hnz (by norm_num)) 351061 g351061 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 683 g683 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11714) h  -- d = 11714: 7^2 | 3037+1
    rw [show (2:ℕ) ^ 11714 = (2 ^ 200) ^ 58 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g163997 : 163997 ∈ P := S2 163997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 163997 (by norm_num))
    have g3037 : 3037 ∈ P := S1 3037 (by norm_num) (by norm_num) (hnz (by norm_num)) 163997 g163997 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3037 g3037 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11722) h  -- d = 11722: 13^2 | 8768057+1
    rw [show (2:ℕ) ^ 11722 = (2 ^ 200) ^ 58 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8768057 : 8768057 ∈ P := S2 8768057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8768057 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 8768057 g8768057 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11738) h  -- d = 11738: 5 | 2^11738+1, 70429+1
    rw [show (2:ℕ) ^ 11738 = (2 ^ 200) ^ 58 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g70429 : 70429 ∈ P := S2 70429 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 70429 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 70429 g70429 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11758) h  -- d = 11758: 5 | 2^11758+1, 1128769+1
    rw [show (2:ℕ) ^ 11758 = (2 ^ 200) ^ 58 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1128769 : 1128769 ∈ P := S2 1128769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1128769 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 1128769 g1128769 (by norm_num)

theorem x53_c14 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([11762, 11794, 11846, 11854, 11874, 11906, 11982, 11994, 12014, 12018, 12058, 12086, 12094, 12106, 12146, 12158, 12178, 12182, 12202, 12226, 12242, 12262,
      12266, 12286, 12302] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11762) h  -- d = 11762: 5 | 2^11762+1, 19+1
    rw [show (2:ℕ) ^ 11762 = (2 ^ 200) ^ 58 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2211257 : 2211257 ∈ P := S2 2211257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2211257 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2211257 g2211257 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11794) h  -- d = 11794: 5 | 2^11794+1, 141529+1
    rw [show (2:ℕ) ^ 11794 = (2 ^ 200) ^ 58 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g141529 : 141529 ∈ P := S2 141529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 141529 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 141529 g141529 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11846) h  -- d = 11846: 5 | 2^11846+1, 63179+1
    rw [show (2:ℕ) ^ 11846 = (2 ^ 200) ^ 59 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 59 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g379073 : 379073 ∈ P := S2 379073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 379073 (by norm_num))
    have g63179 : 63179 ∈ P := S1 63179 (by norm_num) (by norm_num) (hnz (by norm_num)) 379073 g379073 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 63179 g63179 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11854) h  -- d = 11854: 5 | 2^11854+1, 1129+1
    rw [show (2:ℕ) ^ 11854 = (2 ^ 200) ^ 59 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 59 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g47417 : 47417 ∈ P := S2 47417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47417 (by norm_num))
    have g1129 : 1129 ∈ P := S1 1129 (by norm_num) (by norm_num) (hnz (by norm_num)) 47417 g47417 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 1129 g1129 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11874) h  -- d = 11874: 7 | 13+1, 6221977+1
    rw [show (2:ℕ) ^ 11874 = (2 ^ 200) ^ 59 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 59 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g6221977 : 6221977 ∈ P := S2 6221977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6221977 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 6221977 g6221977 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11906) h  -- d = 11906: 7^2 | 23813+1
    rw [show (2:ℕ) ^ 11906 = (2 ^ 200) ^ 59 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 59 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23813 : 23813 ∈ P := S2 23813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23813 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 23813 g23813 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11982) h  -- d = 11982: 7 | 13+1, 95857+1
    rw [show (2:ℕ) ^ 11982 = (2 ^ 200) ^ 59 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 59 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g95857 : 95857 ∈ P := S2 95857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 95857 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 95857 g95857 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11994) h  -- d = 11994: 7 | 13+1, 47977+1
    rw [show (2:ℕ) ^ 11994 = (2 ^ 200) ^ 59 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 59 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g47977 : 47977 ∈ P := S2 47977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47977 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 47977 g47977 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12014) h  -- d = 12014: 5 | 2^12014+1, 24029+1
    rw [show (2:ℕ) ^ 12014 = (2 ^ 200) ^ 60 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24029 : 24029 ∈ P := S2 24029 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24029 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 24029 g24029 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12018) h  -- d = 12018: 13 | 2^12018+1, 48073+1
    rw [show (2:ℕ) ^ 12018 = (2 ^ 200) ^ 60 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g48073 : 48073 ∈ P := S2 48073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48073 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 48073 g48073 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12058) h  -- d = 12058: 5 | 2^12058+1, 19+1
    rw [show (2:ℕ) ^ 12058 = (2 ^ 200) ^ 60 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g265277 : 265277 ∈ P := S2 265277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 265277 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 265277 g265277 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12086) h  -- d = 12086: 5 | 2^12086+1, 41189089+1
    rw [show (2:ℕ) ^ 12086 = (2 ^ 200) ^ 60 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g41189089 : 41189089 ∈ P := S2 41189089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41189089 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 41189089 g41189089 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12094) h  -- d = 12094: 7 | 13+1, 41+1
    rw [show (2:ℕ) ^ 12094 = (2 ^ 200) ^ 60 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1015897 : 1015897 ∈ P := S2 1015897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1015897 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1015897 g1015897 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 1015897 g1015897 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12106) h  -- d = 12106: 5 | 2^12106+1, 5423489+1
    rw [show (2:ℕ) ^ 12106 = (2 ^ 200) ^ 60 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5423489 : 5423489 ∈ P := S2 5423489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5423489 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 5423489 g5423489 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12146) h  -- d = 12146: 5 | 2^12146+1, 97169+1
    rw [show (2:ℕ) ^ 12146 = (2 ^ 200) ^ 60 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g97169 : 97169 ∈ P := S2 97169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 97169 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 97169 g97169 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12158) h  -- d = 12158: 7^2 | 97+1
    rw [show (2:ℕ) ^ 12158 = (2 ^ 200) ^ 60 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24317 : 24317 ∈ P := S2 24317 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24317 (by norm_num))
    have g193 : 193 ∈ P := S1 193 (by norm_num) (by norm_num) (hnz (by norm_num)) 24317 g24317 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 193 g193 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12178) h  -- d = 12178: 5^2 | 7501649+1
    rw [show (2:ℕ) ^ 12178 = (2 ^ 200) ^ 60 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7501649 : 7501649 ∈ P := S2 7501649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7501649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7501649 g7501649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12182) h  -- d = 12182: 5 | 2^12182+1, 229+1
    rw [show (2:ℕ) ^ 12182 = (2 ^ 200) ^ 60 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7163017 : 7163017 ∈ P := S2 7163017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7163017 (by norm_num))
    have g457 : 457 ∈ P := S1 457 (by norm_num) (by norm_num) (hnz (by norm_num)) 7163017 g7163017 (by norm_num)
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 457 g457 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 229 g229 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12202) h  -- d = 12202: 5 | 2^12202+1, 48809+1
    rw [show (2:ℕ) ^ 12202 = (2 ^ 200) ^ 61 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 61 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g48809 : 48809 ∈ P := S2 48809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48809 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 48809 g48809 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12226) h  -- d = 12226: 5 | 2^12226+1, 809+1
    rw [show (2:ℕ) ^ 12226 = (2 ^ 200) ^ 61 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 61 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1956161 : 1956161 ∈ P := S2 1956161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1956161 (by norm_num))
    have g809 : 809 ∈ P := S1 809 (by norm_num) (by norm_num) (hnz (by norm_num)) 1956161 g1956161 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 809 g809 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12242) h  -- d = 12242: 5 | 2^12242+1, 905909+1
    rw [show (2:ℕ) ^ 12242 = (2 ^ 200) ^ 61 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 61 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g905909 : 905909 ∈ P := S2 905909 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 905909 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 905909 g905909 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12262) h  -- d = 12262: 5 | 2^12262+1, 1152629+1
    rw [show (2:ℕ) ^ 12262 = (2 ^ 200) ^ 61 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 61 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1152629 : 1152629 ∈ P := S2 1152629 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1152629 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 1152629 g1152629 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12266) h  -- d = 12266: 5 | 2^12266+1, 220789+1
    rw [show (2:ℕ) ^ 12266 = (2 ^ 200) ^ 61 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 61 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g220789 : 220789 ∈ P := S2 220789 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 220789 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 220789 g220789 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12286) h  -- d = 12286: 5 | 2^12286+1, 6241289+1
    rw [show (2:ℕ) ^ 12286 = (2 ^ 200) ^ 61 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 61 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6241289 : 6241289 ∈ P := S2 6241289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6241289 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 6241289 g6241289 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12302) h  -- d = 12302: 5 | 2^12302+1, 9337219+1
    rw [show (2:ℕ) ^ 12302 = (2 ^ 200) ^ 61 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 61 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18674437 : 18674437 ∈ P := S2 18674437 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18674437 (by norm_num))
    have g9337219 : 9337219 ∈ P := S1 9337219 (by norm_num) (by norm_num) (hnz (by norm_num)) 18674437 g18674437 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 9337219 g9337219 (by norm_num)

theorem x53_c15 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([12346, 12378, 12394, 12406, 12458, 12494, 12514, 12542, 12554, 12634, 12658, 12674, 12678, 12686, 12718, 12722, 12734, 12758, 12778, 12794, 12854, 12898,
      12902, 12946, 12962] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12346) h  -- d = 12346: 5 | 2^12346+1, 37039+1
    rw [show (2:ℕ) ^ 12346 = (2 ^ 200) ^ 61 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 61 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g74077 : 74077 ∈ P := S2 74077 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 74077 (by norm_num))
    have g37039 : 37039 ∈ P := S1 37039 (by norm_num) (by norm_num) (hnz (by norm_num)) 74077 g74077 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 37039 g37039 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12378) h  -- d = 12378: 13 | 2^12378+1, 7877+1
    rw [show (2:ℕ) ^ 12378 = (2 ^ 200) ^ 61 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 61 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g173293 : 173293 ∈ P := S2 173293 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 173293 (by norm_num))
    have g7877 : 7877 ∈ P := S1 7877 (by norm_num) (by norm_num) (hnz (by norm_num)) 173293 g173293 (by norm_num)
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 7877 g7877 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12394) h  -- d = 12394: 7^2 | 40900201+1
    rw [show (2:ℕ) ^ 12394 = (2 ^ 200) ^ 61 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 61 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g40900201 : 40900201 ∈ P := S2 40900201 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40900201 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 40900201 g40900201 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12406) h  -- d = 12406: 5 | 2^12406+1, 439+1
    rw [show (2:ℕ) ^ 12406 = (2 ^ 200) ^ 62 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 62 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39078901 : 39078901 ∈ P := S2 39078901 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39078901 (by norm_num))
    have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 39078901 g39078901 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 439 g439 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12458) h  -- d = 12458: 5 | 2^12458+1, 709+1
    rw [show (2:ℕ) ^ 12458 = (2 ^ 200) ^ 62 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 62 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g174413 : 174413 ∈ P := S2 174413 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 174413 (by norm_num))
    have g709 : 709 ∈ P := S1 709 (by norm_num) (by norm_num) (hnz (by norm_num)) 174413 g174413 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 709 g709 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12494) h  -- d = 12494: 5 | 2^12494+1, 24989+1
    rw [show (2:ℕ) ^ 12494 = (2 ^ 200) ^ 62 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 62 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24989 : 24989 ∈ P := S2 24989 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24989 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 24989 g24989 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12514) h  -- d = 12514: 5 | 2^12514+1, 150169+1
    rw [show (2:ℕ) ^ 12514 = (2 ^ 200) ^ 62 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 62 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g150169 : 150169 ∈ P := S2 150169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 150169 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 150169 g150169 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12542) h  -- d = 12542: 7 | 978277+1, 172801+1
    rw [show (2:ℕ) ^ 12542 = (2 ^ 200) ^ 62 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 62 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1956553 : 1956553 ∈ P := S2 1956553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1956553 (by norm_num))
    have g978277 : 978277 ∈ P := S1 978277 (by norm_num) (by norm_num) (hnz (by norm_num)) 1956553 g1956553 (by norm_num)
    have g3110417 : 3110417 ∈ P := S2 3110417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3110417 (by norm_num))
    have g172801 : 172801 ∈ P := S1 172801 (by norm_num) (by norm_num) (hnz (by norm_num)) 3110417 g3110417 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 978277 g978277 172801 g172801 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12554) h  -- d = 12554: 37 | 251081+1, 2663+1
    rw [show (2:ℕ) ^ 12554 = (2 ^ 200) ^ 62 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 62 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g251081 : 251081 ∈ P := S2 251081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 251081 (by norm_num))
    have g175757 : 175757 ∈ P := S2 175757 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 175757 (by norm_num))
    have g2663 : 2663 ∈ P := S1 2663 (by norm_num) (by norm_num) (hnz (by norm_num)) 175757 g175757 (by norm_num)
    exact absurd (S3 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 251081 g251081 2663 g2663 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12634) h  -- d = 12634: 5 | 2^12634+1, 151609+1
    rw [show (2:ℕ) ^ 12634 = (2 ^ 200) ^ 63 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g151609 : 151609 ∈ P := S2 151609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 151609 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 151609 g151609 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12658) h  -- d = 12658: 5 | 2^12658+1, 324889+1
    rw [show (2:ℕ) ^ 12658 = (2 ^ 200) ^ 63 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1949333 : 1949333 ∈ P := S2 1949333 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1949333 (by norm_num))
    have g324889 : 324889 ∈ P := S1 324889 (by norm_num) (by norm_num) (hnz (by norm_num)) 1949333 g1949333 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 324889 g324889 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12674) h  -- d = 12674: 5^2 | 25349+1
    rw [show (2:ℕ) ^ 12674 = (2 ^ 200) ^ 63 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25349 : 25349 ∈ P := S2 25349 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25349 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 25349 g25349 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12678) h  -- d = 12678: 5 | 2^12678+1, 409+1
    rw [show (2:ℕ) ^ 12678 = (2 ^ 200) ^ 63 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25357 : 25357 ∈ P := S2 25357 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25357 (by norm_num))
    have g409 : 409 ∈ P := S1 409 (by norm_num) (by norm_num) (hnz (by norm_num)) 25357 g25357 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 409 g409 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12686) h  -- d = 12686: 5 | 2^12686+1, 14563529+1
    rw [show (2:ℕ) ^ 12686 = (2 ^ 200) ^ 63 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14563529 : 14563529 ∈ P := S2 14563529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14563529 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 14563529 g14563529 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12718) h  -- d = 12718: 137 | 152617+1, 547+1
    rw [show (2:ℕ) ^ 12718 = (2 ^ 200) ^ 63 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g152617 : 152617 ∈ P := S2 152617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 152617 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 152617 g152617 547 g547 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12722) h  -- d = 12722: 5 | 2^12722+1, 305329+1
    rw [show (2:ℕ) ^ 12722 = (2 ^ 200) ^ 63 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g305329 : 305329 ∈ P := S2 305329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 305329 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 305329 g305329 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12734) h  -- d = 12734: 5 | 2^12734+1, 25469+1
    rw [show (2:ℕ) ^ 12734 = (2 ^ 200) ^ 63 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25469 : 25469 ∈ P := S2 25469 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25469 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 25469 g25469 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12758) h  -- d = 12758: 23 | 137+1, 827+1
    rw [show (2:ℕ) ^ 12758 = (2 ^ 200) ^ 63 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g178613 : 178613 ∈ P := S2 178613 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 178613 (by norm_num))
    have g9923 : 9923 ∈ P := S1 9923 (by norm_num) (by norm_num) (hnz (by norm_num)) 178613 g178613 (by norm_num)
    have g827 : 827 ∈ P := S1 827 (by norm_num) (by norm_num) (hnz (by norm_num)) 9923 g9923 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 827 g827 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12778) h  -- d = 12778: 5 | 2^12778+1, 8637929+1
    rw [show (2:ℕ) ^ 12778 = (2 ^ 200) ^ 63 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8637929 : 8637929 ∈ P := S2 8637929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8637929 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 8637929 g8637929 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12794) h  -- d = 12794: 5 | 2^12794+1, 25589+1
    rw [show (2:ℕ) ^ 12794 = (2 ^ 200) ^ 63 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25589 : 25589 ∈ P := S2 25589 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25589 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 25589 g25589 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12854) h  -- d = 12854: 11 | 43+1, 593+1
    rw [show (2:ℕ) ^ 12854 = (2 ^ 200) ^ 64 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 64 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6272753 : 6272753 ∈ P := S2 6272753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6272753 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 6272753 g6272753 (by norm_num)
    have g593 : 593 ∈ P := S1 593 (by norm_num) (by norm_num) (hnz (by norm_num)) 6272753 g6272753 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 593 g593 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12898) h  -- d = 12898: 5 | 2^12898+1, 59+1
    rw [show (2:ℕ) ^ 12898 = (2 ^ 200) ^ 64 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 64 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1986293 : 1986293 ∈ P := S2 1986293 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1986293 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 1986293 g1986293 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 59 g59 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12902) h  -- d = 12902: 5^2 | 499+1
    rw [show (2:ℕ) ^ 12902 = (2 ^ 200) ^ 64 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 64 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g490277 : 490277 ∈ P := S2 490277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 490277 (by norm_num))
    have g1993 : 1993 ∈ P := S1 1993 (by norm_num) (by norm_num) (hnz (by norm_num)) 490277 g490277 (by norm_num)
    have g997 : 997 ∈ P := S1 997 (by norm_num) (by norm_num) (hnz (by norm_num)) 1993 g1993 (by norm_num)
    have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 997 g997 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12946) h  -- d = 12946: 5 | 2^12946+1, 10789+1
    rw [show (2:ℕ) ^ 12946 = (2 ^ 200) ^ 64 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 64 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g129461 : 129461 ∈ P := S2 129461 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 129461 (by norm_num))
    have g21577 : 21577 ∈ P := S1 21577 (by norm_num) (by norm_num) (hnz (by norm_num)) 129461 g129461 (by norm_num)
    have g10789 : 10789 ∈ P := S1 10789 (by norm_num) (by norm_num) (hnz (by norm_num)) 21577 g21577 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 10789 g10789 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12962) h  -- d = 12962: 7 | 648101+1, 13+1
    rw [show (2:ℕ) ^ 12962 = (2 ^ 200) ^ 64 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 64 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g648101 : 648101 ∈ P := S2 648101 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 648101 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 648101 g648101 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 648101 g648101 13 g13 (by norm_num) (by norm_num)) (by norm_num)

theorem x53_c16 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([12966, 12982, 13042, 13074, 13094, 13142, 13154, 13198, 13214, 13274, 13306, 13322, 13346, 13358, 13402, 13406, 13418, 13522, 13526, 13586, 13606, 13646,
      13654, 13658, 13666] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12966) h  -- d = 12966: 7 | 13+1, 77797+1
    rw [show (2:ℕ) ^ 12966 = (2 ^ 200) ^ 64 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 64 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g77797 : 77797 ∈ P := S2 77797 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 77797 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 77797 g77797 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12982) h  -- d = 12982: 5 | 2^12982+1, 51929+1
    rw [show (2:ℕ) ^ 12982 = (2 ^ 200) ^ 64 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 64 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g51929 : 51929 ∈ P := S2 51929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 51929 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 51929 g51929 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13042) h  -- d = 13042: 5 | 2^13042+1, 99989+1
    rw [show (2:ℕ) ^ 13042 = (2 ^ 200) ^ 65 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 65 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g599933 : 599933 ∈ P := S2 599933 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 599933 (by norm_num))
    have g99989 : 99989 ∈ P := S1 99989 (by norm_num) (by norm_num) (hnz (by norm_num)) 599933 g599933 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 99989 g99989 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13074) h  -- d = 13074: 5 | 2^13074+1, 287629+1
    rw [show (2:ℕ) ^ 13074 = (2 ^ 200) ^ 65 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 65 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g287629 : 287629 ∈ P := S2 287629 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 287629 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 287629 g287629 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13094) h  -- d = 13094: 5 | 2^13094+1, 26189+1
    rw [show (2:ℕ) ^ 13094 = (2 ^ 200) ^ 65 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 65 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26189 : 26189 ∈ P := S2 26189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26189 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 26189 g26189 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13142) h  -- d = 13142: 5 | 2^13142+1, 39741409+1
    rw [show (2:ℕ) ^ 13142 = (2 ^ 200) ^ 65 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 65 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39741409 : 39741409 ∈ P := S2 39741409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39741409 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 39741409 g39741409 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13154) h  -- d = 13154: 5 | 2^13154+1, 26309+1
    rw [show (2:ℕ) ^ 13154 = (2 ^ 200) ^ 65 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 65 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26309 : 26309 ∈ P := S2 26309 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26309 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 26309 g26309 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13198) h  -- d = 13198: 5 | 2^13198+1, 139+1
    rw [show (2:ℕ) ^ 13198 = (2 ^ 200) ^ 65 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 65 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g527921 : 527921 ∈ P := S2 527921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 527921 (by norm_num))
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 527921 g527921 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 139 g139 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13214) h  -- d = 13214: 5 | 2^13214+1, 19+1
    rw [show (2:ℕ) ^ 13214 = (2 ^ 200) ^ 66 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 66 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1823533 : 1823533 ∈ P := S2 1823533 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1823533 (by norm_num))
    have g14947 : 14947 ∈ P := S1 14947 (by norm_num) (by norm_num) (hnz (by norm_num)) 1823533 g1823533 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 14947 g14947 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13274) h  -- d = 13274: 5 | 2^13274+1, 19+1
    rw [show (2:ℕ) ^ 13274 = (2 ^ 200) ^ 66 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 66 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3822913 : 3822913 ∈ P := S2 3822913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3822913 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 3822913 g3822913 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13306) h  -- d = 13306: 5 | 2^13306+1, 638689+1
    rw [show (2:ℕ) ^ 13306 = (2 ^ 200) ^ 66 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 66 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g638689 : 638689 ∈ P := S2 638689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 638689 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 638689 g638689 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13322) h  -- d = 13322: 37 | 479593+1, 1465421+1
    rw [show (2:ℕ) ^ 13322 = (2 ^ 200) ^ 66 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 66 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g479593 : 479593 ∈ P := S2 479593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 479593 (by norm_num))
    have g1465421 : 1465421 ∈ P := S2 1465421 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1465421 (by norm_num))
    exact absurd (S3 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 479593 g479593 1465421 g1465421 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13346) h  -- d = 13346: 5 | 2^13346+1, 1307909+1
    rw [show (2:ℕ) ^ 13346 = (2 ^ 200) ^ 66 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 66 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1307909 : 1307909 ∈ P := S2 1307909 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1307909 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 1307909 g1307909 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13358) h  -- d = 13358: 5^2 | 80149+1
    rw [show (2:ℕ) ^ 13358 = (2 ^ 200) ^ 66 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 66 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g80149 : 80149 ∈ P := S2 80149 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 80149 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 80149 g80149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13402) h  -- d = 13402: 5 | 2^13402+1, 53609+1
    rw [show (2:ℕ) ^ 13402 = (2 ^ 200) ^ 67 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 67 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g53609 : 53609 ∈ P := S2 53609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 53609 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 53609 g53609 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13406) h  -- d = 13406: 5 | 2^13406+1, 109+1
    rw [show (2:ℕ) ^ 13406 = (2 ^ 200) ^ 67 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 67 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26813 : 26813 ∈ P := S2 26813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26813 (by norm_num))
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 26813 g26813 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 109 g109 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13418) h  -- d = 13418: 17 | 724573+1, 101+1
    rw [show (2:ℕ) ^ 13418 = (2 ^ 200) ^ 67 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 67 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g724573 : 724573 ∈ P := S2 724573 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 724573 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 724573 g724573 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 724573 g724573 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13522) h  -- d = 13522: 5 | 2^13522+1, 19+1
    rw [show (2:ℕ) ^ 13522 = (2 ^ 200) ^ 67 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 67 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24582997 : 24582997 ∈ P := S2 24582997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24582997 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 24582997 g24582997 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13526) h  -- d = 13526: 11 | 81157+1, 5139881+1
    rw [show (2:ℕ) ^ 13526 = (2 ^ 200) ^ 67 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 67 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g81157 : 81157 ∈ P := S2 81157 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 81157 (by norm_num))
    have g5139881 : 5139881 ∈ P := S2 5139881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5139881 (by norm_num))
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 81157 g81157 5139881 g5139881 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13586) h  -- d = 13586: 5 | 2^13586+1, 79+1
    rw [show (2:ℕ) ^ 13586 = (2 ^ 200) ^ 67 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 67 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1086881 : 1086881 ∈ P := S2 1086881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1086881 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 1086881 g1086881 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 79 g79 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13606) h  -- d = 13606: 7 | 13061761+1, 13+1
    rw [show (2:ℕ) ^ 13606 = (2 ^ 200) ^ 68 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13061761 : 13061761 ∈ P := S2 13061761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13061761 (by norm_num))
    have g932983 : 932983 ∈ P := S1 932983 (by norm_num) (by norm_num) (hnz (by norm_num)) 13061761 g13061761 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 932983 g932983 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13061761 g13061761 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13646) h  -- d = 13646: 5 | 2^13646+1, 109169+1
    rw [show (2:ℕ) ^ 13646 = (2 ^ 200) ^ 68 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g109169 : 109169 ∈ P := S2 109169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 109169 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 109169 g109169 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13654) h  -- d = 13654: 13^2 | 791933+1
    rw [show (2:ℕ) ^ 13654 = (2 ^ 200) ^ 68 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g791933 : 791933 ∈ P := S2 791933 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 791933 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 791933 g791933 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13658) h  -- d = 13658: 5 | 2^13658+1, 7867009+1
    rw [show (2:ℕ) ^ 13658 = (2 ^ 200) ^ 68 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7867009 : 7867009 ∈ P := S2 7867009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7867009 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 7867009 g7867009 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13666) h  -- d = 13666: 7 | 167+1, 503+1
    rw [show (2:ℕ) ^ 13666 = (2 ^ 200) ^ 68 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g163993 : 163993 ∈ P := S2 163993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 163993 (by norm_num))
    have g167 : 167 ∈ P := S1 167 (by norm_num) (by norm_num) (hnz (by norm_num)) 163993 g163993 (by norm_num)
    have g1940573 : 1940573 ∈ P := S2 1940573 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1940573 (by norm_num))
    have g503 : 503 ∈ P := S1 503 (by norm_num) (by norm_num) (hnz (by norm_num)) 1940573 g1940573 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 167 g167 503 g503 (by norm_num) (by norm_num)) (by norm_num)

theorem x53_c17 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([13682, 13714, 13722, 13726, 13738, 13742, 13766, 13782, 13798, 13822, 13834] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13682) h  -- d = 13682: 7 | 13+1, 3947+1
    rw [show (2:ℕ) ^ 13682 = (2 ^ 200) ^ 68 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g820921 : 820921 ∈ P := S2 820921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 820921 (by norm_num))
    have g410461 : 410461 ∈ P := S1 410461 (by norm_num) (by norm_num) (hnz (by norm_num)) 820921 g820921 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 410461 g410461 (by norm_num)
    have g15787 : 15787 ∈ P := S1 15787 (by norm_num) (by norm_num) (hnz (by norm_num)) 410461 g410461 (by norm_num)
    have g3947 : 3947 ∈ P := S1 3947 (by norm_num) (by norm_num) (hnz (by norm_num)) 15787 g15787 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 3947 g3947 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13714) h  -- d = 13714: 5 | 2^13714+1, 1039+1
    rw [show (2:ℕ) ^ 13714 = (2 ^ 200) ^ 68 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g411421 : 411421 ∈ P := S2 411421 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 411421 (by norm_num))
    have g18701 : 18701 ∈ P := S1 18701 (by norm_num) (by norm_num) (hnz (by norm_num)) 411421 g411421 (by norm_num)
    have g1039 : 1039 ∈ P := S1 1039 (by norm_num) (by norm_num) (hnz (by norm_num)) 18701 g18701 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 1039 g1039 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13722) h  -- d = 13722: 5 | 2^13722+1, 603769+1
    rw [show (2:ℕ) ^ 13722 = (2 ^ 200) ^ 68 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g603769 : 603769 ∈ P := S2 603769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 603769 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 603769 g603769 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13726) h  -- d = 13726: 5 | 2^13726+1, 2855009+1
    rw [show (2:ℕ) ^ 13726 = (2 ^ 200) ^ 68 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2855009 : 2855009 ∈ P := S2 2855009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2855009 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 2855009 g2855009 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13738) h  -- d = 13738: 19^2 | 30251077+1
    rw [show (2:ℕ) ^ 13738 = (2 ^ 200) ^ 68 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30251077 : 30251077 ∈ P := S2 30251077 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30251077 (by norm_num))
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 30251077 g30251077 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13742) h  -- d = 13742: 5 | 2^13742+1, 795979+1
    rw [show (2:ℕ) ^ 13742 = (2 ^ 200) ^ 68 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20695453 : 20695453 ∈ P := S2 20695453 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20695453 (by norm_num))
    have g795979 : 795979 ∈ P := S1 795979 (by norm_num) (by norm_num) (hnz (by norm_num)) 20695453 g20695453 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 795979 g795979 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13766) h  -- d = 13766: 5 | 2^13766+1, 110129+1
    rw [show (2:ℕ) ^ 13766 = (2 ^ 200) ^ 68 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g110129 : 110129 ∈ P := S2 110129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 110129 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 110129 g110129 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13782) h  -- d = 13782: 5^2 | 349+1
    rw [show (2:ℕ) ^ 13782 = (2 ^ 200) ^ 68 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2756401 : 2756401 ∈ P := S2 2756401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2756401 (by norm_num))
    have g349 : 349 ∈ P := S1 349 (by norm_num) (by norm_num) (hnz (by norm_num)) 2756401 g2756401 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 349 g349 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13798) h  -- d = 13798: 5 | 2^13798+1, 634709+1
    rw [show (2:ℕ) ^ 13798 = (2 ^ 200) ^ 68 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g634709 : 634709 ∈ P := S2 634709 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 634709 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 634709 g634709 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13822) h  -- d = 13822: 5 | 2^13822+1, 79+1
    rw [show (2:ℕ) ^ 13822 = (2 ^ 200) ^ 69 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 69 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21120017 : 21120017 ∈ P := S2 21120017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21120017 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 21120017 g21120017 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 79 g79 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13834) h  -- d = 13834: 5^2 | 12049+1
    rw [show (2:ℕ) ^ 13834 = (2 ^ 200) ^ 69 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 69 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g747037 : 747037 ∈ P := S2 747037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 747037 (by norm_num))
    have g12049 : 12049 ∈ P := S1 12049 (by norm_num) (by norm_num) (hnz (by norm_num)) 747037 g747037 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12049 g12049 (by norm_num)

theorem x53_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ (([4478, 4486, 4502, 4538, 4546, 4562, 4586, 4614, 4618, 4622, 4666, 4678, 4682, 4694, 4702, 4742, 4754, 4766, 4778, 4782, 4786, 4798,
      4834, 4846, 4874] : List ℕ) ++
  ([4882, 4894, 4918, 4926, 4934, 4946, 4974, 5006, 5062, 5078, 5098, 5102, 5158, 5186, 5218, 5234, 5266, 5294, 5322, 5326, 5342, 5354,
      5366, 5374, 5378] : List ℕ) ++
  ([5414, 5422, 5426, 5442, 5458, 5462, 5482, 5506, 5534, 5554, 5582, 5602, 5606, 5638, 5666, 5702, 5714, 5718, 5722, 5758, 5774, 5806,
      5818, 5834, 5854] : List ℕ) ++
  ([5862, 5878, 5898, 5906, 5914, 5926, 5938, 5998, 6002, 6046, 6074, 6098, 6122, 6126, 6134, 6158, 6178, 6218, 6234, 6238, 6242, 6274,
      6326, 6334, 6338] : List ℕ) ++
  ([6374, 6382, 6406, 6418, 6442, 6458, 6518, 6598, 6614, 6626, 6638, 6658, 6662, 6686, 6694, 6718, 6742, 6774, 6782, 6814, 6826, 6898,
      6914, 6922, 6926] : List ℕ) ++
  ([6934, 6938, 6982, 6998, 7034, 7054, 7058, 7078, 7082, 7094, 7118, 7158, 7162, 7166, 7186, 7214, 7246, 7262, 7274, 7278, 7286, 7318,
      7382, 7394, 7402] : List ℕ) ++
  ([7418, 7438, 7478, 7534, 7538, 7558, 7586, 7606, 7642, 7666, 7674, 7694, 7702, 7706, 7746, 7754, 7762, 7778, 7814, 7822, 7846, 7862,
      7886, 7926, 7934] : List ℕ) ++
  ([8002, 8006, 8014, 8026, 8054, 8098, 8102, 8114, 8146, 8158, 8182, 8222, 8238, 8254, 8258, 8266, 8278, 8318, 8402, 8434, 8438, 8462,
      8506, 8518, 8522] : List ℕ) ++
  ([8542, 8546, 8578, 8594, 8598, 8654, 8674, 8682, 8698, 8726, 8754, 8782, 8794, 8818, 8846, 8882, 8894, 8914, 8962, 8966, 8986, 8994,
      9014, 9026, 9038] : List ℕ) ++
  ([9046, 9098, 9134, 9138, 9166, 9182, 9186, 9274, 9278, 9286, 9294, 9298, 9318, 9346, 9354, 9358, 9382, 9406, 9442, 9446, 9458, 9502,
      9518, 9566, 9574] : List ℕ) ++
  ([9598, 9602, 9634, 9662, 9678, 9754, 9778, 9818, 9838, 9862, 9866, 9874, 9886, 9902, 9938, 9942, 9946, 9974, 9986, 9998, 10006, 10014,
      10018, 10022, 10078] : List ℕ) ++
  ([10102, 10118, 10174, 10214, 10226, 10238, 10306, 10326, 10334, 10342, 10358, 10378, 10394, 10418, 10462, 10466, 10474, 10546, 10554, 10562, 10594, 10618,
      10694, 10702, 10774] : List ℕ) ++
  ([10806, 10814, 10834, 10862, 10882, 10886, 10898, 10954, 10966, 11002, 11006, 11014, 11042, 11054, 11062, 11114, 11126, 11138, 11146, 11162, 11182, 11262,
      11278, 11302, 11306] : List ℕ) ++
  ([11314, 11318, 11338, 11366, 11386, 11402, 11422, 11434, 11474, 11478, 11486, 11498, 11558, 11566, 11582, 11614, 11642, 11678, 11686, 11698, 11702, 11714,
      11722, 11738, 11758] : List ℕ) ++
  ([11762, 11794, 11846, 11854, 11874, 11906, 11982, 11994, 12014, 12018, 12058, 12086, 12094, 12106, 12146, 12158, 12178, 12182, 12202, 12226, 12242, 12262,
      12266, 12286, 12302] : List ℕ) ++
  ([12346, 12378, 12394, 12406, 12458, 12494, 12514, 12542, 12554, 12634, 12658, 12674, 12678, 12686, 12718, 12722, 12734, 12758, 12778, 12794, 12854, 12898,
      12902, 12946, 12962] : List ℕ) ++
  ([12966, 12982, 13042, 13074, 13094, 13142, 13154, 13198, 13214, 13274, 13306, 13322, 13346, 13358, 13402, 13406, 13418, 13522, 13526, 13586, 13606, 13646,
      13654, 13658, 13666] : List ℕ) ++
  ([13682, 13714, 13722, 13726, 13738, 13742, 13766, 13782, 13798, 13822, 13834] : List ℕ)), m % (2 * d) ≠ d := by
  intro d hd
  simp only [List.mem_append] at hd
  rcases hd with ((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact x53_c0 hP h3P E d h
  · exact x53_c1 hP h3P E d h
  · exact x53_c2 hP h3P E d h
  · exact x53_c3 hP h3P E d h
  · exact x53_c4 hP h3P E d h
  · exact x53_c5 hP h3P E d h
  · exact x53_c6 hP h3P E d h
  · exact x53_c7 hP h3P E d h
  · exact x53_c8 hP h3P E d h
  · exact x53_c9 hP h3P E d h
  · exact x53_c10 hP h3P E d h
  · exact x53_c11 hP h3P E d h
  · exact x53_c12 hP h3P E d h
  · exact x53_c13 hP h3P E d h
  · exact x53_c14 hP h3P E d h
  · exact x53_c15 hP h3P E d h
  · exact x53_c16 hP h3P E d h
  · exact x53_c17 hP h3P E d h

-- Section 2. Helper lemmas and the kernel computation for the survivor form.
-- Every odd k <= 6937 outside the survivor list has a divisor j with 2j an excluded class (kernel computation).
theorem x53_cov {S DL : List ℕ} {lo len : ℕ}
    (h : (List.range' lo len).all (fun k => k % 2 == 0 || S.elem k ||
      DL.any (fun d => d % 4 == 2 && k % (d / 2) == 0)) = true) :
    ∀ k, lo ≤ k → k < lo + len → k % 2 = 1 → k ∉ S → ∃ d ∈ DL, d % 4 = 2 ∧ k % (d / 2) = 0 := by
  intro k h1 h2 hodd hS
  have hk := List.all_eq_true.mp h k (List.mem_range'_1.mpr ⟨h1, h2⟩)
  simp only [Bool.or_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true] at hk
  rcases hk with (h0 | h0) | h0
  · omega
  · exact absurd h0 hS
  · exact h0

-- If a is an odd multiple of 2k and j divides k with 2j = d, then a is an odd multiple of d.
theorem x53_tr {a k d : ℕ} (hdm : d % 4 = 2) (hdk : k % (d / 2) = 0) (hodd : k % 2 = 1)
    (hc : a % (4 * k) = 2 * k) : a % (2 * d) = d := by
  obtain ⟨j, hdj, hjo⟩ : ∃ j, d = 2 * j ∧ j % 2 = 1 := ⟨d / 2, by omega, by omega⟩
  subst hdj
  rw [show 2 * j / 2 = j by omega] at hdk
  obtain ⟨e, rfl⟩ := Nat.dvd_of_mod_eq_zero hdk
  have he : e % 2 = 1 := Nat.odd_iff.mp (Nat.odd_mul.mp (Nat.odd_iff.mpr hodd)).2
  obtain ⟨s, rfl⟩ : ∃ s, e = 2 * s + 1 := ⟨e / 2, by omega⟩
  have h1 := Nat.div_add_mod a (4 * (j * (2 * s + 1)))
  rw [hc] at h1
  have h2 : a = 2 * j + 2 * (2 * j) * ((2 * s + 1) * (a / (4 * (j * (2 * s + 1)))) + s) := by
    nth_rewrite 1 [← h1]; ring
  rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem x53_v0 : (List.range' 0 500).all (fun k => k % 2 == 0 || ([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k ||
    (([10, 14, 18, 22, 26, 30, 34, 38, 42, 46, 50, 54, 58, 62, 66, 70, 74, 78, 82, 86, 90, 94,
      98, 102, 106, 110, 114, 118, 122, 126, 130, 134, 138, 142, 146, 150, 154, 158, 162, 166, 170, 174, 178, 182,
      186, 190, 194, 198, 202, 206, 210, 214, 218, 222, 226, 230, 234, 238, 242, 246, 250, 254] : List ℕ) ++ ([262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398, 422, 446, 454, 458, 466, 478, 482,
      502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694, 698, 718, 758, 766, 778, 794, 802,
      818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006, 1018, 1042, 1046, 1082, 1126, 1138, 1142,
      1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454, 1466, 1478, 1502, 1522, 1546, 1574, 1618,
      1622, 1646, 1654, 1678, 1698, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882, 1894, 1934, 1942, 1982, 1994, 2018,
      2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2238, 2246, 2302, 2306, 2326, 2342, 2362,
      2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638, 2654, 2722, 2734, 2762, 2778,
      2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142, 3158, 3166, 3194, 3202,
      3214, 3218, 3238, 3242, 3254, 3274, 3282, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3558, 3566, 3574, 3578, 3622,
      3642, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3858, 3862, 3866, 3898, 3902, 3918, 3946, 3966, 3974, 3986, 4034,
      4054, 4058, 4062, 4078, 4098, 4138, 4162, 4166, 4178, 4198, 4206, 4222, 4262, 4274, 4282, 4286, 4306, 4406, 4414, 4426, 4442, 4474] : List ℕ) ++
      (([4478, 4486, 4502, 4538, 4546, 4562, 4586, 4614, 4618, 4622, 4666, 4678, 4682, 4694, 4702, 4742, 4754, 4766, 4778, 4782, 4786, 4798,
      4834, 4846, 4874] : List ℕ) ++
  ([4882, 4894, 4918, 4926, 4934, 4946, 4974, 5006, 5062, 5078, 5098, 5102, 5158, 5186, 5218, 5234, 5266, 5294, 5322, 5326, 5342, 5354,
      5366, 5374, 5378] : List ℕ) ++
  ([5414, 5422, 5426, 5442, 5458, 5462, 5482, 5506, 5534, 5554, 5582, 5602, 5606, 5638, 5666, 5702, 5714, 5718, 5722, 5758, 5774, 5806,
      5818, 5834, 5854] : List ℕ) ++
  ([5862, 5878, 5898, 5906, 5914, 5926, 5938, 5998, 6002, 6046, 6074, 6098, 6122, 6126, 6134, 6158, 6178, 6218, 6234, 6238, 6242, 6274,
      6326, 6334, 6338] : List ℕ) ++
  ([6374, 6382, 6406, 6418, 6442, 6458, 6518, 6598, 6614, 6626, 6638, 6658, 6662, 6686, 6694, 6718, 6742, 6774, 6782, 6814, 6826, 6898,
      6914, 6922, 6926] : List ℕ) ++
  ([6934, 6938, 6982, 6998, 7034, 7054, 7058, 7078, 7082, 7094, 7118, 7158, 7162, 7166, 7186, 7214, 7246, 7262, 7274, 7278, 7286, 7318,
      7382, 7394, 7402] : List ℕ) ++
  ([7418, 7438, 7478, 7534, 7538, 7558, 7586, 7606, 7642, 7666, 7674, 7694, 7702, 7706, 7746, 7754, 7762, 7778, 7814, 7822, 7846, 7862,
      7886, 7926, 7934] : List ℕ) ++
  ([8002, 8006, 8014, 8026, 8054, 8098, 8102, 8114, 8146, 8158, 8182, 8222, 8238, 8254, 8258, 8266, 8278, 8318, 8402, 8434, 8438, 8462,
      8506, 8518, 8522] : List ℕ) ++
  ([8542, 8546, 8578, 8594, 8598, 8654, 8674, 8682, 8698, 8726, 8754, 8782, 8794, 8818, 8846, 8882, 8894, 8914, 8962, 8966, 8986, 8994,
      9014, 9026, 9038] : List ℕ) ++
  ([9046, 9098, 9134, 9138, 9166, 9182, 9186, 9274, 9278, 9286, 9294, 9298, 9318, 9346, 9354, 9358, 9382, 9406, 9442, 9446, 9458, 9502,
      9518, 9566, 9574] : List ℕ) ++
  ([9598, 9602, 9634, 9662, 9678, 9754, 9778, 9818, 9838, 9862, 9866, 9874, 9886, 9902, 9938, 9942, 9946, 9974, 9986, 9998, 10006, 10014,
      10018, 10022, 10078] : List ℕ) ++
  ([10102, 10118, 10174, 10214, 10226, 10238, 10306, 10326, 10334, 10342, 10358, 10378, 10394, 10418, 10462, 10466, 10474, 10546, 10554, 10562, 10594, 10618,
      10694, 10702, 10774] : List ℕ) ++
  ([10806, 10814, 10834, 10862, 10882, 10886, 10898, 10954, 10966, 11002, 11006, 11014, 11042, 11054, 11062, 11114, 11126, 11138, 11146, 11162, 11182, 11262,
      11278, 11302, 11306] : List ℕ) ++
  ([11314, 11318, 11338, 11366, 11386, 11402, 11422, 11434, 11474, 11478, 11486, 11498, 11558, 11566, 11582, 11614, 11642, 11678, 11686, 11698, 11702, 11714,
      11722, 11738, 11758] : List ℕ) ++
  ([11762, 11794, 11846, 11854, 11874, 11906, 11982, 11994, 12014, 12018, 12058, 12086, 12094, 12106, 12146, 12158, 12178, 12182, 12202, 12226, 12242, 12262,
      12266, 12286, 12302] : List ℕ) ++
  ([12346, 12378, 12394, 12406, 12458, 12494, 12514, 12542, 12554, 12634, 12658, 12674, 12678, 12686, 12718, 12722, 12734, 12758, 12778, 12794, 12854, 12898,
      12902, 12946, 12962] : List ℕ) ++
  ([12966, 12982, 13042, 13074, 13094, 13142, 13154, 13198, 13214, 13274, 13306, 13322, 13346, 13358, 13402, 13406, 13418, 13522, 13526, 13586, 13606, 13646,
      13654, 13658, 13666] : List ℕ) ++
  ([13682, 13714, 13722, 13726, 13738, 13742, 13766, 13782, 13798, 13822, 13834] : List ℕ))).any (fun d => d % 4 == 2 && k % (d / 2) == 0)) = true := by decide +kernel

theorem x53_v1 : (List.range' 500 500).all (fun k => k % 2 == 0 || ([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k ||
    (([10, 14, 18, 22, 26, 30, 34, 38, 42, 46, 50, 54, 58, 62, 66, 70, 74, 78, 82, 86, 90, 94,
      98, 102, 106, 110, 114, 118, 122, 126, 130, 134, 138, 142, 146, 150, 154, 158, 162, 166, 170, 174, 178, 182,
      186, 190, 194, 198, 202, 206, 210, 214, 218, 222, 226, 230, 234, 238, 242, 246, 250, 254] : List ℕ) ++ ([262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398, 422, 446, 454, 458, 466, 478, 482,
      502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694, 698, 718, 758, 766, 778, 794, 802,
      818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006, 1018, 1042, 1046, 1082, 1126, 1138, 1142,
      1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454, 1466, 1478, 1502, 1522, 1546, 1574, 1618,
      1622, 1646, 1654, 1678, 1698, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882, 1894, 1934, 1942, 1982, 1994, 2018,
      2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2238, 2246, 2302, 2306, 2326, 2342, 2362,
      2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638, 2654, 2722, 2734, 2762, 2778,
      2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142, 3158, 3166, 3194, 3202,
      3214, 3218, 3238, 3242, 3254, 3274, 3282, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3558, 3566, 3574, 3578, 3622,
      3642, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3858, 3862, 3866, 3898, 3902, 3918, 3946, 3966, 3974, 3986, 4034,
      4054, 4058, 4062, 4078, 4098, 4138, 4162, 4166, 4178, 4198, 4206, 4222, 4262, 4274, 4282, 4286, 4306, 4406, 4414, 4426, 4442, 4474] : List ℕ) ++
      (([4478, 4486, 4502, 4538, 4546, 4562, 4586, 4614, 4618, 4622, 4666, 4678, 4682, 4694, 4702, 4742, 4754, 4766, 4778, 4782, 4786, 4798,
      4834, 4846, 4874] : List ℕ) ++
  ([4882, 4894, 4918, 4926, 4934, 4946, 4974, 5006, 5062, 5078, 5098, 5102, 5158, 5186, 5218, 5234, 5266, 5294, 5322, 5326, 5342, 5354,
      5366, 5374, 5378] : List ℕ) ++
  ([5414, 5422, 5426, 5442, 5458, 5462, 5482, 5506, 5534, 5554, 5582, 5602, 5606, 5638, 5666, 5702, 5714, 5718, 5722, 5758, 5774, 5806,
      5818, 5834, 5854] : List ℕ) ++
  ([5862, 5878, 5898, 5906, 5914, 5926, 5938, 5998, 6002, 6046, 6074, 6098, 6122, 6126, 6134, 6158, 6178, 6218, 6234, 6238, 6242, 6274,
      6326, 6334, 6338] : List ℕ) ++
  ([6374, 6382, 6406, 6418, 6442, 6458, 6518, 6598, 6614, 6626, 6638, 6658, 6662, 6686, 6694, 6718, 6742, 6774, 6782, 6814, 6826, 6898,
      6914, 6922, 6926] : List ℕ) ++
  ([6934, 6938, 6982, 6998, 7034, 7054, 7058, 7078, 7082, 7094, 7118, 7158, 7162, 7166, 7186, 7214, 7246, 7262, 7274, 7278, 7286, 7318,
      7382, 7394, 7402] : List ℕ) ++
  ([7418, 7438, 7478, 7534, 7538, 7558, 7586, 7606, 7642, 7666, 7674, 7694, 7702, 7706, 7746, 7754, 7762, 7778, 7814, 7822, 7846, 7862,
      7886, 7926, 7934] : List ℕ) ++
  ([8002, 8006, 8014, 8026, 8054, 8098, 8102, 8114, 8146, 8158, 8182, 8222, 8238, 8254, 8258, 8266, 8278, 8318, 8402, 8434, 8438, 8462,
      8506, 8518, 8522] : List ℕ) ++
  ([8542, 8546, 8578, 8594, 8598, 8654, 8674, 8682, 8698, 8726, 8754, 8782, 8794, 8818, 8846, 8882, 8894, 8914, 8962, 8966, 8986, 8994,
      9014, 9026, 9038] : List ℕ) ++
  ([9046, 9098, 9134, 9138, 9166, 9182, 9186, 9274, 9278, 9286, 9294, 9298, 9318, 9346, 9354, 9358, 9382, 9406, 9442, 9446, 9458, 9502,
      9518, 9566, 9574] : List ℕ) ++
  ([9598, 9602, 9634, 9662, 9678, 9754, 9778, 9818, 9838, 9862, 9866, 9874, 9886, 9902, 9938, 9942, 9946, 9974, 9986, 9998, 10006, 10014,
      10018, 10022, 10078] : List ℕ) ++
  ([10102, 10118, 10174, 10214, 10226, 10238, 10306, 10326, 10334, 10342, 10358, 10378, 10394, 10418, 10462, 10466, 10474, 10546, 10554, 10562, 10594, 10618,
      10694, 10702, 10774] : List ℕ) ++
  ([10806, 10814, 10834, 10862, 10882, 10886, 10898, 10954, 10966, 11002, 11006, 11014, 11042, 11054, 11062, 11114, 11126, 11138, 11146, 11162, 11182, 11262,
      11278, 11302, 11306] : List ℕ) ++
  ([11314, 11318, 11338, 11366, 11386, 11402, 11422, 11434, 11474, 11478, 11486, 11498, 11558, 11566, 11582, 11614, 11642, 11678, 11686, 11698, 11702, 11714,
      11722, 11738, 11758] : List ℕ) ++
  ([11762, 11794, 11846, 11854, 11874, 11906, 11982, 11994, 12014, 12018, 12058, 12086, 12094, 12106, 12146, 12158, 12178, 12182, 12202, 12226, 12242, 12262,
      12266, 12286, 12302] : List ℕ) ++
  ([12346, 12378, 12394, 12406, 12458, 12494, 12514, 12542, 12554, 12634, 12658, 12674, 12678, 12686, 12718, 12722, 12734, 12758, 12778, 12794, 12854, 12898,
      12902, 12946, 12962] : List ℕ) ++
  ([12966, 12982, 13042, 13074, 13094, 13142, 13154, 13198, 13214, 13274, 13306, 13322, 13346, 13358, 13402, 13406, 13418, 13522, 13526, 13586, 13606, 13646,
      13654, 13658, 13666] : List ℕ) ++
  ([13682, 13714, 13722, 13726, 13738, 13742, 13766, 13782, 13798, 13822, 13834] : List ℕ))).any (fun d => d % 4 == 2 && k % (d / 2) == 0)) = true := by decide +kernel

theorem x53_v2 : (List.range' 1000 500).all (fun k => k % 2 == 0 || ([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k ||
    (([10, 14, 18, 22, 26, 30, 34, 38, 42, 46, 50, 54, 58, 62, 66, 70, 74, 78, 82, 86, 90, 94,
      98, 102, 106, 110, 114, 118, 122, 126, 130, 134, 138, 142, 146, 150, 154, 158, 162, 166, 170, 174, 178, 182,
      186, 190, 194, 198, 202, 206, 210, 214, 218, 222, 226, 230, 234, 238, 242, 246, 250, 254] : List ℕ) ++ ([262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398, 422, 446, 454, 458, 466, 478, 482,
      502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694, 698, 718, 758, 766, 778, 794, 802,
      818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006, 1018, 1042, 1046, 1082, 1126, 1138, 1142,
      1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454, 1466, 1478, 1502, 1522, 1546, 1574, 1618,
      1622, 1646, 1654, 1678, 1698, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882, 1894, 1934, 1942, 1982, 1994, 2018,
      2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2238, 2246, 2302, 2306, 2326, 2342, 2362,
      2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638, 2654, 2722, 2734, 2762, 2778,
      2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142, 3158, 3166, 3194, 3202,
      3214, 3218, 3238, 3242, 3254, 3274, 3282, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3558, 3566, 3574, 3578, 3622,
      3642, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3858, 3862, 3866, 3898, 3902, 3918, 3946, 3966, 3974, 3986, 4034,
      4054, 4058, 4062, 4078, 4098, 4138, 4162, 4166, 4178, 4198, 4206, 4222, 4262, 4274, 4282, 4286, 4306, 4406, 4414, 4426, 4442, 4474] : List ℕ) ++
      (([4478, 4486, 4502, 4538, 4546, 4562, 4586, 4614, 4618, 4622, 4666, 4678, 4682, 4694, 4702, 4742, 4754, 4766, 4778, 4782, 4786, 4798,
      4834, 4846, 4874] : List ℕ) ++
  ([4882, 4894, 4918, 4926, 4934, 4946, 4974, 5006, 5062, 5078, 5098, 5102, 5158, 5186, 5218, 5234, 5266, 5294, 5322, 5326, 5342, 5354,
      5366, 5374, 5378] : List ℕ) ++
  ([5414, 5422, 5426, 5442, 5458, 5462, 5482, 5506, 5534, 5554, 5582, 5602, 5606, 5638, 5666, 5702, 5714, 5718, 5722, 5758, 5774, 5806,
      5818, 5834, 5854] : List ℕ) ++
  ([5862, 5878, 5898, 5906, 5914, 5926, 5938, 5998, 6002, 6046, 6074, 6098, 6122, 6126, 6134, 6158, 6178, 6218, 6234, 6238, 6242, 6274,
      6326, 6334, 6338] : List ℕ) ++
  ([6374, 6382, 6406, 6418, 6442, 6458, 6518, 6598, 6614, 6626, 6638, 6658, 6662, 6686, 6694, 6718, 6742, 6774, 6782, 6814, 6826, 6898,
      6914, 6922, 6926] : List ℕ) ++
  ([6934, 6938, 6982, 6998, 7034, 7054, 7058, 7078, 7082, 7094, 7118, 7158, 7162, 7166, 7186, 7214, 7246, 7262, 7274, 7278, 7286, 7318,
      7382, 7394, 7402] : List ℕ) ++
  ([7418, 7438, 7478, 7534, 7538, 7558, 7586, 7606, 7642, 7666, 7674, 7694, 7702, 7706, 7746, 7754, 7762, 7778, 7814, 7822, 7846, 7862,
      7886, 7926, 7934] : List ℕ) ++
  ([8002, 8006, 8014, 8026, 8054, 8098, 8102, 8114, 8146, 8158, 8182, 8222, 8238, 8254, 8258, 8266, 8278, 8318, 8402, 8434, 8438, 8462,
      8506, 8518, 8522] : List ℕ) ++
  ([8542, 8546, 8578, 8594, 8598, 8654, 8674, 8682, 8698, 8726, 8754, 8782, 8794, 8818, 8846, 8882, 8894, 8914, 8962, 8966, 8986, 8994,
      9014, 9026, 9038] : List ℕ) ++
  ([9046, 9098, 9134, 9138, 9166, 9182, 9186, 9274, 9278, 9286, 9294, 9298, 9318, 9346, 9354, 9358, 9382, 9406, 9442, 9446, 9458, 9502,
      9518, 9566, 9574] : List ℕ) ++
  ([9598, 9602, 9634, 9662, 9678, 9754, 9778, 9818, 9838, 9862, 9866, 9874, 9886, 9902, 9938, 9942, 9946, 9974, 9986, 9998, 10006, 10014,
      10018, 10022, 10078] : List ℕ) ++
  ([10102, 10118, 10174, 10214, 10226, 10238, 10306, 10326, 10334, 10342, 10358, 10378, 10394, 10418, 10462, 10466, 10474, 10546, 10554, 10562, 10594, 10618,
      10694, 10702, 10774] : List ℕ) ++
  ([10806, 10814, 10834, 10862, 10882, 10886, 10898, 10954, 10966, 11002, 11006, 11014, 11042, 11054, 11062, 11114, 11126, 11138, 11146, 11162, 11182, 11262,
      11278, 11302, 11306] : List ℕ) ++
  ([11314, 11318, 11338, 11366, 11386, 11402, 11422, 11434, 11474, 11478, 11486, 11498, 11558, 11566, 11582, 11614, 11642, 11678, 11686, 11698, 11702, 11714,
      11722, 11738, 11758] : List ℕ) ++
  ([11762, 11794, 11846, 11854, 11874, 11906, 11982, 11994, 12014, 12018, 12058, 12086, 12094, 12106, 12146, 12158, 12178, 12182, 12202, 12226, 12242, 12262,
      12266, 12286, 12302] : List ℕ) ++
  ([12346, 12378, 12394, 12406, 12458, 12494, 12514, 12542, 12554, 12634, 12658, 12674, 12678, 12686, 12718, 12722, 12734, 12758, 12778, 12794, 12854, 12898,
      12902, 12946, 12962] : List ℕ) ++
  ([12966, 12982, 13042, 13074, 13094, 13142, 13154, 13198, 13214, 13274, 13306, 13322, 13346, 13358, 13402, 13406, 13418, 13522, 13526, 13586, 13606, 13646,
      13654, 13658, 13666] : List ℕ) ++
  ([13682, 13714, 13722, 13726, 13738, 13742, 13766, 13782, 13798, 13822, 13834] : List ℕ))).any (fun d => d % 4 == 2 && k % (d / 2) == 0)) = true := by decide +kernel

theorem x53_v3 : (List.range' 1500 500).all (fun k => k % 2 == 0 || ([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k ||
    (([10, 14, 18, 22, 26, 30, 34, 38, 42, 46, 50, 54, 58, 62, 66, 70, 74, 78, 82, 86, 90, 94,
      98, 102, 106, 110, 114, 118, 122, 126, 130, 134, 138, 142, 146, 150, 154, 158, 162, 166, 170, 174, 178, 182,
      186, 190, 194, 198, 202, 206, 210, 214, 218, 222, 226, 230, 234, 238, 242, 246, 250, 254] : List ℕ) ++ ([262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398, 422, 446, 454, 458, 466, 478, 482,
      502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694, 698, 718, 758, 766, 778, 794, 802,
      818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006, 1018, 1042, 1046, 1082, 1126, 1138, 1142,
      1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454, 1466, 1478, 1502, 1522, 1546, 1574, 1618,
      1622, 1646, 1654, 1678, 1698, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882, 1894, 1934, 1942, 1982, 1994, 2018,
      2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2238, 2246, 2302, 2306, 2326, 2342, 2362,
      2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638, 2654, 2722, 2734, 2762, 2778,
      2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142, 3158, 3166, 3194, 3202,
      3214, 3218, 3238, 3242, 3254, 3274, 3282, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3558, 3566, 3574, 3578, 3622,
      3642, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3858, 3862, 3866, 3898, 3902, 3918, 3946, 3966, 3974, 3986, 4034,
      4054, 4058, 4062, 4078, 4098, 4138, 4162, 4166, 4178, 4198, 4206, 4222, 4262, 4274, 4282, 4286, 4306, 4406, 4414, 4426, 4442, 4474] : List ℕ) ++
      (([4478, 4486, 4502, 4538, 4546, 4562, 4586, 4614, 4618, 4622, 4666, 4678, 4682, 4694, 4702, 4742, 4754, 4766, 4778, 4782, 4786, 4798,
      4834, 4846, 4874] : List ℕ) ++
  ([4882, 4894, 4918, 4926, 4934, 4946, 4974, 5006, 5062, 5078, 5098, 5102, 5158, 5186, 5218, 5234, 5266, 5294, 5322, 5326, 5342, 5354,
      5366, 5374, 5378] : List ℕ) ++
  ([5414, 5422, 5426, 5442, 5458, 5462, 5482, 5506, 5534, 5554, 5582, 5602, 5606, 5638, 5666, 5702, 5714, 5718, 5722, 5758, 5774, 5806,
      5818, 5834, 5854] : List ℕ) ++
  ([5862, 5878, 5898, 5906, 5914, 5926, 5938, 5998, 6002, 6046, 6074, 6098, 6122, 6126, 6134, 6158, 6178, 6218, 6234, 6238, 6242, 6274,
      6326, 6334, 6338] : List ℕ) ++
  ([6374, 6382, 6406, 6418, 6442, 6458, 6518, 6598, 6614, 6626, 6638, 6658, 6662, 6686, 6694, 6718, 6742, 6774, 6782, 6814, 6826, 6898,
      6914, 6922, 6926] : List ℕ) ++
  ([6934, 6938, 6982, 6998, 7034, 7054, 7058, 7078, 7082, 7094, 7118, 7158, 7162, 7166, 7186, 7214, 7246, 7262, 7274, 7278, 7286, 7318,
      7382, 7394, 7402] : List ℕ) ++
  ([7418, 7438, 7478, 7534, 7538, 7558, 7586, 7606, 7642, 7666, 7674, 7694, 7702, 7706, 7746, 7754, 7762, 7778, 7814, 7822, 7846, 7862,
      7886, 7926, 7934] : List ℕ) ++
  ([8002, 8006, 8014, 8026, 8054, 8098, 8102, 8114, 8146, 8158, 8182, 8222, 8238, 8254, 8258, 8266, 8278, 8318, 8402, 8434, 8438, 8462,
      8506, 8518, 8522] : List ℕ) ++
  ([8542, 8546, 8578, 8594, 8598, 8654, 8674, 8682, 8698, 8726, 8754, 8782, 8794, 8818, 8846, 8882, 8894, 8914, 8962, 8966, 8986, 8994,
      9014, 9026, 9038] : List ℕ) ++
  ([9046, 9098, 9134, 9138, 9166, 9182, 9186, 9274, 9278, 9286, 9294, 9298, 9318, 9346, 9354, 9358, 9382, 9406, 9442, 9446, 9458, 9502,
      9518, 9566, 9574] : List ℕ) ++
  ([9598, 9602, 9634, 9662, 9678, 9754, 9778, 9818, 9838, 9862, 9866, 9874, 9886, 9902, 9938, 9942, 9946, 9974, 9986, 9998, 10006, 10014,
      10018, 10022, 10078] : List ℕ) ++
  ([10102, 10118, 10174, 10214, 10226, 10238, 10306, 10326, 10334, 10342, 10358, 10378, 10394, 10418, 10462, 10466, 10474, 10546, 10554, 10562, 10594, 10618,
      10694, 10702, 10774] : List ℕ) ++
  ([10806, 10814, 10834, 10862, 10882, 10886, 10898, 10954, 10966, 11002, 11006, 11014, 11042, 11054, 11062, 11114, 11126, 11138, 11146, 11162, 11182, 11262,
      11278, 11302, 11306] : List ℕ) ++
  ([11314, 11318, 11338, 11366, 11386, 11402, 11422, 11434, 11474, 11478, 11486, 11498, 11558, 11566, 11582, 11614, 11642, 11678, 11686, 11698, 11702, 11714,
      11722, 11738, 11758] : List ℕ) ++
  ([11762, 11794, 11846, 11854, 11874, 11906, 11982, 11994, 12014, 12018, 12058, 12086, 12094, 12106, 12146, 12158, 12178, 12182, 12202, 12226, 12242, 12262,
      12266, 12286, 12302] : List ℕ) ++
  ([12346, 12378, 12394, 12406, 12458, 12494, 12514, 12542, 12554, 12634, 12658, 12674, 12678, 12686, 12718, 12722, 12734, 12758, 12778, 12794, 12854, 12898,
      12902, 12946, 12962] : List ℕ) ++
  ([12966, 12982, 13042, 13074, 13094, 13142, 13154, 13198, 13214, 13274, 13306, 13322, 13346, 13358, 13402, 13406, 13418, 13522, 13526, 13586, 13606, 13646,
      13654, 13658, 13666] : List ℕ) ++
  ([13682, 13714, 13722, 13726, 13738, 13742, 13766, 13782, 13798, 13822, 13834] : List ℕ))).any (fun d => d % 4 == 2 && k % (d / 2) == 0)) = true := by decide +kernel

theorem x53_v4 : (List.range' 2000 500).all (fun k => k % 2 == 0 || ([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k ||
    (([10, 14, 18, 22, 26, 30, 34, 38, 42, 46, 50, 54, 58, 62, 66, 70, 74, 78, 82, 86, 90, 94,
      98, 102, 106, 110, 114, 118, 122, 126, 130, 134, 138, 142, 146, 150, 154, 158, 162, 166, 170, 174, 178, 182,
      186, 190, 194, 198, 202, 206, 210, 214, 218, 222, 226, 230, 234, 238, 242, 246, 250, 254] : List ℕ) ++ ([262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398, 422, 446, 454, 458, 466, 478, 482,
      502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694, 698, 718, 758, 766, 778, 794, 802,
      818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006, 1018, 1042, 1046, 1082, 1126, 1138, 1142,
      1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454, 1466, 1478, 1502, 1522, 1546, 1574, 1618,
      1622, 1646, 1654, 1678, 1698, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882, 1894, 1934, 1942, 1982, 1994, 2018,
      2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2238, 2246, 2302, 2306, 2326, 2342, 2362,
      2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638, 2654, 2722, 2734, 2762, 2778,
      2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142, 3158, 3166, 3194, 3202,
      3214, 3218, 3238, 3242, 3254, 3274, 3282, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3558, 3566, 3574, 3578, 3622,
      3642, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3858, 3862, 3866, 3898, 3902, 3918, 3946, 3966, 3974, 3986, 4034,
      4054, 4058, 4062, 4078, 4098, 4138, 4162, 4166, 4178, 4198, 4206, 4222, 4262, 4274, 4282, 4286, 4306, 4406, 4414, 4426, 4442, 4474] : List ℕ) ++
      (([4478, 4486, 4502, 4538, 4546, 4562, 4586, 4614, 4618, 4622, 4666, 4678, 4682, 4694, 4702, 4742, 4754, 4766, 4778, 4782, 4786, 4798,
      4834, 4846, 4874] : List ℕ) ++
  ([4882, 4894, 4918, 4926, 4934, 4946, 4974, 5006, 5062, 5078, 5098, 5102, 5158, 5186, 5218, 5234, 5266, 5294, 5322, 5326, 5342, 5354,
      5366, 5374, 5378] : List ℕ) ++
  ([5414, 5422, 5426, 5442, 5458, 5462, 5482, 5506, 5534, 5554, 5582, 5602, 5606, 5638, 5666, 5702, 5714, 5718, 5722, 5758, 5774, 5806,
      5818, 5834, 5854] : List ℕ) ++
  ([5862, 5878, 5898, 5906, 5914, 5926, 5938, 5998, 6002, 6046, 6074, 6098, 6122, 6126, 6134, 6158, 6178, 6218, 6234, 6238, 6242, 6274,
      6326, 6334, 6338] : List ℕ) ++
  ([6374, 6382, 6406, 6418, 6442, 6458, 6518, 6598, 6614, 6626, 6638, 6658, 6662, 6686, 6694, 6718, 6742, 6774, 6782, 6814, 6826, 6898,
      6914, 6922, 6926] : List ℕ) ++
  ([6934, 6938, 6982, 6998, 7034, 7054, 7058, 7078, 7082, 7094, 7118, 7158, 7162, 7166, 7186, 7214, 7246, 7262, 7274, 7278, 7286, 7318,
      7382, 7394, 7402] : List ℕ) ++
  ([7418, 7438, 7478, 7534, 7538, 7558, 7586, 7606, 7642, 7666, 7674, 7694, 7702, 7706, 7746, 7754, 7762, 7778, 7814, 7822, 7846, 7862,
      7886, 7926, 7934] : List ℕ) ++
  ([8002, 8006, 8014, 8026, 8054, 8098, 8102, 8114, 8146, 8158, 8182, 8222, 8238, 8254, 8258, 8266, 8278, 8318, 8402, 8434, 8438, 8462,
      8506, 8518, 8522] : List ℕ) ++
  ([8542, 8546, 8578, 8594, 8598, 8654, 8674, 8682, 8698, 8726, 8754, 8782, 8794, 8818, 8846, 8882, 8894, 8914, 8962, 8966, 8986, 8994,
      9014, 9026, 9038] : List ℕ) ++
  ([9046, 9098, 9134, 9138, 9166, 9182, 9186, 9274, 9278, 9286, 9294, 9298, 9318, 9346, 9354, 9358, 9382, 9406, 9442, 9446, 9458, 9502,
      9518, 9566, 9574] : List ℕ) ++
  ([9598, 9602, 9634, 9662, 9678, 9754, 9778, 9818, 9838, 9862, 9866, 9874, 9886, 9902, 9938, 9942, 9946, 9974, 9986, 9998, 10006, 10014,
      10018, 10022, 10078] : List ℕ) ++
  ([10102, 10118, 10174, 10214, 10226, 10238, 10306, 10326, 10334, 10342, 10358, 10378, 10394, 10418, 10462, 10466, 10474, 10546, 10554, 10562, 10594, 10618,
      10694, 10702, 10774] : List ℕ) ++
  ([10806, 10814, 10834, 10862, 10882, 10886, 10898, 10954, 10966, 11002, 11006, 11014, 11042, 11054, 11062, 11114, 11126, 11138, 11146, 11162, 11182, 11262,
      11278, 11302, 11306] : List ℕ) ++
  ([11314, 11318, 11338, 11366, 11386, 11402, 11422, 11434, 11474, 11478, 11486, 11498, 11558, 11566, 11582, 11614, 11642, 11678, 11686, 11698, 11702, 11714,
      11722, 11738, 11758] : List ℕ) ++
  ([11762, 11794, 11846, 11854, 11874, 11906, 11982, 11994, 12014, 12018, 12058, 12086, 12094, 12106, 12146, 12158, 12178, 12182, 12202, 12226, 12242, 12262,
      12266, 12286, 12302] : List ℕ) ++
  ([12346, 12378, 12394, 12406, 12458, 12494, 12514, 12542, 12554, 12634, 12658, 12674, 12678, 12686, 12718, 12722, 12734, 12758, 12778, 12794, 12854, 12898,
      12902, 12946, 12962] : List ℕ) ++
  ([12966, 12982, 13042, 13074, 13094, 13142, 13154, 13198, 13214, 13274, 13306, 13322, 13346, 13358, 13402, 13406, 13418, 13522, 13526, 13586, 13606, 13646,
      13654, 13658, 13666] : List ℕ) ++
  ([13682, 13714, 13722, 13726, 13738, 13742, 13766, 13782, 13798, 13822, 13834] : List ℕ))).any (fun d => d % 4 == 2 && k % (d / 2) == 0)) = true := by decide +kernel

theorem x53_v5 : (List.range' 2500 500).all (fun k => k % 2 == 0 || ([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k ||
    (([10, 14, 18, 22, 26, 30, 34, 38, 42, 46, 50, 54, 58, 62, 66, 70, 74, 78, 82, 86, 90, 94,
      98, 102, 106, 110, 114, 118, 122, 126, 130, 134, 138, 142, 146, 150, 154, 158, 162, 166, 170, 174, 178, 182,
      186, 190, 194, 198, 202, 206, 210, 214, 218, 222, 226, 230, 234, 238, 242, 246, 250, 254] : List ℕ) ++ ([262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398, 422, 446, 454, 458, 466, 478, 482,
      502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694, 698, 718, 758, 766, 778, 794, 802,
      818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006, 1018, 1042, 1046, 1082, 1126, 1138, 1142,
      1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454, 1466, 1478, 1502, 1522, 1546, 1574, 1618,
      1622, 1646, 1654, 1678, 1698, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882, 1894, 1934, 1942, 1982, 1994, 2018,
      2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2238, 2246, 2302, 2306, 2326, 2342, 2362,
      2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638, 2654, 2722, 2734, 2762, 2778,
      2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142, 3158, 3166, 3194, 3202,
      3214, 3218, 3238, 3242, 3254, 3274, 3282, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3558, 3566, 3574, 3578, 3622,
      3642, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3858, 3862, 3866, 3898, 3902, 3918, 3946, 3966, 3974, 3986, 4034,
      4054, 4058, 4062, 4078, 4098, 4138, 4162, 4166, 4178, 4198, 4206, 4222, 4262, 4274, 4282, 4286, 4306, 4406, 4414, 4426, 4442, 4474] : List ℕ) ++
      (([4478, 4486, 4502, 4538, 4546, 4562, 4586, 4614, 4618, 4622, 4666, 4678, 4682, 4694, 4702, 4742, 4754, 4766, 4778, 4782, 4786, 4798,
      4834, 4846, 4874] : List ℕ) ++
  ([4882, 4894, 4918, 4926, 4934, 4946, 4974, 5006, 5062, 5078, 5098, 5102, 5158, 5186, 5218, 5234, 5266, 5294, 5322, 5326, 5342, 5354,
      5366, 5374, 5378] : List ℕ) ++
  ([5414, 5422, 5426, 5442, 5458, 5462, 5482, 5506, 5534, 5554, 5582, 5602, 5606, 5638, 5666, 5702, 5714, 5718, 5722, 5758, 5774, 5806,
      5818, 5834, 5854] : List ℕ) ++
  ([5862, 5878, 5898, 5906, 5914, 5926, 5938, 5998, 6002, 6046, 6074, 6098, 6122, 6126, 6134, 6158, 6178, 6218, 6234, 6238, 6242, 6274,
      6326, 6334, 6338] : List ℕ) ++
  ([6374, 6382, 6406, 6418, 6442, 6458, 6518, 6598, 6614, 6626, 6638, 6658, 6662, 6686, 6694, 6718, 6742, 6774, 6782, 6814, 6826, 6898,
      6914, 6922, 6926] : List ℕ) ++
  ([6934, 6938, 6982, 6998, 7034, 7054, 7058, 7078, 7082, 7094, 7118, 7158, 7162, 7166, 7186, 7214, 7246, 7262, 7274, 7278, 7286, 7318,
      7382, 7394, 7402] : List ℕ) ++
  ([7418, 7438, 7478, 7534, 7538, 7558, 7586, 7606, 7642, 7666, 7674, 7694, 7702, 7706, 7746, 7754, 7762, 7778, 7814, 7822, 7846, 7862,
      7886, 7926, 7934] : List ℕ) ++
  ([8002, 8006, 8014, 8026, 8054, 8098, 8102, 8114, 8146, 8158, 8182, 8222, 8238, 8254, 8258, 8266, 8278, 8318, 8402, 8434, 8438, 8462,
      8506, 8518, 8522] : List ℕ) ++
  ([8542, 8546, 8578, 8594, 8598, 8654, 8674, 8682, 8698, 8726, 8754, 8782, 8794, 8818, 8846, 8882, 8894, 8914, 8962, 8966, 8986, 8994,
      9014, 9026, 9038] : List ℕ) ++
  ([9046, 9098, 9134, 9138, 9166, 9182, 9186, 9274, 9278, 9286, 9294, 9298, 9318, 9346, 9354, 9358, 9382, 9406, 9442, 9446, 9458, 9502,
      9518, 9566, 9574] : List ℕ) ++
  ([9598, 9602, 9634, 9662, 9678, 9754, 9778, 9818, 9838, 9862, 9866, 9874, 9886, 9902, 9938, 9942, 9946, 9974, 9986, 9998, 10006, 10014,
      10018, 10022, 10078] : List ℕ) ++
  ([10102, 10118, 10174, 10214, 10226, 10238, 10306, 10326, 10334, 10342, 10358, 10378, 10394, 10418, 10462, 10466, 10474, 10546, 10554, 10562, 10594, 10618,
      10694, 10702, 10774] : List ℕ) ++
  ([10806, 10814, 10834, 10862, 10882, 10886, 10898, 10954, 10966, 11002, 11006, 11014, 11042, 11054, 11062, 11114, 11126, 11138, 11146, 11162, 11182, 11262,
      11278, 11302, 11306] : List ℕ) ++
  ([11314, 11318, 11338, 11366, 11386, 11402, 11422, 11434, 11474, 11478, 11486, 11498, 11558, 11566, 11582, 11614, 11642, 11678, 11686, 11698, 11702, 11714,
      11722, 11738, 11758] : List ℕ) ++
  ([11762, 11794, 11846, 11854, 11874, 11906, 11982, 11994, 12014, 12018, 12058, 12086, 12094, 12106, 12146, 12158, 12178, 12182, 12202, 12226, 12242, 12262,
      12266, 12286, 12302] : List ℕ) ++
  ([12346, 12378, 12394, 12406, 12458, 12494, 12514, 12542, 12554, 12634, 12658, 12674, 12678, 12686, 12718, 12722, 12734, 12758, 12778, 12794, 12854, 12898,
      12902, 12946, 12962] : List ℕ) ++
  ([12966, 12982, 13042, 13074, 13094, 13142, 13154, 13198, 13214, 13274, 13306, 13322, 13346, 13358, 13402, 13406, 13418, 13522, 13526, 13586, 13606, 13646,
      13654, 13658, 13666] : List ℕ) ++
  ([13682, 13714, 13722, 13726, 13738, 13742, 13766, 13782, 13798, 13822, 13834] : List ℕ))).any (fun d => d % 4 == 2 && k % (d / 2) == 0)) = true := by decide +kernel

theorem x53_v6 : (List.range' 3000 500).all (fun k => k % 2 == 0 || ([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k ||
    (([10, 14, 18, 22, 26, 30, 34, 38, 42, 46, 50, 54, 58, 62, 66, 70, 74, 78, 82, 86, 90, 94,
      98, 102, 106, 110, 114, 118, 122, 126, 130, 134, 138, 142, 146, 150, 154, 158, 162, 166, 170, 174, 178, 182,
      186, 190, 194, 198, 202, 206, 210, 214, 218, 222, 226, 230, 234, 238, 242, 246, 250, 254] : List ℕ) ++ ([262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398, 422, 446, 454, 458, 466, 478, 482,
      502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694, 698, 718, 758, 766, 778, 794, 802,
      818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006, 1018, 1042, 1046, 1082, 1126, 1138, 1142,
      1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454, 1466, 1478, 1502, 1522, 1546, 1574, 1618,
      1622, 1646, 1654, 1678, 1698, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882, 1894, 1934, 1942, 1982, 1994, 2018,
      2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2238, 2246, 2302, 2306, 2326, 2342, 2362,
      2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638, 2654, 2722, 2734, 2762, 2778,
      2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142, 3158, 3166, 3194, 3202,
      3214, 3218, 3238, 3242, 3254, 3274, 3282, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3558, 3566, 3574, 3578, 3622,
      3642, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3858, 3862, 3866, 3898, 3902, 3918, 3946, 3966, 3974, 3986, 4034,
      4054, 4058, 4062, 4078, 4098, 4138, 4162, 4166, 4178, 4198, 4206, 4222, 4262, 4274, 4282, 4286, 4306, 4406, 4414, 4426, 4442, 4474] : List ℕ) ++
      (([4478, 4486, 4502, 4538, 4546, 4562, 4586, 4614, 4618, 4622, 4666, 4678, 4682, 4694, 4702, 4742, 4754, 4766, 4778, 4782, 4786, 4798,
      4834, 4846, 4874] : List ℕ) ++
  ([4882, 4894, 4918, 4926, 4934, 4946, 4974, 5006, 5062, 5078, 5098, 5102, 5158, 5186, 5218, 5234, 5266, 5294, 5322, 5326, 5342, 5354,
      5366, 5374, 5378] : List ℕ) ++
  ([5414, 5422, 5426, 5442, 5458, 5462, 5482, 5506, 5534, 5554, 5582, 5602, 5606, 5638, 5666, 5702, 5714, 5718, 5722, 5758, 5774, 5806,
      5818, 5834, 5854] : List ℕ) ++
  ([5862, 5878, 5898, 5906, 5914, 5926, 5938, 5998, 6002, 6046, 6074, 6098, 6122, 6126, 6134, 6158, 6178, 6218, 6234, 6238, 6242, 6274,
      6326, 6334, 6338] : List ℕ) ++
  ([6374, 6382, 6406, 6418, 6442, 6458, 6518, 6598, 6614, 6626, 6638, 6658, 6662, 6686, 6694, 6718, 6742, 6774, 6782, 6814, 6826, 6898,
      6914, 6922, 6926] : List ℕ) ++
  ([6934, 6938, 6982, 6998, 7034, 7054, 7058, 7078, 7082, 7094, 7118, 7158, 7162, 7166, 7186, 7214, 7246, 7262, 7274, 7278, 7286, 7318,
      7382, 7394, 7402] : List ℕ) ++
  ([7418, 7438, 7478, 7534, 7538, 7558, 7586, 7606, 7642, 7666, 7674, 7694, 7702, 7706, 7746, 7754, 7762, 7778, 7814, 7822, 7846, 7862,
      7886, 7926, 7934] : List ℕ) ++
  ([8002, 8006, 8014, 8026, 8054, 8098, 8102, 8114, 8146, 8158, 8182, 8222, 8238, 8254, 8258, 8266, 8278, 8318, 8402, 8434, 8438, 8462,
      8506, 8518, 8522] : List ℕ) ++
  ([8542, 8546, 8578, 8594, 8598, 8654, 8674, 8682, 8698, 8726, 8754, 8782, 8794, 8818, 8846, 8882, 8894, 8914, 8962, 8966, 8986, 8994,
      9014, 9026, 9038] : List ℕ) ++
  ([9046, 9098, 9134, 9138, 9166, 9182, 9186, 9274, 9278, 9286, 9294, 9298, 9318, 9346, 9354, 9358, 9382, 9406, 9442, 9446, 9458, 9502,
      9518, 9566, 9574] : List ℕ) ++
  ([9598, 9602, 9634, 9662, 9678, 9754, 9778, 9818, 9838, 9862, 9866, 9874, 9886, 9902, 9938, 9942, 9946, 9974, 9986, 9998, 10006, 10014,
      10018, 10022, 10078] : List ℕ) ++
  ([10102, 10118, 10174, 10214, 10226, 10238, 10306, 10326, 10334, 10342, 10358, 10378, 10394, 10418, 10462, 10466, 10474, 10546, 10554, 10562, 10594, 10618,
      10694, 10702, 10774] : List ℕ) ++
  ([10806, 10814, 10834, 10862, 10882, 10886, 10898, 10954, 10966, 11002, 11006, 11014, 11042, 11054, 11062, 11114, 11126, 11138, 11146, 11162, 11182, 11262,
      11278, 11302, 11306] : List ℕ) ++
  ([11314, 11318, 11338, 11366, 11386, 11402, 11422, 11434, 11474, 11478, 11486, 11498, 11558, 11566, 11582, 11614, 11642, 11678, 11686, 11698, 11702, 11714,
      11722, 11738, 11758] : List ℕ) ++
  ([11762, 11794, 11846, 11854, 11874, 11906, 11982, 11994, 12014, 12018, 12058, 12086, 12094, 12106, 12146, 12158, 12178, 12182, 12202, 12226, 12242, 12262,
      12266, 12286, 12302] : List ℕ) ++
  ([12346, 12378, 12394, 12406, 12458, 12494, 12514, 12542, 12554, 12634, 12658, 12674, 12678, 12686, 12718, 12722, 12734, 12758, 12778, 12794, 12854, 12898,
      12902, 12946, 12962] : List ℕ) ++
  ([12966, 12982, 13042, 13074, 13094, 13142, 13154, 13198, 13214, 13274, 13306, 13322, 13346, 13358, 13402, 13406, 13418, 13522, 13526, 13586, 13606, 13646,
      13654, 13658, 13666] : List ℕ) ++
  ([13682, 13714, 13722, 13726, 13738, 13742, 13766, 13782, 13798, 13822, 13834] : List ℕ))).any (fun d => d % 4 == 2 && k % (d / 2) == 0)) = true := by decide +kernel

theorem x53_v7 : (List.range' 3500 500).all (fun k => k % 2 == 0 || ([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k ||
    (([10, 14, 18, 22, 26, 30, 34, 38, 42, 46, 50, 54, 58, 62, 66, 70, 74, 78, 82, 86, 90, 94,
      98, 102, 106, 110, 114, 118, 122, 126, 130, 134, 138, 142, 146, 150, 154, 158, 162, 166, 170, 174, 178, 182,
      186, 190, 194, 198, 202, 206, 210, 214, 218, 222, 226, 230, 234, 238, 242, 246, 250, 254] : List ℕ) ++ ([262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398, 422, 446, 454, 458, 466, 478, 482,
      502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694, 698, 718, 758, 766, 778, 794, 802,
      818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006, 1018, 1042, 1046, 1082, 1126, 1138, 1142,
      1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454, 1466, 1478, 1502, 1522, 1546, 1574, 1618,
      1622, 1646, 1654, 1678, 1698, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882, 1894, 1934, 1942, 1982, 1994, 2018,
      2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2238, 2246, 2302, 2306, 2326, 2342, 2362,
      2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638, 2654, 2722, 2734, 2762, 2778,
      2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142, 3158, 3166, 3194, 3202,
      3214, 3218, 3238, 3242, 3254, 3274, 3282, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3558, 3566, 3574, 3578, 3622,
      3642, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3858, 3862, 3866, 3898, 3902, 3918, 3946, 3966, 3974, 3986, 4034,
      4054, 4058, 4062, 4078, 4098, 4138, 4162, 4166, 4178, 4198, 4206, 4222, 4262, 4274, 4282, 4286, 4306, 4406, 4414, 4426, 4442, 4474] : List ℕ) ++
      (([4478, 4486, 4502, 4538, 4546, 4562, 4586, 4614, 4618, 4622, 4666, 4678, 4682, 4694, 4702, 4742, 4754, 4766, 4778, 4782, 4786, 4798,
      4834, 4846, 4874] : List ℕ) ++
  ([4882, 4894, 4918, 4926, 4934, 4946, 4974, 5006, 5062, 5078, 5098, 5102, 5158, 5186, 5218, 5234, 5266, 5294, 5322, 5326, 5342, 5354,
      5366, 5374, 5378] : List ℕ) ++
  ([5414, 5422, 5426, 5442, 5458, 5462, 5482, 5506, 5534, 5554, 5582, 5602, 5606, 5638, 5666, 5702, 5714, 5718, 5722, 5758, 5774, 5806,
      5818, 5834, 5854] : List ℕ) ++
  ([5862, 5878, 5898, 5906, 5914, 5926, 5938, 5998, 6002, 6046, 6074, 6098, 6122, 6126, 6134, 6158, 6178, 6218, 6234, 6238, 6242, 6274,
      6326, 6334, 6338] : List ℕ) ++
  ([6374, 6382, 6406, 6418, 6442, 6458, 6518, 6598, 6614, 6626, 6638, 6658, 6662, 6686, 6694, 6718, 6742, 6774, 6782, 6814, 6826, 6898,
      6914, 6922, 6926] : List ℕ) ++
  ([6934, 6938, 6982, 6998, 7034, 7054, 7058, 7078, 7082, 7094, 7118, 7158, 7162, 7166, 7186, 7214, 7246, 7262, 7274, 7278, 7286, 7318,
      7382, 7394, 7402] : List ℕ) ++
  ([7418, 7438, 7478, 7534, 7538, 7558, 7586, 7606, 7642, 7666, 7674, 7694, 7702, 7706, 7746, 7754, 7762, 7778, 7814, 7822, 7846, 7862,
      7886, 7926, 7934] : List ℕ) ++
  ([8002, 8006, 8014, 8026, 8054, 8098, 8102, 8114, 8146, 8158, 8182, 8222, 8238, 8254, 8258, 8266, 8278, 8318, 8402, 8434, 8438, 8462,
      8506, 8518, 8522] : List ℕ) ++
  ([8542, 8546, 8578, 8594, 8598, 8654, 8674, 8682, 8698, 8726, 8754, 8782, 8794, 8818, 8846, 8882, 8894, 8914, 8962, 8966, 8986, 8994,
      9014, 9026, 9038] : List ℕ) ++
  ([9046, 9098, 9134, 9138, 9166, 9182, 9186, 9274, 9278, 9286, 9294, 9298, 9318, 9346, 9354, 9358, 9382, 9406, 9442, 9446, 9458, 9502,
      9518, 9566, 9574] : List ℕ) ++
  ([9598, 9602, 9634, 9662, 9678, 9754, 9778, 9818, 9838, 9862, 9866, 9874, 9886, 9902, 9938, 9942, 9946, 9974, 9986, 9998, 10006, 10014,
      10018, 10022, 10078] : List ℕ) ++
  ([10102, 10118, 10174, 10214, 10226, 10238, 10306, 10326, 10334, 10342, 10358, 10378, 10394, 10418, 10462, 10466, 10474, 10546, 10554, 10562, 10594, 10618,
      10694, 10702, 10774] : List ℕ) ++
  ([10806, 10814, 10834, 10862, 10882, 10886, 10898, 10954, 10966, 11002, 11006, 11014, 11042, 11054, 11062, 11114, 11126, 11138, 11146, 11162, 11182, 11262,
      11278, 11302, 11306] : List ℕ) ++
  ([11314, 11318, 11338, 11366, 11386, 11402, 11422, 11434, 11474, 11478, 11486, 11498, 11558, 11566, 11582, 11614, 11642, 11678, 11686, 11698, 11702, 11714,
      11722, 11738, 11758] : List ℕ) ++
  ([11762, 11794, 11846, 11854, 11874, 11906, 11982, 11994, 12014, 12018, 12058, 12086, 12094, 12106, 12146, 12158, 12178, 12182, 12202, 12226, 12242, 12262,
      12266, 12286, 12302] : List ℕ) ++
  ([12346, 12378, 12394, 12406, 12458, 12494, 12514, 12542, 12554, 12634, 12658, 12674, 12678, 12686, 12718, 12722, 12734, 12758, 12778, 12794, 12854, 12898,
      12902, 12946, 12962] : List ℕ) ++
  ([12966, 12982, 13042, 13074, 13094, 13142, 13154, 13198, 13214, 13274, 13306, 13322, 13346, 13358, 13402, 13406, 13418, 13522, 13526, 13586, 13606, 13646,
      13654, 13658, 13666] : List ℕ) ++
  ([13682, 13714, 13722, 13726, 13738, 13742, 13766, 13782, 13798, 13822, 13834] : List ℕ))).any (fun d => d % 4 == 2 && k % (d / 2) == 0)) = true := by decide +kernel

theorem x53_v8 : (List.range' 4000 500).all (fun k => k % 2 == 0 || ([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k ||
    (([10, 14, 18, 22, 26, 30, 34, 38, 42, 46, 50, 54, 58, 62, 66, 70, 74, 78, 82, 86, 90, 94,
      98, 102, 106, 110, 114, 118, 122, 126, 130, 134, 138, 142, 146, 150, 154, 158, 162, 166, 170, 174, 178, 182,
      186, 190, 194, 198, 202, 206, 210, 214, 218, 222, 226, 230, 234, 238, 242, 246, 250, 254] : List ℕ) ++ ([262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398, 422, 446, 454, 458, 466, 478, 482,
      502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694, 698, 718, 758, 766, 778, 794, 802,
      818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006, 1018, 1042, 1046, 1082, 1126, 1138, 1142,
      1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454, 1466, 1478, 1502, 1522, 1546, 1574, 1618,
      1622, 1646, 1654, 1678, 1698, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882, 1894, 1934, 1942, 1982, 1994, 2018,
      2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2238, 2246, 2302, 2306, 2326, 2342, 2362,
      2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638, 2654, 2722, 2734, 2762, 2778,
      2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142, 3158, 3166, 3194, 3202,
      3214, 3218, 3238, 3242, 3254, 3274, 3282, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3558, 3566, 3574, 3578, 3622,
      3642, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3858, 3862, 3866, 3898, 3902, 3918, 3946, 3966, 3974, 3986, 4034,
      4054, 4058, 4062, 4078, 4098, 4138, 4162, 4166, 4178, 4198, 4206, 4222, 4262, 4274, 4282, 4286, 4306, 4406, 4414, 4426, 4442, 4474] : List ℕ) ++
      (([4478, 4486, 4502, 4538, 4546, 4562, 4586, 4614, 4618, 4622, 4666, 4678, 4682, 4694, 4702, 4742, 4754, 4766, 4778, 4782, 4786, 4798,
      4834, 4846, 4874] : List ℕ) ++
  ([4882, 4894, 4918, 4926, 4934, 4946, 4974, 5006, 5062, 5078, 5098, 5102, 5158, 5186, 5218, 5234, 5266, 5294, 5322, 5326, 5342, 5354,
      5366, 5374, 5378] : List ℕ) ++
  ([5414, 5422, 5426, 5442, 5458, 5462, 5482, 5506, 5534, 5554, 5582, 5602, 5606, 5638, 5666, 5702, 5714, 5718, 5722, 5758, 5774, 5806,
      5818, 5834, 5854] : List ℕ) ++
  ([5862, 5878, 5898, 5906, 5914, 5926, 5938, 5998, 6002, 6046, 6074, 6098, 6122, 6126, 6134, 6158, 6178, 6218, 6234, 6238, 6242, 6274,
      6326, 6334, 6338] : List ℕ) ++
  ([6374, 6382, 6406, 6418, 6442, 6458, 6518, 6598, 6614, 6626, 6638, 6658, 6662, 6686, 6694, 6718, 6742, 6774, 6782, 6814, 6826, 6898,
      6914, 6922, 6926] : List ℕ) ++
  ([6934, 6938, 6982, 6998, 7034, 7054, 7058, 7078, 7082, 7094, 7118, 7158, 7162, 7166, 7186, 7214, 7246, 7262, 7274, 7278, 7286, 7318,
      7382, 7394, 7402] : List ℕ) ++
  ([7418, 7438, 7478, 7534, 7538, 7558, 7586, 7606, 7642, 7666, 7674, 7694, 7702, 7706, 7746, 7754, 7762, 7778, 7814, 7822, 7846, 7862,
      7886, 7926, 7934] : List ℕ) ++
  ([8002, 8006, 8014, 8026, 8054, 8098, 8102, 8114, 8146, 8158, 8182, 8222, 8238, 8254, 8258, 8266, 8278, 8318, 8402, 8434, 8438, 8462,
      8506, 8518, 8522] : List ℕ) ++
  ([8542, 8546, 8578, 8594, 8598, 8654, 8674, 8682, 8698, 8726, 8754, 8782, 8794, 8818, 8846, 8882, 8894, 8914, 8962, 8966, 8986, 8994,
      9014, 9026, 9038] : List ℕ) ++
  ([9046, 9098, 9134, 9138, 9166, 9182, 9186, 9274, 9278, 9286, 9294, 9298, 9318, 9346, 9354, 9358, 9382, 9406, 9442, 9446, 9458, 9502,
      9518, 9566, 9574] : List ℕ) ++
  ([9598, 9602, 9634, 9662, 9678, 9754, 9778, 9818, 9838, 9862, 9866, 9874, 9886, 9902, 9938, 9942, 9946, 9974, 9986, 9998, 10006, 10014,
      10018, 10022, 10078] : List ℕ) ++
  ([10102, 10118, 10174, 10214, 10226, 10238, 10306, 10326, 10334, 10342, 10358, 10378, 10394, 10418, 10462, 10466, 10474, 10546, 10554, 10562, 10594, 10618,
      10694, 10702, 10774] : List ℕ) ++
  ([10806, 10814, 10834, 10862, 10882, 10886, 10898, 10954, 10966, 11002, 11006, 11014, 11042, 11054, 11062, 11114, 11126, 11138, 11146, 11162, 11182, 11262,
      11278, 11302, 11306] : List ℕ) ++
  ([11314, 11318, 11338, 11366, 11386, 11402, 11422, 11434, 11474, 11478, 11486, 11498, 11558, 11566, 11582, 11614, 11642, 11678, 11686, 11698, 11702, 11714,
      11722, 11738, 11758] : List ℕ) ++
  ([11762, 11794, 11846, 11854, 11874, 11906, 11982, 11994, 12014, 12018, 12058, 12086, 12094, 12106, 12146, 12158, 12178, 12182, 12202, 12226, 12242, 12262,
      12266, 12286, 12302] : List ℕ) ++
  ([12346, 12378, 12394, 12406, 12458, 12494, 12514, 12542, 12554, 12634, 12658, 12674, 12678, 12686, 12718, 12722, 12734, 12758, 12778, 12794, 12854, 12898,
      12902, 12946, 12962] : List ℕ) ++
  ([12966, 12982, 13042, 13074, 13094, 13142, 13154, 13198, 13214, 13274, 13306, 13322, 13346, 13358, 13402, 13406, 13418, 13522, 13526, 13586, 13606, 13646,
      13654, 13658, 13666] : List ℕ) ++
  ([13682, 13714, 13722, 13726, 13738, 13742, 13766, 13782, 13798, 13822, 13834] : List ℕ))).any (fun d => d % 4 == 2 && k % (d / 2) == 0)) = true := by decide +kernel

theorem x53_v9 : (List.range' 4500 500).all (fun k => k % 2 == 0 || ([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k ||
    (([10, 14, 18, 22, 26, 30, 34, 38, 42, 46, 50, 54, 58, 62, 66, 70, 74, 78, 82, 86, 90, 94,
      98, 102, 106, 110, 114, 118, 122, 126, 130, 134, 138, 142, 146, 150, 154, 158, 162, 166, 170, 174, 178, 182,
      186, 190, 194, 198, 202, 206, 210, 214, 218, 222, 226, 230, 234, 238, 242, 246, 250, 254] : List ℕ) ++ ([262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398, 422, 446, 454, 458, 466, 478, 482,
      502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694, 698, 718, 758, 766, 778, 794, 802,
      818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006, 1018, 1042, 1046, 1082, 1126, 1138, 1142,
      1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454, 1466, 1478, 1502, 1522, 1546, 1574, 1618,
      1622, 1646, 1654, 1678, 1698, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882, 1894, 1934, 1942, 1982, 1994, 2018,
      2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2238, 2246, 2302, 2306, 2326, 2342, 2362,
      2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638, 2654, 2722, 2734, 2762, 2778,
      2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142, 3158, 3166, 3194, 3202,
      3214, 3218, 3238, 3242, 3254, 3274, 3282, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3558, 3566, 3574, 3578, 3622,
      3642, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3858, 3862, 3866, 3898, 3902, 3918, 3946, 3966, 3974, 3986, 4034,
      4054, 4058, 4062, 4078, 4098, 4138, 4162, 4166, 4178, 4198, 4206, 4222, 4262, 4274, 4282, 4286, 4306, 4406, 4414, 4426, 4442, 4474] : List ℕ) ++
      (([4478, 4486, 4502, 4538, 4546, 4562, 4586, 4614, 4618, 4622, 4666, 4678, 4682, 4694, 4702, 4742, 4754, 4766, 4778, 4782, 4786, 4798,
      4834, 4846, 4874] : List ℕ) ++
  ([4882, 4894, 4918, 4926, 4934, 4946, 4974, 5006, 5062, 5078, 5098, 5102, 5158, 5186, 5218, 5234, 5266, 5294, 5322, 5326, 5342, 5354,
      5366, 5374, 5378] : List ℕ) ++
  ([5414, 5422, 5426, 5442, 5458, 5462, 5482, 5506, 5534, 5554, 5582, 5602, 5606, 5638, 5666, 5702, 5714, 5718, 5722, 5758, 5774, 5806,
      5818, 5834, 5854] : List ℕ) ++
  ([5862, 5878, 5898, 5906, 5914, 5926, 5938, 5998, 6002, 6046, 6074, 6098, 6122, 6126, 6134, 6158, 6178, 6218, 6234, 6238, 6242, 6274,
      6326, 6334, 6338] : List ℕ) ++
  ([6374, 6382, 6406, 6418, 6442, 6458, 6518, 6598, 6614, 6626, 6638, 6658, 6662, 6686, 6694, 6718, 6742, 6774, 6782, 6814, 6826, 6898,
      6914, 6922, 6926] : List ℕ) ++
  ([6934, 6938, 6982, 6998, 7034, 7054, 7058, 7078, 7082, 7094, 7118, 7158, 7162, 7166, 7186, 7214, 7246, 7262, 7274, 7278, 7286, 7318,
      7382, 7394, 7402] : List ℕ) ++
  ([7418, 7438, 7478, 7534, 7538, 7558, 7586, 7606, 7642, 7666, 7674, 7694, 7702, 7706, 7746, 7754, 7762, 7778, 7814, 7822, 7846, 7862,
      7886, 7926, 7934] : List ℕ) ++
  ([8002, 8006, 8014, 8026, 8054, 8098, 8102, 8114, 8146, 8158, 8182, 8222, 8238, 8254, 8258, 8266, 8278, 8318, 8402, 8434, 8438, 8462,
      8506, 8518, 8522] : List ℕ) ++
  ([8542, 8546, 8578, 8594, 8598, 8654, 8674, 8682, 8698, 8726, 8754, 8782, 8794, 8818, 8846, 8882, 8894, 8914, 8962, 8966, 8986, 8994,
      9014, 9026, 9038] : List ℕ) ++
  ([9046, 9098, 9134, 9138, 9166, 9182, 9186, 9274, 9278, 9286, 9294, 9298, 9318, 9346, 9354, 9358, 9382, 9406, 9442, 9446, 9458, 9502,
      9518, 9566, 9574] : List ℕ) ++
  ([9598, 9602, 9634, 9662, 9678, 9754, 9778, 9818, 9838, 9862, 9866, 9874, 9886, 9902, 9938, 9942, 9946, 9974, 9986, 9998, 10006, 10014,
      10018, 10022, 10078] : List ℕ) ++
  ([10102, 10118, 10174, 10214, 10226, 10238, 10306, 10326, 10334, 10342, 10358, 10378, 10394, 10418, 10462, 10466, 10474, 10546, 10554, 10562, 10594, 10618,
      10694, 10702, 10774] : List ℕ) ++
  ([10806, 10814, 10834, 10862, 10882, 10886, 10898, 10954, 10966, 11002, 11006, 11014, 11042, 11054, 11062, 11114, 11126, 11138, 11146, 11162, 11182, 11262,
      11278, 11302, 11306] : List ℕ) ++
  ([11314, 11318, 11338, 11366, 11386, 11402, 11422, 11434, 11474, 11478, 11486, 11498, 11558, 11566, 11582, 11614, 11642, 11678, 11686, 11698, 11702, 11714,
      11722, 11738, 11758] : List ℕ) ++
  ([11762, 11794, 11846, 11854, 11874, 11906, 11982, 11994, 12014, 12018, 12058, 12086, 12094, 12106, 12146, 12158, 12178, 12182, 12202, 12226, 12242, 12262,
      12266, 12286, 12302] : List ℕ) ++
  ([12346, 12378, 12394, 12406, 12458, 12494, 12514, 12542, 12554, 12634, 12658, 12674, 12678, 12686, 12718, 12722, 12734, 12758, 12778, 12794, 12854, 12898,
      12902, 12946, 12962] : List ℕ) ++
  ([12966, 12982, 13042, 13074, 13094, 13142, 13154, 13198, 13214, 13274, 13306, 13322, 13346, 13358, 13402, 13406, 13418, 13522, 13526, 13586, 13606, 13646,
      13654, 13658, 13666] : List ℕ) ++
  ([13682, 13714, 13722, 13726, 13738, 13742, 13766, 13782, 13798, 13822, 13834] : List ℕ))).any (fun d => d % 4 == 2 && k % (d / 2) == 0)) = true := by decide +kernel

theorem x53_v10 : (List.range' 5000 500).all (fun k => k % 2 == 0 || ([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k ||
    (([10, 14, 18, 22, 26, 30, 34, 38, 42, 46, 50, 54, 58, 62, 66, 70, 74, 78, 82, 86, 90, 94,
      98, 102, 106, 110, 114, 118, 122, 126, 130, 134, 138, 142, 146, 150, 154, 158, 162, 166, 170, 174, 178, 182,
      186, 190, 194, 198, 202, 206, 210, 214, 218, 222, 226, 230, 234, 238, 242, 246, 250, 254] : List ℕ) ++ ([262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398, 422, 446, 454, 458, 466, 478, 482,
      502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694, 698, 718, 758, 766, 778, 794, 802,
      818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006, 1018, 1042, 1046, 1082, 1126, 1138, 1142,
      1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454, 1466, 1478, 1502, 1522, 1546, 1574, 1618,
      1622, 1646, 1654, 1678, 1698, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882, 1894, 1934, 1942, 1982, 1994, 2018,
      2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2238, 2246, 2302, 2306, 2326, 2342, 2362,
      2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638, 2654, 2722, 2734, 2762, 2778,
      2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142, 3158, 3166, 3194, 3202,
      3214, 3218, 3238, 3242, 3254, 3274, 3282, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3558, 3566, 3574, 3578, 3622,
      3642, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3858, 3862, 3866, 3898, 3902, 3918, 3946, 3966, 3974, 3986, 4034,
      4054, 4058, 4062, 4078, 4098, 4138, 4162, 4166, 4178, 4198, 4206, 4222, 4262, 4274, 4282, 4286, 4306, 4406, 4414, 4426, 4442, 4474] : List ℕ) ++
      (([4478, 4486, 4502, 4538, 4546, 4562, 4586, 4614, 4618, 4622, 4666, 4678, 4682, 4694, 4702, 4742, 4754, 4766, 4778, 4782, 4786, 4798,
      4834, 4846, 4874] : List ℕ) ++
  ([4882, 4894, 4918, 4926, 4934, 4946, 4974, 5006, 5062, 5078, 5098, 5102, 5158, 5186, 5218, 5234, 5266, 5294, 5322, 5326, 5342, 5354,
      5366, 5374, 5378] : List ℕ) ++
  ([5414, 5422, 5426, 5442, 5458, 5462, 5482, 5506, 5534, 5554, 5582, 5602, 5606, 5638, 5666, 5702, 5714, 5718, 5722, 5758, 5774, 5806,
      5818, 5834, 5854] : List ℕ) ++
  ([5862, 5878, 5898, 5906, 5914, 5926, 5938, 5998, 6002, 6046, 6074, 6098, 6122, 6126, 6134, 6158, 6178, 6218, 6234, 6238, 6242, 6274,
      6326, 6334, 6338] : List ℕ) ++
  ([6374, 6382, 6406, 6418, 6442, 6458, 6518, 6598, 6614, 6626, 6638, 6658, 6662, 6686, 6694, 6718, 6742, 6774, 6782, 6814, 6826, 6898,
      6914, 6922, 6926] : List ℕ) ++
  ([6934, 6938, 6982, 6998, 7034, 7054, 7058, 7078, 7082, 7094, 7118, 7158, 7162, 7166, 7186, 7214, 7246, 7262, 7274, 7278, 7286, 7318,
      7382, 7394, 7402] : List ℕ) ++
  ([7418, 7438, 7478, 7534, 7538, 7558, 7586, 7606, 7642, 7666, 7674, 7694, 7702, 7706, 7746, 7754, 7762, 7778, 7814, 7822, 7846, 7862,
      7886, 7926, 7934] : List ℕ) ++
  ([8002, 8006, 8014, 8026, 8054, 8098, 8102, 8114, 8146, 8158, 8182, 8222, 8238, 8254, 8258, 8266, 8278, 8318, 8402, 8434, 8438, 8462,
      8506, 8518, 8522] : List ℕ) ++
  ([8542, 8546, 8578, 8594, 8598, 8654, 8674, 8682, 8698, 8726, 8754, 8782, 8794, 8818, 8846, 8882, 8894, 8914, 8962, 8966, 8986, 8994,
      9014, 9026, 9038] : List ℕ) ++
  ([9046, 9098, 9134, 9138, 9166, 9182, 9186, 9274, 9278, 9286, 9294, 9298, 9318, 9346, 9354, 9358, 9382, 9406, 9442, 9446, 9458, 9502,
      9518, 9566, 9574] : List ℕ) ++
  ([9598, 9602, 9634, 9662, 9678, 9754, 9778, 9818, 9838, 9862, 9866, 9874, 9886, 9902, 9938, 9942, 9946, 9974, 9986, 9998, 10006, 10014,
      10018, 10022, 10078] : List ℕ) ++
  ([10102, 10118, 10174, 10214, 10226, 10238, 10306, 10326, 10334, 10342, 10358, 10378, 10394, 10418, 10462, 10466, 10474, 10546, 10554, 10562, 10594, 10618,
      10694, 10702, 10774] : List ℕ) ++
  ([10806, 10814, 10834, 10862, 10882, 10886, 10898, 10954, 10966, 11002, 11006, 11014, 11042, 11054, 11062, 11114, 11126, 11138, 11146, 11162, 11182, 11262,
      11278, 11302, 11306] : List ℕ) ++
  ([11314, 11318, 11338, 11366, 11386, 11402, 11422, 11434, 11474, 11478, 11486, 11498, 11558, 11566, 11582, 11614, 11642, 11678, 11686, 11698, 11702, 11714,
      11722, 11738, 11758] : List ℕ) ++
  ([11762, 11794, 11846, 11854, 11874, 11906, 11982, 11994, 12014, 12018, 12058, 12086, 12094, 12106, 12146, 12158, 12178, 12182, 12202, 12226, 12242, 12262,
      12266, 12286, 12302] : List ℕ) ++
  ([12346, 12378, 12394, 12406, 12458, 12494, 12514, 12542, 12554, 12634, 12658, 12674, 12678, 12686, 12718, 12722, 12734, 12758, 12778, 12794, 12854, 12898,
      12902, 12946, 12962] : List ℕ) ++
  ([12966, 12982, 13042, 13074, 13094, 13142, 13154, 13198, 13214, 13274, 13306, 13322, 13346, 13358, 13402, 13406, 13418, 13522, 13526, 13586, 13606, 13646,
      13654, 13658, 13666] : List ℕ) ++
  ([13682, 13714, 13722, 13726, 13738, 13742, 13766, 13782, 13798, 13822, 13834] : List ℕ))).any (fun d => d % 4 == 2 && k % (d / 2) == 0)) = true := by decide +kernel

theorem x53_v11 : (List.range' 5500 500).all (fun k => k % 2 == 0 || ([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k ||
    (([10, 14, 18, 22, 26, 30, 34, 38, 42, 46, 50, 54, 58, 62, 66, 70, 74, 78, 82, 86, 90, 94,
      98, 102, 106, 110, 114, 118, 122, 126, 130, 134, 138, 142, 146, 150, 154, 158, 162, 166, 170, 174, 178, 182,
      186, 190, 194, 198, 202, 206, 210, 214, 218, 222, 226, 230, 234, 238, 242, 246, 250, 254] : List ℕ) ++ ([262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398, 422, 446, 454, 458, 466, 478, 482,
      502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694, 698, 718, 758, 766, 778, 794, 802,
      818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006, 1018, 1042, 1046, 1082, 1126, 1138, 1142,
      1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454, 1466, 1478, 1502, 1522, 1546, 1574, 1618,
      1622, 1646, 1654, 1678, 1698, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882, 1894, 1934, 1942, 1982, 1994, 2018,
      2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2238, 2246, 2302, 2306, 2326, 2342, 2362,
      2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638, 2654, 2722, 2734, 2762, 2778,
      2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142, 3158, 3166, 3194, 3202,
      3214, 3218, 3238, 3242, 3254, 3274, 3282, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3558, 3566, 3574, 3578, 3622,
      3642, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3858, 3862, 3866, 3898, 3902, 3918, 3946, 3966, 3974, 3986, 4034,
      4054, 4058, 4062, 4078, 4098, 4138, 4162, 4166, 4178, 4198, 4206, 4222, 4262, 4274, 4282, 4286, 4306, 4406, 4414, 4426, 4442, 4474] : List ℕ) ++
      (([4478, 4486, 4502, 4538, 4546, 4562, 4586, 4614, 4618, 4622, 4666, 4678, 4682, 4694, 4702, 4742, 4754, 4766, 4778, 4782, 4786, 4798,
      4834, 4846, 4874] : List ℕ) ++
  ([4882, 4894, 4918, 4926, 4934, 4946, 4974, 5006, 5062, 5078, 5098, 5102, 5158, 5186, 5218, 5234, 5266, 5294, 5322, 5326, 5342, 5354,
      5366, 5374, 5378] : List ℕ) ++
  ([5414, 5422, 5426, 5442, 5458, 5462, 5482, 5506, 5534, 5554, 5582, 5602, 5606, 5638, 5666, 5702, 5714, 5718, 5722, 5758, 5774, 5806,
      5818, 5834, 5854] : List ℕ) ++
  ([5862, 5878, 5898, 5906, 5914, 5926, 5938, 5998, 6002, 6046, 6074, 6098, 6122, 6126, 6134, 6158, 6178, 6218, 6234, 6238, 6242, 6274,
      6326, 6334, 6338] : List ℕ) ++
  ([6374, 6382, 6406, 6418, 6442, 6458, 6518, 6598, 6614, 6626, 6638, 6658, 6662, 6686, 6694, 6718, 6742, 6774, 6782, 6814, 6826, 6898,
      6914, 6922, 6926] : List ℕ) ++
  ([6934, 6938, 6982, 6998, 7034, 7054, 7058, 7078, 7082, 7094, 7118, 7158, 7162, 7166, 7186, 7214, 7246, 7262, 7274, 7278, 7286, 7318,
      7382, 7394, 7402] : List ℕ) ++
  ([7418, 7438, 7478, 7534, 7538, 7558, 7586, 7606, 7642, 7666, 7674, 7694, 7702, 7706, 7746, 7754, 7762, 7778, 7814, 7822, 7846, 7862,
      7886, 7926, 7934] : List ℕ) ++
  ([8002, 8006, 8014, 8026, 8054, 8098, 8102, 8114, 8146, 8158, 8182, 8222, 8238, 8254, 8258, 8266, 8278, 8318, 8402, 8434, 8438, 8462,
      8506, 8518, 8522] : List ℕ) ++
  ([8542, 8546, 8578, 8594, 8598, 8654, 8674, 8682, 8698, 8726, 8754, 8782, 8794, 8818, 8846, 8882, 8894, 8914, 8962, 8966, 8986, 8994,
      9014, 9026, 9038] : List ℕ) ++
  ([9046, 9098, 9134, 9138, 9166, 9182, 9186, 9274, 9278, 9286, 9294, 9298, 9318, 9346, 9354, 9358, 9382, 9406, 9442, 9446, 9458, 9502,
      9518, 9566, 9574] : List ℕ) ++
  ([9598, 9602, 9634, 9662, 9678, 9754, 9778, 9818, 9838, 9862, 9866, 9874, 9886, 9902, 9938, 9942, 9946, 9974, 9986, 9998, 10006, 10014,
      10018, 10022, 10078] : List ℕ) ++
  ([10102, 10118, 10174, 10214, 10226, 10238, 10306, 10326, 10334, 10342, 10358, 10378, 10394, 10418, 10462, 10466, 10474, 10546, 10554, 10562, 10594, 10618,
      10694, 10702, 10774] : List ℕ) ++
  ([10806, 10814, 10834, 10862, 10882, 10886, 10898, 10954, 10966, 11002, 11006, 11014, 11042, 11054, 11062, 11114, 11126, 11138, 11146, 11162, 11182, 11262,
      11278, 11302, 11306] : List ℕ) ++
  ([11314, 11318, 11338, 11366, 11386, 11402, 11422, 11434, 11474, 11478, 11486, 11498, 11558, 11566, 11582, 11614, 11642, 11678, 11686, 11698, 11702, 11714,
      11722, 11738, 11758] : List ℕ) ++
  ([11762, 11794, 11846, 11854, 11874, 11906, 11982, 11994, 12014, 12018, 12058, 12086, 12094, 12106, 12146, 12158, 12178, 12182, 12202, 12226, 12242, 12262,
      12266, 12286, 12302] : List ℕ) ++
  ([12346, 12378, 12394, 12406, 12458, 12494, 12514, 12542, 12554, 12634, 12658, 12674, 12678, 12686, 12718, 12722, 12734, 12758, 12778, 12794, 12854, 12898,
      12902, 12946, 12962] : List ℕ) ++
  ([12966, 12982, 13042, 13074, 13094, 13142, 13154, 13198, 13214, 13274, 13306, 13322, 13346, 13358, 13402, 13406, 13418, 13522, 13526, 13586, 13606, 13646,
      13654, 13658, 13666] : List ℕ) ++
  ([13682, 13714, 13722, 13726, 13738, 13742, 13766, 13782, 13798, 13822, 13834] : List ℕ))).any (fun d => d % 4 == 2 && k % (d / 2) == 0)) = true := by decide +kernel

theorem x53_v12 : (List.range' 6000 500).all (fun k => k % 2 == 0 || ([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k ||
    (([10, 14, 18, 22, 26, 30, 34, 38, 42, 46, 50, 54, 58, 62, 66, 70, 74, 78, 82, 86, 90, 94,
      98, 102, 106, 110, 114, 118, 122, 126, 130, 134, 138, 142, 146, 150, 154, 158, 162, 166, 170, 174, 178, 182,
      186, 190, 194, 198, 202, 206, 210, 214, 218, 222, 226, 230, 234, 238, 242, 246, 250, 254] : List ℕ) ++ ([262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398, 422, 446, 454, 458, 466, 478, 482,
      502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694, 698, 718, 758, 766, 778, 794, 802,
      818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006, 1018, 1042, 1046, 1082, 1126, 1138, 1142,
      1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454, 1466, 1478, 1502, 1522, 1546, 1574, 1618,
      1622, 1646, 1654, 1678, 1698, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882, 1894, 1934, 1942, 1982, 1994, 2018,
      2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2238, 2246, 2302, 2306, 2326, 2342, 2362,
      2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638, 2654, 2722, 2734, 2762, 2778,
      2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142, 3158, 3166, 3194, 3202,
      3214, 3218, 3238, 3242, 3254, 3274, 3282, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3558, 3566, 3574, 3578, 3622,
      3642, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3858, 3862, 3866, 3898, 3902, 3918, 3946, 3966, 3974, 3986, 4034,
      4054, 4058, 4062, 4078, 4098, 4138, 4162, 4166, 4178, 4198, 4206, 4222, 4262, 4274, 4282, 4286, 4306, 4406, 4414, 4426, 4442, 4474] : List ℕ) ++
      (([4478, 4486, 4502, 4538, 4546, 4562, 4586, 4614, 4618, 4622, 4666, 4678, 4682, 4694, 4702, 4742, 4754, 4766, 4778, 4782, 4786, 4798,
      4834, 4846, 4874] : List ℕ) ++
  ([4882, 4894, 4918, 4926, 4934, 4946, 4974, 5006, 5062, 5078, 5098, 5102, 5158, 5186, 5218, 5234, 5266, 5294, 5322, 5326, 5342, 5354,
      5366, 5374, 5378] : List ℕ) ++
  ([5414, 5422, 5426, 5442, 5458, 5462, 5482, 5506, 5534, 5554, 5582, 5602, 5606, 5638, 5666, 5702, 5714, 5718, 5722, 5758, 5774, 5806,
      5818, 5834, 5854] : List ℕ) ++
  ([5862, 5878, 5898, 5906, 5914, 5926, 5938, 5998, 6002, 6046, 6074, 6098, 6122, 6126, 6134, 6158, 6178, 6218, 6234, 6238, 6242, 6274,
      6326, 6334, 6338] : List ℕ) ++
  ([6374, 6382, 6406, 6418, 6442, 6458, 6518, 6598, 6614, 6626, 6638, 6658, 6662, 6686, 6694, 6718, 6742, 6774, 6782, 6814, 6826, 6898,
      6914, 6922, 6926] : List ℕ) ++
  ([6934, 6938, 6982, 6998, 7034, 7054, 7058, 7078, 7082, 7094, 7118, 7158, 7162, 7166, 7186, 7214, 7246, 7262, 7274, 7278, 7286, 7318,
      7382, 7394, 7402] : List ℕ) ++
  ([7418, 7438, 7478, 7534, 7538, 7558, 7586, 7606, 7642, 7666, 7674, 7694, 7702, 7706, 7746, 7754, 7762, 7778, 7814, 7822, 7846, 7862,
      7886, 7926, 7934] : List ℕ) ++
  ([8002, 8006, 8014, 8026, 8054, 8098, 8102, 8114, 8146, 8158, 8182, 8222, 8238, 8254, 8258, 8266, 8278, 8318, 8402, 8434, 8438, 8462,
      8506, 8518, 8522] : List ℕ) ++
  ([8542, 8546, 8578, 8594, 8598, 8654, 8674, 8682, 8698, 8726, 8754, 8782, 8794, 8818, 8846, 8882, 8894, 8914, 8962, 8966, 8986, 8994,
      9014, 9026, 9038] : List ℕ) ++
  ([9046, 9098, 9134, 9138, 9166, 9182, 9186, 9274, 9278, 9286, 9294, 9298, 9318, 9346, 9354, 9358, 9382, 9406, 9442, 9446, 9458, 9502,
      9518, 9566, 9574] : List ℕ) ++
  ([9598, 9602, 9634, 9662, 9678, 9754, 9778, 9818, 9838, 9862, 9866, 9874, 9886, 9902, 9938, 9942, 9946, 9974, 9986, 9998, 10006, 10014,
      10018, 10022, 10078] : List ℕ) ++
  ([10102, 10118, 10174, 10214, 10226, 10238, 10306, 10326, 10334, 10342, 10358, 10378, 10394, 10418, 10462, 10466, 10474, 10546, 10554, 10562, 10594, 10618,
      10694, 10702, 10774] : List ℕ) ++
  ([10806, 10814, 10834, 10862, 10882, 10886, 10898, 10954, 10966, 11002, 11006, 11014, 11042, 11054, 11062, 11114, 11126, 11138, 11146, 11162, 11182, 11262,
      11278, 11302, 11306] : List ℕ) ++
  ([11314, 11318, 11338, 11366, 11386, 11402, 11422, 11434, 11474, 11478, 11486, 11498, 11558, 11566, 11582, 11614, 11642, 11678, 11686, 11698, 11702, 11714,
      11722, 11738, 11758] : List ℕ) ++
  ([11762, 11794, 11846, 11854, 11874, 11906, 11982, 11994, 12014, 12018, 12058, 12086, 12094, 12106, 12146, 12158, 12178, 12182, 12202, 12226, 12242, 12262,
      12266, 12286, 12302] : List ℕ) ++
  ([12346, 12378, 12394, 12406, 12458, 12494, 12514, 12542, 12554, 12634, 12658, 12674, 12678, 12686, 12718, 12722, 12734, 12758, 12778, 12794, 12854, 12898,
      12902, 12946, 12962] : List ℕ) ++
  ([12966, 12982, 13042, 13074, 13094, 13142, 13154, 13198, 13214, 13274, 13306, 13322, 13346, 13358, 13402, 13406, 13418, 13522, 13526, 13586, 13606, 13646,
      13654, 13658, 13666] : List ℕ) ++
  ([13682, 13714, 13722, 13726, 13738, 13742, 13766, 13782, 13798, 13822, 13834] : List ℕ))).any (fun d => d % 4 == 2 && k % (d / 2) == 0)) = true := by decide +kernel

theorem x53_v13 : (List.range' 6500 438).all (fun k => k % 2 == 0 || ([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k ||
    (([10, 14, 18, 22, 26, 30, 34, 38, 42, 46, 50, 54, 58, 62, 66, 70, 74, 78, 82, 86, 90, 94,
      98, 102, 106, 110, 114, 118, 122, 126, 130, 134, 138, 142, 146, 150, 154, 158, 162, 166, 170, 174, 178, 182,
      186, 190, 194, 198, 202, 206, 210, 214, 218, 222, 226, 230, 234, 238, 242, 246, 250, 254] : List ℕ) ++ ([262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398, 422, 446, 454, 458, 466, 478, 482,
      502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694, 698, 718, 758, 766, 778, 794, 802,
      818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006, 1018, 1042, 1046, 1082, 1126, 1138, 1142,
      1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454, 1466, 1478, 1502, 1522, 1546, 1574, 1618,
      1622, 1646, 1654, 1678, 1698, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882, 1894, 1934, 1942, 1982, 1994, 2018,
      2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2238, 2246, 2302, 2306, 2326, 2342, 2362,
      2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638, 2654, 2722, 2734, 2762, 2778,
      2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142, 3158, 3166, 3194, 3202,
      3214, 3218, 3238, 3242, 3254, 3274, 3282, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3558, 3566, 3574, 3578, 3622,
      3642, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3858, 3862, 3866, 3898, 3902, 3918, 3946, 3966, 3974, 3986, 4034,
      4054, 4058, 4062, 4078, 4098, 4138, 4162, 4166, 4178, 4198, 4206, 4222, 4262, 4274, 4282, 4286, 4306, 4406, 4414, 4426, 4442, 4474] : List ℕ) ++
      (([4478, 4486, 4502, 4538, 4546, 4562, 4586, 4614, 4618, 4622, 4666, 4678, 4682, 4694, 4702, 4742, 4754, 4766, 4778, 4782, 4786, 4798,
      4834, 4846, 4874] : List ℕ) ++
  ([4882, 4894, 4918, 4926, 4934, 4946, 4974, 5006, 5062, 5078, 5098, 5102, 5158, 5186, 5218, 5234, 5266, 5294, 5322, 5326, 5342, 5354,
      5366, 5374, 5378] : List ℕ) ++
  ([5414, 5422, 5426, 5442, 5458, 5462, 5482, 5506, 5534, 5554, 5582, 5602, 5606, 5638, 5666, 5702, 5714, 5718, 5722, 5758, 5774, 5806,
      5818, 5834, 5854] : List ℕ) ++
  ([5862, 5878, 5898, 5906, 5914, 5926, 5938, 5998, 6002, 6046, 6074, 6098, 6122, 6126, 6134, 6158, 6178, 6218, 6234, 6238, 6242, 6274,
      6326, 6334, 6338] : List ℕ) ++
  ([6374, 6382, 6406, 6418, 6442, 6458, 6518, 6598, 6614, 6626, 6638, 6658, 6662, 6686, 6694, 6718, 6742, 6774, 6782, 6814, 6826, 6898,
      6914, 6922, 6926] : List ℕ) ++
  ([6934, 6938, 6982, 6998, 7034, 7054, 7058, 7078, 7082, 7094, 7118, 7158, 7162, 7166, 7186, 7214, 7246, 7262, 7274, 7278, 7286, 7318,
      7382, 7394, 7402] : List ℕ) ++
  ([7418, 7438, 7478, 7534, 7538, 7558, 7586, 7606, 7642, 7666, 7674, 7694, 7702, 7706, 7746, 7754, 7762, 7778, 7814, 7822, 7846, 7862,
      7886, 7926, 7934] : List ℕ) ++
  ([8002, 8006, 8014, 8026, 8054, 8098, 8102, 8114, 8146, 8158, 8182, 8222, 8238, 8254, 8258, 8266, 8278, 8318, 8402, 8434, 8438, 8462,
      8506, 8518, 8522] : List ℕ) ++
  ([8542, 8546, 8578, 8594, 8598, 8654, 8674, 8682, 8698, 8726, 8754, 8782, 8794, 8818, 8846, 8882, 8894, 8914, 8962, 8966, 8986, 8994,
      9014, 9026, 9038] : List ℕ) ++
  ([9046, 9098, 9134, 9138, 9166, 9182, 9186, 9274, 9278, 9286, 9294, 9298, 9318, 9346, 9354, 9358, 9382, 9406, 9442, 9446, 9458, 9502,
      9518, 9566, 9574] : List ℕ) ++
  ([9598, 9602, 9634, 9662, 9678, 9754, 9778, 9818, 9838, 9862, 9866, 9874, 9886, 9902, 9938, 9942, 9946, 9974, 9986, 9998, 10006, 10014,
      10018, 10022, 10078] : List ℕ) ++
  ([10102, 10118, 10174, 10214, 10226, 10238, 10306, 10326, 10334, 10342, 10358, 10378, 10394, 10418, 10462, 10466, 10474, 10546, 10554, 10562, 10594, 10618,
      10694, 10702, 10774] : List ℕ) ++
  ([10806, 10814, 10834, 10862, 10882, 10886, 10898, 10954, 10966, 11002, 11006, 11014, 11042, 11054, 11062, 11114, 11126, 11138, 11146, 11162, 11182, 11262,
      11278, 11302, 11306] : List ℕ) ++
  ([11314, 11318, 11338, 11366, 11386, 11402, 11422, 11434, 11474, 11478, 11486, 11498, 11558, 11566, 11582, 11614, 11642, 11678, 11686, 11698, 11702, 11714,
      11722, 11738, 11758] : List ℕ) ++
  ([11762, 11794, 11846, 11854, 11874, 11906, 11982, 11994, 12014, 12018, 12058, 12086, 12094, 12106, 12146, 12158, 12178, 12182, 12202, 12226, 12242, 12262,
      12266, 12286, 12302] : List ℕ) ++
  ([12346, 12378, 12394, 12406, 12458, 12494, 12514, 12542, 12554, 12634, 12658, 12674, 12678, 12686, 12718, 12722, 12734, 12758, 12778, 12794, 12854, 12898,
      12902, 12946, 12962] : List ℕ) ++
  ([12966, 12982, 13042, 13074, 13094, 13142, 13154, 13198, 13214, 13274, 13306, 13322, 13346, 13358, 13402, 13406, 13418, 13522, 13526, 13586, 13606, 13646,
      13654, 13658, 13666] : List ℕ) ++
  ([13682, 13714, 13722, 13726, 13738, 13742, 13766, 13782, 13798, 13822, 13834] : List ℕ))).any (fun d => d % 4 == 2 && k % (d / 2) == 0)) = true := by decide +kernel

-- Section 3. The step.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he b2 b3 hb hf => ?_⟩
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
  have hB : ∀ d ∈ ([10, 14, 18, 22, 26, 30, 34, 38, 42, 46, 50, 54, 58, 62, 66, 70, 74, 78, 82, 86, 90, 94,
      98, 102, 106, 110, 114, 118, 122, 126, 130, 134, 138, 142, 146, 150, 154, 158, 162, 166, 170, 174, 178, 182,
      186, 190, 194, 198, 202, 206, 210, 214, 218, 222, 226, 230, 234, 238, 242, 246, 250, 254] : List ℕ), 10 ≤ d ∧ d ≤ 257 ∧ d ∉ ({11, 13} : Finset ℕ) := by decide +kernel
  have hPP : ∀ d ∈ ([262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398, 422, 446, 454, 458, 466, 478, 482,
      502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694, 698, 718, 758, 766, 778, 794, 802,
      818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006, 1018, 1042, 1046, 1082, 1126, 1138, 1142,
      1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454, 1466, 1478, 1502, 1522, 1546, 1574, 1618,
      1622, 1646, 1654, 1678, 1698, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882, 1894, 1934, 1942, 1982, 1994, 2018,
      2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2238, 2246, 2302, 2306, 2326, 2342, 2362,
      2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638, 2654, 2722, 2734, 2762, 2778,
      2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142, 3158, 3166, 3194, 3202,
      3214, 3218, 3238, 3242, 3254, 3274, 3282, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3558, 3566, 3574, 3578, 3622,
      3642, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3858, 3862, 3866, 3898, 3902, 3918, 3946, 3966, 3974, 3986, 4034,
      4054, 4058, 4062, 4078, 4098, 4138, 4162, 4166, 4178, 4198, 4206, 4222, 4262, 4274, 4282, 4286, 4306, 4406, 4414, 4426, 4442, 4474] : List ℕ), d ∈ ((({262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398, 422, 446, 454, 458, 466, 478, 482, 502, 514, 526} : Finset ℕ) ∪
      ({538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694, 698, 718, 758, 766, 778, 794, 802, 818, 838, 842, 862, 866, 878} : Finset ℕ) ∪
      ({898, 914, 922, 934, 958, 974, 982, 998, 1006, 1018, 1042, 1046, 1082, 1126, 1138, 1142, 1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294} : Finset ℕ) ∪
      ({1318, 1346, 1382, 1418, 1438, 1454, 1466, 1478, 1502, 1522, 1546, 1574, 1618, 1622, 1646, 1654, 1678, 1698, 1706, 1718, 1726, 1754, 1762, 1766, 1822} : Finset ℕ) ∪
      ({1838, 1858, 1874, 1882, 1894, 1934, 1942, 1982, 1994, 2018, 2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234} : Finset ℕ) ∪
      ({2238, 2246, 2302, 2306, 2326, 2342, 2362, 2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638, 2654} : Finset ℕ) ∪
      ({2722, 2734, 2762, 2778, 2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978} : Finset ℕ)) ∪
      (({2986, 3022, 3086, 3134, 3142, 3158, 3166, 3194, 3202, 3214, 3218, 3238, 3242, 3254, 3274, 3282, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506} : Finset ℕ) ∪
      ({3554, 3558, 3566, 3574, 3578, 3622, 3642, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3858, 3862, 3866, 3898, 3902, 3918, 3946, 3966} : Finset ℕ) ∪
      ({3974, 3986, 4034, 4054, 4058, 4062, 4078, 4098, 4138, 4162, 4166, 4178, 4198, 4206, 4222, 4262, 4274, 4282, 4286, 4306, 4406, 4414, 4426, 4442, 4474} : Finset ℕ))) := by decide +kernel
  have hD : ∀ d ∈ (([10, 14, 18, 22, 26, 30, 34, 38, 42, 46, 50, 54, 58, 62, 66, 70, 74, 78, 82, 86, 90, 94,
      98, 102, 106, 110, 114, 118, 122, 126, 130, 134, 138, 142, 146, 150, 154, 158, 162, 166, 170, 174, 178, 182,
      186, 190, 194, 198, 202, 206, 210, 214, 218, 222, 226, 230, 234, 238, 242, 246, 250, 254] : List ℕ) ++ ([262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398, 422, 446, 454, 458, 466, 478, 482,
      502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694, 698, 718, 758, 766, 778, 794, 802,
      818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006, 1018, 1042, 1046, 1082, 1126, 1138, 1142,
      1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454, 1466, 1478, 1502, 1522, 1546, 1574, 1618,
      1622, 1646, 1654, 1678, 1698, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882, 1894, 1934, 1942, 1982, 1994, 2018,
      2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2238, 2246, 2302, 2306, 2326, 2342, 2362,
      2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638, 2654, 2722, 2734, 2762, 2778,
      2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142, 3158, 3166, 3194, 3202,
      3214, 3218, 3238, 3242, 3254, 3274, 3282, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3558, 3566, 3574, 3578, 3622,
      3642, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3858, 3862, 3866, 3898, 3902, 3918, 3946, 3966, 3974, 3986, 4034,
      4054, 4058, 4062, 4078, 4098, 4138, 4162, 4166, 4178, 4198, 4206, 4222, 4262, 4274, 4282, 4286, 4306, 4406, 4414, 4426, 4442, 4474] : List ℕ) ++
      (([4478, 4486, 4502, 4538, 4546, 4562, 4586, 4614, 4618, 4622, 4666, 4678, 4682, 4694, 4702, 4742, 4754, 4766, 4778, 4782, 4786, 4798,
      4834, 4846, 4874] : List ℕ) ++
  ([4882, 4894, 4918, 4926, 4934, 4946, 4974, 5006, 5062, 5078, 5098, 5102, 5158, 5186, 5218, 5234, 5266, 5294, 5322, 5326, 5342, 5354,
      5366, 5374, 5378] : List ℕ) ++
  ([5414, 5422, 5426, 5442, 5458, 5462, 5482, 5506, 5534, 5554, 5582, 5602, 5606, 5638, 5666, 5702, 5714, 5718, 5722, 5758, 5774, 5806,
      5818, 5834, 5854] : List ℕ) ++
  ([5862, 5878, 5898, 5906, 5914, 5926, 5938, 5998, 6002, 6046, 6074, 6098, 6122, 6126, 6134, 6158, 6178, 6218, 6234, 6238, 6242, 6274,
      6326, 6334, 6338] : List ℕ) ++
  ([6374, 6382, 6406, 6418, 6442, 6458, 6518, 6598, 6614, 6626, 6638, 6658, 6662, 6686, 6694, 6718, 6742, 6774, 6782, 6814, 6826, 6898,
      6914, 6922, 6926] : List ℕ) ++
  ([6934, 6938, 6982, 6998, 7034, 7054, 7058, 7078, 7082, 7094, 7118, 7158, 7162, 7166, 7186, 7214, 7246, 7262, 7274, 7278, 7286, 7318,
      7382, 7394, 7402] : List ℕ) ++
  ([7418, 7438, 7478, 7534, 7538, 7558, 7586, 7606, 7642, 7666, 7674, 7694, 7702, 7706, 7746, 7754, 7762, 7778, 7814, 7822, 7846, 7862,
      7886, 7926, 7934] : List ℕ) ++
  ([8002, 8006, 8014, 8026, 8054, 8098, 8102, 8114, 8146, 8158, 8182, 8222, 8238, 8254, 8258, 8266, 8278, 8318, 8402, 8434, 8438, 8462,
      8506, 8518, 8522] : List ℕ) ++
  ([8542, 8546, 8578, 8594, 8598, 8654, 8674, 8682, 8698, 8726, 8754, 8782, 8794, 8818, 8846, 8882, 8894, 8914, 8962, 8966, 8986, 8994,
      9014, 9026, 9038] : List ℕ) ++
  ([9046, 9098, 9134, 9138, 9166, 9182, 9186, 9274, 9278, 9286, 9294, 9298, 9318, 9346, 9354, 9358, 9382, 9406, 9442, 9446, 9458, 9502,
      9518, 9566, 9574] : List ℕ) ++
  ([9598, 9602, 9634, 9662, 9678, 9754, 9778, 9818, 9838, 9862, 9866, 9874, 9886, 9902, 9938, 9942, 9946, 9974, 9986, 9998, 10006, 10014,
      10018, 10022, 10078] : List ℕ) ++
  ([10102, 10118, 10174, 10214, 10226, 10238, 10306, 10326, 10334, 10342, 10358, 10378, 10394, 10418, 10462, 10466, 10474, 10546, 10554, 10562, 10594, 10618,
      10694, 10702, 10774] : List ℕ) ++
  ([10806, 10814, 10834, 10862, 10882, 10886, 10898, 10954, 10966, 11002, 11006, 11014, 11042, 11054, 11062, 11114, 11126, 11138, 11146, 11162, 11182, 11262,
      11278, 11302, 11306] : List ℕ) ++
  ([11314, 11318, 11338, 11366, 11386, 11402, 11422, 11434, 11474, 11478, 11486, 11498, 11558, 11566, 11582, 11614, 11642, 11678, 11686, 11698, 11702, 11714,
      11722, 11738, 11758] : List ℕ) ++
  ([11762, 11794, 11846, 11854, 11874, 11906, 11982, 11994, 12014, 12018, 12058, 12086, 12094, 12106, 12146, 12158, 12178, 12182, 12202, 12226, 12242, 12262,
      12266, 12286, 12302] : List ℕ) ++
  ([12346, 12378, 12394, 12406, 12458, 12494, 12514, 12542, 12554, 12634, 12658, 12674, 12678, 12686, 12718, 12722, 12734, 12758, 12778, 12794, 12854, 12898,
      12902, 12946, 12962] : List ℕ) ++
  ([12966, 12982, 13042, 13074, 13094, 13142, 13154, 13198, 13214, 13274, 13306, 13322, 13346, 13358, 13402, 13406, 13418, 13522, 13526, 13586, 13606, 13646,
      13654, 13658, 13666] : List ℕ) ++
  ([13682, 13714, 13722, 13726, 13738, 13742, 13766, 13782, 13798, 13822, 13834] : List ℕ))), padicValNat 2 n % (2 * d) ≠ d := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · rcases List.mem_append.mp hd with hd | hd
      · obtain ⟨b1, b2, b3⟩ := hB d hd
        exact hb d b1 b2 b3
      · exact hf d (hPP d hd)
    · exact t1 d hd
  have hK : ∀ k, k ≤ 6937 → k % 2 = 1 → k ∉ ([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ) →
      padicValNat 2 n % (4 * k) ≠ 2 * k := by
    intro k hk hodd hS hc
    have hS' := hS
    obtain ⟨d, hd, hdm, hdk⟩ : ∃ d ∈ (([10, 14, 18, 22, 26, 30, 34, 38, 42, 46, 50, 54, 58, 62, 66, 70, 74, 78, 82, 86, 90, 94,
      98, 102, 106, 110, 114, 118, 122, 126, 130, 134, 138, 142, 146, 150, 154, 158, 162, 166, 170, 174, 178, 182,
      186, 190, 194, 198, 202, 206, 210, 214, 218, 222, 226, 230, 234, 238, 242, 246, 250, 254] : List ℕ) ++ ([262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398, 422, 446, 454, 458, 466, 478, 482,
      502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694, 698, 718, 758, 766, 778, 794, 802,
      818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006, 1018, 1042, 1046, 1082, 1126, 1138, 1142,
      1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454, 1466, 1478, 1502, 1522, 1546, 1574, 1618,
      1622, 1646, 1654, 1678, 1698, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882, 1894, 1934, 1942, 1982, 1994, 2018,
      2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2238, 2246, 2302, 2306, 2326, 2342, 2362,
      2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638, 2654, 2722, 2734, 2762, 2778,
      2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142, 3158, 3166, 3194, 3202,
      3214, 3218, 3238, 3242, 3254, 3274, 3282, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3558, 3566, 3574, 3578, 3622,
      3642, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3858, 3862, 3866, 3898, 3902, 3918, 3946, 3966, 3974, 3986, 4034,
      4054, 4058, 4062, 4078, 4098, 4138, 4162, 4166, 4178, 4198, 4206, 4222, 4262, 4274, 4282, 4286, 4306, 4406, 4414, 4426, 4442, 4474] : List ℕ) ++
      (([4478, 4486, 4502, 4538, 4546, 4562, 4586, 4614, 4618, 4622, 4666, 4678, 4682, 4694, 4702, 4742, 4754, 4766, 4778, 4782, 4786, 4798,
      4834, 4846, 4874] : List ℕ) ++
  ([4882, 4894, 4918, 4926, 4934, 4946, 4974, 5006, 5062, 5078, 5098, 5102, 5158, 5186, 5218, 5234, 5266, 5294, 5322, 5326, 5342, 5354,
      5366, 5374, 5378] : List ℕ) ++
  ([5414, 5422, 5426, 5442, 5458, 5462, 5482, 5506, 5534, 5554, 5582, 5602, 5606, 5638, 5666, 5702, 5714, 5718, 5722, 5758, 5774, 5806,
      5818, 5834, 5854] : List ℕ) ++
  ([5862, 5878, 5898, 5906, 5914, 5926, 5938, 5998, 6002, 6046, 6074, 6098, 6122, 6126, 6134, 6158, 6178, 6218, 6234, 6238, 6242, 6274,
      6326, 6334, 6338] : List ℕ) ++
  ([6374, 6382, 6406, 6418, 6442, 6458, 6518, 6598, 6614, 6626, 6638, 6658, 6662, 6686, 6694, 6718, 6742, 6774, 6782, 6814, 6826, 6898,
      6914, 6922, 6926] : List ℕ) ++
  ([6934, 6938, 6982, 6998, 7034, 7054, 7058, 7078, 7082, 7094, 7118, 7158, 7162, 7166, 7186, 7214, 7246, 7262, 7274, 7278, 7286, 7318,
      7382, 7394, 7402] : List ℕ) ++
  ([7418, 7438, 7478, 7534, 7538, 7558, 7586, 7606, 7642, 7666, 7674, 7694, 7702, 7706, 7746, 7754, 7762, 7778, 7814, 7822, 7846, 7862,
      7886, 7926, 7934] : List ℕ) ++
  ([8002, 8006, 8014, 8026, 8054, 8098, 8102, 8114, 8146, 8158, 8182, 8222, 8238, 8254, 8258, 8266, 8278, 8318, 8402, 8434, 8438, 8462,
      8506, 8518, 8522] : List ℕ) ++
  ([8542, 8546, 8578, 8594, 8598, 8654, 8674, 8682, 8698, 8726, 8754, 8782, 8794, 8818, 8846, 8882, 8894, 8914, 8962, 8966, 8986, 8994,
      9014, 9026, 9038] : List ℕ) ++
  ([9046, 9098, 9134, 9138, 9166, 9182, 9186, 9274, 9278, 9286, 9294, 9298, 9318, 9346, 9354, 9358, 9382, 9406, 9442, 9446, 9458, 9502,
      9518, 9566, 9574] : List ℕ) ++
  ([9598, 9602, 9634, 9662, 9678, 9754, 9778, 9818, 9838, 9862, 9866, 9874, 9886, 9902, 9938, 9942, 9946, 9974, 9986, 9998, 10006, 10014,
      10018, 10022, 10078] : List ℕ) ++
  ([10102, 10118, 10174, 10214, 10226, 10238, 10306, 10326, 10334, 10342, 10358, 10378, 10394, 10418, 10462, 10466, 10474, 10546, 10554, 10562, 10594, 10618,
      10694, 10702, 10774] : List ℕ) ++
  ([10806, 10814, 10834, 10862, 10882, 10886, 10898, 10954, 10966, 11002, 11006, 11014, 11042, 11054, 11062, 11114, 11126, 11138, 11146, 11162, 11182, 11262,
      11278, 11302, 11306] : List ℕ) ++
  ([11314, 11318, 11338, 11366, 11386, 11402, 11422, 11434, 11474, 11478, 11486, 11498, 11558, 11566, 11582, 11614, 11642, 11678, 11686, 11698, 11702, 11714,
      11722, 11738, 11758] : List ℕ) ++
  ([11762, 11794, 11846, 11854, 11874, 11906, 11982, 11994, 12014, 12018, 12058, 12086, 12094, 12106, 12146, 12158, 12178, 12182, 12202, 12226, 12242, 12262,
      12266, 12286, 12302] : List ℕ) ++
  ([12346, 12378, 12394, 12406, 12458, 12494, 12514, 12542, 12554, 12634, 12658, 12674, 12678, 12686, 12718, 12722, 12734, 12758, 12778, 12794, 12854, 12898,
      12902, 12946, 12962] : List ℕ) ++
  ([12966, 12982, 13042, 13074, 13094, 13142, 13154, 13198, 13214, 13274, 13306, 13322, 13346, 13358, 13402, 13406, 13418, 13522, 13526, 13586, 13606, 13646,
      13654, 13658, 13666] : List ℕ) ++
  ([13682, 13714, 13722, 13726, 13738, 13742, 13766, 13782, 13798, 13822, 13834] : List ℕ))), d % 4 = 2 ∧ k % (d / 2) = 0 := by
      rcases (by omega : k < 500 ∨ (500 ≤ k ∧ k < 1000) ∨ (1000 ≤ k ∧ k < 1500) ∨ (1500 ≤ k ∧ k < 2000) ∨ (2000 ≤ k ∧ k < 2500) ∨ (2500 ≤ k ∧ k < 3000) ∨ (3000 ≤ k ∧ k < 3500) ∨ (3500 ≤ k ∧ k < 4000) ∨ (4000 ≤ k ∧ k < 4500) ∨ (4500 ≤ k ∧ k < 5000) ∨ (5000 ≤ k ∧ k < 5500) ∨ (5500 ≤ k ∧ k < 6000) ∨ (6000 ≤ k ∧ k < 6500) ∨ 6500 ≤ k) with h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact x53_cov x53_v0 k (by omega) (by omega) hodd hS'
      · exact x53_cov x53_v1 k (by omega) (by omega) hodd hS'
      · exact x53_cov x53_v2 k (by omega) (by omega) hodd hS'
      · exact x53_cov x53_v3 k (by omega) (by omega) hodd hS'
      · exact x53_cov x53_v4 k (by omega) (by omega) hodd hS'
      · exact x53_cov x53_v5 k (by omega) (by omega) hodd hS'
      · exact x53_cov x53_v6 k (by omega) (by omega) hodd hS'
      · exact x53_cov x53_v7 k (by omega) (by omega) hodd hS'
      · exact x53_cov x53_v8 k (by omega) (by omega) hodd hS'
      · exact x53_cov x53_v9 k (by omega) (by omega) hodd hS'
      · exact x53_cov x53_v10 k (by omega) (by omega) hodd hS'
      · exact x53_cov x53_v11 k (by omega) (by omega) hodd hS'
      · exact x53_cov x53_v12 k (by omega) (by omega) hodd hS'
      · exact x53_cov x53_v13 k (by omega) (by omega) hodd hS'
    exact hD d hd (x53_tr hdm hdk hodd hc)
  by_cases hc : padicValNat 2 n % 12 = 6
  · exact (h1 n h hiff he b2 b3 hb hc hK).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 hb hc hK).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
