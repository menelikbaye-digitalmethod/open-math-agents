import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 19, a = padicValNat 2 n is odd, a >= 262, and a avoids the classes excluded there)
-- by whether a = padicValNat 2 n is an odd multiple of 401 (the smallest class d = 1 mod 2 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^19 + 1) prod (p + 1) = 2^(a+1) 3^19 prod p over the simple primes p.
-- Since a = 1 mod 2, only classes d = 1 mod 2 matter. The new classes d = 1k beyond the parent's range
-- 400 are listed as k in the hypotheses below (a mod 2k <> 1k).
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   y93_sieve: a is no odd multiple of any of 229 new values d = 1 mod 2, 807 <= d <= 7079,
--   none of them an odd multiple of a class d <= 400 excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^19 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in a prime with two sources (178), a square dividing some p+1 (51).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the new classes give every k listed (checked by decide +kernel), then the case split.
--
-- H1 (OPEN): a mod 802 = 401.   H2 (OPEN): a mod 802 <> 401.
-- Both keep all parent conditions except the parent's list of k (classes 1k up to 4327), which is dropped
-- to make room: those classes follow from the other conditions by the parent file's sieve (x55_sieve),
-- so a proof of H1 or H2 can recover them with no hypothesis. The new classes below are disjoint from them.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1 hiding H1 H2 main

-- H1: a is bounded when a mod 802 = 401.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 802 = 401 →
    (∀ k ∈ ({807, 1041, 1227, 1293, 1461, 1509, 1713, 1797, 1803, 1839, 1857, 2103, 2199, 2217, 2271, 2517, 2571, 2589, 2721, 2767, 2837, 2927, 2949, 2969, 2999, 3093, 3169, 3187, 3189, 3191, 3203, 3261, 3273, 3361, 3369, 3407, 3457, 3489, 3533, 3547} ∪
      {3671, 3677, 3727, 3903, 3917, 3963, 3967, 4099, 4111, 4143, 4201, 4229, 4269, 4271, 4273, 4287, 4349, 4357, 4373, 4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659} ∪
      {4663, 4673, 4679, 4703, 4723, 4729, 4733, 4749, 4783, 4791, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4967, 4971, 5011, 5021, 5039, 5081, 5091, 5113, 5147, 5167, 5169, 5197, 5209, 5259, 5279, 5303, 5309, 5331, 5333, 5349} ∪
      {5361, 5381, 5387, 5393, 5399, 5407, 5433, 5437, 5441, 5493, 5501, 5507, 5519, 5521, 5531, 5541, 5569, 5583, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5791, 5793, 5801, 5813, 5827, 5839, 5843, 5849, 5851, 5853, 5867} ∪
      {5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6101, 6113, 6151, 6163, 6173, 6189, 6197, 6199, 6247, 6263, 6269, 6287, 6299, 6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6521, 6537, 6563, 6569, 6571, 6581} ∪
      {6621, 6639, 6653, 6661, 6673, 6689, 6691, 6709, 6737, 6761, 6793, 6801, 6803, 6823, 6861, 6863, 6871, 6883, 6911, 6947, 6949, 6961, 6967, 6991, 7001, 7019, 7053, 7069, 7079} : Finset ℕ),
      padicValNat 2 n % (2 * k) ≠ 1 * k) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 13) →
    padicValNat 2 n % 3 ≠ 0 →
    padicValNat 2 n % 538 ≠ 269 →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 802 <> 401.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 802 ≠ 401 →
    (∀ k ∈ ({807, 1041, 1227, 1293, 1461, 1509, 1713, 1797, 1803, 1839, 1857, 2103, 2199, 2217, 2271, 2517, 2571, 2589, 2721, 2767, 2837, 2927, 2949, 2969, 2999, 3093, 3169, 3187, 3189, 3191, 3203, 3261, 3273, 3361, 3369, 3407, 3457, 3489, 3533, 3547} ∪
      {3671, 3677, 3727, 3903, 3917, 3963, 3967, 4099, 4111, 4143, 4201, 4229, 4269, 4271, 4273, 4287, 4349, 4357, 4373, 4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659} ∪
      {4663, 4673, 4679, 4703, 4723, 4729, 4733, 4749, 4783, 4791, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4967, 4971, 5011, 5021, 5039, 5081, 5091, 5113, 5147, 5167, 5169, 5197, 5209, 5259, 5279, 5303, 5309, 5331, 5333, 5349} ∪
      {5361, 5381, 5387, 5393, 5399, 5407, 5433, 5437, 5441, 5493, 5501, 5507, 5519, 5521, 5531, 5541, 5569, 5583, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5791, 5793, 5801, 5813, 5827, 5839, 5843, 5849, 5851, 5853, 5867} ∪
      {5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6101, 6113, 6151, 6163, 6173, 6189, 6197, 6199, 6247, 6263, 6269, 6287, 6299, 6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6521, 6537, 6563, 6569, 6571, 6581} ∪
      {6621, 6639, 6653, 6661, 6673, 6689, 6691, 6709, 6737, 6761, 6793, 6801, 6803, 6823, 6861, 6863, 6871, 6883, 6911, 6947, 6949, 6961, 6967, 6991, 7001, 7019, 7053, 7069, 7079} : Finset ℕ),
      padicValNat 2 n % (2 * k) ≠ 1 * k) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 13) →
    padicValNat 2 n % 3 ≠ 0 →
    padicValNat 2 n % 538 ≠ 269 →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem y93_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({807, 1041, 1227, 1293, 1461, 1509, 1713, 1797, 1803, 1839, 1857, 2103, 2199, 2217, 2271, 2517, 2571, 2589, 2721, 2767, 2837, 2927, 2949, 2969, 2999} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 807) h  -- d = 807: 5^2 | 11299+1
    rw [show (2:ℕ) ^ 807 = (2 ^ 200) ^ 4 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 7 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11299 : 11299 ∈ P := S2 11299 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11299 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11299 g11299 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1041) h  -- d = 1041: 5 | 389+1, 29+1
    rw [show (2:ℕ) ^ 1041 = (2 ^ 200) ^ 5 * 2 ^ 41 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 41 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g2083 : 2083 ∈ P := S2 2083 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2083 (by norm_num))
    have g521 : 521 ∈ P := S1 521 (by norm_num) (by norm_num) (hnz (by norm_num)) 2083 g2083 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 521 g521 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1227) h  -- d = 1227: 5^2 | 2422099+1
    rw [show (2:ℕ) ^ 1227 = (2 ^ 200) ^ 6 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 27 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2422099 : 2422099 ∈ P := S2 2422099 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2422099 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2422099 g2422099 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1293) h  -- d = 1293: 5 | 29+1, 379+1
    rw [show (2:ℕ) ^ 1293 = (2 ^ 200) ^ 6 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43963 : 43963 ∈ P := S2 43963 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43963 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 43963 g43963 (by norm_num)
    have g379 : 379 ∈ P := S1 379 (by norm_num) (by norm_num) (hnz (by norm_num)) 43963 g43963 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 379 g379 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1461) h  -- d = 1461: 17 | 101+1, 373+1
    rw [show (2:ℕ) ^ 1461 = (2 ^ 200) ^ 7 * 2 ^ 61 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 61 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1054843 : 1054843 ∈ P := S2 1054843 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1054843 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 1054843 g1054843 (by norm_num)
    have g373 : 373 ∈ P := S1 373 (by norm_num) (by norm_num) (hnz (by norm_num)) 1054843 g1054843 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 101 g101 373 g373 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1509) h  -- d = 1509: 7^2 | 20127043+1
    rw [show (2:ℕ) ^ 1509 = (2 ^ 200) ^ 7 * 2 ^ 109 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 109 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20127043 : 20127043 ∈ P := S2 20127043 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20127043 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 20127043 g20127043 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1713) h  -- d = 1713: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 1713 = (2 ^ 200) ^ 8 * 2 ^ 113 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 113 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g274081 : 274081 ∈ P := S2 274081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 274081 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 274081 g274081 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1797) h  -- d = 1797: 7 | 4493+1, 13+1
    rw [show (2:ℕ) ^ 1797 = (2 ^ 200) ^ 8 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 197 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17971 : 17971 ∈ P := S2 17971 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17971 (by norm_num))
    have g4493 : 4493 ∈ P := S1 4493 (by norm_num) (by norm_num) (hnz (by norm_num)) 17971 g17971 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4493 g4493 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1803) h  -- d = 1803: 11^2 | 5807+1
    rw [show (2:ℕ) ^ 1803 = (2 ^ 200) ^ 9 * 2 ^ 3 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 3 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16573177 : 16573177 ∈ P := S2 16573177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16573177 (by norm_num))
    have g5807 : 5807 ∈ P := S1 5807 (by norm_num) (by norm_num) (hnz (by norm_num)) 16573177 g16573177 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 5807 g5807 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1839) h  -- d = 1839: 7 | 14713+1, 13+1
    rw [show (2:ℕ) ^ 1839 = (2 ^ 200) ^ 9 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14713 : 14713 ∈ P := S2 14713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14713 (by norm_num))
    have g55171 : 55171 ∈ P := S2 55171 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55171 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 55171 g55171 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 14713 g14713 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1857) h  -- d = 1857: 5^2 | 14449+1
    rw [show (2:ℕ) ^ 1857 = (2 ^ 200) ^ 9 * 2 ^ 57 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 57 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2109553 : 2109553 ∈ P := S2 2109553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2109553 (by norm_num))
    have g14449 : 14449 ∈ P := S1 14449 (by norm_num) (by norm_num) (hnz (by norm_num)) 2109553 g2109553 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 14449 g14449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2103) h  -- d = 2103: 7 | 214507+1, 41+1
    rw [show (2:ℕ) ^ 2103 = (2 ^ 200) ^ 10 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g214507 : 214507 ∈ P := S2 214507 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 214507 (by norm_num))
    have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 214507 g214507 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 214507 g214507 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2199) h  -- d = 2199: 5 | 1037929+1, 389+1
    rw [show (2:ℕ) ^ 2199 = (2 ^ 200) ^ 10 * 2 ^ 199 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 199 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1037929 : 1037929 ∈ P := S2 1037929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1037929 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1037929 g1037929 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2217) h  -- d = 2217: 23 | 124153+1, 2851+1
    rw [show (2:ℕ) ^ 2217 = (2 ^ 200) ^ 11 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 17 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g124153 : 124153 ∈ P := S2 124153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 124153 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 124153 g124153 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2271) h  -- d = 2271: 23 | 18169+1, 2851+1
    rw [show (2:ℕ) ^ 2271 = (2 ^ 200) ^ 11 * 2 ^ 71 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 71 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18169 : 18169 ∈ P := S2 18169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18169 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 18169 g18169 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2517) h  -- d = 2517: 5 | 3181489+1, 389+1
    rw [show (2:ℕ) ^ 2517 = (2 ^ 200) ^ 12 * 2 ^ 117 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 117 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3181489 : 3181489 ∈ P := S2 3181489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3181489 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3181489 g3181489 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2571) h  -- d = 2571: 5^2 | 2749+1
    rw [show (2:ℕ) ^ 2571 = (2 ^ 200) ^ 12 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 171 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g714739 : 714739 ∈ P := S2 714739 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 714739 (by norm_num))
    have g2749 : 2749 ∈ P := S1 2749 (by norm_num) (by norm_num) (hnz (by norm_num)) 714739 g714739 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2749 g2749 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2589) h  -- d = 2589: 5 | 5179+1, 389+1
    rw [show (2:ℕ) ^ 2589 = (2 ^ 200) ^ 12 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 189 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5179 : 5179 ∈ P := S2 5179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5179 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5179 g5179 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2721) h  -- d = 2721: 7 | 6803+1, 13+1
    rw [show (2:ℕ) ^ 2721 = (2 ^ 200) ^ 13 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 121 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27211 : 27211 ∈ P := S2 27211 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27211 (by norm_num))
    have g6803 : 6803 ∈ P := S1 6803 (by norm_num) (by norm_num) (hnz (by norm_num)) 27211 g27211 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 6803 g6803 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2767) h  -- d = 2767: 5 | 389+1, 79+1
    rw [show (2:ℕ) ^ 2767 = (2 ^ 200) ^ 13 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g44273 : 44273 ∈ P := S2 44273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44273 (by norm_num))
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 44273 g44273 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2837) h  -- d = 2837: 5 | 389+1, 3709+1
    rw [show (2:ℕ) ^ 2837 = (2 ^ 200) ^ 14 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 37 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g2269601 : 2269601 ∈ P := S2 2269601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2269601 (by norm_num))
    have g7417 : 7417 ∈ P := S1 7417 (by norm_num) (by norm_num) (hnz (by norm_num)) 2269601 g2269601 (by norm_num)
    have g3709 : 3709 ∈ P := S1 3709 (by norm_num) (by norm_num) (hnz (by norm_num)) 7417 g7417 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 3709 g3709 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2927) h  -- d = 2927: 31 | 2851+1, 1301+1
    rw [show (2:ℕ) ^ 2927 = (2 ^ 200) ^ 14 * 2 ^ 127 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 127 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g23417 : 23417 ∈ P := S2 23417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23417 (by norm_num))
    have g1301 : 1301 ∈ P := S1 1301 (by norm_num) (by norm_num) (hnz (by norm_num)) 23417 g23417 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 1301 g1301 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2949) h  -- d = 2949: 5 | 389+1, 229+1
    rw [show (2:ℕ) ^ 2949 = (2 ^ 200) ^ 14 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 149 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g1368337 : 1368337 ∈ P := S2 1368337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1368337 (by norm_num))
    have g8243 : 8243 ∈ P := S1 8243 (by norm_num) (by norm_num) (hnz (by norm_num)) 1368337 g1368337 (by norm_num)
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 8243 g8243 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2969) h  -- d = 2969: 11 | 5939+1, 131+1
    rw [show (2:ℕ) ^ 2969 = (2 ^ 200) ^ 14 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5939 : 5939 ∈ P := S2 5939 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5939 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 5939 g5939 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2999) h  -- d = 2999: 31 | 23993+1, 2851+1
    rw [show (2:ℕ) ^ 2999 = (2 ^ 200) ^ 14 * 2 ^ 199 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 199 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23993 : 23993 ∈ P := S2 23993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23993 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 23993 g23993 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)

theorem y93_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({3093, 3169, 3187, 3189, 3191, 3203, 3261, 3273, 3361, 3369, 3407, 3457, 3489, 3533, 3547, 3671, 3677, 3727, 3903, 3917, 3963, 3967, 4099, 4111, 4143} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3093) h  -- d = 3093: 5 | 79+1, 389+1
    rw [show (2:ℕ) ^ 3093 = (2 ^ 200) ^ 15 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g773251 : 773251 ∈ P := S2 773251 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 773251 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 773251 g773251 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3169) h  -- d = 3169: 131 | 101917+1, 73883+1
    rw [show (2:ℕ) ^ 3169 = (2 ^ 200) ^ 15 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g5171809 : 5171809 ∈ P := S2 5171809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5171809 (by norm_num))
    have g73883 : 73883 ∈ P := S1 73883 (by norm_num) (by norm_num) (hnz (by norm_num)) 5171809 g5171809 (by norm_num)
    exact absurd (S3 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 73883 g73883 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3187) h  -- d = 3187: 23 | 2851+1, 50461+1
    rw [show (2:ℕ) ^ 3187 = (2 ^ 200) ^ 15 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 187 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g605531 : 605531 ∈ P := S2 605531 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 605531 (by norm_num))
    have g50461 : 50461 ∈ P := S1 50461 (by norm_num) (by norm_num) (hnz (by norm_num)) 605531 g605531 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 50461 g50461 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3189) h  -- d = 3189: 5 | 6379+1, 29+1
    rw [show (2:ℕ) ^ 3189 = (2 ^ 200) ^ 15 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 189 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6379 : 6379 ∈ P := S2 6379 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6379 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 6379 g6379 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6379 g6379 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3191) h  -- d = 3191: 5 | 389+1, 2539+1
    rw [show (2:ℕ) ^ 3191 = (2 ^ 200) ^ 15 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 191 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g3624977 : 3624977 ∈ P := S2 3624977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3624977 (by norm_num))
    have g5077 : 5077 ∈ P := S1 5077 (by norm_num) (by norm_num) (hnz (by norm_num)) 3624977 g3624977 (by norm_num)
    have g2539 : 2539 ∈ P := S1 2539 (by norm_num) (by norm_num) (hnz (by norm_num)) 5077 g5077 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 2539 g2539 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3203) h  -- d = 3203: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 3203 = (2 ^ 200) ^ 16 * 2 ^ 3 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 3 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g44843 : 44843 ∈ P := S2 44843 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44843 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 44843 g44843 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3261) h  -- d = 3261: 31 | 32611+1, 2851+1
    rw [show (2:ℕ) ^ 3261 = (2 ^ 200) ^ 16 * 2 ^ 61 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 61 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g32611 : 32611 ∈ P := S2 32611 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32611 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 32611 g32611 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3273) h  -- d = 3273: 13 | 1637+1, 389+1
    rw [show (2:ℕ) ^ 3273 = (2 ^ 200) ^ 16 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 73 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6547 : 6547 ∈ P := S2 6547 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6547 (by norm_num))
    have g1637 : 1637 ∈ P := S1 1637 (by norm_num) (by norm_num) (hnz (by norm_num)) 6547 g6547 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1637 g1637 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3361) h  -- d = 3361: 7 | 83+1, 13+1
    rw [show (2:ℕ) ^ 3361 = (2 ^ 200) ^ 16 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 161 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g53777 : 53777 ∈ P := S2 53777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 53777 (by norm_num))
    have g8963 : 8963 ∈ P := S1 8963 (by norm_num) (by norm_num) (hnz (by norm_num)) 53777 g53777 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 8963 g8963 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3369) h  -- d = 3369: 23 | 2851+1, 13477+1
    rw [show (2:ℕ) ^ 3369 = (2 ^ 200) ^ 16 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g26953 : 26953 ∈ P := S2 26953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26953 (by norm_num))
    have g13477 : 13477 ∈ P := S1 13477 (by norm_num) (by norm_num) (hnz (by norm_num)) 26953 g26953 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 13477 g13477 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3407) h  -- d = 3407: 31 | 2851+1, 130261+1
    rw [show (2:ℕ) ^ 3407 = (2 ^ 200) ^ 17 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 7 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g7815659 : 7815659 ∈ P := S2 7815659 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7815659 (by norm_num))
    have g130261 : 130261 ∈ P := S1 130261 (by norm_num) (by norm_num) (hnz (by norm_num)) 7815659 g7815659 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 130261 g130261 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3457) h  -- d = 3457: 11 | 439+1, 131+1
    rw [show (2:ℕ) ^ 3457 = (2 ^ 200) ^ 17 * 2 ^ 57 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 57 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g55313 : 55313 ∈ P := S2 55313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55313 (by norm_num))
    have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 55313 g55313 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 439 g439 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3489) h  -- d = 3489: 7^2 | 307033+1
    rw [show (2:ℕ) ^ 3489 = (2 ^ 200) ^ 17 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 89 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g307033 : 307033 ∈ P := S2 307033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 307033 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 307033 g307033 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3533) h  -- d = 3533: 5 | 389+1, 29+1
    rw [show (2:ℕ) ^ 3533 = (2 ^ 200) ^ 17 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g84793 : 84793 ∈ P := S2 84793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 84793 (by norm_num))
    have g42397 : 42397 ∈ P := S1 42397 (by norm_num) (by norm_num) (hnz (by norm_num)) 84793 g84793 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 42397 g42397 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3547) h  -- d = 3547: 5 | 389+1, 79+1
    rw [show (2:ℕ) ^ 3547 = (2 ^ 200) ^ 17 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g21283 : 21283 ∈ P := S2 21283 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21283 (by norm_num))
    have g313 : 313 ∈ P := S1 313 (by norm_num) (by norm_num) (hnz (by norm_num)) 21283 g21283 (by norm_num)
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3671) h  -- d = 3671: 23 | 1989683+1, 2851+1
    rw [show (2:ℕ) ^ 3671 = (2 ^ 200) ^ 18 * 2 ^ 71 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 71 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1989683 : 1989683 ∈ P := S2 1989683 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1989683 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 1989683 g1989683 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3677) h  -- d = 3677: 31 | 95603+1, 2851+1
    rw [show (2:ℕ) ^ 3677 = (2 ^ 200) ^ 18 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g95603 : 95603 ∈ P := S2 95603 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 95603 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 95603 g95603 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3727) h  -- d = 3727: 5 | 797579+1, 389+1
    rw [show (2:ℕ) ^ 3727 = (2 ^ 200) ^ 18 * 2 ^ 127 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 127 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g797579 : 797579 ∈ P := S2 797579 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 797579 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 797579 g797579 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3903) h  -- d = 3903: 5^2 | 35970049+1
    rw [show (2:ℕ) ^ 3903 = (2 ^ 200) ^ 19 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35970049 : 35970049 ∈ P := S2 35970049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35970049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 35970049 g35970049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3917) h  -- d = 3917: 13 | 1741+1, 389+1
    rw [show (2:ℕ) ^ 3917 = (2 ^ 200) ^ 19 * 2 ^ 117 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 117 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g31337 : 31337 ∈ P := S2 31337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31337 (by norm_num))
    have g1741 : 1741 ∈ P := S1 1741 (by norm_num) (by norm_num) (hnz (by norm_num)) 31337 g31337 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1741 g1741 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3963) h  -- d = 3963: 11 | 307+1, 131+1
    rw [show (2:ℕ) ^ 3963 = (2 ^ 200) ^ 19 * 2 ^ 163 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 163 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g87187 : 87187 ∈ P := S2 87187 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 87187 (by norm_num))
    have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 87187 g87187 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 307 g307 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3967) h  -- d = 3967: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 3967 = (2 ^ 200) ^ 19 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g277691 : 277691 ∈ P := S2 277691 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 277691 (by norm_num))
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 277691 g277691 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4099) h  -- d = 4099: 7 | 2164273+1, 13+1
    rw [show (2:ℕ) ^ 4099 = (2 ^ 200) ^ 20 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2164273 : 2164273 ∈ P := S2 2164273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2164273 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2164273 g2164273 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4111) h  -- d = 4111: 31 | 2851+1, 61+1
    rw [show (2:ℕ) ^ 4111 = (2 ^ 200) ^ 20 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 111 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1274411 : 1274411 ∈ P := S2 1274411 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1274411 (by norm_num))
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 1274411 g1274411 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 61 g61 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4143) h  -- d = 4143: 5^2 | 563449+1
    rw [show (2:ℕ) ^ 4143 = (2 ^ 200) ^ 20 * 2 ^ 143 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 143 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1126897 : 1126897 ∈ P := S2 1126897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1126897 (by norm_num))
    have g563449 : 563449 ∈ P := S1 563449 (by norm_num) (by norm_num) (hnz (by norm_num)) 1126897 g1126897 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 563449 g563449 (by norm_num)

theorem y93_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({4201, 4229, 4269, 4271, 4273, 4287, 4349, 4357, 4373, 4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4201) h  -- d = 4201: 11 | 659+1, 131+1
    rw [show (2:ℕ) ^ 4201 = (2 ^ 200) ^ 21 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 1 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67217 : 67217 ∈ P := S2 67217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 67217 (by norm_num))
    have g659 : 659 ∈ P := S1 659 (by norm_num) (by norm_num) (hnz (by norm_num)) 67217 g67217 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 659 g659 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4229) h  -- d = 4229: 13 | 19031+1, 389+1
    rw [show (2:ℕ) ^ 4229 = (2 ^ 200) ^ 21 * 2 ^ 29 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 29 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g76123 : 76123 ∈ P := S2 76123 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 76123 (by norm_num))
    have g19031 : 19031 ∈ P := S1 19031 (by norm_num) (by norm_num) (hnz (by norm_num)) 76123 g76123 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 19031 g19031 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4269) h  -- d = 4269: 31 | 2851+1, 61+1
    rw [show (2:ℕ) ^ 4269 = (2 ^ 200) ^ 21 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g8539 : 8539 ∈ P := S2 8539 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8539 (by norm_num))
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 8539 g8539 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 61 g61 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4271) h  -- d = 4271: 131 | 538147+1, 101917+1
    rw [show (2:ℕ) ^ 4271 = (2 ^ 200) ^ 21 * 2 ^ 71 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 71 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g538147 : 538147 ∈ P := S2 538147 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 538147 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 538147 g538147 101917 g101917 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4273) h  -- d = 4273: 5 | 389+1, 29+1
    rw [show (2:ℕ) ^ 4273 = (2 ^ 200) ^ 21 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 73 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g4922497 : 4922497 ∈ P := S2 4922497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4922497 (by norm_num))
    have g7481 : 7481 ∈ P := S1 7481 (by norm_num) (by norm_num) (hnz (by norm_num)) 4922497 g4922497 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 7481 g7481 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4287) h  -- d = 4287: 5 | 179+1, 479+1
    rw [show (2:ℕ) ^ 4287 = (2 ^ 200) ^ 21 * 2 ^ 87 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 87 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g171481 : 171481 ∈ P := S2 171481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 171481 (by norm_num))
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 171481 g171481 (by norm_num)
    have g479 : 479 ∈ P := S1 479 (by norm_num) (by norm_num) (hnz (by norm_num)) 171481 g171481 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 179 g179 479 g479 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4349) h  -- d = 4349: 5^2 | 8699+1
    rw [show (2:ℕ) ^ 4349 = (2 ^ 200) ^ 21 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 149 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8699 : 8699 ∈ P := S2 8699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8699 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8699 g8699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4357) h  -- d = 4357: 31 | 174281+1, 2851+1
    rw [show (2:ℕ) ^ 4357 = (2 ^ 200) ^ 21 * 2 ^ 157 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 157 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g174281 : 174281 ∈ P := S2 174281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 174281 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 174281 g174281 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4373) h  -- d = 4373: 5 | 163259+1, 389+1
    rw [show (2:ℕ) ^ 4373 = (2 ^ 200) ^ 21 * 2 ^ 173 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 173 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g979553 : 979553 ∈ P := S2 979553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 979553 (by norm_num))
    have g163259 : 163259 ∈ P := S1 163259 (by norm_num) (by norm_num) (hnz (by norm_num)) 979553 g979553 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 163259 g163259 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4391) h  -- d = 4391: 11 | 32933+1, 131+1
    rw [show (2:ℕ) ^ 4391 = (2 ^ 200) ^ 21 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 191 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g131731 : 131731 ∈ P := S2 131731 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 131731 (by norm_num))
    have g32933 : 32933 ∈ P := S1 32933 (by norm_num) (by norm_num) (hnz (by norm_num)) 131731 g131731 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 32933 g32933 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4409) h  -- d = 4409: 7^2 | 8819+1
    rw [show (2:ℕ) ^ 4409 = (2 ^ 200) ^ 22 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8819 : 8819 ∈ P := S2 8819 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8819 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 8819 g8819 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4413) h  -- d = 4413: 5 | 12603529+1, 11779+1
    rw [show (2:ℕ) ^ 4413 = (2 ^ 200) ^ 22 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 13 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12603529 : 12603529 ∈ P := S2 12603529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12603529 (by norm_num))
    have g11779 : 11779 ∈ P := S1 11779 (by norm_num) (by norm_num) (hnz (by norm_num)) 12603529 g12603529 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12603529 g12603529 11779 g11779 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4421) h  -- d = 4421: 23 | 79579+1, 2851+1
    rw [show (2:ℕ) ^ 4421 = (2 ^ 200) ^ 22 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g79579 : 79579 ∈ P := S2 79579 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 79579 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 79579 g79579 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4441) h  -- d = 4441: 11 | 571+1, 131+1
    rw [show (2:ℕ) ^ 4441 = (2 ^ 200) ^ 22 * 2 ^ 41 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 41 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g79939 : 79939 ∈ P := S2 79939 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 79939 (by norm_num))
    have g571 : 571 ∈ P := S1 571 (by norm_num) (by norm_num) (hnz (by norm_num)) 79939 g79939 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 571 g571 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4451) h  -- d = 4451: 13 | 4094921+1, 1117+1
    rw [show (2:ℕ) ^ 4451 = (2 ^ 200) ^ 22 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4094921 : 4094921 ∈ P := S2 4094921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4094921 (by norm_num))
    have g1117 : 1117 ∈ P := S1 1117 (by norm_num) (by norm_num) (hnz (by norm_num)) 4094921 g4094921 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 4094921 g4094921 1117 g1117 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4463) h  -- d = 4463: 7^2 | 97+1
    rw [show (2:ℕ) ^ 4463 = (2 ^ 200) ^ 22 * 2 ^ 63 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 63 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g856897 : 856897 ∈ P := S2 856897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 856897 (by norm_num))
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 856897 g856897 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4467) h  -- d = 4467: 7 | 178681+1, 3191+1
    rw [show (2:ℕ) ^ 4467 = (2 ^ 200) ^ 22 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 67 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g178681 : 178681 ∈ P := S2 178681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 178681 (by norm_num))
    have g12763 : 12763 ∈ P := S1 12763 (by norm_num) (by norm_num) (hnz (by norm_num)) 178681 g178681 (by norm_num)
    have g3191 : 3191 ∈ P := S1 3191 (by norm_num) (by norm_num) (hnz (by norm_num)) 12763 g12763 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 178681 g178681 3191 g3191 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4481) h  -- d = 4481: 7 | 83+1, 13+1
    rw [show (2:ℕ) ^ 4481 = (2 ^ 200) ^ 22 * 2 ^ 81 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 81 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8963 : 8963 ∈ P := S2 8963 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8963 (by norm_num))
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 8963 g8963 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4483) h  -- d = 4483: 5^2 | 2716699+1
    rw [show (2:ℕ) ^ 4483 = (2 ^ 200) ^ 22 * 2 ^ 83 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 83 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2716699 : 2716699 ∈ P := S2 2716699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2716699 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2716699 g2716699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4493) h  -- d = 4493: 5 | 1069+1, 389+1
    rw [show (2:ℕ) ^ 4493 = (2 ^ 200) ^ 22 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5400587 : 5400587 ∈ P := S2 5400587 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5400587 (by norm_num))
    have g1069 : 1069 ∈ P := S1 1069 (by norm_num) (by norm_num) (hnz (by norm_num)) 5400587 g5400587 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1069 g1069 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4513) h  -- d = 4513: 5 | 19+1, 389+1
    rw [show (2:ℕ) ^ 4513 = (2 ^ 200) ^ 22 * 2 ^ 113 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 113 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g153443 : 153443 ∈ P := S2 153443 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 153443 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 153443 g153443 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4517) h  -- d = 4517: 5 | 19+1, 389+1
    rw [show (2:ℕ) ^ 4517 = (2 ^ 200) ^ 22 * 2 ^ 117 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 117 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36137 : 36137 ∈ P := S2 36137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36137 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 36137 g36137 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4547) h  -- d = 4547: 5 | 19+1, 359+1
    rw [show (2:ℕ) ^ 4547 = (2 ^ 200) ^ 22 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27283 : 27283 ∈ P := S2 27283 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27283 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 27283 g27283 (by norm_num)
    have g359 : 359 ∈ P := S1 359 (by norm_num) (by norm_num) (hnz (by norm_num)) 27283 g27283 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 359 g359 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4561) h  -- d = 4561: 23 | 957811+1, 2851+1
    rw [show (2:ℕ) ^ 4561 = (2 ^ 200) ^ 22 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 161 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g957811 : 957811 ∈ P := S2 957811 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 957811 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 957811 g957811 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4603) h  -- d = 4603: 31 | 2851+1, 1487+1
    rw [show (2:ℕ) ^ 4603 = (2 ^ 200) ^ 23 * 2 ^ 3 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 3 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g5109331 : 5109331 ∈ P := S2 5109331 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5109331 (by norm_num))
    have g1487 : 1487 ∈ P := S1 1487 (by norm_num) (by norm_num) (hnz (by norm_num)) 5109331 g5109331 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 1487 g1487 (by norm_num) (by norm_num)) (by norm_num)

theorem y93_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({4639, 4643, 4647, 4657, 4659, 4663, 4673, 4679, 4703, 4723, 4729, 4733, 4749, 4783, 4791, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4943, 4951, 4957} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4639) h  -- d = 4639: 5 | 24229+1, 389+1
    rw [show (2:ℕ) ^ 4639 = (2 ^ 200) ^ 23 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8044027 : 8044027 ∈ P := S2 8044027 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8044027 (by norm_num))
    have g24229 : 24229 ∈ P := S1 24229 (by norm_num) (by norm_num) (hnz (by norm_num)) 8044027 g8044027 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 24229 g24229 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4643) h  -- d = 4643: 11 | 131+1, 43+1
    rw [show (2:ℕ) ^ 4643 = (2 ^ 200) ^ 23 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 43 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g65003 : 65003 ∈ P := S2 65003 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 65003 (by norm_num))
    have g5417 : 5417 ∈ P := S1 5417 (by norm_num) (by norm_num) (hnz (by norm_num)) 65003 g65003 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 5417 g5417 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4647) h  -- d = 4647: 7 | 6971+1, 83+1
    rw [show (2:ℕ) ^ 4647 = (2 ^ 200) ^ 23 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 47 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27883 : 27883 ∈ P := S2 27883 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27883 (by norm_num))
    have g6971 : 6971 ∈ P := S1 6971 (by norm_num) (by norm_num) (hnz (by norm_num)) 27883 g27883 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 6971 g6971 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 6971 g6971 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4657) h  -- d = 4657: 5^2 | 298049+1
    rw [show (2:ℕ) ^ 4657 = (2 ^ 200) ^ 23 * 2 ^ 57 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 57 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g298049 : 298049 ∈ P := S2 298049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 298049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 298049 g298049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4659) h  -- d = 4659: 5 | 389+1, 9319+1
    rw [show (2:ℕ) ^ 4659 = (2 ^ 200) ^ 23 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 59 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g37273 : 37273 ∈ P := S2 37273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37273 (by norm_num))
    have g18637 : 18637 ∈ P := S1 18637 (by norm_num) (by norm_num) (hnz (by norm_num)) 37273 g37273 (by norm_num)
    have g9319 : 9319 ∈ P := S1 9319 (by norm_num) (by norm_num) (hnz (by norm_num)) 18637 g18637 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 9319 g9319 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4663) h  -- d = 4663: 5 | 74609+1, 829+1
    rw [show (2:ℕ) ^ 4663 = (2 ^ 200) ^ 23 * 2 ^ 63 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 63 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g74609 : 74609 ∈ P := S2 74609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 74609 (by norm_num))
    have g829 : 829 ∈ P := S1 829 (by norm_num) (by norm_num) (hnz (by norm_num)) 74609 g74609 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 74609 g74609 829 g829 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4673) h  -- d = 4673: 11 | 3343+1, 131+1
    rw [show (2:ℕ) ^ 4673 = (2 ^ 200) ^ 23 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 73 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g869179 : 869179 ∈ P := S2 869179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 869179 (by norm_num))
    have g3343 : 3343 ∈ P := S1 3343 (by norm_num) (by norm_num) (hnz (by norm_num)) 869179 g869179 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3343 g3343 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4679) h  -- d = 4679: 5^2 | 56149+1
    rw [show (2:ℕ) ^ 4679 = (2 ^ 200) ^ 23 * 2 ^ 79 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 79 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g112297 : 112297 ∈ P := S2 112297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 112297 (by norm_num))
    have g56149 : 56149 ∈ P := S1 56149 (by norm_num) (by norm_num) (hnz (by norm_num)) 112297 g112297 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 56149 g56149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4703) h  -- d = 4703: 5 | 28219+1, 389+1
    rw [show (2:ℕ) ^ 4703 = (2 ^ 200) ^ 23 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28219 : 28219 ∈ P := S2 28219 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28219 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 28219 g28219 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4723) h  -- d = 4723: 7^2 | 170029+1
    rw [show (2:ℕ) ^ 4723 = (2 ^ 200) ^ 23 * 2 ^ 123 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 123 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g340057 : 340057 ∈ P := S2 340057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 340057 (by norm_num))
    have g170029 : 170029 ∈ P := S1 170029 (by norm_num) (by norm_num) (hnz (by norm_num)) 340057 g340057 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 170029 g170029 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4729) h  -- d = 4729: 11^2 | 113497+1
    rw [show (2:ℕ) ^ 4729 = (2 ^ 200) ^ 23 * 2 ^ 129 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 129 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g113497 : 113497 ∈ P := S2 113497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 113497 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 113497 g113497 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4733) h  -- d = 4733: 11 | 263+1, 131+1
    rw [show (2:ℕ) ^ 4733 = (2 ^ 200) ^ 23 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9467 : 9467 ∈ P := S2 9467 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9467 (by norm_num))
    have g263 : 263 ∈ P := S1 263 (by norm_num) (by norm_num) (hnz (by norm_num)) 9467 g9467 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 263 g263 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4749) h  -- d = 4749: 11^2 | 37993+1
    rw [show (2:ℕ) ^ 4749 = (2 ^ 200) ^ 23 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 149 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g37993 : 37993 ∈ P := S2 37993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37993 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 37993 g37993 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4783) h  -- d = 4783: 5 | 79+1, 389+1
    rw [show (2:ℕ) ^ 4783 = (2 ^ 200) ^ 23 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 183 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g105227 : 105227 ∈ P := S2 105227 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 105227 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 105227 g105227 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4791) h  -- d = 4791: 13 | 389+1, 103+1
    rw [show (2:ℕ) ^ 4791 = (2 ^ 200) ^ 23 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 191 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g268297 : 268297 ∈ P := S2 268297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 268297 (by norm_num))
    have g823 : 823 ∈ P := S1 823 (by norm_num) (by norm_num) (hnz (by norm_num)) 268297 g268297 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 823 g823 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4801) h  -- d = 4801: 5 | 359+1, 1579+1
    rw [show (2:ℕ) ^ 4801 = (2 ^ 200) ^ 24 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 1 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15872107 : 15872107 ∈ P := S2 15872107 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15872107 (by norm_num))
    have g359 : 359 ∈ P := S1 359 (by norm_num) (by norm_num) (hnz (by norm_num)) 15872107 g15872107 (by norm_num)
    have g1579 : 1579 ∈ P := S1 1579 (by norm_num) (by norm_num) (hnz (by norm_num)) 15872107 g15872107 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 359 g359 1579 g1579 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4813) h  -- d = 4813: 7 | 48131+1, 13+1
    rw [show (2:ℕ) ^ 4813 = (2 ^ 200) ^ 24 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 13 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g48131 : 48131 ∈ P := S2 48131 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48131 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 48131 g48131 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4817) h  -- d = 4817: 7^2 | 125243+1
    rw [show (2:ℕ) ^ 4817 = (2 ^ 200) ^ 24 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 17 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g125243 : 125243 ∈ P := S2 125243 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 125243 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 125243 g125243 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4877) h  -- d = 4877: 5 | 17332859+1, 389+1
    rw [show (2:ℕ) ^ 4877 = (2 ^ 200) ^ 24 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17332859 : 17332859 ∈ P := S2 17332859 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17332859 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 17332859 g17332859 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4889) h  -- d = 4889: 7 | 41+1, 13+1
    rw [show (2:ℕ) ^ 4889 = (2 ^ 200) ^ 24 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 89 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39113 : 39113 ∈ P := S2 39113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39113 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 39113 g39113 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4919) h  -- d = 4919: 23 | 304979+1, 2851+1
    rw [show (2:ℕ) ^ 4919 = (2 ^ 200) ^ 24 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 119 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g304979 : 304979 ∈ P := S2 304979 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 304979 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 304979 g304979 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4933) h  -- d = 4933: 13 | 404507+1, 389+1
    rw [show (2:ℕ) ^ 4933 = (2 ^ 200) ^ 24 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g404507 : 404507 ∈ P := S2 404507 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 404507 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 404507 g404507 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4943) h  -- d = 4943: 5^2 | 206399+1
    rw [show (2:ℕ) ^ 4943 = (2 ^ 200) ^ 24 * 2 ^ 143 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 143 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35500627 : 35500627 ∈ P := S2 35500627 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35500627 (by norm_num))
    have g206399 : 206399 ∈ P := S1 206399 (by norm_num) (by norm_num) (hnz (by norm_num)) 35500627 g35500627 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 206399 g206399 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4951) h  -- d = 4951: 5 | 22418129+1, 389+1
    rw [show (2:ℕ) ^ 4951 = (2 ^ 200) ^ 24 * 2 ^ 151 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 151 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22418129 : 22418129 ∈ P := S2 22418129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22418129 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 22418129 g22418129 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4957) h  -- d = 4957: 7 | 198281+1, 13+1
    rw [show (2:ℕ) ^ 4957 = (2 ^ 200) ^ 24 * 2 ^ 157 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 157 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g198281 : 198281 ∈ P := S2 198281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 198281 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 198281 g198281 13 g13 (by norm_num) (by norm_num)) (by norm_num)

theorem y93_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({4967, 4971, 5011, 5021, 5039, 5081, 5091, 5113, 5147, 5167, 5169, 5197, 5209, 5259, 5279, 5303, 5309, 5331, 5333, 5349, 5361, 5381, 5387, 5393, 5399} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4967) h  -- d = 4967: 23 | 2851+1, 7451+1
    rw [show (2:ℕ) ^ 4967 = (2 ^ 200) ^ 24 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g29803 : 29803 ∈ P := S2 29803 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29803 (by norm_num))
    have g7451 : 7451 ∈ P := S1 7451 (by norm_num) (by norm_num) (hnz (by norm_num)) 29803 g29803 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 7451 g7451 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4971) h  -- d = 4971: 7^2 | 97+1
    rw [show (2:ℕ) ^ 4971 = (2 ^ 200) ^ 24 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 171 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39769 : 39769 ∈ P := S2 39769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39769 (by norm_num))
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 39769 g39769 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5011) h  -- d = 5011: 13^2 | 337+1
    rw [show (2:ℕ) ^ 5011 = (2 ^ 200) ^ 25 * 2 ^ 11 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 11 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g230507 : 230507 ∈ P := S2 230507 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 230507 (by norm_num))
    have g337 : 337 ∈ P := S1 337 (by norm_num) (by norm_num) (hnz (by norm_num)) 230507 g230507 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 337 g337 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5021) h  -- d = 5021: 11 | 20921+1, 131+1
    rw [show (2:ℕ) ^ 5021 = (2 ^ 200) ^ 25 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g251051 : 251051 ∈ P := S2 251051 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 251051 (by norm_num))
    have g20921 : 20921 ∈ P := S1 20921 (by norm_num) (by norm_num) (hnz (by norm_num)) 251051 g251051 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 20921 g20921 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5039) h  -- d = 5039: 5 | 3789329+1, 389+1
    rw [show (2:ℕ) ^ 5039 = (2 ^ 200) ^ 25 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3789329 : 3789329 ∈ P := S2 3789329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3789329 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3789329 g3789329 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5081) h  -- d = 5081: 11^2 | 10163+1
    rw [show (2:ℕ) ^ 5081 = (2 ^ 200) ^ 25 * 2 ^ 81 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 81 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10163 : 10163 ∈ P := S2 10163 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10163 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 10163 g10163 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5091) h  -- d = 5091: 11 | 1249841+1, 946417+1
    rw [show (2:ℕ) ^ 5091 = (2 ^ 200) ^ 25 * 2 ^ 91 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 91 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4999363 : 4999363 ∈ P := S2 4999363 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4999363 (by norm_num))
    have g1249841 : 1249841 ∈ P := S1 1249841 (by norm_num) (by norm_num) (hnz (by norm_num)) 4999363 g4999363 (by norm_num)
    have g18928339 : 18928339 ∈ P := S2 18928339 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18928339 (by norm_num))
    have g946417 : 946417 ∈ P := S1 946417 (by norm_num) (by norm_num) (hnz (by norm_num)) 18928339 g18928339 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1249841 g1249841 946417 g946417 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5113) h  -- d = 5113: 7 | 10399843+1, 13+1
    rw [show (2:ℕ) ^ 5113 = (2 ^ 200) ^ 25 * 2 ^ 113 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 113 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10399843 : 10399843 ∈ P := S2 10399843 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10399843 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 10399843 g10399843 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 10399843 g10399843 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5147) h  -- d = 5147: 11 | 6863+1, 131+1
    rw [show (2:ℕ) ^ 5147 = (2 ^ 200) ^ 25 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g41177 : 41177 ∈ P := S2 41177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41177 (by norm_num))
    have g6863 : 6863 ∈ P := S1 6863 (by norm_num) (by norm_num) (hnz (by norm_num)) 41177 g41177 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 6863 g6863 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5167) h  -- d = 5167: 31 | 2851+1, 433+1
    rw [show (2:ℕ) ^ 5167 = (2 ^ 200) ^ 25 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g651043 : 651043 ∈ P := S2 651043 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 651043 (by norm_num))
    have g3463 : 3463 ∈ P := S1 3463 (by norm_num) (by norm_num) (hnz (by norm_num)) 651043 g651043 (by norm_num)
    have g433 : 433 ∈ P := S1 433 (by norm_num) (by norm_num) (hnz (by norm_num)) 3463 g3463 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 433 g433 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5169) h  -- d = 5169: 31 | 21833857+1, 2851+1
    rw [show (2:ℕ) ^ 5169 = (2 ^ 200) ^ 25 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21833857 : 21833857 ∈ P := S2 21833857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21833857 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 21833857 g21833857 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5197) h  -- d = 5197: 7^2 | 97+1
    rw [show (2:ℕ) ^ 5197 = (2 ^ 200) ^ 25 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 197 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2213923 : 2213923 ∈ P := S2 2213923 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2213923 (by norm_num))
    have g553481 : 553481 ∈ P := S1 553481 (by norm_num) (by norm_num) (hnz (by norm_num)) 2213923 g2213923 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 553481 g553481 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5209) h  -- d = 5209: 31 | 2851+1, 929+1
    rw [show (2:ℕ) ^ 5209 = (2 ^ 200) ^ 26 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g9970027 : 9970027 ∈ P := S2 9970027 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9970027 (by norm_num))
    have g929 : 929 ∈ P := S1 929 (by norm_num) (by norm_num) (hnz (by norm_num)) 9970027 g9970027 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 929 g929 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5259) h  -- d = 5259: 5 | 389+1, 1069+1
    rw [show (2:ℕ) ^ 5259 = (2 ^ 200) ^ 26 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 59 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g410203 : 410203 ∈ P := S2 410203 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 410203 (by norm_num))
    have g102551 : 102551 ∈ P := S1 102551 (by norm_num) (by norm_num) (hnz (by norm_num)) 410203 g410203 (by norm_num)
    have g4273 : 4273 ∈ P := S1 4273 (by norm_num) (by norm_num) (hnz (by norm_num)) 102551 g102551 (by norm_num)
    have g2137 : 2137 ∈ P := S1 2137 (by norm_num) (by norm_num) (hnz (by norm_num)) 4273 g4273 (by norm_num)
    have g1069 : 1069 ∈ P := S1 1069 (by norm_num) (by norm_num) (hnz (by norm_num)) 2137 g2137 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 1069 g1069 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5279) h  -- d = 5279: 23 | 2851+1, 950221+1
    rw [show (2:ℕ) ^ 5279 = (2 ^ 200) ^ 26 * 2 ^ 79 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 79 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1900441 : 1900441 ∈ P := S2 1900441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1900441 (by norm_num))
    have g950221 : 950221 ∈ P := S1 950221 (by norm_num) (by norm_num) (hnz (by norm_num)) 1900441 g1900441 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 950221 g950221 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5303) h  -- d = 5303: 5 | 19739+1, 389+1
    rw [show (2:ℕ) ^ 5303 = (2 ^ 200) ^ 26 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g710603 : 710603 ∈ P := S2 710603 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 710603 (by norm_num))
    have g19739 : 19739 ∈ P := S1 19739 (by norm_num) (by norm_num) (hnz (by norm_num)) 710603 g710603 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19739 g19739 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5309) h  -- d = 5309: 5 | 7079+1, 1669+1
    rw [show (2:ℕ) ^ 5309 = (2 ^ 200) ^ 26 * 2 ^ 109 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 109 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g42473 : 42473 ∈ P := S2 42473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42473 (by norm_num))
    have g7079 : 7079 ∈ P := S1 7079 (by norm_num) (by norm_num) (hnz (by norm_num)) 42473 g42473 (by norm_num)
    have g1114891 : 1114891 ∈ P := S2 1114891 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1114891 (by norm_num))
    have g1669 : 1669 ∈ P := S1 1669 (by norm_num) (by norm_num) (hnz (by norm_num)) 1114891 g1114891 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7079 g7079 1669 g1669 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5331) h  -- d = 5331: 5 | 5160409+1, 389+1
    rw [show (2:ℕ) ^ 5331 = (2 ^ 200) ^ 26 * 2 ^ 131 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 131 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5160409 : 5160409 ∈ P := S2 5160409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5160409 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5160409 g5160409 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5333) h  -- d = 5333: 7 | 10667+1, 13+1
    rw [show (2:ℕ) ^ 5333 = (2 ^ 200) ^ 26 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10667 : 10667 ∈ P := S2 10667 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10667 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 10667 g10667 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5349) h  -- d = 5349: 13 | 21397+1, 389+1
    rw [show (2:ℕ) ^ 5349 = (2 ^ 200) ^ 26 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 149 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g42793 : 42793 ∈ P := S2 42793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42793 (by norm_num))
    have g21397 : 21397 ∈ P := S1 21397 (by norm_num) (by norm_num) (hnz (by norm_num)) 42793 g42793 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 21397 g21397 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5361) h  -- d = 5361: 7 | 10723+1, 13+1
    rw [show (2:ℕ) ^ 5361 = (2 ^ 200) ^ 26 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 161 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10723 : 10723 ∈ P := S2 10723 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10723 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 10723 g10723 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5381) h  -- d = 5381: 5^2 | 43049+1
    rw [show (2:ℕ) ^ 5381 = (2 ^ 200) ^ 26 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 181 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43049 : 43049 ∈ P := S2 43049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 43049 g43049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5387) h  -- d = 5387: 5 | 8048179+1, 389+1
    rw [show (2:ℕ) ^ 5387 = (2 ^ 200) ^ 26 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 187 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8048179 : 8048179 ∈ P := S2 8048179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8048179 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8048179 g8048179 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5393) h  -- d = 5393: 5 | 3529+1, 389+1
    rw [show (2:ℕ) ^ 5393 = (2 ^ 200) ^ 26 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5738153 : 5738153 ∈ P := S2 5738153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5738153 (by norm_num))
    have g3529 : 3529 ∈ P := S1 3529 (by norm_num) (by norm_num) (hnz (by norm_num)) 5738153 g5738153 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3529 g3529 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5399) h  -- d = 5399: 5 | 6867529+1, 14669+1
    rw [show (2:ℕ) ^ 5399 = (2 ^ 200) ^ 26 * 2 ^ 199 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 199 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6867529 : 6867529 ∈ P := S2 6867529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6867529 (by norm_num))
    have g1554913 : 1554913 ∈ P := S2 1554913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1554913 (by norm_num))
    have g14669 : 14669 ∈ P := S1 14669 (by norm_num) (by norm_num) (hnz (by norm_num)) 1554913 g1554913 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6867529 g6867529 14669 g14669 (by norm_num) (by norm_num)) (by norm_num)

theorem y93_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({5407, 5433, 5437, 5441, 5493, 5501, 5507, 5519, 5521, 5531, 5541, 5569, 5583, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5791} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5407) h  -- d = 5407: 5 | 439+1, 739+1
    rw [show (2:ℕ) ^ 5407 = (2 ^ 200) ^ 27 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 7 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g648841 : 648841 ∈ P := S2 648841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 648841 (by norm_num))
    have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 648841 g648841 (by norm_num)
    have g739 : 739 ∈ P := S1 739 (by norm_num) (by norm_num) (hnz (by norm_num)) 648841 g648841 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 439 g439 739 g739 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5433) h  -- d = 5433: 11 | 10867+1, 131+1
    rw [show (2:ℕ) ^ 5433 = (2 ^ 200) ^ 27 * 2 ^ 33 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 33 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10867 : 10867 ∈ P := S2 10867 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10867 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 10867 g10867 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5437) h  -- d = 5437: 23 | 54371+1, 2851+1
    rw [show (2:ℕ) ^ 5437 = (2 ^ 200) ^ 27 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 37 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g54371 : 54371 ∈ P := S2 54371 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 54371 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 54371 g54371 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5441) h  -- d = 5441: 5 | 89+1, 389+1
    rw [show (2:ℕ) ^ 5441 = (2 ^ 200) ^ 27 * 2 ^ 41 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 41 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7182121 : 7182121 ∈ P := S2 7182121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7182121 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 7182121 g7182121 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5493) h  -- d = 5493: 5^2 | 6514699+1
    rw [show (2:ℕ) ^ 5493 = (2 ^ 200) ^ 27 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6514699 : 6514699 ∈ P := S2 6514699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6514699 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6514699 g6514699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5501) h  -- d = 5501: 131 | 11003+1, 101917+1
    rw [show (2:ℕ) ^ 5501 = (2 ^ 200) ^ 27 * 2 ^ 101 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 101 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11003 : 11003 ∈ P := S2 11003 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11003 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 11003 g11003 101917 g101917 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5507) h  -- d = 5507: 5 | 4427629+1, 389+1
    rw [show (2:ℕ) ^ 5507 = (2 ^ 200) ^ 27 * 2 ^ 107 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 107 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8855257 : 8855257 ∈ P := S2 8855257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8855257 (by norm_num))
    have g4427629 : 4427629 ∈ P := S1 4427629 (by norm_num) (by norm_num) (hnz (by norm_num)) 8855257 g8855257 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4427629 g4427629 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5519) h  -- d = 5519: 5 | 389+1, 59+1
    rw [show (2:ℕ) ^ 5519 = (2 ^ 200) ^ 27 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 119 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g573977 : 573977 ∈ P := S2 573977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 573977 (by norm_num))
    have g353 : 353 ∈ P := S1 353 (by norm_num) (by norm_num) (hnz (by norm_num)) 573977 g573977 (by norm_num)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 353 g353 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5521) h  -- d = 5521: 11 | 593+1, 131+1
    rw [show (2:ℕ) ^ 5521 = (2 ^ 200) ^ 27 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 121 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g320219 : 320219 ∈ P := S2 320219 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 320219 (by norm_num))
    have g593 : 593 ∈ P := S1 593 (by norm_num) (by norm_num) (hnz (by norm_num)) 320219 g320219 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 593 g593 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5531) h  -- d = 5531: 13 | 103+1, 571+1
    rw [show (2:ℕ) ^ 5531 = (2 ^ 200) ^ 27 * 2 ^ 131 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 131 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3528779 : 3528779 ∈ P := S2 3528779 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3528779 (by norm_num))
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 3528779 g3528779 (by norm_num)
    have g571 : 571 ∈ P := S1 571 (by norm_num) (by norm_num) (hnz (by norm_num)) 3528779 g3528779 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 571 g571 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5541) h  -- d = 5541: 11 | 124673+1, 131+1
    rw [show (2:ℕ) ^ 5541 = (2 ^ 200) ^ 27 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g498691 : 498691 ∈ P := S2 498691 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 498691 (by norm_num))
    have g124673 : 124673 ∈ P := S1 124673 (by norm_num) (by norm_num) (hnz (by norm_num)) 498691 g498691 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 124673 g124673 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5569) h  -- d = 5569: 7 | 133657+1, 9547+1
    rw [show (2:ℕ) ^ 5569 = (2 ^ 200) ^ 27 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g133657 : 133657 ∈ P := S2 133657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 133657 (by norm_num))
    have g9547 : 9547 ∈ P := S1 9547 (by norm_num) (by norm_num) (hnz (by norm_num)) 133657 g133657 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 133657 g133657 9547 g9547 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5583) h  -- d = 5583: 5 | 89329+1, 389+1
    rw [show (2:ℕ) ^ 5583 = (2 ^ 200) ^ 27 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 183 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g89329 : 89329 ∈ P := S2 89329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 89329 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89329 g89329 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5619) h  -- d = 5619: 5 | 123619+1, 389+1
    rw [show (2:ℕ) ^ 5619 = (2 ^ 200) ^ 28 * 2 ^ 19 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 19 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g123619 : 123619 ∈ P := S2 123619 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 123619 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 123619 g123619 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5647) h  -- d = 5647: 37^2 | 90353+1
    rw [show (2:ℕ) ^ 5647 = (2 ^ 200) ^ 28 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 47 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g90353 : 90353 ∈ P := S2 90353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 90353 (by norm_num))
    exact S6 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 90353 g90353 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5651) h  -- d = 5651: 11 | 101287+1, 131+1
    rw [show (2:ℕ) ^ 5651 = (2 ^ 200) ^ 28 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23903731 : 23903731 ∈ P := S2 23903731 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23903731 (by norm_num))
    have g101287 : 101287 ∈ P := S1 101287 (by norm_num) (by norm_num) (hnz (by norm_num)) 23903731 g23903731 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 101287 g101287 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5659) h  -- d = 5659: 7 | 41+1, 22567+1
    rw [show (2:ℕ) ^ 5659 = (2 ^ 200) ^ 28 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 59 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3700987 : 3700987 ∈ P := S2 3700987 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3700987 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 3700987 g3700987 (by norm_num)
    have g22567 : 22567 ∈ P := S1 22567 (by norm_num) (by norm_num) (hnz (by norm_num)) 3700987 g3700987 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 22567 g22567 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5669) h  -- d = 5669: 7^2 | 97+1
    rw [show (2:ℕ) ^ 5669 = (2 ^ 200) ^ 28 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g102043 : 102043 ∈ P := S2 102043 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 102043 (by norm_num))
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 102043 g102043 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5703) h  -- d = 5703: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 5703 = (2 ^ 200) ^ 28 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3832417 : 3832417 ∈ P := S2 3832417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3832417 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 3832417 g3832417 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5737) h  -- d = 5737: 5^2 | 9199+1
    rw [show (2:ℕ) ^ 5737 = (2 ^ 200) ^ 28 * 2 ^ 137 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 137 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1067083 : 1067083 ∈ P := S2 1067083 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1067083 (by norm_num))
    have g9199 : 9199 ∈ P := S1 9199 (by norm_num) (by norm_num) (hnz (by norm_num)) 1067083 g1067083 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 9199 g9199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5739) h  -- d = 5739: 5 | 389+1, 29+1
    rw [show (2:ℕ) ^ 5739 = (2 ^ 200) ^ 28 * 2 ^ 139 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 139 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g229561 : 229561 ∈ P := S2 229561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 229561 (by norm_num))
    have g114781 : 114781 ∈ P := S1 114781 (by norm_num) (by norm_num) (hnz (by norm_num)) 229561 g229561 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 114781 g114781 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5741) h  -- d = 5741: 11 | 11483+1, 131+1
    rw [show (2:ℕ) ^ 5741 = (2 ^ 200) ^ 28 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11483 : 11483 ∈ P := S2 11483 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11483 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 11483 g11483 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5779) h  -- d = 5779: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 5779 = (2 ^ 200) ^ 28 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 179 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    have g404531 : 404531 ∈ P := S2 404531 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 404531 (by norm_num))
    have g661 : 661 ∈ P := S1 661 (by norm_num) (by norm_num) (hnz (by norm_num)) 404531 g404531 (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5783) h  -- d = 5783: 13 | 80963+1, 389+1
    rw [show (2:ℕ) ^ 5783 = (2 ^ 200) ^ 28 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 183 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g80963 : 80963 ∈ P := S2 80963 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 80963 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 80963 g80963 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5791) h  -- d = 5791: 5 | 4621219+1, 229+1
    rw [show (2:ℕ) ^ 5791 = (2 ^ 200) ^ 28 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 191 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4621219 : 4621219 ∈ P := S2 4621219 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4621219 (by norm_num))
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 4621219 g4621219 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4621219 g4621219 229 g229 (by norm_num) (by norm_num)) (by norm_num)

theorem y93_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({5793, 5801, 5813, 5827, 5839, 5843, 5849, 5851, 5853, 5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6101, 6113, 6151, 6163} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5793) h  -- d = 5793: 7 | 17981473+1, 2897+1
    rw [show (2:ℕ) ^ 5793 = (2 ^ 200) ^ 28 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17981473 : 17981473 ∈ P := S2 17981473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17981473 (by norm_num))
    have g11587 : 11587 ∈ P := S2 11587 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11587 (by norm_num))
    have g2897 : 2897 ∈ P := S1 2897 (by norm_num) (by norm_num) (hnz (by norm_num)) 11587 g11587 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 17981473 g17981473 2897 g2897 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5801) h  -- d = 5801: 23 | 16115179+1, 2851+1
    rw [show (2:ℕ) ^ 5801 = (2 ^ 200) ^ 29 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 1 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16115179 : 16115179 ∈ P := S2 16115179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16115179 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 16115179 g16115179 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5813) h  -- d = 5813: 23 | 7266251+1, 2851+1
    rw [show (2:ℕ) ^ 5813 = (2 ^ 200) ^ 29 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 13 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7266251 : 7266251 ∈ P := S2 7266251 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7266251 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 7266251 g7266251 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5827) h  -- d = 5827: 7 | 268043+1, 3191+1
    rw [show (2:ℕ) ^ 5827 = (2 ^ 200) ^ 29 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 27 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g268043 : 268043 ∈ P := S2 268043 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 268043 (by norm_num))
    have g3191 : 3191 ∈ P := S1 3191 (by norm_num) (by norm_num) (hnz (by norm_num)) 268043 g268043 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 268043 g268043 3191 g3191 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5839) h  -- d = 5839: 5^2 | 6025849+1
    rw [show (2:ℕ) ^ 5839 = (2 ^ 200) ^ 29 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6025849 : 6025849 ∈ P := S2 6025849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6025849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6025849 g6025849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5843) h  -- d = 5843: 5 | 35059+1, 389+1
    rw [show (2:ℕ) ^ 5843 = (2 ^ 200) ^ 29 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 43 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35059 : 35059 ∈ P := S2 35059 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35059 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 35059 g35059 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5849) h  -- d = 5849: 5^2 | 11699+1
    rw [show (2:ℕ) ^ 5849 = (2 ^ 200) ^ 29 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 49 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11699 : 11699 ∈ P := S2 11699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11699 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11699 g11699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5851) h  -- d = 5851: 31 | 1497857+1, 2851+1
    rw [show (2:ℕ) ^ 5851 = (2 ^ 200) ^ 29 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1497857 : 1497857 ∈ P := S2 1497857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1497857 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 1497857 g1497857 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5853) h  -- d = 5853: 7^2 | 234121+1
    rw [show (2:ℕ) ^ 5853 = (2 ^ 200) ^ 29 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 53 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g234121 : 234121 ∈ P := S2 234121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 234121 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 234121 g234121 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5867) h  -- d = 5867: 37^2 | 82139+1
    rw [show (2:ℕ) ^ 5867 = (2 ^ 200) ^ 29 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 67 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g82139 : 82139 ∈ P := S2 82139 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 82139 (by norm_num))
    exact S6 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 82139 g82139 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5869) h  -- d = 5869: 5 | 1709+1, 389+1
    rw [show (2:ℕ) ^ 5869 = (2 ^ 200) ^ 29 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4190467 : 4190467 ∈ P := S2 4190467 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4190467 (by norm_num))
    have g1709 : 1709 ∈ P := S1 1709 (by norm_num) (by norm_num) (hnz (by norm_num)) 4190467 g4190467 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1709 g1709 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5879) h  -- d = 5879: 7 | 423289+1, 6047+1
    rw [show (2:ℕ) ^ 5879 = (2 ^ 200) ^ 29 * 2 ^ 79 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 79 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g423289 : 423289 ∈ P := S2 423289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 423289 (by norm_num))
    have g6047 : 6047 ∈ P := S1 6047 (by norm_num) (by norm_num) (hnz (by norm_num)) 423289 g423289 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 423289 g423289 6047 g6047 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5903) h  -- d = 5903: 5 | 389+1, 89+1
    rw [show (2:ℕ) ^ 5903 = (2 ^ 200) ^ 29 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g8689217 : 8689217 ∈ P := S2 8689217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8689217 (by norm_num))
    have g1448203 : 1448203 ∈ P := S1 1448203 (by norm_num) (by norm_num) (hnz (by norm_num)) 8689217 g8689217 (by norm_num)
    have g362051 : 362051 ∈ P := S1 362051 (by norm_num) (by norm_num) (hnz (by norm_num)) 1448203 g1448203 (by norm_num)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 362051 g362051 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 89 g89 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5927) h  -- d = 5927: 31 | 2851+1, 44453+1
    rw [show (2:ℕ) ^ 5927 = (2 ^ 200) ^ 29 * 2 ^ 127 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 127 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g177811 : 177811 ∈ P := S2 177811 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 177811 (by norm_num))
    have g44453 : 44453 ∈ P := S1 44453 (by norm_num) (by norm_num) (hnz (by norm_num)) 177811 g177811 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 44453 g44453 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5939) h  -- d = 5939: 11^2 | 142537+1
    rw [show (2:ℕ) ^ 5939 = (2 ^ 200) ^ 29 * 2 ^ 139 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 139 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g142537 : 142537 ∈ P := S2 142537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 142537 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 142537 g142537 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5991) h  -- d = 5991: 5^2 | 3163249+1
    rw [show (2:ℕ) ^ 5991 = (2 ^ 200) ^ 29 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 191 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6326497 : 6326497 ∈ P := S2 6326497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6326497 (by norm_num))
    have g3163249 : 3163249 ∈ P := S1 3163249 (by norm_num) (by norm_num) (hnz (by norm_num)) 6326497 g6326497 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3163249 g3163249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6011) h  -- d = 6011: 5 | 30042979+1, 136559+1
    rw [show (2:ℕ) ^ 6011 = (2 ^ 200) ^ 30 * 2 ^ 11 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 11 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30042979 : 30042979 ∈ P := S2 30042979 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30042979 (by norm_num))
    have g136559 : 136559 ∈ P := S1 136559 (by norm_num) (by norm_num) (hnz (by norm_num)) 30042979 g30042979 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 30042979 g30042979 136559 g136559 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6033) h  -- d = 6033: 11 | 184007+1, 131+1
    rw [show (2:ℕ) ^ 6033 = (2 ^ 200) ^ 30 * 2 ^ 33 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 33 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g736027 : 736027 ∈ P := S2 736027 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 736027 (by norm_num))
    have g184007 : 184007 ∈ P := S1 184007 (by norm_num) (by norm_num) (hnz (by norm_num)) 736027 g736027 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 184007 g184007 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6053) h  -- d = 6053: 11^2 | 27103+1
    rw [show (2:ℕ) ^ 6053 = (2 ^ 200) ^ 30 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 53 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3631801 : 3631801 ∈ P := S2 3631801 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3631801 (by norm_num))
    have g27103 : 27103 ∈ P := S1 27103 (by norm_num) (by norm_num) (hnz (by norm_num)) 3631801 g3631801 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 27103 g27103 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6067) h  -- d = 6067: 5^2 | 1783699+1
    rw [show (2:ℕ) ^ 6067 = (2 ^ 200) ^ 30 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 67 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1783699 : 1783699 ∈ P := S2 1783699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1783699 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1783699 g1783699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6079) h  -- d = 6079: 5^2 | 72949+1
    rw [show (2:ℕ) ^ 6079 = (2 ^ 200) ^ 30 * 2 ^ 79 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 79 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g145897 : 145897 ∈ P := S2 145897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 145897 (by norm_num))
    have g72949 : 72949 ∈ P := S1 72949 (by norm_num) (by norm_num) (hnz (by norm_num)) 145897 g145897 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 72949 g72949 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6101) h  -- d = 6101: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 6101 = (2 ^ 200) ^ 30 * 2 ^ 101 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 101 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g12203 : 12203 ∈ P := S2 12203 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12203 (by norm_num))
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 12203 g12203 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6113) h  -- d = 6113: 5 | 1019+1, 389+1
    rw [show (2:ℕ) ^ 6113 = (2 ^ 200) ^ 30 * 2 ^ 113 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 113 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12227 : 12227 ∈ P := S2 12227 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12227 (by norm_num))
    have g1019 : 1019 ∈ P := S1 1019 (by norm_num) (by norm_num) (hnz (by norm_num)) 12227 g12227 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1019 g1019 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6151) h  -- d = 6151: 7 | 13+1, 307+1
    rw [show (2:ℕ) ^ 6151 = (2 ^ 200) ^ 30 * 2 ^ 151 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 151 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3432259 : 3432259 ∈ P := S2 3432259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3432259 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3432259 g3432259 (by norm_num)
    have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 3432259 g3432259 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 307 g307 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6163) h  -- d = 6163: 43^2 | 36979+1
    rw [show (2:ℕ) ^ 6163 = (2 ^ 200) ^ 30 * 2 ^ 163 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 163 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36979 : 36979 ∈ P := S2 36979 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36979 (by norm_num))
    exact S6 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 36979 g36979 (by norm_num)

theorem y93_c7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({6173, 6189, 6197, 6199, 6247, 6263, 6269, 6287, 6299, 6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6521, 6537, 6563, 6569, 6571, 6581} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6173) h  -- d = 6173: 7^2 | 12347+1
    rw [show (2:ℕ) ^ 6173 = (2 ^ 200) ^ 30 * 2 ^ 173 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 173 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12347 : 12347 ∈ P := S2 12347 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12347 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 12347 g12347 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6189) h  -- d = 6189: 5 | 12379+1, 619+1
    rw [show (2:ℕ) ^ 6189 = (2 ^ 200) ^ 30 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 189 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12379 : 12379 ∈ P := S2 12379 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12379 (by norm_num))
    have g619 : 619 ∈ P := S1 619 (by norm_num) (by norm_num) (hnz (by norm_num)) 12379 g12379 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12379 g12379 619 g619 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6197) h  -- d = 6197: 31 | 644489+1, 2851+1
    rw [show (2:ℕ) ^ 6197 = (2 ^ 200) ^ 30 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 197 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g644489 : 644489 ∈ P := S2 644489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 644489 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 644489 g644489 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6199) h  -- d = 6199: 13^2 | 892657+1
    rw [show (2:ℕ) ^ 6199 = (2 ^ 200) ^ 30 * 2 ^ 199 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 199 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g892657 : 892657 ∈ P := S2 892657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 892657 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 892657 g892657 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6247) h  -- d = 6247: 11 | 98911+1, 131+1
    rw [show (2:ℕ) ^ 6247 = (2 ^ 200) ^ 31 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 47 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1186931 : 1186931 ∈ P := S2 1186931 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1186931 (by norm_num))
    have g98911 : 98911 ∈ P := S1 98911 (by norm_num) (by norm_num) (hnz (by norm_num)) 1186931 g1186931 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 98911 g98911 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6263) h  -- d = 6263: 5^2 | 2699+1
    rw [show (2:ℕ) ^ 6263 = (2 ^ 200) ^ 31 * 2 ^ 63 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 63 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20480011 : 20480011 ∈ P := S2 20480011 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20480011 (by norm_num))
    have g2699 : 2699 ∈ P := S1 2699 (by norm_num) (by norm_num) (hnz (by norm_num)) 20480011 g20480011 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2699 g2699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6269) h  -- d = 6269: 5 | 12539+1, 19+1
    rw [show (2:ℕ) ^ 6269 = (2 ^ 200) ^ 31 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12539 : 12539 ∈ P := S2 12539 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12539 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 12539 g12539 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12539 g12539 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6287) h  -- d = 6287: 23 | 2851+1, 137+1
    rw [show (2:ℕ) ^ 6287 = (2 ^ 200) ^ 31 * 2 ^ 87 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 87 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g502961 : 502961 ∈ P := S2 502961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 502961 (by norm_num))
    have g4931 : 4931 ∈ P := S1 4931 (by norm_num) (by norm_num) (hnz (by norm_num)) 502961 g502961 (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 4931 g4931 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6299) h  -- d = 6299: 23 | 390539+1, 2851+1
    rw [show (2:ℕ) ^ 6299 = (2 ^ 200) ^ 31 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g390539 : 390539 ∈ P := S2 390539 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 390539 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 390539 g390539 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6317) h  -- d = 6317: 5 | 1478179+1, 6719+1
    rw [show (2:ℕ) ^ 6317 = (2 ^ 200) ^ 31 * 2 ^ 117 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 117 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1478179 : 1478179 ∈ P := S2 1478179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1478179 (by norm_num))
    have g6719 : 6719 ∈ P := S1 6719 (by norm_num) (by norm_num) (hnz (by norm_num)) 1478179 g1478179 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1478179 g1478179 6719 g6719 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6329) h  -- d = 6329: 5 | 12659+1, 389+1
    rw [show (2:ℕ) ^ 6329 = (2 ^ 200) ^ 31 * 2 ^ 129 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 129 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12659 : 12659 ∈ P := S2 12659 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12659 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12659 g12659 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6337) h  -- d = 6337: 5 | 215459+1, 19+1
    rw [show (2:ℕ) ^ 6337 = (2 ^ 200) ^ 31 * 2 ^ 137 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 137 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g215459 : 215459 ∈ P := S2 215459 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 215459 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 215459 g215459 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 215459 g215459 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6343) h  -- d = 6343: 23 | 761161+1, 2851+1
    rw [show (2:ℕ) ^ 6343 = (2 ^ 200) ^ 31 * 2 ^ 143 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 143 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g761161 : 761161 ∈ P := S2 761161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 761161 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 761161 g761161 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6361) h  -- d = 6361: 131 | 7442371+1, 101917+1
    rw [show (2:ℕ) ^ 6361 = (2 ^ 200) ^ 31 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 161 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7442371 : 7442371 ∈ P := S2 7442371 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7442371 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 7442371 g7442371 101917 g101917 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6367) h  -- d = 6367: 5 | 16979+1, 389+1
    rw [show (2:ℕ) ^ 6367 = (2 ^ 200) ^ 31 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101873 : 101873 ∈ P := S2 101873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 101873 (by norm_num))
    have g16979 : 16979 ∈ P := S1 16979 (by norm_num) (by norm_num) (hnz (by norm_num)) 101873 g101873 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 16979 g16979 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6379) h  -- d = 6379: 7 | 2573927+1, 13+1
    rw [show (2:ℕ) ^ 6379 = (2 ^ 200) ^ 31 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 179 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10295707 : 10295707 ∈ P := S2 10295707 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10295707 (by norm_num))
    have g2573927 : 2573927 ∈ P := S1 2573927 (by norm_num) (by norm_num) (hnz (by norm_num)) 10295707 g10295707 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2573927 g2573927 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6397) h  -- d = 6397: 5^2 | 199+1
    rw [show (2:ℕ) ^ 6397 = (2 ^ 200) ^ 31 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 197 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g614113 : 614113 ∈ P := S2 614113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 614113 (by norm_num))
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 614113 g614113 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6449) h  -- d = 6449: 5^2 | 12899+1
    rw [show (2:ℕ) ^ 6449 = (2 ^ 200) ^ 32 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 49 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12899 : 12899 ∈ P := S2 12899 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12899 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12899 g12899 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6451) h  -- d = 6451: 11 | 8966891+1, 131+1
    rw [show (2:ℕ) ^ 6451 = (2 ^ 200) ^ 32 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8966891 : 8966891 ∈ P := S2 8966891 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8966891 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 8966891 g8966891 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6521) h  -- d = 6521: 17 | 1087+1, 11593+1
    rw [show (2:ℕ) ^ 6521 = (2 ^ 200) ^ 32 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 121 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13043 : 13043 ∈ P := S2 13043 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13043 (by norm_num))
    have g1087 : 1087 ∈ P := S1 1087 (by norm_num) (by norm_num) (hnz (by norm_num)) 13043 g13043 (by norm_num)
    have g208673 : 208673 ∈ P := S2 208673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 208673 (by norm_num))
    have g11593 : 11593 ∈ P := S1 11593 (by norm_num) (by norm_num) (hnz (by norm_num)) 208673 g208673 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1087 g1087 11593 g11593 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6537) h  -- d = 6537: 31 | 104593+1, 2851+1
    rw [show (2:ℕ) ^ 6537 = (2 ^ 200) ^ 32 * 2 ^ 137 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 137 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g104593 : 104593 ∈ P := S2 104593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 104593 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 104593 g104593 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6563) h  -- d = 6563: 5 | 36595289+1, 389+1
    rw [show (2:ℕ) ^ 6563 = (2 ^ 200) ^ 32 * 2 ^ 163 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 163 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36595289 : 36595289 ∈ P := S2 36595289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36595289 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 36595289 g36595289 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6569) h  -- d = 6569: 11 | 461+1, 131+1
    rw [show (2:ℕ) ^ 6569 = (2 ^ 200) ^ 32 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g52553 : 52553 ∈ P := S2 52553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 52553 (by norm_num))
    have g461 : 461 ∈ P := S1 461 (by norm_num) (by norm_num) (hnz (by norm_num)) 52553 g52553 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 461 g461 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6571) h  -- d = 6571: 5 | 28899259+1, 59+1
    rw [show (2:ℕ) ^ 6571 = (2 ^ 200) ^ 32 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 171 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28899259 : 28899259 ∈ P := S2 28899259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28899259 (by norm_num))
    have g105137 : 105137 ∈ P := S2 105137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 105137 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 105137 g105137 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 28899259 g28899259 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6581) h  -- d = 6581: 31 | 2851+1, 61+1
    rw [show (2:ℕ) ^ 6581 = (2 ^ 200) ^ 32 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 181 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g13163 : 13163 ∈ P := S2 13163 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13163 (by norm_num))
    have g1097 : 1097 ∈ P := S1 1097 (by norm_num) (by norm_num) (hnz (by norm_num)) 13163 g13163 (by norm_num)
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 1097 g1097 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 61 g61 (by norm_num) (by norm_num)) (by norm_num)

theorem y93_c8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({6621, 6639, 6653, 6661, 6673, 6689, 6691, 6709, 6737, 6761, 6793, 6801, 6803, 6823, 6861, 6863, 6871, 6883, 6911, 6947, 6949, 6961, 6967, 6991, 7001} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6621) h  -- d = 6621: 5 | 119179+1, 59+1
    rw [show (2:ℕ) ^ 6621 = (2 ^ 200) ^ 33 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g119179 : 119179 ∈ P := S2 119179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 119179 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 119179 g119179 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 119179 g119179 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6639) h  -- d = 6639: 31 | 2851+1, 79669+1
    rw [show (2:ℕ) ^ 6639 = (2 ^ 200) ^ 33 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g159337 : 159337 ∈ P := S2 159337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 159337 (by norm_num))
    have g79669 : 79669 ∈ P := S1 79669 (by norm_num) (by norm_num) (hnz (by norm_num)) 159337 g159337 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 79669 g79669 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6653) h  -- d = 6653: 5 | 971339+1, 29+1
    rw [show (2:ℕ) ^ 6653 = (2 ^ 200) ^ 33 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 53 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g971339 : 971339 ∈ P := S2 971339 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 971339 (by norm_num))
    have g159673 : 159673 ∈ P := S2 159673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 159673 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 159673 g159673 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 971339 g971339 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6661) h  -- d = 6661: 23 | 3303857+1, 2851+1
    rw [show (2:ℕ) ^ 6661 = (2 ^ 200) ^ 33 * 2 ^ 61 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 61 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3303857 : 3303857 ∈ P := S2 3303857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3303857 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 3303857 g3303857 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6673) h  -- d = 6673: 5 | 40745339+1, 389+1
    rw [show (2:ℕ) ^ 6673 = (2 ^ 200) ^ 33 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 73 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g40745339 : 40745339 ∈ P := S2 40745339 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40745339 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 40745339 g40745339 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6689) h  -- d = 6689: 11 | 280939+1, 131+1
    rw [show (2:ℕ) ^ 6689 = (2 ^ 200) ^ 33 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 89 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g280939 : 280939 ∈ P := S2 280939 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 280939 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 280939 g280939 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6691) h  -- d = 6691: 7 | 107057+1, 200731+1
    rw [show (2:ℕ) ^ 6691 = (2 ^ 200) ^ 33 * 2 ^ 91 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 91 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g107057 : 107057 ∈ P := S2 107057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 107057 (by norm_num))
    have g200731 : 200731 ∈ P := S2 200731 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 200731 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 107057 g107057 200731 g200731 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6709) h  -- d = 6709: 11 | 161017+1, 131+1
    rw [show (2:ℕ) ^ 6709 = (2 ^ 200) ^ 33 * 2 ^ 109 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 109 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g161017 : 161017 ∈ P := S2 161017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 161017 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 161017 g161017 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6737) h  -- d = 6737: 7 | 121267+1, 13+1
    rw [show (2:ℕ) ^ 6737 = (2 ^ 200) ^ 33 * 2 ^ 137 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 137 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g121267 : 121267 ∈ P := S2 121267 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 121267 (by norm_num))
    have g53897 : 53897 ∈ P := S2 53897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 53897 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 53897 g53897 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 121267 g121267 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6761) h  -- d = 6761: 7^2 | 13523+1
    rw [show (2:ℕ) ^ 6761 = (2 ^ 200) ^ 33 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 161 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13523 : 13523 ∈ P := S2 13523 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13523 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13523 g13523 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6793) h  -- d = 6793: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 6793 = (2 ^ 200) ^ 33 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g67931 : 67931 ∈ P := S2 67931 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 67931 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 67931 g67931 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6801) h  -- d = 6801: 5 | 54409+1, 389+1
    rw [show (2:ℕ) ^ 6801 = (2 ^ 200) ^ 34 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 1 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g54409 : 54409 ∈ P := S2 54409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 54409 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 54409 g54409 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6803) h  -- d = 6803: 5 | 40819+1, 389+1
    rw [show (2:ℕ) ^ 6803 = (2 ^ 200) ^ 34 * 2 ^ 3 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 3 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g40819 : 40819 ∈ P := S2 40819 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40819 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 40819 g40819 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6823) h  -- d = 6823: 5^2 | 149+1
    rw [show (2:ℕ) ^ 6823 = (2 ^ 200) ^ 34 * 2 ^ 23 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 23 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g150107 : 150107 ∈ P := S2 150107 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 150107 (by norm_num))
    have g1787 : 1787 ∈ P := S1 1787 (by norm_num) (by norm_num) (hnz (by norm_num)) 150107 g150107 (by norm_num)
    have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 1787 g1787 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6861) h  -- d = 6861: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 6861 = (2 ^ 200) ^ 34 * 2 ^ 61 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 61 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13723 : 13723 ∈ P := S2 13723 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13723 (by norm_num))
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 13723 g13723 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6863) h  -- d = 6863: 37^2 | 1043177+1
    rw [show (2:ℕ) ^ 6863 = (2 ^ 200) ^ 34 * 2 ^ 63 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 63 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1043177 : 1043177 ∈ P := S2 1043177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1043177 (by norm_num))
    exact S6 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 1043177 g1043177 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6871) h  -- d = 6871: 7 | 251+1, 742069+1
    rw [show (2:ℕ) ^ 6871 = (2 ^ 200) ^ 34 * 2 ^ 71 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 71 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g109937 : 109937 ∈ P := S2 109937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 109937 (by norm_num))
    have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 109937 g109937 (by norm_num)
    have g1484137 : 1484137 ∈ P := S2 1484137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1484137 (by norm_num))
    have g742069 : 742069 ∈ P := S1 742069 (by norm_num) (by norm_num) (hnz (by norm_num)) 1484137 g1484137 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 251 g251 742069 g742069 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6883) h  -- d = 6883: 5 | 389+1, 239+1
    rw [show (2:ℕ) ^ 6883 = (2 ^ 200) ^ 34 * 2 ^ 83 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 83 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g275321 : 275321 ∈ P := S2 275321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 275321 (by norm_num))
    have g45887 : 45887 ∈ P := S1 45887 (by norm_num) (by norm_num) (hnz (by norm_num)) 275321 g275321 (by norm_num)
    have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 45887 g45887 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 239 g239 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6911) h  -- d = 6911: 5^2 | 10399+1
    rw [show (2:ℕ) ^ 6911 = (2 ^ 200) ^ 34 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 111 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6634561 : 6634561 ∈ P := S2 6634561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6634561 (by norm_num))
    have g10399 : 10399 ∈ P := S1 10399 (by norm_num) (by norm_num) (hnz (by norm_num)) 6634561 g6634561 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 10399 g10399 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6947) h  -- d = 6947: 5 | 97259+1, 389+1
    rw [show (2:ℕ) ^ 6947 = (2 ^ 200) ^ 34 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g97259 : 97259 ∈ P := S2 97259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 97259 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 97259 g97259 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6949) h  -- d = 6949: 11 | 1278617+1, 131+1
    rw [show (2:ℕ) ^ 6949 = (2 ^ 200) ^ 34 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 149 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1278617 : 1278617 ∈ P := S2 1278617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1278617 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1278617 g1278617 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6961) h  -- d = 6961: 5^2 | 125299+1
    rw [show (2:ℕ) ^ 6961 = (2 ^ 200) ^ 34 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 161 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g125299 : 125299 ∈ P := S2 125299 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 125299 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 125299 g125299 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6967) h  -- d = 6967: 31 | 2851+1, 557+1
    rw [show (2:ℕ) ^ 6967 = (2 ^ 200) ^ 34 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g18100267 : 18100267 ∈ P := S2 18100267 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18100267 (by norm_num))
    have g4525067 : 4525067 ∈ P := S1 4525067 (by norm_num) (by norm_num) (hnz (by norm_num)) 18100267 g18100267 (by norm_num)
    have g557 : 557 ∈ P := S1 557 (by norm_num) (by norm_num) (hnz (by norm_num)) 4525067 g4525067 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 557 g557 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6991) h  -- d = 6991: 23 | 2851+1, 10487+1
    rw [show (2:ℕ) ^ 6991 = (2 ^ 200) ^ 34 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 191 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g41947 : 41947 ∈ P := S2 41947 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41947 (by norm_num))
    have g10487 : 10487 ∈ P := S1 10487 (by norm_num) (by norm_num) (hnz (by norm_num)) 41947 g41947 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 10487 g10487 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7001) h  -- d = 7001: 23 | 2851+1, 6301+1
    rw [show (2:ℕ) ^ 7001 = (2 ^ 200) ^ 35 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 1 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g126019 : 126019 ∈ P := S2 126019 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 126019 (by norm_num))
    have g6301 : 6301 ∈ P := S1 6301 (by norm_num) (by norm_num) (hnz (by norm_num)) 126019 g126019 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 6301 g6301 (by norm_num) (by norm_num)) (by norm_num)

theorem y93_c9 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({7019, 7053, 7069, 7079} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7019) h  -- d = 7019: 11 | 571+1, 131+1
    rw [show (2:ℕ) ^ 7019 = (2 ^ 200) ^ 35 * 2 ^ 19 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 19 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14543369 : 14543369 ∈ P := S2 14543369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14543369 (by norm_num))
    have g571 : 571 ∈ P := S1 571 (by norm_num) (by norm_num) (hnz (by norm_num)) 14543369 g14543369 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 571 g571 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7053) h  -- d = 7053: 7^2 | 3527+1
    rw [show (2:ℕ) ^ 7053 = (2 ^ 200) ^ 35 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 53 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14107 : 14107 ∈ P := S2 14107 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14107 (by norm_num))
    have g3527 : 3527 ∈ P := S1 3527 (by norm_num) (by norm_num) (hnz (by norm_num)) 14107 g14107 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3527 g3527 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7069) h  -- d = 7069: 131 | 3336569+1, 101917+1
    rw [show (2:ℕ) ^ 7069 = (2 ^ 200) ^ 35 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3336569 : 3336569 ∈ P := S2 3336569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3336569 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 3336569 g3336569 101917 g101917 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7079) h  -- d = 7079: 5^2 | 3270499+1
    rw [show (2:ℕ) ^ 7079 = (2 ^ 200) ^ 35 * 2 ^ 79 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 79 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3270499 : 3270499 ∈ P := S2 3270499 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3270499 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3270499 g3270499 (by norm_num)

theorem y93_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ (({807, 1041, 1227, 1293, 1461, 1509, 1713, 1797, 1803, 1839, 1857, 2103, 2199, 2217, 2271, 2517, 2571, 2589, 2721, 2767, 2837, 2927, 2949, 2969, 2999} : Finset ℕ) ∪
      ({3093, 3169, 3187, 3189, 3191, 3203, 3261, 3273, 3361, 3369, 3407, 3457, 3489, 3533, 3547, 3671, 3677, 3727, 3903, 3917, 3963, 3967, 4099, 4111, 4143} : Finset ℕ) ∪
      ({4201, 4229, 4269, 4271, 4273, 4287, 4349, 4357, 4373, 4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603} : Finset ℕ) ∪
      ({4639, 4643, 4647, 4657, 4659, 4663, 4673, 4679, 4703, 4723, 4729, 4733, 4749, 4783, 4791, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4943, 4951, 4957} : Finset ℕ) ∪
      ({4967, 4971, 5011, 5021, 5039, 5081, 5091, 5113, 5147, 5167, 5169, 5197, 5209, 5259, 5279, 5303, 5309, 5331, 5333, 5349, 5361, 5381, 5387, 5393, 5399} : Finset ℕ) ∪
      ({5407, 5433, 5437, 5441, 5493, 5501, 5507, 5519, 5521, 5531, 5541, 5569, 5583, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5791} : Finset ℕ) ∪
      ({5793, 5801, 5813, 5827, 5839, 5843, 5849, 5851, 5853, 5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6101, 6113, 6151, 6163} : Finset ℕ) ∪
      ({6173, 6189, 6197, 6199, 6247, 6263, 6269, 6287, 6299, 6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6521, 6537, 6563, 6569, 6571, 6581} : Finset ℕ) ∪
      ({6621, 6639, 6653, 6661, 6673, 6689, 6691, 6709, 6737, 6761, 6793, 6801, 6803, 6823, 6861, 6863, 6871, 6883, 6911, 6947, 6949, 6961, 6967, 6991, 7001} : Finset ℕ) ∪
      ({7019, 7053, 7069, 7079} : Finset ℕ)),
      m % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact y93_c0 hP h3P E d h
  · exact y93_c1 hP h3P E d h
  · exact y93_c2 hP h3P E d h
  · exact y93_c3 hP h3P E d h
  · exact y93_c4 hP h3P E d h
  · exact y93_c5 hP h3P E d h
  · exact y93_c6 hP h3P E d h
  · exact y93_c7 hP h3P E d h
  · exact y93_c8 hP h3P E d h
  · exact y93_c9 hP h3P E d h

-- Section 2. The step.
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he b2 b3 hf b5 b6 b7 _ => ?_⟩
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
  have t1 := y93_sieve hP h3P E
  rw [ha] at t1
  have hsub : ∀ k ∈ ({807, 1041, 1227, 1293, 1461, 1509, 1713, 1797, 1803, 1839, 1857, 2103, 2199, 2217, 2271, 2517, 2571, 2589, 2721, 2767, 2837, 2927, 2949, 2969, 2999, 3093, 3169, 3187, 3189, 3191, 3203, 3261, 3273, 3361, 3369, 3407, 3457, 3489, 3533, 3547} ∪
      {3671, 3677, 3727, 3903, 3917, 3963, 3967, 4099, 4111, 4143, 4201, 4229, 4269, 4271, 4273, 4287, 4349, 4357, 4373, 4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659} ∪
      {4663, 4673, 4679, 4703, 4723, 4729, 4733, 4749, 4783, 4791, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4967, 4971, 5011, 5021, 5039, 5081, 5091, 5113, 5147, 5167, 5169, 5197, 5209, 5259, 5279, 5303, 5309, 5331, 5333, 5349} ∪
      {5361, 5381, 5387, 5393, 5399, 5407, 5433, 5437, 5441, 5493, 5501, 5507, 5519, 5521, 5531, 5541, 5569, 5583, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5791, 5793, 5801, 5813, 5827, 5839, 5843, 5849, 5851, 5853, 5867} ∪
      {5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6101, 6113, 6151, 6163, 6173, 6189, 6197, 6199, 6247, 6263, 6269, 6287, 6299, 6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6521, 6537, 6563, 6569, 6571, 6581} ∪
      {6621, 6639, 6653, 6661, 6673, 6689, 6691, 6709, 6737, 6761, 6793, 6801, 6803, 6823, 6861, 6863, 6871, 6883, 6911, 6947, 6949, 6961, 6967, 6991, 7001, 7019, 7053, 7069, 7079} : Finset ℕ),
      1 * k ∈ (({807, 1041, 1227, 1293, 1461, 1509, 1713, 1797, 1803, 1839, 1857, 2103, 2199, 2217, 2271, 2517, 2571, 2589, 2721, 2767, 2837, 2927, 2949, 2969, 2999} : Finset ℕ) ∪
      ({3093, 3169, 3187, 3189, 3191, 3203, 3261, 3273, 3361, 3369, 3407, 3457, 3489, 3533, 3547, 3671, 3677, 3727, 3903, 3917, 3963, 3967, 4099, 4111, 4143} : Finset ℕ) ∪
      ({4201, 4229, 4269, 4271, 4273, 4287, 4349, 4357, 4373, 4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603} : Finset ℕ) ∪
      ({4639, 4643, 4647, 4657, 4659, 4663, 4673, 4679, 4703, 4723, 4729, 4733, 4749, 4783, 4791, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4943, 4951, 4957} : Finset ℕ) ∪
      ({4967, 4971, 5011, 5021, 5039, 5081, 5091, 5113, 5147, 5167, 5169, 5197, 5209, 5259, 5279, 5303, 5309, 5331, 5333, 5349, 5361, 5381, 5387, 5393, 5399} : Finset ℕ) ∪
      ({5407, 5433, 5437, 5441, 5493, 5501, 5507, 5519, 5521, 5531, 5541, 5569, 5583, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5791} : Finset ℕ) ∪
      ({5793, 5801, 5813, 5827, 5839, 5843, 5849, 5851, 5853, 5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6101, 6113, 6151, 6163} : Finset ℕ) ∪
      ({6173, 6189, 6197, 6199, 6247, 6263, 6269, 6287, 6299, 6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6521, 6537, 6563, 6569, 6571, 6581} : Finset ℕ) ∪
      ({6621, 6639, 6653, 6661, 6673, 6689, 6691, 6709, 6737, 6761, 6793, 6801, 6803, 6823, 6861, 6863, 6871, 6883, 6911, 6947, 6949, 6961, 6967, 6991, 7001} : Finset ℕ) ∪
      ({7019, 7053, 7069, 7079} : Finset ℕ)) := by decide +kernel
  have hK : ∀ k ∈ ({807, 1041, 1227, 1293, 1461, 1509, 1713, 1797, 1803, 1839, 1857, 2103, 2199, 2217, 2271, 2517, 2571, 2589, 2721, 2767, 2837, 2927, 2949, 2969, 2999, 3093, 3169, 3187, 3189, 3191, 3203, 3261, 3273, 3361, 3369, 3407, 3457, 3489, 3533, 3547} ∪
      {3671, 3677, 3727, 3903, 3917, 3963, 3967, 4099, 4111, 4143, 4201, 4229, 4269, 4271, 4273, 4287, 4349, 4357, 4373, 4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659} ∪
      {4663, 4673, 4679, 4703, 4723, 4729, 4733, 4749, 4783, 4791, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4967, 4971, 5011, 5021, 5039, 5081, 5091, 5113, 5147, 5167, 5169, 5197, 5209, 5259, 5279, 5303, 5309, 5331, 5333, 5349} ∪
      {5361, 5381, 5387, 5393, 5399, 5407, 5433, 5437, 5441, 5493, 5501, 5507, 5519, 5521, 5531, 5541, 5569, 5583, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5791, 5793, 5801, 5813, 5827, 5839, 5843, 5849, 5851, 5853, 5867} ∪
      {5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6101, 6113, 6151, 6163, 6173, 6189, 6197, 6199, 6247, 6263, 6269, 6287, 6299, 6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6521, 6537, 6563, 6569, 6571, 6581} ∪
      {6621, 6639, 6653, 6661, 6673, 6689, 6691, 6709, 6737, 6761, 6793, 6801, 6803, 6823, 6861, 6863, 6871, 6883, 6911, 6947, 6949, 6961, 6967, 6991, 7001, 7019, 7053, 7069, 7079} : Finset ℕ),
      padicValNat 2 n % (2 * k) ≠ 1 * k := fun k hk => by
    have := t1 _ (hsub k hk)
    rwa [show 2 * (1 * k) = 2 * k by ring] at this
  by_cases hc : padicValNat 2 n % 802 = 401
  · exact (h1 n h hiff he b2 b3 hf hc hK b5 b6 b7).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 hf hc hK b5 b6 b7).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
