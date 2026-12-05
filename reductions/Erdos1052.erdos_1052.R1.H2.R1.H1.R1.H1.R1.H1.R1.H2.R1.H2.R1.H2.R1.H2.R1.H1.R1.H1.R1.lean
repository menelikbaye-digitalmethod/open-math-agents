import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1
-- Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 7, a = padicValNat 2 n = 4 mod 8, a >= 262, and a avoids the classes excluded there)
-- by whether a = padicValNat 2 n is an odd multiple of 404 (the smallest class d = 4 mod 8 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^7 + 1) prod (p + 1) = 2^(a+1) 3^7 prod p over the simple primes p.
-- Since a = 4 mod 8, only classes d = 4 mod 8 matter. The new classes d = 4k beyond the parent's range
-- 257 are listed as k in the hypotheses below (a mod 8k <> 4k).
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   ga489d31_sieve: a is no odd multiple of any of 207 new values d = 4 mod 8, 80356 <= d <= 111164,
--   none of them an odd multiple of a class d <= 257 excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^7 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in a prime with two sources (102), a prime dividing both 2^d+1 and some p+1 (40), a square dividing some p+1 (65).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the new classes give every k listed (checked by decide +kernel), then the case split.
--
-- H1 (OPEN): a mod 808 = 404.   H2 (OPEN): a mod 808 <> 404.
-- Both keep all parent conditions except the parent's list of k (classes 4k up to 80188), which is dropped
-- to make room: those classes follow from the other conditions by the parent file's sieve (vb1_sieve),
-- so a proof of H1 or H2 can recover them with no hypothesis. The new classes below are disjoint from them.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 main

-- H1: a is bounded when a mod 808 = 404.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n →
    padicValNat 2 n % 8 = 4 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 808 = 404 →
    (∀ k ∈ ({20089, 20101, 20173, 20201, 20297, 20369, 20411, 20443, 20477, 20479, 20509, 20513, 20599, 20627, 20659, 20663, 20717, 20731, 20743, 20749, 20759, 20773, 20833, 20921, 20939, 21013, 21019, 21059, 21067, 21089, 21163, 21187, 21283, 21397, 21419, 21433, 21503, 21577, 21727, 21737} ∪
      {21751, 21863, 21961, 21997, 22003, 22051, 22073, 22147, 22247, 22339, 22349, 22369, 22397, 22469, 22483, 22531, 22571, 22621, 22639, 22721, 22777, 22811, 22873, 22877, 22991, 23003, 23021, 23029, 23071, 23141, 23167, 23197, 23203, 23213, 23227, 23269, 23323, 23327, 23339, 23447} ∪
      {23497, 23549, 23581, 23593, 23599, 23633, 23677, 23743, 23773, 23813, 23827, 23831, 23857, 23899, 23929, 23993, 24007, 24043, 24097, 24103, 24133, 24197, 24203, 24247, 24251, 24317, 24341, 24379, 24413, 24419, 24421, 24439, 24469, 24473, 24499, 24509, 24527, 24571, 24683, 24691} ∪
      {24697, 24749, 24799, 24841, 24847, 24851, 24859, 24877, 24883, 25021, 25031, 25087, 25097, 25303, 25351, 25357, 25367, 25409, 25411, 25423, 25439, 25447, 25453, 25463, 25469, 25583, 25603, 25633, 25643, 25657, 25673, 25733, 25741, 25769, 25801, 25867, 25889, 25913, 25919, 25939} ∪
      {25943, 25957, 25979, 25981, 25997, 26029, 26053, 26161, 26203, 26209, 26249, 26293, 26311, 26321, 26431, 26459, 26489, 26497, 26513, 26557, 26647, 26687, 26717, 26723, 26731, 26801, 26839, 26893, 26947, 26959, 27017, 27059, 27067, 27109, 27179, 27283, 27299, 27323, 27337, 27361} ∪
      {27367, 27487, 27679, 27691, 27697, 27763, 27791} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k) →
    padicValNat 2 n % 712 = 356 →
    padicValNat 2 n % 664 = 332 →
    padicValNat 2 n % 584 ≠ 292 →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 808 <> 404.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n →
    padicValNat 2 n % 8 = 4 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 808 ≠ 404 →
    (∀ k ∈ ({20089, 20101, 20173, 20201, 20297, 20369, 20411, 20443, 20477, 20479, 20509, 20513, 20599, 20627, 20659, 20663, 20717, 20731, 20743, 20749, 20759, 20773, 20833, 20921, 20939, 21013, 21019, 21059, 21067, 21089, 21163, 21187, 21283, 21397, 21419, 21433, 21503, 21577, 21727, 21737} ∪
      {21751, 21863, 21961, 21997, 22003, 22051, 22073, 22147, 22247, 22339, 22349, 22369, 22397, 22469, 22483, 22531, 22571, 22621, 22639, 22721, 22777, 22811, 22873, 22877, 22991, 23003, 23021, 23029, 23071, 23141, 23167, 23197, 23203, 23213, 23227, 23269, 23323, 23327, 23339, 23447} ∪
      {23497, 23549, 23581, 23593, 23599, 23633, 23677, 23743, 23773, 23813, 23827, 23831, 23857, 23899, 23929, 23993, 24007, 24043, 24097, 24103, 24133, 24197, 24203, 24247, 24251, 24317, 24341, 24379, 24413, 24419, 24421, 24439, 24469, 24473, 24499, 24509, 24527, 24571, 24683, 24691} ∪
      {24697, 24749, 24799, 24841, 24847, 24851, 24859, 24877, 24883, 25021, 25031, 25087, 25097, 25303, 25351, 25357, 25367, 25409, 25411, 25423, 25439, 25447, 25453, 25463, 25469, 25583, 25603, 25633, 25643, 25657, 25673, 25733, 25741, 25769, 25801, 25867, 25889, 25913, 25919, 25939} ∪
      {25943, 25957, 25979, 25981, 25997, 26029, 26053, 26161, 26203, 26209, 26249, 26293, 26311, 26321, 26431, 26459, 26489, 26497, 26513, 26557, 26647, 26687, 26717, 26723, 26731, 26801, 26839, 26893, 26947, 26959, 27017, 27059, 27067, 27109, 27179, 27283, 27299, 27323, 27337, 27361} ∪
      {27367, 27487, 27679, 27691, 27697, 27763, 27791} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k) →
    padicValNat 2 n % 712 = 356 →
    padicValNat 2 n % 664 = 332 →
    padicValNat 2 n % 584 ≠ 292 →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem ga489d31_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({80356, 80404, 80692, 80804, 81188, 81476, 81644, 81772, 81908, 81916, 82036, 82052, 82396, 82508, 82636, 82652, 82868, 82924, 82972, 82996, 83036, 83092, 83332, 83684, 83756} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 80356) h  -- d = 80356: 23 | 6163+1, 137+1
    rw [show (2:ℕ) ^ 80356 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 145 * 2 ^ 156 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 145 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4178513 : 4178513 ∈ P := S2 4178513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4178513 (by norm_num))
    have g6163 : 6163 ∈ P := S1 6163 (by norm_num) (by norm_num) (hnz (by norm_num)) 4178513 g4178513 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 6163 g6163 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 80404) h  -- d = 80404: 5 | 3376969+1, 19+1
    rw [show (2:ℕ) ^ 80404 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 146 * 2 ^ 4 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 146 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6753937 : 6753937 ∈ P := S2 6753937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6753937 (by norm_num))
    have g3376969 : 3376969 ∈ P := S1 3376969 (by norm_num) (by norm_num) (hnz (by norm_num)) 6753937 g6753937 (by norm_num)
    have g337697 : 337697 ∈ P := S1 337697 (by norm_num) (by norm_num) (hnz (by norm_num)) 3376969 g3376969 (by norm_num)
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 337697 g337697 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3376969 g3376969 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 80692) h  -- d = 80692: 5 | 322769+1, 1936609+1
    rw [show (2:ℕ) ^ 80692 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 147 * 2 ^ 92 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 147 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g322769 : 322769 ∈ P := S2 322769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 322769 (by norm_num))
    have g1936609 : 1936609 ∈ P := S2 1936609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1936609 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 322769 g322769 1936609 g1936609 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 80804) h  -- d = 80804: 7^2 | 97+1
    rw [show (2:ℕ) ^ 80804 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 148 * 2 ^ 4 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 148 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18100097 : 18100097 ∈ P := S2 18100097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18100097 (by norm_num))
    have g37243 : 37243 ∈ P := S1 37243 (by norm_num) (by norm_num) (hnz (by norm_num)) 18100097 g18100097 (by norm_num)
    have g9311 : 9311 ∈ P := S1 9311 (by norm_num) (by norm_num) (hnz (by norm_num)) 37243 g37243 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 9311 g9311 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 81188) h  -- d = 81188: 17 | 2^81188+1, 67+1
    rw [show (2:ℕ) ^ 81188 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 149 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 149 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14289089 : 14289089 ∈ P := S2 14289089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14289089 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 14289089 g14289089 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 81476) h  -- d = 81476: 7^2 | 97+1
    rw [show (2:ℕ) ^ 81476 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 151 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 151 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g651809 : 651809 ∈ P := S2 651809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 651809 (by norm_num))
    have g21727 : 21727 ∈ P := S1 21727 (by norm_num) (by norm_num) (hnz (by norm_num)) 651809 g651809 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 21727 g21727 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 81644) h  -- d = 81644: 23 | 653153+1, 137+1
    rw [show (2:ℕ) ^ 81644 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 152 * 2 ^ 44 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 152 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g653153 : 653153 ∈ P := S2 653153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 653153 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 653153 g653153 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 81772) h  -- d = 81772: 17 | 2^81772+1, 1308353+1
    rw [show (2:ℕ) ^ 81772 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 152 * 2 ^ 172 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 152 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1308353 : 1308353 ∈ P := S2 1308353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1308353 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 1308353 g1308353 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 81908) h  -- d = 81908: 5^2 | 4586849+1
    rw [show (2:ℕ) ^ 81908 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 153 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 153 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4586849 : 4586849 ∈ P := S2 4586849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4586849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4586849 g4586849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 81916) h  -- d = 81916: 5^2 | 2293649+1
    rw [show (2:ℕ) ^ 81916 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 153 * 2 ^ 116 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 153 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2293649 : 2293649 ∈ P := S2 2293649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2293649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2293649 g2293649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 82036) h  -- d = 82036: 17 | 2^82036+1, 3281441+1
    rw [show (2:ℕ) ^ 82036 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 154 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 154 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3281441 : 3281441 ∈ P := S2 3281441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3281441 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 3281441 g3281441 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 82052) h  -- d = 82052: 5^2 | 1969249+1
    rw [show (2:ℕ) ^ 82052 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 154 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 154 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1969249 : 1969249 ∈ P := S2 1969249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1969249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1969249 g1969249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 82396) h  -- d = 82396: 23 | 40538833+1, 137+1
    rw [show (2:ℕ) ^ 82396 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 155 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 155 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g40538833 : 40538833 ∈ P := S2 40538833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40538833 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 40538833 g40538833 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 82508) h  -- d = 82508: 23 | 5940577+1, 137+1
    rw [show (2:ℕ) ^ 82508 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 156 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 156 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5940577 : 5940577 ∈ P := S2 5940577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5940577 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 5940577 g5940577 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 82636) h  -- d = 82636: 17 | 2^82636+1, 67+1
    rw [show (2:ℕ) ^ 82636 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 157 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 157 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1322177 : 1322177 ∈ P := S2 1322177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1322177 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 1322177 g1322177 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 82652) h  -- d = 82652: 5^2 | 1983649+1
    rw [show (2:ℕ) ^ 82652 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 157 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 157 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1983649 : 1983649 ∈ P := S2 1983649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1983649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1983649 g1983649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 82868) h  -- d = 82868: 11 | 43+1, 373+1
    rw [show (2:ℕ) ^ 82868 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 158 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 158 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g994417 : 994417 ∈ P := S2 994417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 994417 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 994417 g994417 (by norm_num)
    have g373 : 373 ∈ P := S1 373 (by norm_num) (by norm_num) (hnz (by norm_num)) 994417 g994417 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 373 g373 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 82924) h  -- d = 82924: 17 | 2^82924+1, 67+1
    rw [show (2:ℕ) ^ 82924 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 158 * 2 ^ 124 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 158 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g331697 : 331697 ∈ P := S2 331697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 331697 (by norm_num))
    have g937 : 937 ∈ P := S1 937 (by norm_num) (by norm_num) (hnz (by norm_num)) 331697 g331697 (by norm_num)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 937 g937 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 82972) h  -- d = 82972: 5 | 331889+1, 3540139+1
    rw [show (2:ℕ) ^ 82972 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 158 * 2 ^ 172 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 158 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g331889 : 331889 ∈ P := S2 331889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 331889 (by norm_num))
    have g21240833 : 21240833 ∈ P := S2 21240833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21240833 (by norm_num))
    have g3540139 : 3540139 ∈ P := S1 3540139 (by norm_num) (by norm_num) (hnz (by norm_num)) 21240833 g21240833 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 331889 g331889 3540139 g3540139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 82996) h  -- d = 82996: 5 | 4639+1, 29+1
    rw [show (2:ℕ) ^ 82996 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 158 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 158 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9295553 : 9295553 ∈ P := S2 9295553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9295553 (by norm_num))
    have g9277 : 9277 ∈ P := S1 9277 (by norm_num) (by norm_num) (hnz (by norm_num)) 9295553 g9295553 (by norm_num)
    have g4639 : 4639 ∈ P := S1 4639 (by norm_num) (by norm_num) (hnz (by norm_num)) 9277 g9277 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 4639 g4639 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4639 g4639 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 83036) h  -- d = 83036: 11^2 | 664289+1
    rw [show (2:ℕ) ^ 83036 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 159 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 159 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g664289 : 664289 ∈ P := S2 664289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 664289 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 664289 g664289 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 83092) h  -- d = 83092: 13 | 4708547+1, 10061+1
    rw [show (2:ℕ) ^ 83092 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 159 * 2 ^ 92 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 159 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28251281 : 28251281 ∈ P := S2 28251281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28251281 (by norm_num))
    have g4708547 : 4708547 ∈ P := S1 4708547 (by norm_num) (by norm_num) (hnz (by norm_num)) 28251281 g28251281 (by norm_num)
    have g10061 : 10061 ∈ P := S1 10061 (by norm_num) (by norm_num) (hnz (by norm_num)) 4708547 g4708547 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 4708547 g4708547 10061 g10061 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 83332) h  -- d = 83332: 5 | 1999969+1, 139+1
    rw [show (2:ℕ) ^ 83332 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 160 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 160 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1999969 : 1999969 ∈ P := S2 1999969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1999969 (by norm_num))
    have g11953 : 11953 ∈ P := S2 11953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11953 (by norm_num))
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 11953 g11953 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1999969 g1999969 139 g139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 83684) h  -- d = 83684: 5 | 21088369+1, 59+1
    rw [show (2:ℕ) ^ 83684 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 162 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 162 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21088369 : 21088369 ∈ P := S2 21088369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21088369 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 21088369 g21088369 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 21088369 g21088369 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 83756) h  -- d = 83756: 5^2 | 670049+1
    rw [show (2:ℕ) ^ 83756 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 162 * 2 ^ 156 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 162 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g670049 : 670049 ∈ P := S2 670049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 670049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 670049 g670049 (by norm_num)

theorem ga489d31_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({84052, 84076, 84236, 84268, 84356, 84652, 84748, 85132, 85588, 85676, 85732, 86012, 86308, 86908, 86948, 87004, 87452, 87844, 87988, 88012, 88204, 88292, 88588, 88988, 89356} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 84052) h  -- d = 84052: 5^2 | 199+1
    rw [show (2:ℕ) ^ 84052 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 164 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 164 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25215601 : 25215601 ∈ P := S2 25215601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25215601 (by norm_num))
    have g12607801 : 12607801 ∈ P := S1 12607801 (by norm_num) (by norm_num) (hnz (by norm_num)) 25215601 g25215601 (by norm_num)
    have g6303901 : 6303901 ∈ P := S1 6303901 (by norm_num) (by norm_num) (hnz (by norm_num)) 12607801 g12607801 (by norm_num)
    have g286541 : 286541 ∈ P := S1 286541 (by norm_num) (by norm_num) (hnz (by norm_num)) 6303901 g6303901 (by norm_num)
    have g15919 : 15919 ∈ P := S1 15919 (by norm_num) (by norm_num) (hnz (by norm_num)) 286541 g286541 (by norm_num)
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 15919 g15919 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 84076) h  -- d = 84076: 17 | 2^84076+1, 504457+1
    rw [show (2:ℕ) ^ 84076 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 164 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 164 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1008913 : 1008913 ∈ P := S2 1008913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1008913 (by norm_num))
    have g504457 : 504457 ∈ P := S1 504457 (by norm_num) (by norm_num) (hnz (by norm_num)) 1008913 g1008913 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 504457 g504457 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 84236) h  -- d = 84236: 11^2 | 1010833+1
    rw [show (2:ℕ) ^ 84236 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 165 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 165 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1010833 : 1010833 ∈ P := S2 1010833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1010833 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1010833 g1010833 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 84268) h  -- d = 84268: 17 | 2^84268+1, 67+1
    rw [show (2:ℕ) ^ 84268 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 165 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 165 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5393153 : 5393153 ∈ P := S2 5393153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5393153 (by norm_num))
    have g69143 : 69143 ∈ P := S1 69143 (by norm_num) (by norm_num) (hnz (by norm_num)) 5393153 g5393153 (by norm_num)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 69143 g69143 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 84356) h  -- d = 84356: 23 | 6163+1, 137+1
    rw [show (2:ℕ) ^ 84356 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 165 * 2 ^ 156 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 165 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2699393 : 2699393 ∈ P := S2 2699393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2699393 (by norm_num))
    have g6163 : 6163 ∈ P := S1 6163 (by norm_num) (by norm_num) (hnz (by norm_num)) 2699393 g2699393 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 6163 g6163 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 84652) h  -- d = 84652: 5^2 | 35892449+1
    rw [show (2:ℕ) ^ 84652 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 167 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 167 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35892449 : 35892449 ∈ P := S2 35892449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35892449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 35892449 g35892449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 84748) h  -- d = 84748: 17 | 2^84748+1, 509+1
    rw [show (2:ℕ) ^ 84748 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 167 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 167 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g338993 : 338993 ∈ P := S2 338993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 338993 (by norm_num))
    have g509 : 509 ∈ P := S1 509 (by norm_num) (by norm_num) (hnz (by norm_num)) 338993 g338993 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 509 g509 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 85132) h  -- d = 85132: 5 | 2043169+1, 59+1
    rw [show (2:ℕ) ^ 85132 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 169 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 169 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4086337 : 4086337 ∈ P := S2 4086337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4086337 (by norm_num))
    have g2043169 : 2043169 ∈ P := S1 2043169 (by norm_num) (by norm_num) (hnz (by norm_num)) 4086337 g4086337 (by norm_num)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 2043169 g2043169 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2043169 g2043169 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 85588) h  -- d = 85588: 7^2 | 6162337+1
    rw [show (2:ℕ) ^ 85588 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 171 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 171 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6162337 : 6162337 ∈ P := S2 6162337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6162337 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 6162337 g6162337 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 85676) h  -- d = 85676: 5 | 6269+1, 19+1
    rw [show (2:ℕ) ^ 85676 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 172 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 172 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1028113 : 1028113 ∈ P := S2 1028113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1028113 (by norm_num))
    have g514057 : 514057 ∈ P := S1 514057 (by norm_num) (by norm_num) (hnz (by norm_num)) 1028113 g1028113 (by norm_num)
    have g6269 : 6269 ∈ P := S1 6269 (by norm_num) (by norm_num) (hnz (by norm_num)) 514057 g514057 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 6269 g6269 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6269 g6269 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 85732) h  -- d = 85732: 5 | 342929+1, 2057569+1
    rw [show (2:ℕ) ^ 85732 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 172 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 172 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g342929 : 342929 ∈ P := S2 342929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 342929 (by norm_num))
    have g2057569 : 2057569 ∈ P := S2 2057569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2057569 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 342929 g342929 2057569 g2057569 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 86012) h  -- d = 86012: 7 | 5160721+1, 1511+1
    rw [show (2:ℕ) ^ 86012 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 174 * 2 ^ 12 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 174 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5160721 : 5160721 ∈ P := S2 5160721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5160721 (by norm_num))
    have g6043 : 6043 ∈ P := S1 6043 (by norm_num) (by norm_num) (hnz (by norm_num)) 5160721 g5160721 (by norm_num)
    have g1511 : 1511 ∈ P := S1 1511 (by norm_num) (by norm_num) (hnz (by norm_num)) 6043 g6043 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 5160721 g5160721 1511 g1511 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 86308) h  -- d = 86308: 71^2 | 5696329+1
    rw [show (2:ℕ) ^ 86308 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 175 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 175 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11392657 : 11392657 ∈ P := S2 11392657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11392657 (by norm_num))
    have g5696329 : 5696329 ∈ P := S1 5696329 (by norm_num) (by norm_num) (hnz (by norm_num)) 11392657 g11392657 (by norm_num)
    exact S6 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 5696329 g5696329 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 86908) h  -- d = 86908: 5 | 29+1, 19+1
    rw [show (2:ℕ) ^ 86908 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 178 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 178 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1042897 : 1042897 ∈ P := S2 1042897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1042897 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 1042897 g1042897 (by norm_num)
    have g17981 : 17981 ∈ P := S1 17981 (by norm_num) (by norm_num) (hnz (by norm_num)) 1042897 g1042897 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 17981 g17981 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 86948) h  -- d = 86948: 5 | 19+1, 809+1
    rw [show (2:ℕ) ^ 86948 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 178 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 178 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28866737 : 28866737 ∈ P := S2 28866737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28866737 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 28866737 g28866737 (by norm_num)
    have g809 : 809 ∈ P := S1 809 (by norm_num) (by norm_num) (hnz (by norm_num)) 28866737 g28866737 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 809 g809 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 87004) h  -- d = 87004: 17 | 2^87004+1, 4524209+1
    rw [show (2:ℕ) ^ 87004 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 179 * 2 ^ 4 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 179 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4524209 : 4524209 ∈ P := S2 4524209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4524209 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 4524209 g4524209 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 87452) h  -- d = 87452: 17 | 2^87452+1, 699617+1
    rw [show (2:ℕ) ^ 87452 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 181 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 181 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g699617 : 699617 ∈ P := S2 699617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 699617 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 699617 g699617 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 87844) h  -- d = 87844: 5 | 20379809+1, 19+1
    rw [show (2:ℕ) ^ 87844 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 183 * 2 ^ 44 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 183 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20379809 : 20379809 ∈ P := S2 20379809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20379809 (by norm_num))
    have g61757 : 61757 ∈ P := S1 61757 (by norm_num) (by norm_num) (hnz (by norm_num)) 20379809 g20379809 (by norm_num)
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 61757 g61757 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 20379809 g20379809 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 87988) h  -- d = 87988: 7 | 41+1, 251+1
    rw [show (2:ℕ) ^ 87988 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 183 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 183 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3519521 : 3519521 ∈ P := S2 3519521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3519521 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 3519521 g3519521 (by norm_num)
    have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 3519521 g3519521 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 251 g251 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 88012) h  -- d = 88012: 5^2 | 352049+1
    rw [show (2:ℕ) ^ 88012 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 184 * 2 ^ 12 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 184 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g352049 : 352049 ∈ P := S2 352049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 352049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 352049 g352049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 88204) h  -- d = 88204: 17 | 2^88204+1, 352817+1
    rw [show (2:ℕ) ^ 88204 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 185 * 2 ^ 4 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 185 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g352817 : 352817 ∈ P := S2 352817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 352817 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 352817 g352817 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 88292) h  -- d = 88292: 5^2 | 142949+1
    rw [show (2:ℕ) ^ 88292 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 185 * 2 ^ 92 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 185 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6003857 : 6003857 ∈ P := S2 6003857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6003857 (by norm_num))
    have g142949 : 142949 ∈ P := S1 142949 (by norm_num) (by norm_num) (hnz (by norm_num)) 6003857 g6003857 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 142949 g142949 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 88588) h  -- d = 88588: 7 | 354353+1, 13+1
    rw [show (2:ℕ) ^ 88588 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 186 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 186 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g354353 : 354353 ∈ P := S2 354353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 354353 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 354353 g354353 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 354353 g354353 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 88988) h  -- d = 88988: 5 | 15661889+1, 19+1
    rw [show (2:ℕ) ^ 88988 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 188 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 188 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15661889 : 15661889 ∈ P := S2 15661889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15661889 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 15661889 g15661889 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 15661889 g15661889 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 89356) h  -- d = 89356: 5^2 | 499+1
    rw [show (2:ℕ) ^ 89356 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 190 * 2 ^ 156 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 190 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1429697 : 1429697 ∈ P := S2 1429697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1429697 (by norm_num))
    have g997 : 997 ∈ P := S1 997 (by norm_num) (by norm_num) (hnz (by norm_num)) 1429697 g1429697 (by norm_num)
    have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 997 g997 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (by norm_num)

theorem ga489d31_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({89396, 89476, 89588, 89876, 89932, 90124, 90284, 90484, 90556, 90884, 91108, 91244, 91492, 91508, 91964, 92012, 92084, 92116, 92284, 92564, 92668, 92788, 92812, 92852, 92908} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 89396) h  -- d = 89396: 5^2 | 449+1
    rw [show (2:ℕ) ^ 89396 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 190 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 190 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2860673 : 2860673 ∈ P := S2 2860673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2860673 (by norm_num))
    have g8081 : 8081 ∈ P := S1 8081 (by norm_num) (by norm_num) (hnz (by norm_num)) 2860673 g2860673 (by norm_num)
    have g449 : 449 ∈ P := S1 449 (by norm_num) (by norm_num) (hnz (by norm_num)) 8081 g8081 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 449 g449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 89476) h  -- d = 89476: 31 | 536857+1, 619+1
    rw [show (2:ℕ) ^ 89476 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 191 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 191 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1073713 : 1073713 ∈ P := S2 1073713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1073713 (by norm_num))
    have g536857 : 536857 ∈ P := S1 536857 (by norm_num) (by norm_num) (hnz (by norm_num)) 1073713 g1073713 (by norm_num)
    have g1237 : 1237 ∈ P := S1 1237 (by norm_num) (by norm_num) (hnz (by norm_num)) 536857 g536857 (by norm_num)
    have g619 : 619 ∈ P := S1 619 (by norm_num) (by norm_num) (hnz (by norm_num)) 1237 g1237 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 536857 g536857 619 g619 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 89588) h  -- d = 89588: 17 | 2^89588+1, 29026513+1
    rw [show (2:ℕ) ^ 89588 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 191 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 191 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g29026513 : 29026513 ∈ P := S2 29026513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29026513 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 29026513 g29026513 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 89876) h  -- d = 89876: 5 | 719009+1, 19+1
    rw [show (2:ℕ) ^ 89876 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 193 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 193 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g719009 : 719009 ∈ P := S2 719009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 719009 (by norm_num))
    have g2663 : 2663 ∈ P := S1 2663 (by norm_num) (by norm_num) (hnz (by norm_num)) 719009 g719009 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 2663 g2663 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 719009 g719009 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 89932) h  -- d = 89932: 7 | 5395921+1, 13+1
    rw [show (2:ℕ) ^ 89932 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 193 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 193 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10791841 : 10791841 ∈ P := S2 10791841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10791841 (by norm_num))
    have g5395921 : 5395921 ∈ P := S1 5395921 (by norm_num) (by norm_num) (hnz (by norm_num)) 10791841 g10791841 (by norm_num)
    have g12433 : 12433 ∈ P := S1 12433 (by norm_num) (by norm_num) (hnz (by norm_num)) 5395921 g5395921 (by norm_num)
    have g6217 : 6217 ∈ P := S1 6217 (by norm_num) (by norm_num) (hnz (by norm_num)) 12433 g12433 (by norm_num)
    have g3109 : 3109 ∈ P := S1 3109 (by norm_num) (by norm_num) (hnz (by norm_num)) 6217 g6217 (by norm_num)
    have g311 : 311 ∈ P := S1 311 (by norm_num) (by norm_num) (hnz (by norm_num)) 3109 g3109 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 311 g311 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 5395921 g5395921 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 90124) h  -- d = 90124: 17 | 2^90124+1, 2162977+1
    rw [show (2:ℕ) ^ 90124 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 194 * 2 ^ 124 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 194 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4325953 : 4325953 ∈ P := S2 4325953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4325953 (by norm_num))
    have g2162977 : 2162977 ∈ P := S1 2162977 (by norm_num) (by norm_num) (hnz (by norm_num)) 4325953 g4325953 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 2162977 g2162977 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 90284) h  -- d = 90284: 17 | 2^90284+1, 1083409+1
    rw [show (2:ℕ) ^ 90284 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 195 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 195 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1083409 : 1083409 ∈ P := S2 1083409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1083409 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 1083409 g1083409 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 90484) h  -- d = 90484: 17^2 | 116177+1
    rw [show (2:ℕ) ^ 90484 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 196 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 196 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18820673 : 18820673 ∈ P := S2 18820673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18820673 (by norm_num))
    have g116177 : 116177 ∈ P := S1 116177 (by norm_num) (by norm_num) (hnz (by norm_num)) 18820673 g18820673 (by norm_num)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 116177 g116177 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 90556) h  -- d = 90556: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 90556 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 196 * 2 ^ 156 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 196 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11953393 : 11953393 ∈ P := S2 11953393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11953393 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 11953393 g11953393 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 11953393 g11953393 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 90884) h  -- d = 90884: 5 | 1312769+1, 43759+1
    rw [show (2:ℕ) ^ 90884 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 198 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 198 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23629841 : 23629841 ∈ P := S2 23629841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23629841 (by norm_num))
    have g1312769 : 1312769 ∈ P := S1 1312769 (by norm_num) (by norm_num) (hnz (by norm_num)) 23629841 g23629841 (by norm_num)
    have g43759 : 43759 ∈ P := S1 43759 (by norm_num) (by norm_num) (hnz (by norm_num)) 1312769 g1312769 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1312769 g1312769 43759 g43759 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 91108) h  -- d = 91108: 7 | 364433+1, 4339+1
    rw [show (2:ℕ) ^ 91108 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 199 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 199 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g364433 : 364433 ∈ P := S2 364433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 364433 (by norm_num))
    have g8677 : 8677 ∈ P := S1 8677 (by norm_num) (by norm_num) (hnz (by norm_num)) 364433 g364433 (by norm_num)
    have g4339 : 4339 ∈ P := S1 4339 (by norm_num) (by norm_num) (hnz (by norm_num)) 8677 g8677 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 364433 g364433 4339 g4339 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 91244) h  -- d = 91244: 17 | 2^91244+1, 1824881+1
    rw [show (2:ℕ) ^ 91244 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 200 * 2 ^ 44 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 200 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1824881 : 1824881 ∈ P := S2 1824881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1824881 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 1824881 g1824881 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 91492) h  -- d = 91492: 5 | 365969+1, 1109+1
    rw [show (2:ℕ) ^ 91492 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 201 * 2 ^ 92 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 201 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g365969 : 365969 ∈ P := S2 365969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 365969 (by norm_num))
    have g1109 : 1109 ∈ P := S1 1109 (by norm_num) (by norm_num) (hnz (by norm_num)) 365969 g365969 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 365969 g365969 1109 g1109 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 91508) h  -- d = 91508: 5 | 671059+1, 29+1
    rw [show (2:ℕ) ^ 91508 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 201 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 201 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4026353 : 4026353 ∈ P := S2 4026353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4026353 (by norm_num))
    have g671059 : 671059 ∈ P := S1 671059 (by norm_num) (by norm_num) (hnz (by norm_num)) 4026353 g4026353 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 671059 g671059 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 671059 g671059 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 91964) h  -- d = 91964: 7 | 26485633+1, 139+1
    rw [show (2:ℕ) ^ 91964 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 203 * 2 ^ 164 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 203 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26485633 : 26485633 ∈ P := S2 26485633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26485633 (by norm_num))
    have g11953 : 11953 ∈ P := S2 11953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11953 (by norm_num))
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 11953 g11953 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 26485633 g26485633 139 g139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 92012) h  -- d = 92012: 7^2 | 587+1
    rw [show (2:ℕ) ^ 92012 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 204 * 2 ^ 12 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 204 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g736097 : 736097 ∈ P := S2 736097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 736097 (by norm_num))
    have g587 : 587 ∈ P := S1 587 (by norm_num) (by norm_num) (hnz (by norm_num)) 736097 g736097 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 587 g587 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 92084) h  -- d = 92084: 5 | 139+1, 29+1
    rw [show (2:ℕ) ^ 92084 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 204 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 204 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5525041 : 5525041 ∈ P := S2 5525041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5525041 (by norm_num))
    have g277 : 277 ∈ P := S1 277 (by norm_num) (by norm_num) (hnz (by norm_num)) 5525041 g5525041 (by norm_num)
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 277 g277 (by norm_num)
    have g9973 : 9973 ∈ P := S1 9973 (by norm_num) (by norm_num) (hnz (by norm_num)) 5525041 g5525041 (by norm_num)
    have g4987 : 4987 ∈ P := S1 4987 (by norm_num) (by norm_num) (hnz (by norm_num)) 9973 g9973 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 4987 g4987 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 139 g139 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 92116) h  -- d = 92116: 7 | 1658089+1, 23687+1
    rw [show (2:ℕ) ^ 92116 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 204 * 2 ^ 116 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 204 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3316177 : 3316177 ∈ P := S2 3316177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3316177 (by norm_num))
    have g1658089 : 1658089 ∈ P := S1 1658089 (by norm_num) (by norm_num) (hnz (by norm_num)) 3316177 g3316177 (by norm_num)
    have g23687 : 23687 ∈ P := S1 23687 (by norm_num) (by norm_num) (hnz (by norm_num)) 1658089 g1658089 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1658089 g1658089 23687 g23687 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 92284) h  -- d = 92284: 17 | 2^92284+1, 3383747+1
    rw [show (2:ℕ) ^ 92284 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 205 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 205 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20302481 : 20302481 ∈ P := S2 20302481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20302481 (by norm_num))
    have g3383747 : 3383747 ∈ P := S1 3383747 (by norm_num) (by norm_num) (hnz (by norm_num)) 20302481 g20302481 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 3383747 g3383747 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 92564) h  -- d = 92564: 11^2 | 123419+1
    rw [show (2:ℕ) ^ 92564 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 206 * 2 ^ 164 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 206 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g740513 : 740513 ∈ P := S2 740513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 740513 (by norm_num))
    have g123419 : 123419 ∈ P := S1 123419 (by norm_num) (by norm_num) (hnz (by norm_num)) 740513 g740513 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 123419 g123419 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 92668) h  -- d = 92668: 23 | 137+1, 1471+1
    rw [show (2:ℕ) ^ 92668 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 207 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 207 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g370673 : 370673 ∈ P := S2 370673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 370673 (by norm_num))
    have g20593 : 20593 ∈ P := S1 20593 (by norm_num) (by norm_num) (hnz (by norm_num)) 370673 g370673 (by norm_num)
    have g1471 : 1471 ∈ P := S1 1471 (by norm_num) (by norm_num) (hnz (by norm_num)) 20593 g20593 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 1471 g1471 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 92788) h  -- d = 92788: 7 | 371153+1, 41+1
    rw [show (2:ℕ) ^ 92788 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 207 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 207 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g371153 : 371153 ∈ P := S2 371153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 371153 (by norm_num))
    have g8837 : 8837 ∈ P := S1 8837 (by norm_num) (by norm_num) (hnz (by norm_num)) 371153 g371153 (by norm_num)
    have g491 : 491 ∈ P := S1 491 (by norm_num) (by norm_num) (hnz (by norm_num)) 8837 g8837 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 491 g491 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 371153 g371153 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 92812) h  -- d = 92812: 5^2 | 371249+1
    rw [show (2:ℕ) ^ 92812 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 208 * 2 ^ 12 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 208 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g371249 : 371249 ∈ P := S2 371249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 371249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 371249 g371249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 92852) h  -- d = 92852: 7 | 10028017+1, 13+1
    rw [show (2:ℕ) ^ 92852 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 208 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 208 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10028017 : 10028017 ∈ P := S2 10028017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10028017 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 10028017 g10028017 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 10028017 g10028017 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 92908) h  -- d = 92908: 23 | 371633+1, 137+1
    rw [show (2:ℕ) ^ 92908 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 208 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 208 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g371633 : 371633 ∈ P := S2 371633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 371633 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 371633 g371633 137 g137 (by norm_num) (by norm_num)) (by norm_num)

theorem ga489d31_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({93076, 93292, 93308, 93356, 93788, 93988, 94196, 94324, 94372, 94396, 94532, 94708, 94972, 95092, 95252, 95308, 95324, 95428, 95596, 95716, 95972, 96028, 96172, 96388, 96412} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 93076) h  -- d = 93076: 5 | 2606129+1, 1259+1
    rw [show (2:ℕ) ^ 93076 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 209 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 209 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2606129 : 2606129 ∈ P := S2 2606129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2606129 (by norm_num))
    have g1259 : 1259 ∈ P := S1 1259 (by norm_num) (by norm_num) (hnz (by norm_num)) 2606129 g2606129 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2606129 g2606129 1259 g1259 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 93292) h  -- d = 93292: 13^2 | 7836529+1
    rw [show (2:ℕ) ^ 93292 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 210 * 2 ^ 92 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 210 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7836529 : 7836529 ∈ P := S2 7836529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7836529 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 7836529 g7836529 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 93308) h  -- d = 93308: 7^2 | 97+1
    rw [show (2:ℕ) ^ 93308 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 210 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 210 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15302513 : 15302513 ∈ P := S2 15302513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15302513 (by norm_num))
    have g5237 : 5237 ∈ P := S1 5237 (by norm_num) (by norm_num) (hnz (by norm_num)) 15302513 g15302513 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 5237 g5237 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 93356) h  -- d = 93356: 17 | 2^93356+1, 12322993+1
    rw [show (2:ℕ) ^ 93356 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 210 * 2 ^ 156 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 210 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12322993 : 12322993 ∈ P := S2 12322993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12322993 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 12322993 g12322993 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 93788) h  -- d = 93788: 17 | 2^93788+1, 3376369+1
    rw [show (2:ℕ) ^ 93788 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 212 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 212 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3376369 : 3376369 ∈ P := S2 3376369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3376369 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 3376369 g3376369 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 93988) h  -- d = 93988: 11^2 | 241+1
    rw [show (2:ℕ) ^ 93988 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 213 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 213 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1127857 : 1127857 ∈ P := S2 1127857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1127857 (by norm_num))
    have g563929 : 563929 ∈ P := S1 563929 (by norm_num) (by norm_num) (hnz (by norm_num)) 1127857 g1127857 (by norm_num)
    have g56393 : 56393 ∈ P := S1 56393 (by norm_num) (by norm_num) (hnz (by norm_num)) 563929 g563929 (by norm_num)
    have g241 : 241 ∈ P := S1 241 (by norm_num) (by norm_num) (hnz (by norm_num)) 56393 g56393 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 241 g241 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 94196) h  -- d = 94196: 17 | 2^94196+1, 2719+1
    rw [show (2:ℕ) ^ 94196 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 214 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 214 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7535681 : 7535681 ∈ P := S2 7535681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7535681 (by norm_num))
    have g5437 : 5437 ∈ P := S1 5437 (by norm_num) (by norm_num) (hnz (by norm_num)) 7535681 g7535681 (by norm_num)
    have g2719 : 2719 ∈ P := S1 2719 (by norm_num) (by norm_num) (hnz (by norm_num)) 5437 g5437 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 2719 g2719 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 94324) h  -- d = 94324: 11 | 2263777+1, 43+1
    rw [show (2:ℕ) ^ 94324 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 215 * 2 ^ 124 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 215 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2263777 : 2263777 ∈ P := S2 2263777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2263777 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 2263777 g2263777 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2263777 g2263777 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 94372) h  -- d = 94372: 17 | 2^94372+1, 9587+1
    rw [show (2:ℕ) ^ 94372 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 215 * 2 ^ 172 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 215 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6039809 : 6039809 ∈ P := S2 6039809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6039809 (by norm_num))
    have g9587 : 9587 ∈ P := S1 9587 (by norm_num) (by norm_num) (hnz (by norm_num)) 6039809 g6039809 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 9587 g9587 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 94396) h  -- d = 94396: 7 | 13+1, 41+1
    rw [show (2:ℕ) ^ 94396 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 215 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 215 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25298129 : 25298129 ∈ P := S2 25298129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25298129 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 25298129 g25298129 (by norm_num)
    have g5897 : 5897 ∈ P := S1 5897 (by norm_num) (by norm_num) (hnz (by norm_num)) 25298129 g25298129 (by norm_num)
    have g983 : 983 ∈ P := S1 983 (by norm_num) (by norm_num) (hnz (by norm_num)) 5897 g5897 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 983 g983 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 94532) h  -- d = 94532: 17 | 2^94532+1, 101+1
    rw [show (2:ℕ) ^ 94532 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 216 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 216 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1890641 : 1890641 ∈ P := S2 1890641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1890641 (by norm_num))
    have g24239 : 24239 ∈ P := S1 24239 (by norm_num) (by norm_num) (hnz (by norm_num)) 1890641 g1890641 (by norm_num)
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 24239 g24239 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 101 g101 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 94708) h  -- d = 94708: 5 | 41292689+1, 19+1
    rw [show (2:ℕ) ^ 94708 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 217 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 217 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g41292689 : 41292689 ∈ P := S2 41292689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41292689 (by norm_num))
    have g1376423 : 1376423 ∈ P := S1 1376423 (by norm_num) (by norm_num) (hnz (by norm_num)) 41292689 g41292689 (by norm_num)
    have g2731 : 2731 ∈ P := S1 2731 (by norm_num) (by norm_num) (hnz (by norm_num)) 1376423 g1376423 (by norm_num)
    have g683 : 683 ∈ P := S1 683 (by norm_num) (by norm_num) (hnz (by norm_num)) 2731 g2731 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 683 g683 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 41292689 g41292689 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 94972) h  -- d = 94972: 11^2 | 241+1
    rw [show (2:ℕ) ^ 94972 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 218 * 2 ^ 172 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 218 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33050257 : 33050257 ∈ P := S2 33050257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33050257 (by norm_num))
    have g241 : 241 ∈ P := S1 241 (by norm_num) (by norm_num) (hnz (by norm_num)) 33050257 g33050257 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 241 g241 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 95092) h  -- d = 95092: 7 | 181+1, 13+1
    rw [show (2:ℕ) ^ 95092 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 219 * 2 ^ 92 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 219 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30809809 : 30809809 ∈ P := S2 30809809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30809809 (by norm_num))
    have g3080981 : 3080981 ∈ P := S1 3080981 (by norm_num) (by norm_num) (hnz (by norm_num)) 30809809 g30809809 (by norm_num)
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 3080981 g3080981 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 95252) h  -- d = 95252: 7 | 5715121+1, 1427+1
    rw [show (2:ℕ) ^ 95252 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 220 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 220 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5715121 : 5715121 ∈ P := S2 5715121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5715121 (by norm_num))
    have g762017 : 762017 ∈ P := S2 762017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 762017 (by norm_num))
    have g1427 : 1427 ∈ P := S1 1427 (by norm_num) (by norm_num) (hnz (by norm_num)) 762017 g762017 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 5715121 g5715121 1427 g1427 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 95308) h  -- d = 95308: 5 | 29+1, 79+1
    rw [show (2:ℕ) ^ 95308 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 220 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 220 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g381233 : 381233 ∈ P := S2 381233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 381233 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 381233 g381233 (by norm_num)
    have g313 : 313 ∈ P := S1 313 (by norm_num) (by norm_num) (hnz (by norm_num)) 381233 g381233 (by norm_num)
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 95324) h  -- d = 95324: 7 | 8769809+1, 13+1
    rw [show (2:ℕ) ^ 95324 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 220 * 2 ^ 124 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 220 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8769809 : 8769809 ∈ P := S2 8769809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8769809 (by norm_num))
    have g6482033 : 6482033 ∈ P := S2 6482033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6482033 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 6482033 g6482033 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 8769809 g8769809 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 95428) h  -- d = 95428: 5 | 7252529+1, 19+1
    rw [show (2:ℕ) ^ 95428 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 221 * 2 ^ 28 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 221 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7252529 : 7252529 ∈ P := S2 7252529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7252529 (by norm_num))
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 7252529 g7252529 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 151 g151 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7252529 g7252529 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 95596) h  -- d = 95596: 5^2 | 6449+1
    rw [show (2:ℕ) ^ 95596 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 221 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 221 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13001057 : 13001057 ∈ P := S2 13001057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13001057 (by norm_num))
    have g103183 : 103183 ∈ P := S1 103183 (by norm_num) (by norm_num) (hnz (by norm_num)) 13001057 g13001057 (by norm_num)
    have g6449 : 6449 ∈ P := S1 6449 (by norm_num) (by norm_num) (hnz (by norm_num)) 103183 g103183 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6449 g6449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 95716) h  -- d = 95716: 17 | 2^95716+1, 101+1
    rw [show (2:ℕ) ^ 95716 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 222 * 2 ^ 116 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 222 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11485921 : 11485921 ∈ P := S2 11485921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11485921 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 11485921 g11485921 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 101 g101 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 95972) h  -- d = 95972: 7 | 1919441+1, 1987+1
    rw [show (2:ℕ) ^ 95972 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 223 * 2 ^ 172 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 223 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1919441 : 1919441 ∈ P := S2 1919441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1919441 (by norm_num))
    have g1987 : 1987 ∈ P := S1 1987 (by norm_num) (by norm_num) (hnz (by norm_num)) 1919441 g1919441 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1919441 g1919441 1987 g1987 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 96028) h  -- d = 96028: 11 | 1152337+1, 64019+1
    rw [show (2:ℕ) ^ 96028 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 224 * 2 ^ 28 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 224 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1152337 : 1152337 ∈ P := S2 1152337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1152337 (by norm_num))
    have g384113 : 384113 ∈ P := S2 384113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 384113 (by norm_num))
    have g64019 : 64019 ∈ P := S1 64019 (by norm_num) (by norm_num) (hnz (by norm_num)) 384113 g384113 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1152337 g1152337 64019 g64019 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 96172) h  -- d = 96172: 53 | 5770321+1, 211+1
    rw [show (2:ℕ) ^ 96172 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 224 * 2 ^ 172 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 224 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5770321 : 5770321 ∈ P := S2 5770321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5770321 (by norm_num))
    have g54437 : 54437 ∈ P := S1 54437 (by norm_num) (by norm_num) (hnz (by norm_num)) 5770321 g5770321 (by norm_num)
    have g211 : 211 ∈ P := S1 211 (by norm_num) (by norm_num) (hnz (by norm_num)) 54437 g54437 (by norm_num)
    exact absurd (S3 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 5770321 g5770321 211 g211 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 96388) h  -- d = 96388: 11^2 | 8096593+1
    rw [show (2:ℕ) ^ 96388 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 225 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 225 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8096593 : 8096593 ∈ P := S2 8096593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8096593 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 8096593 g8096593 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 96412) h  -- d = 96412: 5 | 2313889+1, 3259+1
    rw [show (2:ℕ) ^ 96412 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 226 * 2 ^ 12 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 226 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2313889 : 2313889 ∈ P := S2 2313889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2313889 (by norm_num))
    have g3259 : 3259 ∈ P := S1 3259 (by norm_num) (by norm_num) (hnz (by norm_num)) 2313889 g2313889 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2313889 g2313889 3259 g3259 (by norm_num) (by norm_num)) (by norm_num)

theorem ga489d31_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({96532, 96788, 96812, 96988, 97004, 97268, 97364, 97516, 97652, 97676, 97684, 97756, 97876, 97892, 97996, 98036, 98108, 98284, 98732, 98764, 98788, 98996, 99196, 99364, 99388} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 96532) h  -- d = 96532: 53 | 38226673+1, 211+1
    rw [show (2:ℕ) ^ 96532 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 226 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 226 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g38226673 : 38226673 ∈ P := S2 38226673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38226673 (by norm_num))
    have g386129 : 386129 ∈ P := S2 386129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 386129 (by norm_num))
    have g211 : 211 ∈ P := S1 211 (by norm_num) (by norm_num) (hnz (by norm_num)) 386129 g386129 (by norm_num)
    exact absurd (S3 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 38226673 g38226673 211 g211 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 96788) h  -- d = 96788: 5 | 29+1, 19+1
    rw [show (2:ℕ) ^ 96788 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 227 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 227 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4258673 : 4258673 ∈ P := S2 4258673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4258673 (by norm_num))
    have g463 : 463 ∈ P := S1 463 (by norm_num) (by norm_num) (hnz (by norm_num)) 4258673 g4258673 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 463 g463 (by norm_num)
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 4258673 g4258673 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 96812) h  -- d = 96812: 5^2 | 17749+1
    rw [show (2:ℕ) ^ 96812 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 228 * 2 ^ 12 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 228 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4259729 : 4259729 ∈ P := S2 4259729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4259729 (by norm_num))
    have g141991 : 141991 ∈ P := S1 141991 (by norm_num) (by norm_num) (hnz (by norm_num)) 4259729 g4259729 (by norm_num)
    have g17749 : 17749 ∈ P := S1 17749 (by norm_num) (by norm_num) (hnz (by norm_num)) 141991 g141991 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 17749 g17749 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 96988) h  -- d = 96988: 7 | 387953+1, 3079+1
    rw [show (2:ℕ) ^ 96988 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 228 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 228 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g387953 : 387953 ∈ P := S2 387953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 387953 (by norm_num))
    have g3079 : 3079 ∈ P := S1 3079 (by norm_num) (by norm_num) (hnz (by norm_num)) 387953 g387953 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 387953 g387953 3079 g3079 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 97004) h  -- d = 97004: 31 | 22691+1, 61+1
    rw [show (2:ℕ) ^ 97004 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 229 * 2 ^ 4 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 229 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7760321 : 7760321 ∈ P := S2 7760321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7760321 (by norm_num))
    have g22691 : 22691 ∈ P := S1 22691 (by norm_num) (by norm_num) (hnz (by norm_num)) 7760321 g7760321 (by norm_num)
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 22691 g22691 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 22691 g22691 61 g61 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 97268) h  -- d = 97268: 23 | 137+1, 22447+1
    rw [show (2:ℕ) ^ 97268 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 230 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 230 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g1167217 : 1167217 ∈ P := S2 1167217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1167217 (by norm_num))
    have g44893 : 44893 ∈ P := S1 44893 (by norm_num) (by norm_num) (hnz (by norm_num)) 1167217 g1167217 (by norm_num)
    have g22447 : 22447 ∈ P := S1 22447 (by norm_num) (by norm_num) (hnz (by norm_num)) 44893 g44893 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 22447 g22447 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 97364) h  -- d = 97364: 5^2 | 199+1
    rw [show (2:ℕ) ^ 97364 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 230 * 2 ^ 164 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 230 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g778913 : 778913 ∈ P := S2 778913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 778913 (by norm_num))
    have g397 : 397 ∈ P := S1 397 (by norm_num) (by norm_num) (hnz (by norm_num)) 778913 g778913 (by norm_num)
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 397 g397 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 97516) h  -- d = 97516: 7^2 | 1560257+1
    rw [show (2:ℕ) ^ 97516 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 231 * 2 ^ 116 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 231 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1560257 : 1560257 ∈ P := S2 1560257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1560257 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1560257 g1560257 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 97652) h  -- d = 97652: 7^2 | 1953041+1
    rw [show (2:ℕ) ^ 97652 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 232 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 232 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1953041 : 1953041 ∈ P := S2 1953041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1953041 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1953041 g1953041 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 97676) h  -- d = 97676: 61^2 | 781409+1
    rw [show (2:ℕ) ^ 97676 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 232 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 232 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g781409 : 781409 ∈ P := S2 781409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 781409 (by norm_num))
    exact S6 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 781409 g781409 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 97684) h  -- d = 97684: 17 | 2^97684+1, 67+1
    rw [show (2:ℕ) ^ 97684 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 232 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 232 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g390737 : 390737 ∈ P := S2 390737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 390737 (by norm_num))
    have g65123 : 65123 ∈ P := S1 65123 (by norm_num) (by norm_num) (hnz (by norm_num)) 390737 g390737 (by norm_num)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 65123 g65123 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 97756) h  -- d = 97756: 19 | 3571+1, 37+1
    rw [show (2:ℕ) ^ 97756 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 232 * 2 ^ 156 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 232 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1564097 : 1564097 ∈ P := S2 1564097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1564097 (by norm_num))
    have g3571 : 3571 ∈ P := S1 3571 (by norm_num) (by norm_num) (hnz (by norm_num)) 1564097 g1564097 (by norm_num)
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 1564097 g1564097 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 3571 g3571 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 97876) h  -- d = 97876: 23 | 27405281+1, 137+1
    rw [show (2:ℕ) ^ 97876 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 233 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 233 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27405281 : 27405281 ∈ P := S2 27405281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27405281 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 27405281 g27405281 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 97892) h  -- d = 97892: 5^2 | 4307249+1
    rw [show (2:ℕ) ^ 97892 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 233 * 2 ^ 92 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 233 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4307249 : 4307249 ∈ P := S2 4307249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4307249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4307249 g4307249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 97996) h  -- d = 97996: 5 | 1459+1, 19+1
    rw [show (2:ℕ) ^ 97996 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 233 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 233 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1175953 : 1175953 ∈ P := S2 1175953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1175953 (by norm_num))
    have g1459 : 1459 ∈ P := S1 1459 (by norm_num) (by norm_num) (hnz (by norm_num)) 1175953 g1175953 (by norm_num)
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 1459 g1459 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1459 g1459 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 98036) h  -- d = 98036: 17 | 2^98036+1, 1176433+1
    rw [show (2:ℕ) ^ 98036 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 234 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 234 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1176433 : 1176433 ∈ P := S2 1176433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1176433 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 1176433 g1176433 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 98108) h  -- d = 98108: 7^2 | 27862673+1
    rw [show (2:ℕ) ^ 98108 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 234 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 234 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27862673 : 27862673 ∈ P := S2 27862673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27862673 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 27862673 g27862673 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 98284) h  -- d = 98284: 17 | 2^98284+1, 67+1
    rw [show (2:ℕ) ^ 98284 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 235 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 235 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g393137 : 393137 ∈ P := S2 393137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 393137 (by norm_num))
    have g21841 : 21841 ∈ P := S1 21841 (by norm_num) (by norm_num) (hnz (by norm_num)) 393137 g393137 (by norm_num)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 21841 g21841 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 98732) h  -- d = 98732: 23 | 14627+1, 137+1
    rw [show (2:ℕ) ^ 98732 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 237 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 237 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g789857 : 789857 ∈ P := S2 789857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 789857 (by norm_num))
    have g14627 : 14627 ∈ P := S1 14627 (by norm_num) (by norm_num) (hnz (by norm_num)) 789857 g789857 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 14627 g14627 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 98764) h  -- d = 98764: 7 | 13+1, 3863+1
    rw [show (2:ℕ) ^ 98764 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 237 * 2 ^ 164 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 237 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5925841 : 5925841 ∈ P := S2 5925841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5925841 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 5925841 g5925841 (by norm_num)
    have g3863 : 3863 ∈ P := S1 3863 (by norm_num) (by norm_num) (hnz (by norm_num)) 5925841 g5925841 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 3863 g3863 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 98788) h  -- d = 98788: 7 | 27265489+1, 389507+1
    rw [show (2:ℕ) ^ 98788 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 237 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 237 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27265489 : 27265489 ∈ P := S2 27265489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27265489 (by norm_num))
    have g389507 : 389507 ∈ P := S1 389507 (by norm_num) (by norm_num) (hnz (by norm_num)) 27265489 g27265489 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 27265489 g27265489 389507 g389507 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 98996) h  -- d = 98996: 5^2 | 26399+1
    rw [show (2:ℕ) ^ 98996 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 238 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 238 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g791969 : 791969 ∈ P := S2 791969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 791969 (by norm_num))
    have g26399 : 26399 ∈ P := S1 26399 (by norm_num) (by norm_num) (hnz (by norm_num)) 791969 g791969 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 26399 g26399 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 99196) h  -- d = 99196: 19 | 37+1, 151+1
    rw [show (2:ℕ) ^ 99196 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 239 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 239 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3967841 : 3967841 ∈ P := S2 3967841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3967841 (by norm_num))
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 3967841 g3967841 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    have g9059 : 9059 ∈ P := S1 9059 (by norm_num) (by norm_num) (hnz (by norm_num)) 3967841 g3967841 (by norm_num)
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 9059 g9059 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 151 g151 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 99364) h  -- d = 99364: 17 | 2^99364+1, 119237+1
    rw [show (2:ℕ) ^ 99364 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 240 * 2 ^ 164 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 240 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1192369 : 1192369 ∈ P := S2 1192369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1192369 (by norm_num))
    have g119237 : 119237 ∈ P := S1 119237 (by norm_num) (by norm_num) (hnz (by norm_num)) 1192369 g1192369 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 119237 g119237 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 99388) h  -- d = 99388: 7^2 | 29816401+1
    rw [show (2:ℕ) ^ 99388 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 240 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 240 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g29816401 : 29816401 ∈ P := S2 29816401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29816401 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 29816401 g29816401 (by norm_num)

theorem ga489d31_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({99404, 99436, 99508, 99532, 100084, 100124, 100348, 100388, 101212, 101404, 101428, 101468, 101636, 101644, 101692, 101756, 101788, 101812, 101852, 101876, 102332, 102412, 102532, 102572, 102628} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 99404) h  -- d = 99404: 11 | 109+1, 1187+1
    rw [show (2:ℕ) ^ 99404 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 241 * 2 ^ 4 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 241 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16302257 : 16302257 ∈ P := S2 16302257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16302257 (by norm_num))
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 16302257 g16302257 (by norm_num)
    have g1187 : 1187 ∈ P := S1 1187 (by norm_num) (by norm_num) (hnz (by norm_num)) 16302257 g16302257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 109 g109 1187 g1187 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 99436) h  -- d = 99436: 5 | 29+1, 2939+1
    rw [show (2:ℕ) ^ 99436 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 241 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 241 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1193233 : 1193233 ∈ P := S2 1193233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1193233 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 1193233 g1193233 (by norm_num)
    have g2939 : 2939 ∈ P := S1 2939 (by norm_num) (by norm_num) (hnz (by norm_num)) 1193233 g1193233 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 2939 g2939 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 99508) h  -- d = 99508: 7 | 398033+1, 13+1
    rw [show (2:ℕ) ^ 99508 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 241 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 241 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398033 : 398033 ∈ P := S2 398033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 398033 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 398033 g398033 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 398033 g398033 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 99532) h  -- d = 99532: 5 | 398129+1, 2388769+1
    rw [show (2:ℕ) ^ 99532 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 241 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 241 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398129 : 398129 ∈ P := S2 398129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 398129 (by norm_num))
    have g2388769 : 2388769 ∈ P := S2 2388769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2388769 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 398129 g398129 2388769 g2388769 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 100084) h  -- d = 100084: 13 | 2068403+1, 13259+1
    rw [show (2:ℕ) ^ 100084 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 244 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 244 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12410417 : 12410417 ∈ P := S2 12410417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12410417 (by norm_num))
    have g2068403 : 2068403 ∈ P := S1 2068403 (by norm_num) (by norm_num) (hnz (by norm_num)) 12410417 g12410417 (by norm_num)
    have g13259 : 13259 ∈ P := S1 13259 (by norm_num) (by norm_num) (hnz (by norm_num)) 2068403 g2068403 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2068403 g2068403 13259 g13259 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 100124) h  -- d = 100124: 5 | 19+1, 79+1
    rw [show (2:ℕ) ^ 100124 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 244 * 2 ^ 124 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 244 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18823313 : 18823313 ∈ P := S2 18823313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18823313 (by norm_num))
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 18823313 g18823313 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 (by norm_num)
    have g27763 : 27763 ∈ P := S1 27763 (by norm_num) (by norm_num) (hnz (by norm_num)) 18823313 g18823313 (by norm_num)
    have g631 : 631 ∈ P := S1 631 (by norm_num) (by norm_num) (hnz (by norm_num)) 27763 g27763 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 631 g631 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 100348) h  -- d = 100348: 5 | 3612529+1, 29+1
    rw [show (2:ℕ) ^ 100348 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 245 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 245 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3612529 : 3612529 ∈ P := S2 3612529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3612529 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 3612529 g3612529 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3612529 g3612529 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 100388) h  -- d = 100388: 19^2 | 2409313+1
    rw [show (2:ℕ) ^ 100388 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 245 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 245 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2409313 : 2409313 ∈ P := S2 2409313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2409313 (by norm_num))
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2409313 g2409313 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 101212) h  -- d = 101212: 5^2 | 404849+1
    rw [show (2:ℕ) ^ 101212 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 250 * 2 ^ 12 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 250 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g404849 : 404849 ∈ P := S2 404849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 404849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 404849 g404849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 101404) h  -- d = 101404: 11^2 | 4056161+1
    rw [show (2:ℕ) ^ 101404 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 251 * 2 ^ 4 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 251 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4056161 : 4056161 ∈ P := S2 4056161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4056161 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 4056161 g4056161 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 101428) h  -- d = 101428: 5^2 | 1622849+1
    rw [show (2:ℕ) ^ 101428 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 251 * 2 ^ 28 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 251 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1622849 : 1622849 ∈ P := S2 1622849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1622849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1622849 g1622849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 101468) h  -- d = 101468: 5^2 | 1499+1
    rw [show (2:ℕ) ^ 101468 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 251 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 251 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8523313 : 8523313 ∈ P := S2 8523313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8523313 (by norm_num))
    have g1499 : 1499 ∈ P := S1 1499 (by norm_num) (by norm_num) (hnz (by norm_num)) 8523313 g8523313 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1499 g1499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 101636) h  -- d = 101636: 5 | 1879+1, 19+1
    rw [show (2:ℕ) ^ 101636 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 252 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 252 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g42687121 : 42687121 ∈ P := S2 42687121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42687121 (by norm_num))
    have g1879 : 1879 ∈ P := S1 1879 (by norm_num) (by norm_num) (hnz (by norm_num)) 42687121 g42687121 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 42687121 g42687121 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1879 g1879 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 101644) h  -- d = 101644: 7 | 2439457+1, 41+1
    rw [show (2:ℕ) ^ 101644 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 252 * 2 ^ 44 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 252 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2439457 : 2439457 ∈ P := S2 2439457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2439457 (by norm_num))
    have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 2439457 g2439457 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2439457 g2439457 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 101692) h  -- d = 101692: 137 | 3660913+1, 547+1
    rw [show (2:ℕ) ^ 101692 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 252 * 2 ^ 92 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 252 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3660913 : 3660913 ∈ P := S2 3660913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3660913 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 3660913 g3660913 547 g547 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 101756) h  -- d = 101756: 5^2 | 814049+1
    rw [show (2:ℕ) ^ 101756 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 252 * 2 ^ 156 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 252 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g814049 : 814049 ∈ P := S2 814049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 814049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 814049 g814049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 101788) h  -- d = 101788: 5^2 | 199+1
    rw [show (2:ℕ) ^ 101788 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 252 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 252 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g407153 : 407153 ∈ P := S2 407153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 407153 (by norm_num))
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 407153 g407153 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 101812) h  -- d = 101812: 5^2 | 407249+1
    rw [show (2:ℕ) ^ 101812 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 253 * 2 ^ 12 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 253 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g407249 : 407249 ∈ P := S2 407249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 407249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 407249 g407249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 101852) h  -- d = 101852: 5 | 19+1, 5059+1
    rw [show (2:ℕ) ^ 101852 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 253 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 253 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12222241 : 12222241 ∈ P := S2 12222241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12222241 (by norm_num))
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 12222241 g12222241 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 151 g151 (by norm_num)
    have g40471 : 40471 ∈ P := S1 40471 (by norm_num) (by norm_num) (hnz (by norm_num)) 12222241 g12222241 (by norm_num)
    have g5059 : 5059 ∈ P := S1 5059 (by norm_num) (by norm_num) (hnz (by norm_num)) 40471 g40471 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 5059 g5059 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 101876) h  -- d = 101876: 17 | 2^101876+1, 9859+1
    rw [show (2:ℕ) ^ 101876 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 253 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 253 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1222513 : 1222513 ∈ P := S2 1222513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1222513 (by norm_num))
    have g611257 : 611257 ∈ P := S1 611257 (by norm_num) (by norm_num) (hnz (by norm_num)) 1222513 g1222513 (by norm_num)
    have g9859 : 9859 ∈ P := S1 9859 (by norm_num) (by norm_num) (hnz (by norm_num)) 611257 g611257 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 9859 g9859 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 102332) h  -- d = 102332: 5 | 19+1, 419+1
    rw [show (2:ℕ) ^ 102332 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 255 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 255 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9823873 : 9823873 ∈ P := S2 9823873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9823873 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 9823873 g9823873 (by norm_num)
    have g419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 9823873 g9823873 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 419 g419 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 102412) h  -- d = 102412: 7 | 727+1, 13+1
    rw [show (2:ℕ) ^ 102412 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 0 * 2 ^ 12 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 0 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18843809 : 18843809 ∈ P := S2 18843809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18843809 (by norm_num))
    have g628127 : 628127 ∈ P := S1 628127 (by norm_num) (by norm_num) (hnz (by norm_num)) 18843809 g18843809 (by norm_num)
    have g727 : 727 ∈ P := S1 727 (by norm_num) (by norm_num) (hnz (by norm_num)) 628127 g628127 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 727 g727 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 727 g727 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 102532) h  -- d = 102532: 5^2 | 1999+1
    rw [show (2:ℕ) ^ 102532 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 0 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 0 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4921537 : 4921537 ∈ P := S2 4921537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4921537 (by norm_num))
    have g1999 : 1999 ∈ P := S1 1999 (by norm_num) (by norm_num) (hnz (by norm_num)) 4921537 g4921537 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1999 g1999 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 102572) h  -- d = 102572: 11 | 9846913+1, 43+1
    rw [show (2:ℕ) ^ 102572 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 0 * 2 ^ 172 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 0 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9846913 : 9846913 ∈ P := S2 9846913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9846913 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 9846913 g9846913 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 9846913 g9846913 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 102628) h  -- d = 102628: 5 | 19+1, 139+1
    rw [show (2:ℕ) ^ 102628 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 1 * 2 ^ 28 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 1 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g410513 : 410513 ∈ P := S2 410513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 410513 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 410513 g410513 (by norm_num)
    have g277 : 277 ∈ P := S1 277 (by norm_num) (by norm_num) (hnz (by norm_num)) 410513 g410513 (by norm_num)
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 277 g277 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 139 g139 (by norm_num) (by norm_num)) (by norm_num)

theorem ga489d31_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({102692, 102932, 102964, 103076, 103204, 103468, 103556, 103652, 103676, 103756, 103772, 103828, 103916, 103924, 103988, 104116, 104212, 104644, 104812, 104836, 104996, 105172, 105244, 105284, 105724} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 102692) h  -- d = 102692: 5 | 19+1, 89+1
    rw [show (2:ℕ) ^ 102692 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 1 * 2 ^ 92 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 1 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14376881 : 14376881 ∈ P := S2 14376881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14376881 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 14376881 g14376881 (by norm_num)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 14376881 g14376881 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 89 g89 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 102932) h  -- d = 102932: 11^2 | 967+1
    rw [show (2:ℕ) ^ 102932 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 2 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 2 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g823457 : 823457 ∈ P := S2 823457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 823457 (by norm_num))
    have g1933 : 1933 ∈ P := S1 1933 (by norm_num) (by norm_num) (hnz (by norm_num)) 823457 g823457 (by norm_num)
    have g967 : 967 ∈ P := S1 967 (by norm_num) (by norm_num) (hnz (by norm_num)) 1933 g1933 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 967 g967 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 102964) h  -- d = 102964: 5^2 | 480499+1
    rw [show (2:ℕ) ^ 102964 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 2 * 2 ^ 164 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 2 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2882993 : 2882993 ∈ P := S2 2882993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2882993 (by norm_num))
    have g480499 : 480499 ∈ P := S1 480499 (by norm_num) (by norm_num) (hnz (by norm_num)) 2882993 g2882993 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 480499 g480499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 103076) h  -- d = 103076: 23 | 34633537+1, 137+1
    rw [show (2:ℕ) ^ 103076 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 3 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 3 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g34633537 : 34633537 ∈ P := S2 34633537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34633537 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 34633537 g34633537 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 103204) h  -- d = 103204: 5^2 | 1238449+1
    rw [show (2:ℕ) ^ 103204 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 4 * 2 ^ 4 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 4 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1238449 : 1238449 ∈ P := S2 1238449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1238449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1238449 g1238449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 103468) h  -- d = 103468: 23 | 137+1, 5657+1
    rw [show (2:ℕ) ^ 103468 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 5 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 5 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g12830033 : 12830033 ∈ P := S2 12830033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12830033 (by norm_num))
    have g305477 : 305477 ∈ P := S1 305477 (by norm_num) (by norm_num) (hnz (by norm_num)) 12830033 g12830033 (by norm_num)
    have g5657 : 5657 ∈ P := S1 5657 (by norm_num) (by norm_num) (hnz (by norm_num)) 305477 g305477 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 5657 g5657 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 103556) h  -- d = 103556: 5^2 | 828449+1
    rw [show (2:ℕ) ^ 103556 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 5 * 2 ^ 156 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 5 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g828449 : 828449 ∈ P := S2 828449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 828449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 828449 g828449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 103652) h  -- d = 103652: 53^2 | 2073041+1
    rw [show (2:ℕ) ^ 103652 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 6 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 6 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2073041 : 2073041 ∈ P := S2 2073041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2073041 (by norm_num))
    exact S6 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 2073041 g2073041 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 103676) h  -- d = 103676: 5 | 89+1, 59+1
    rw [show (2:ℕ) ^ 103676 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 6 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 6 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2073521 : 2073521 ∈ P := S2 2073521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2073521 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 2073521 g2073521 (by norm_num)
    have g353 : 353 ∈ P := S1 353 (by norm_num) (by norm_num) (hnz (by norm_num)) 2073521 g2073521 (by norm_num)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 353 g353 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 103756) h  -- d = 103756: 17 | 2^103756+1, 186761+1
    rw [show (2:ℕ) ^ 103756 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 6 * 2 ^ 156 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 6 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3735217 : 3735217 ∈ P := S2 3735217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3735217 (by norm_num))
    have g1867609 : 1867609 ∈ P := S1 1867609 (by norm_num) (by norm_num) (hnz (by norm_num)) 3735217 g3735217 (by norm_num)
    have g186761 : 186761 ∈ P := S1 186761 (by norm_num) (by norm_num) (hnz (by norm_num)) 1867609 g1867609 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 186761 g186761 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 103772) h  -- d = 103772: 5^2 | 933949+1
    rw [show (2:ℕ) ^ 103772 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 6 * 2 ^ 172 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 6 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3735793 : 3735793 ∈ P := S2 3735793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3735793 (by norm_num))
    have g1867897 : 1867897 ∈ P := S1 1867897 (by norm_num) (by norm_num) (hnz (by norm_num)) 3735793 g3735793 (by norm_num)
    have g933949 : 933949 ∈ P := S1 933949 (by norm_num) (by norm_num) (hnz (by norm_num)) 1867897 g1867897 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 933949 g933949 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 103828) h  -- d = 103828: 7 | 13+1, 1006333+1
    rw [show (2:ℕ) ^ 103828 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 7 * 2 ^ 28 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 7 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26164657 : 26164657 ∈ P := S2 26164657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26164657 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 26164657 g26164657 (by norm_num)
    have g1006333 : 1006333 ∈ P := S1 1006333 (by norm_num) (by norm_num) (hnz (by norm_num)) 26164657 g26164657 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 1006333 g1006333 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 103916) h  -- d = 103916: 5 | 5009+1, 139+1
    rw [show (2:ℕ) ^ 103916 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 7 * 2 ^ 116 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 7 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5009 : 5009 ∈ P := S2 5009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5009 (by norm_num))
    have g11953 : 11953 ∈ P := S2 11953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11953 (by norm_num))
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 11953 g11953 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5009 g5009 139 g139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 103924) h  -- d = 103924: 5 | 79+1, 439+1
    rw [show (2:ℕ) ^ 103924 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 7 * 2 ^ 124 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 7 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g415697 : 415697 ∈ P := S2 415697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 415697 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 415697 g415697 (by norm_num)
    have g877 : 877 ∈ P := S1 877 (by norm_num) (by norm_num) (hnz (by norm_num)) 415697 g415697 (by norm_num)
    have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 877 g877 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 439 g439 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 103988) h  -- d = 103988: 7 | 601+1, 769+1
    rw [show (2:ℕ) ^ 103988 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 7 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 7 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33276161 : 33276161 ∈ P := S2 33276161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33276161 (by norm_num))
    have g5546027 : 5546027 ∈ P := S1 5546027 (by norm_num) (by norm_num) (hnz (by norm_num)) 33276161 g33276161 (by norm_num)
    have g601 : 601 ∈ P := S1 601 (by norm_num) (by norm_num) (hnz (by norm_num)) 5546027 g5546027 (by norm_num)
    have g769 : 769 ∈ P := S1 769 (by norm_num) (by norm_num) (hnz (by norm_num)) 5546027 g5546027 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 601 g601 769 g769 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 104116) h  -- d = 104116: 71^2 | 5414033+1
    rw [show (2:ℕ) ^ 104116 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 8 * 2 ^ 116 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 8 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5414033 : 5414033 ∈ P := S2 5414033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5414033 (by norm_num))
    exact S6 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 5414033 g5414033 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 104212) h  -- d = 104212: 5^2 | 416849+1
    rw [show (2:ℕ) ^ 104212 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 9 * 2 ^ 12 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 9 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g416849 : 416849 ∈ P := S2 416849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 416849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 416849 g416849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 104644) h  -- d = 104644: 23 | 137+1, 2713+1
    rw [show (2:ℕ) ^ 104644 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 11 * 2 ^ 44 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 11 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g2930033 : 2930033 ∈ P := S2 2930033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2930033 (by norm_num))
    have g488339 : 488339 ∈ P := S1 488339 (by norm_num) (by norm_num) (hnz (by norm_num)) 2930033 g2930033 (by norm_num)
    have g2713 : 2713 ∈ P := S1 2713 (by norm_num) (by norm_num) (hnz (by norm_num)) 488339 g488339 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 2713 g2713 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 104812) h  -- d = 104812: 5^2 | 419249+1
    rw [show (2:ℕ) ^ 104812 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 12 * 2 ^ 12 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 12 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g419249 : 419249 ∈ P := S2 419249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 419249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 419249 g419249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 104836) h  -- d = 104836: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 104836 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 12 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 12 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7548193 : 7548193 ∈ P := S2 7548193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7548193 (by norm_num))
    have g2857 : 2857 ∈ P := S1 2857 (by norm_num) (by norm_num) (hnz (by norm_num)) 7548193 g7548193 (by norm_num)
    have g1429 : 1429 ∈ P := S1 1429 (by norm_num) (by norm_num) (hnz (by norm_num)) 2857 g2857 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1429 g1429 (by norm_num)
    have g1321 : 1321 ∈ P := S1 1321 (by norm_num) (by norm_num) (hnz (by norm_num)) 7548193 g7548193 (by norm_num)
    have g661 : 661 ∈ P := S1 661 (by norm_num) (by norm_num) (hnz (by norm_num)) 1321 g1321 (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 104996) h  -- d = 104996: 17 | 2^104996+1, 5303+1
    rw [show (2:ℕ) ^ 104996 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 12 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 12 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2099921 : 2099921 ∈ P := S2 2099921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2099921 (by norm_num))
    have g31817 : 31817 ∈ P := S1 31817 (by norm_num) (by norm_num) (hnz (by norm_num)) 2099921 g2099921 (by norm_num)
    have g5303 : 5303 ∈ P := S1 5303 (by norm_num) (by norm_num) (hnz (by norm_num)) 31817 g31817 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 5303 g5303 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 105172) h  -- d = 105172: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 105172 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 13 * 2 ^ 172 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 13 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1682753 : 1682753 ∈ P := S2 1682753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1682753 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1682753 g1682753 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 1682753 g1682753 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 105244) h  -- d = 105244: 17^2 | 1262929+1
    rw [show (2:ℕ) ^ 105244 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 14 * 2 ^ 44 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 14 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1262929 : 1262929 ∈ P := S2 1262929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1262929 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1262929 g1262929 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 105284) h  -- d = 105284: 17 | 2^105284+1, 350947+1
    rw [show (2:ℕ) ^ 105284 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 14 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 14 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2105681 : 2105681 ∈ P := S2 2105681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2105681 (by norm_num))
    have g350947 : 350947 ∈ P := S1 350947 (by norm_num) (by norm_num) (hnz (by norm_num)) 2105681 g2105681 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 350947 g350947 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 105724) h  -- d = 105724: 5 | 10069+1, 19+1
    rw [show (2:ℕ) ^ 105724 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 16 * 2 ^ 124 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 16 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g422897 : 422897 ∈ P := S2 422897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 422897 (by norm_num))
    have g10069 : 10069 ∈ P := S1 10069 (by norm_num) (by norm_num) (hnz (by norm_num)) 422897 g422897 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 10069 g10069 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 10069 g10069 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem ga489d31_c7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({105836, 105956, 105988, 106052, 106228, 106588, 106748, 106868, 106892, 106924, 107204, 107356, 107572, 107788, 107836, 108068, 108236, 108268, 108436, 108716, 109132, 109196, 109292, 109348, 109444} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 105836) h  -- d = 105836: 13^2 | 846689+1
    rw [show (2:ℕ) ^ 105836 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 17 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 17 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g846689 : 846689 ∈ P := S2 846689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 846689 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 846689 g846689 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 105956) h  -- d = 105956: 17 | 2^105956+1, 5085889+1
    rw [show (2:ℕ) ^ 105956 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 17 * 2 ^ 156 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 17 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5085889 : 5085889 ∈ P := S2 5085889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5085889 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 5085889 g5085889 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 105988) h  -- d = 105988: 17 | 2^105988+1, 271+1
    rw [show (2:ℕ) ^ 105988 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 17 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 17 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3815569 : 3815569 ∈ P := S2 3815569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3815569 (by norm_num))
    have g34687 : 34687 ∈ P := S1 34687 (by norm_num) (by norm_num) (hnz (by norm_num)) 3815569 g3815569 (by norm_num)
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 34687 g34687 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 271 g271 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 106052) h  -- d = 106052: 23 | 141403+1, 137+1
    rw [show (2:ℕ) ^ 106052 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 18 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 18 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g848417 : 848417 ∈ P := S2 848417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 848417 (by norm_num))
    have g141403 : 141403 ∈ P := S1 141403 (by norm_num) (by norm_num) (hnz (by norm_num)) 848417 g848417 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 141403 g141403 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 106228) h  -- d = 106228: 17 | 2^106228+1, 67+1
    rw [show (2:ℕ) ^ 106228 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 19 * 2 ^ 28 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 19 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g424913 : 424913 ∈ P := S2 424913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 424913 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 424913 g424913 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 106588) h  -- d = 106588: 5^2 | 42208849+1
    rw [show (2:ℕ) ^ 106588 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 20 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 20 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g42208849 : 42208849 ∈ P := S2 42208849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42208849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 42208849 g42208849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 106748) h  -- d = 106748: 17 | 2^106748+1, 2134961+1
    rw [show (2:ℕ) ^ 106748 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 21 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 21 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2134961 : 2134961 ∈ P := S2 2134961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2134961 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 2134961 g2134961 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 106868) h  -- d = 106868: 17 | 2^106868+1, 10259329+1
    rw [show (2:ℕ) ^ 106868 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 22 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 22 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20518657 : 20518657 ∈ P := S2 20518657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20518657 (by norm_num))
    have g10259329 : 10259329 ∈ P := S1 10259329 (by norm_num) (by norm_num) (hnz (by norm_num)) 20518657 g20518657 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 10259329 g10259329 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 106892) h  -- d = 106892: 19^2 | 2137841+1
    rw [show (2:ℕ) ^ 106892 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 22 * 2 ^ 92 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 22 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2137841 : 2137841 ∈ P := S2 2137841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2137841 (by norm_num))
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2137841 g2137841 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 106924) h  -- d = 106924: 7^2 | 881+1
    rw [show (2:ℕ) ^ 106924 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 22 * 2 ^ 124 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 22 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6415441 : 6415441 ∈ P := S2 6415441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6415441 (by norm_num))
    have g881 : 881 ∈ P := S1 881 (by norm_num) (by norm_num) (hnz (by norm_num)) 6415441 g6415441 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 881 g881 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 107204) h  -- d = 107204: 17 | 2^107204+1, 101+1
    rw [show (2:ℕ) ^ 107204 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 24 * 2 ^ 4 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 24 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11578033 : 11578033 ∈ P := S2 11578033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11578033 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 11578033 g11578033 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 101 g101 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 107356) h  -- d = 107356: 17 | 2^107356+1, 67+1
    rw [show (2:ℕ) ^ 107356 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 24 * 2 ^ 156 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 24 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14170993 : 14170993 ∈ P := S2 14170993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14170993 (by norm_num))
    have g4019 : 4019 ∈ P := S1 4019 (by norm_num) (by norm_num) (hnz (by norm_num)) 14170993 g14170993 (by norm_num)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 4019 g4019 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 107572) h  -- d = 107572: 5 | 430289+1, 19+1
    rw [show (2:ℕ) ^ 107572 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 25 * 2 ^ 172 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 25 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g430289 : 430289 ∈ P := S2 430289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 430289 (by norm_num))
    have g683 : 683 ∈ P := S1 683 (by norm_num) (by norm_num) (hnz (by norm_num)) 430289 g430289 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 683 g683 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 430289 g430289 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 107788) h  -- d = 107788: 5 | 34061009+1, 19+1
    rw [show (2:ℕ) ^ 107788 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 26 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 26 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g34061009 : 34061009 ∈ P := S2 34061009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34061009 (by norm_num))
    have g1135367 : 1135367 ∈ P := S1 1135367 (by norm_num) (by norm_num) (hnz (by norm_num)) 34061009 g34061009 (by norm_num)
    have g1213 : 1213 ∈ P := S1 1213 (by norm_num) (by norm_num) (hnz (by norm_num)) 1135367 g1135367 (by norm_num)
    have g607 : 607 ∈ P := S1 607 (by norm_num) (by norm_num) (hnz (by norm_num)) 1213 g1213 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 607 g607 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 34061009 g34061009 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 107836) h  -- d = 107836: 5 | 739+1, 19+1
    rw [show (2:ℕ) ^ 107836 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 27 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 27 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27606017 : 27606017 ∈ P := S2 27606017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27606017 (by norm_num))
    have g418273 : 418273 ∈ P := S1 418273 (by norm_num) (by norm_num) (hnz (by norm_num)) 27606017 g27606017 (by norm_num)
    have g739 : 739 ∈ P := S1 739 (by norm_num) (by norm_num) (hnz (by norm_num)) 418273 g418273 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 739 g739 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 739 g739 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 108068) h  -- d = 108068: 5 | 2179+1, 3229+1
    rw [show (2:ℕ) ^ 108068 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 28 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 28 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9077713 : 9077713 ∈ P := S2 9077713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9077713 (by norm_num))
    have g2179 : 2179 ∈ P := S1 2179 (by norm_num) (by norm_num) (hnz (by norm_num)) 9077713 g9077713 (by norm_num)
    have g33717217 : 33717217 ∈ P := S2 33717217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33717217 (by norm_num))
    have g3229 : 3229 ∈ P := S1 3229 (by norm_num) (by norm_num) (hnz (by norm_num)) 33717217 g33717217 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2179 g2179 3229 g3229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 108236) h  -- d = 108236: 7 | 27551+1, 41+1
    rw [show (2:ℕ) ^ 108236 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 29 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 29 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36367297 : 36367297 ∈ P := S2 36367297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36367297 (by norm_num))
    have g1653059 : 1653059 ∈ P := S1 1653059 (by norm_num) (by norm_num) (hnz (by norm_num)) 36367297 g36367297 (by norm_num)
    have g27551 : 27551 ∈ P := S1 27551 (by norm_num) (by norm_num) (hnz (by norm_num)) 1653059 g1653059 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 27551 g27551 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 27551 g27551 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 108268) h  -- d = 108268: 5 | 89+1, 29+1
    rw [show (2:ℕ) ^ 108268 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 29 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 29 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g433073 : 433073 ∈ P := S2 433073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 433073 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 433073 g433073 (by norm_num)
    have g811 : 811 ∈ P := S1 811 (by norm_num) (by norm_num) (hnz (by norm_num)) 433073 g433073 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 811 g811 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 108436) h  -- d = 108436: 59 | 353+1, 1297+1
    rw [show (2:ℕ) ^ 108436 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 30 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 30 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8241137 : 8241137 ∈ P := S2 8241137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8241137 (by norm_num))
    have g353 : 353 ∈ P := S1 353 (by norm_num) (by norm_num) (hnz (by norm_num)) 8241137 g8241137 (by norm_num)
    have g1297 : 1297 ∈ P := S1 1297 (by norm_num) (by norm_num) (hnz (by norm_num)) 8241137 g8241137 (by norm_num)
    exact absurd (S3 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 353 g353 1297 g1297 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 108716) h  -- d = 108716: 17^2 | 19073+1
    rw [show (2:ℕ) ^ 108716 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 31 * 2 ^ 116 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 31 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2174321 : 2174321 ∈ P := S2 2174321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2174321 (by norm_num))
    have g19073 : 19073 ∈ P := S1 19073 (by norm_num) (by norm_num) (hnz (by norm_num)) 2174321 g2174321 (by norm_num)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 19073 g19073 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 109132) h  -- d = 109132: 17 | 2^109132+1, 14551+1
    rw [show (2:ℕ) ^ 109132 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 33 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 33 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g436529 : 436529 ∈ P := S2 436529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 436529 (by norm_num))
    have g14551 : 14551 ∈ P := S1 14551 (by norm_num) (by norm_num) (hnz (by norm_num)) 436529 g436529 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 14551 g14551 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 109196) h  -- d = 109196: 5 | 873569+1, 19+1
    rw [show (2:ℕ) ^ 109196 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 33 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 33 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g873569 : 873569 ∈ P := S2 873569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 873569 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 873569 g873569 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 873569 g873569 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 109292) h  -- d = 109292: 17 | 2^109292+1, 145723+1
    rw [show (2:ℕ) ^ 109292 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 34 * 2 ^ 92 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 34 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g874337 : 874337 ∈ P := S2 874337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 874337 (by norm_num))
    have g145723 : 145723 ∈ P := S1 145723 (by norm_num) (by norm_num) (hnz (by norm_num)) 874337 g874337 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 145723 g145723 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 109348) h  -- d = 109348: 5 | 1749569+1, 29+1
    rw [show (2:ℕ) ^ 109348 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 34 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 34 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1749569 : 1749569 ∈ P := S2 1749569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1749569 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 1749569 g1749569 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1749569 g1749569 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 109444) h  -- d = 109444: 13^2 | 337+1
    rw [show (2:ℕ) ^ 109444 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 35 * 2 ^ 44 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 35 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9193297 : 9193297 ∈ P := S2 9193297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9193297 (by norm_num))
    have g148279 : 148279 ∈ P := S1 148279 (by norm_num) (by norm_num) (hnz (by norm_num)) 9193297 g9193297 (by norm_num)
    have g337 : 337 ∈ P := S1 337 (by norm_num) (by norm_num) (hnz (by norm_num)) 148279 g148279 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 337 g337 (by norm_num)

theorem ga489d31_c8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({109468, 109948, 110716, 110764, 110788, 111052, 111164} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 109468) h  -- d = 109468: 17^2 | 17077009+1
    rw [show (2:ℕ) ^ 109468 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 35 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 35 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17077009 : 17077009 ∈ P := S2 17077009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17077009 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 17077009 g17077009 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 109948) h  -- d = 109948: 17 | 2^109948+1, 952883+1
    rw [show (2:ℕ) ^ 109948 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 37 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 37 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5717297 : 5717297 ∈ P := S2 5717297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5717297 (by norm_num))
    have g952883 : 952883 ∈ P := S1 952883 (by norm_num) (by norm_num) (hnz (by norm_num)) 5717297 g5717297 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 952883 g952883 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 110716) h  -- d = 110716: 7^2 | 293+1
    rw [show (2:ℕ) ^ 110716 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 41 * 2 ^ 116 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 41 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11957329 : 11957329 ∈ P := S2 11957329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11957329 (by norm_num))
    have g293 : 293 ∈ P := S1 293 (by norm_num) (by norm_num) (hnz (by norm_num)) 11957329 g11957329 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 293 g293 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 110764) h  -- d = 110764: 7^2 | 443057+1
    rw [show (2:ℕ) ^ 110764 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 41 * 2 ^ 164 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 41 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g443057 : 443057 ∈ P := S2 443057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 443057 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 443057 g443057 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 110788) h  -- d = 110788: 5 | 1772609+1, 30577489+1
    rw [show (2:ℕ) ^ 110788 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 41 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 41 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1772609 : 1772609 ∈ P := S2 1772609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1772609 (by norm_num))
    have g30577489 : 30577489 ∈ P := S2 30577489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30577489 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1772609 g1772609 30577489 g30577489 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 111052) h  -- d = 111052: 5^2 | 2665249+1
    rw [show (2:ℕ) ^ 111052 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 43 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 43 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2665249 : 2665249 ∈ P := S2 2665249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2665249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2665249 g2665249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 111164) h  -- d = 111164: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 111164 = ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 43 * 2 ^ 164 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 2 * (2 ^ 200) ^ 43 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g889313 : 889313 ∈ P := S2 889313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 889313 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 889313 g889313 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 889313 g889313 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)

theorem ga489d31_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ (({80356, 80404, 80692, 80804, 81188, 81476, 81644, 81772, 81908, 81916, 82036, 82052, 82396, 82508, 82636, 82652, 82868, 82924, 82972, 82996, 83036, 83092, 83332, 83684, 83756} : Finset ℕ) ∪
      ({84052, 84076, 84236, 84268, 84356, 84652, 84748, 85132, 85588, 85676, 85732, 86012, 86308, 86908, 86948, 87004, 87452, 87844, 87988, 88012, 88204, 88292, 88588, 88988, 89356} : Finset ℕ) ∪
      ({89396, 89476, 89588, 89876, 89932, 90124, 90284, 90484, 90556, 90884, 91108, 91244, 91492, 91508, 91964, 92012, 92084, 92116, 92284, 92564, 92668, 92788, 92812, 92852, 92908} : Finset ℕ) ∪
      ({93076, 93292, 93308, 93356, 93788, 93988, 94196, 94324, 94372, 94396, 94532, 94708, 94972, 95092, 95252, 95308, 95324, 95428, 95596, 95716, 95972, 96028, 96172, 96388, 96412} : Finset ℕ) ∪
      ({96532, 96788, 96812, 96988, 97004, 97268, 97364, 97516, 97652, 97676, 97684, 97756, 97876, 97892, 97996, 98036, 98108, 98284, 98732, 98764, 98788, 98996, 99196, 99364, 99388} : Finset ℕ) ∪
      ({99404, 99436, 99508, 99532, 100084, 100124, 100348, 100388, 101212, 101404, 101428, 101468, 101636, 101644, 101692, 101756, 101788, 101812, 101852, 101876, 102332, 102412, 102532, 102572, 102628} : Finset ℕ) ∪
      ({102692, 102932, 102964, 103076, 103204, 103468, 103556, 103652, 103676, 103756, 103772, 103828, 103916, 103924, 103988, 104116, 104212, 104644, 104812, 104836, 104996, 105172, 105244, 105284, 105724} : Finset ℕ) ∪
      ({105836, 105956, 105988, 106052, 106228, 106588, 106748, 106868, 106892, 106924, 107204, 107356, 107572, 107788, 107836, 108068, 108236, 108268, 108436, 108716, 109132, 109196, 109292, 109348, 109444} : Finset ℕ) ∪
      ({109468, 109948, 110716, 110764, 110788, 111052, 111164} : Finset ℕ)),
      m % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · exact ga489d31_c0 hP h3P E d h
  · exact ga489d31_c1 hP h3P E d h
  · exact ga489d31_c2 hP h3P E d h
  · exact ga489d31_c3 hP h3P E d h
  · exact ga489d31_c4 hP h3P E d h
  · exact ga489d31_c5 hP h3P E d h
  · exact ga489d31_c6 hP h3P E d h
  · exact ga489d31_c7 hP h3P E d h
  · exact ga489d31_c8 hP h3P E d h

-- Section 2. The step.
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have t1 := ga489d31_sieve hP h3P E
  rw [ha] at t1
  have hsub : ∀ k ∈ ({20089, 20101, 20173, 20201, 20297, 20369, 20411, 20443, 20477, 20479, 20509, 20513, 20599, 20627, 20659, 20663, 20717, 20731, 20743, 20749, 20759, 20773, 20833, 20921, 20939, 21013, 21019, 21059, 21067, 21089, 21163, 21187, 21283, 21397, 21419, 21433, 21503, 21577, 21727, 21737} ∪
      {21751, 21863, 21961, 21997, 22003, 22051, 22073, 22147, 22247, 22339, 22349, 22369, 22397, 22469, 22483, 22531, 22571, 22621, 22639, 22721, 22777, 22811, 22873, 22877, 22991, 23003, 23021, 23029, 23071, 23141, 23167, 23197, 23203, 23213, 23227, 23269, 23323, 23327, 23339, 23447} ∪
      {23497, 23549, 23581, 23593, 23599, 23633, 23677, 23743, 23773, 23813, 23827, 23831, 23857, 23899, 23929, 23993, 24007, 24043, 24097, 24103, 24133, 24197, 24203, 24247, 24251, 24317, 24341, 24379, 24413, 24419, 24421, 24439, 24469, 24473, 24499, 24509, 24527, 24571, 24683, 24691} ∪
      {24697, 24749, 24799, 24841, 24847, 24851, 24859, 24877, 24883, 25021, 25031, 25087, 25097, 25303, 25351, 25357, 25367, 25409, 25411, 25423, 25439, 25447, 25453, 25463, 25469, 25583, 25603, 25633, 25643, 25657, 25673, 25733, 25741, 25769, 25801, 25867, 25889, 25913, 25919, 25939} ∪
      {25943, 25957, 25979, 25981, 25997, 26029, 26053, 26161, 26203, 26209, 26249, 26293, 26311, 26321, 26431, 26459, 26489, 26497, 26513, 26557, 26647, 26687, 26717, 26723, 26731, 26801, 26839, 26893, 26947, 26959, 27017, 27059, 27067, 27109, 27179, 27283, 27299, 27323, 27337, 27361} ∪
      {27367, 27487, 27679, 27691, 27697, 27763, 27791} : Finset ℕ),
      4 * k ∈ (({80356, 80404, 80692, 80804, 81188, 81476, 81644, 81772, 81908, 81916, 82036, 82052, 82396, 82508, 82636, 82652, 82868, 82924, 82972, 82996, 83036, 83092, 83332, 83684, 83756} : Finset ℕ) ∪
      ({84052, 84076, 84236, 84268, 84356, 84652, 84748, 85132, 85588, 85676, 85732, 86012, 86308, 86908, 86948, 87004, 87452, 87844, 87988, 88012, 88204, 88292, 88588, 88988, 89356} : Finset ℕ) ∪
      ({89396, 89476, 89588, 89876, 89932, 90124, 90284, 90484, 90556, 90884, 91108, 91244, 91492, 91508, 91964, 92012, 92084, 92116, 92284, 92564, 92668, 92788, 92812, 92852, 92908} : Finset ℕ) ∪
      ({93076, 93292, 93308, 93356, 93788, 93988, 94196, 94324, 94372, 94396, 94532, 94708, 94972, 95092, 95252, 95308, 95324, 95428, 95596, 95716, 95972, 96028, 96172, 96388, 96412} : Finset ℕ) ∪
      ({96532, 96788, 96812, 96988, 97004, 97268, 97364, 97516, 97652, 97676, 97684, 97756, 97876, 97892, 97996, 98036, 98108, 98284, 98732, 98764, 98788, 98996, 99196, 99364, 99388} : Finset ℕ) ∪
      ({99404, 99436, 99508, 99532, 100084, 100124, 100348, 100388, 101212, 101404, 101428, 101468, 101636, 101644, 101692, 101756, 101788, 101812, 101852, 101876, 102332, 102412, 102532, 102572, 102628} : Finset ℕ) ∪
      ({102692, 102932, 102964, 103076, 103204, 103468, 103556, 103652, 103676, 103756, 103772, 103828, 103916, 103924, 103988, 104116, 104212, 104644, 104812, 104836, 104996, 105172, 105244, 105284, 105724} : Finset ℕ) ∪
      ({105836, 105956, 105988, 106052, 106228, 106588, 106748, 106868, 106892, 106924, 107204, 107356, 107572, 107788, 107836, 108068, 108236, 108268, 108436, 108716, 109132, 109196, 109292, 109348, 109444} : Finset ℕ) ∪
      ({109468, 109948, 110716, 110764, 110788, 111052, 111164} : Finset ℕ)) := by decide +kernel
  have hK : ∀ k ∈ ({20089, 20101, 20173, 20201, 20297, 20369, 20411, 20443, 20477, 20479, 20509, 20513, 20599, 20627, 20659, 20663, 20717, 20731, 20743, 20749, 20759, 20773, 20833, 20921, 20939, 21013, 21019, 21059, 21067, 21089, 21163, 21187, 21283, 21397, 21419, 21433, 21503, 21577, 21727, 21737} ∪
      {21751, 21863, 21961, 21997, 22003, 22051, 22073, 22147, 22247, 22339, 22349, 22369, 22397, 22469, 22483, 22531, 22571, 22621, 22639, 22721, 22777, 22811, 22873, 22877, 22991, 23003, 23021, 23029, 23071, 23141, 23167, 23197, 23203, 23213, 23227, 23269, 23323, 23327, 23339, 23447} ∪
      {23497, 23549, 23581, 23593, 23599, 23633, 23677, 23743, 23773, 23813, 23827, 23831, 23857, 23899, 23929, 23993, 24007, 24043, 24097, 24103, 24133, 24197, 24203, 24247, 24251, 24317, 24341, 24379, 24413, 24419, 24421, 24439, 24469, 24473, 24499, 24509, 24527, 24571, 24683, 24691} ∪
      {24697, 24749, 24799, 24841, 24847, 24851, 24859, 24877, 24883, 25021, 25031, 25087, 25097, 25303, 25351, 25357, 25367, 25409, 25411, 25423, 25439, 25447, 25453, 25463, 25469, 25583, 25603, 25633, 25643, 25657, 25673, 25733, 25741, 25769, 25801, 25867, 25889, 25913, 25919, 25939} ∪
      {25943, 25957, 25979, 25981, 25997, 26029, 26053, 26161, 26203, 26209, 26249, 26293, 26311, 26321, 26431, 26459, 26489, 26497, 26513, 26557, 26647, 26687, 26717, 26723, 26731, 26801, 26839, 26893, 26947, 26959, 27017, 27059, 27067, 27109, 27179, 27283, 27299, 27323, 27337, 27361} ∪
      {27367, 27487, 27679, 27691, 27697, 27763, 27791} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k := fun k hk => by
    have := t1 _ (hsub k hk)
    rwa [show 2 * (4 * k) = 8 * k by ring] at this
  by_cases hc : padicValNat 2 n % 808 = 404
  · exact (h1 n h hiff he b2 b3 hf hc hK b5 b7 b8).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 hf hc hK b5 b7 b8).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
