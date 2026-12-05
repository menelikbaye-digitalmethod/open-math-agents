import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R2.H2.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R2.H2.R1
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 19, a = padicValNat 2 n is odd, a >= 269, and a avoids the classes excluded there)
-- by whether a = padicValNat 2 n is an odd multiple of 409 (the smallest class d = 1 mod 2 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^19 + 1) prod (p + 1) = 2^(a+1) 3^19 prod p over the simple primes p.
-- Since a = 1 mod 2, only classes d = 1 mod 2 matter. The new classes d = 1k beyond the parent's range
-- 400 are listed as k in the hypotheses below (a mod 2k <> 1k).
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   z322_sieve: a is no odd multiple of any of 155 new values d = 1 mod 2, 2477 <= d <= 4783,
--   none of them an odd multiple of a class d <= 400 excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^19 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in a prime with two sources (118), a square dividing some p+1 (37).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the new classes give every k listed (checked by decide +kernel), then the case split.
--
-- H1 (OPEN): a mod 818 = 409.   H2 (OPEN): a mod 818 <> 409.
-- Both keep all parent conditions except the parent's list of k (classes 1k up to 2447), which is dropped
-- to make room: those classes follow from the other conditions by the parent file's sieve (x63_sieve),
-- so a proof of H1 or H2 can recover them with no hypothesis. The new classes below are disjoint from them.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1 hiding H1 H2 main

-- H1: a is bounded when a mod 818 = 409.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 2 = 1 →
    269 ≤ padicValNat 2 n →
    ¬ 9 ∣ padicValNat 2 n →
    (3 ∣ padicValNat 2 n → 807 ≤ padicValNat 2 n) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 818 = 409 →
    (∀ k ∈ ({2477, 2503, 2517, 2543, 2549, 2551, 2571, 2579, 2589, 2593, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2721, 2741, 2753, 2767, 2819, 2837, 2851, 2903, 2927, 2939, 2949, 2953, 2957, 2969, 2999, 3037, 3061, 3067, 3089, 3093, 3121, 3137} ∪
      {3167, 3169, 3187, 3189, 3191, 3203, 3209, 3217, 3221, 3253, 3261, 3273, 3307, 3323, 3329, 3331, 3347, 3361, 3369, 3371, 3373, 3389, 3407, 3413, 3449, 3457, 3489, 3491, 3511, 3533, 3547, 3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673, 3677} ∪
      {3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923, 3929, 3947, 3963, 3967, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4099, 4111, 4139, 4143, 4157, 4177, 4201, 4229, 4259, 4269, 4271, 4273} ∪
      {4287, 4327, 4349, 4357, 4373, 4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663, 4673, 4679, 4703, 4723, 4729, 4733, 4749, 4783} : Finset ℕ),
      padicValNat 2 n % (2 * k) ≠ 1 * k) →
    padicValNat 2 n % 802 ≠ 401 →
    (∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n →
      q ∈ ({3, 269, 347, 353, 383} : Finset ℕ) ∨ 401 ≤ q) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 13) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) →
    (∀ p : ℕ, p.Prime → p < 150 → p ∣ n → p ∈ ({2, 3, 5, 7, 11, 13, 17, 23, 31, 47, 53, 67, 71, 101, 107, 127, 131} : Finset ℕ)) →
    ¬ (67 ∣ n ∧ 101 ∣ n) →
    ¬ 47 ∣ n →
    53 ∣ n →
    (71 ∣ n ∨ (107 ∣ n ∧ 127 ∣ n)) →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 818 <> 409.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 2 = 1 →
    269 ≤ padicValNat 2 n →
    ¬ 9 ∣ padicValNat 2 n →
    (3 ∣ padicValNat 2 n → 807 ≤ padicValNat 2 n) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 818 ≠ 409 →
    (∀ k ∈ ({2477, 2503, 2517, 2543, 2549, 2551, 2571, 2579, 2589, 2593, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2721, 2741, 2753, 2767, 2819, 2837, 2851, 2903, 2927, 2939, 2949, 2953, 2957, 2969, 2999, 3037, 3061, 3067, 3089, 3093, 3121, 3137} ∪
      {3167, 3169, 3187, 3189, 3191, 3203, 3209, 3217, 3221, 3253, 3261, 3273, 3307, 3323, 3329, 3331, 3347, 3361, 3369, 3371, 3373, 3389, 3407, 3413, 3449, 3457, 3489, 3491, 3511, 3533, 3547, 3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673, 3677} ∪
      {3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923, 3929, 3947, 3963, 3967, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4099, 4111, 4139, 4143, 4157, 4177, 4201, 4229, 4259, 4269, 4271, 4273} ∪
      {4287, 4327, 4349, 4357, 4373, 4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663, 4673, 4679, 4703, 4723, 4729, 4733, 4749, 4783} : Finset ℕ),
      padicValNat 2 n % (2 * k) ≠ 1 * k) →
    padicValNat 2 n % 802 ≠ 401 →
    (∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n →
      q ∈ ({3, 269, 347, 353, 383} : Finset ℕ) ∨ 401 ≤ q) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 13) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) →
    (∀ p : ℕ, p.Prime → p < 150 → p ∣ n → p ∈ ({2, 3, 5, 7, 11, 13, 17, 23, 31, 47, 53, 67, 71, 101, 107, 127, 131} : Finset ℕ)) →
    ¬ (67 ∣ n ∧ 101 ∣ n) →
    ¬ 47 ∣ n →
    53 ∣ n →
    (71 ∣ n ∨ (107 ∣ n ∧ 127 ∣ n)) →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem z322_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({2477, 2503, 2517, 2543, 2549, 2551, 2571, 2579, 2589, 2593, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2721, 2741, 2753, 2767, 2819, 2837, 2851} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2477) h  -- d = 2477: 5 | 1789+1, 269+1
    rw [show (2:ℕ) ^ 2477 = (2 ^ 200) ^ 12 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g64403 : 64403 ∈ P := S2 64403 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 64403 (by norm_num))
    have g1789 : 1789 ∈ P := S1 1789 (by norm_num) (by norm_num) (hnz (by norm_num)) 64403 g64403 (by norm_num)
    have g118897 : 118897 ∈ P := S2 118897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 118897 (by norm_num))
    have g269 : 269 ∈ P := S1 269 (by norm_num) (by norm_num) (hnz (by norm_num)) 118897 g118897 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1789 g1789 269 g269 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2503) h  -- d = 2503: 23 | 2851+1, 1884481+1
    rw [show (2:ℕ) ^ 2503 = (2 ^ 200) ^ 12 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g33920657 : 33920657 ∈ P := S2 33920657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33920657 (by norm_num))
    have g1884481 : 1884481 ∈ P := S1 1884481 (by norm_num) (by norm_num) (hnz (by norm_num)) 33920657 g33920657 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 1884481 g1884481 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2517) h  -- d = 2517: 5 | 3181489+1, 389+1
    rw [show (2:ℕ) ^ 2517 = (2 ^ 200) ^ 12 * 2 ^ 117 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 117 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3181489 : 3181489 ∈ P := S2 3181489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3181489 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3181489 g3181489 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2543) h  -- d = 2543: 5 | 1464769+1, 389+1
    rw [show (2:ℕ) ^ 2543 = (2 ^ 200) ^ 12 * 2 ^ 143 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 143 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1464769 : 1464769 ∈ P := S2 1464769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1464769 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1464769 g1464769 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2549) h  -- d = 2549: 5^2 | 5099+1
    rw [show (2:ℕ) ^ 2549 = (2 ^ 200) ^ 12 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 149 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5099 : 5099 ∈ P := S2 5099 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5099 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5099 g5099 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2551) h  -- d = 2551: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 2551 = (2 ^ 200) ^ 12 * 2 ^ 151 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 151 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15307 : 15307 ∈ P := S2 15307 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15307 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 15307 g15307 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2571) h  -- d = 2571: 5^2 | 2749+1
    rw [show (2:ℕ) ^ 2571 = (2 ^ 200) ^ 12 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 171 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g714739 : 714739 ∈ P := S2 714739 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 714739 (by norm_num))
    have g2749 : 2749 ∈ P := S1 2749 (by norm_num) (by norm_num) (hnz (by norm_num)) 714739 g714739 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2749 g2749 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2579) h  -- d = 2579: 5 | 389+1, 29+1
    rw [show (2:ℕ) ^ 2579 = (2 ^ 200) ^ 12 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 179 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g14891147 : 14891147 ∈ P := S2 14891147 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14891147 (by norm_num))
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 14891147 g14891147 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2589) h  -- d = 2589: 5 | 5179+1, 389+1
    rw [show (2:ℕ) ^ 2589 = (2 ^ 200) ^ 12 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 189 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5179 : 5179 ∈ P := S2 5179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5179 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5179 g5179 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2593) h  -- d = 2593: 5 | 1069+1, 389+1
    rw [show (2:ℕ) ^ 2593 = (2 ^ 200) ^ 12 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8821387 : 8821387 ∈ P := S2 8821387 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8821387 (by norm_num))
    have g1069 : 1069 ∈ P := S1 1069 (by norm_num) (by norm_num) (hnz (by norm_num)) 8821387 g8821387 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1069 g1069 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2609) h  -- d = 2609: 7^2 | 20873+1
    rw [show (2:ℕ) ^ 2609 = (2 ^ 200) ^ 13 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20873 : 20873 ∈ P := S2 20873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20873 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 20873 g20873 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2647) h  -- d = 2647: 11 | 8110409+1, 131+1
    rw [show (2:ℕ) ^ 2647 = (2 ^ 200) ^ 13 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 47 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8110409 : 8110409 ∈ P := S2 8110409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8110409 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 8110409 g8110409 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2689) h  -- d = 2689: 7^2 | 523907+1
    rw [show (2:ℕ) ^ 2689 = (2 ^ 200) ^ 13 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 89 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6286883 : 6286883 ∈ P := S2 6286883 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6286883 (by norm_num))
    have g523907 : 523907 ∈ P := S1 523907 (by norm_num) (by norm_num) (hnz (by norm_num)) 6286883 g6286883 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 523907 g523907 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2693) h  -- d = 2693: 389 | 70019+1, 101917+1
    rw [show (2:ℕ) ^ 2693 = (2 ^ 200) ^ 13 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g70019 : 70019 ∈ P := S2 70019 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 70019 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 70019 g70019 101917 g101917 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2699) h  -- d = 2699: 5 | 1039+1, 389+1
    rw [show (2:ℕ) ^ 2699 = (2 ^ 200) ^ 13 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g469627 : 469627 ∈ P := S2 469627 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 469627 (by norm_num))
    have g1039 : 1039 ∈ P := S1 1039 (by norm_num) (by norm_num) (hnz (by norm_num)) 469627 g469627 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1039 g1039 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2707) h  -- d = 2707: 19^2 | 7219+1
    rw [show (2:ℕ) ^ 2707 = (2 ^ 200) ^ 13 * 2 ^ 107 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 107 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43313 : 43313 ∈ P := S2 43313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43313 (by norm_num))
    have g7219 : 7219 ∈ P := S1 7219 (by norm_num) (by norm_num) (hnz (by norm_num)) 43313 g43313 (by norm_num)
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 7219 g7219 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2711) h  -- d = 2711: 7^2 | 16267+1
    rw [show (2:ℕ) ^ 2711 = (2 ^ 200) ^ 13 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 111 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16267 : 16267 ∈ P := S2 16267 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16267 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 16267 g16267 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2719) h  -- d = 2719: 23 | 174017+1, 2851+1
    rw [show (2:ℕ) ^ 2719 = (2 ^ 200) ^ 13 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 119 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g174017 : 174017 ∈ P := S2 174017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 174017 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 174017 g174017 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2721) h  -- d = 2721: 7 | 6803+1, 13+1
    rw [show (2:ℕ) ^ 2721 = (2 ^ 200) ^ 13 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 121 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27211 : 27211 ∈ P := S2 27211 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27211 (by norm_num))
    have g6803 : 6803 ∈ P := S1 6803 (by norm_num) (by norm_num) (hnz (by norm_num)) 27211 g27211 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 6803 g6803 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2741) h  -- d = 2741: 5 | 49339+1, 389+1
    rw [show (2:ℕ) ^ 2741 = (2 ^ 200) ^ 13 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g49339 : 49339 ∈ P := S2 49339 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 49339 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 49339 g49339 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2753) h  -- d = 2753: 23 | 2851+1, 4783+1
    rw [show (2:ℕ) ^ 2753 = (2 ^ 200) ^ 13 * 2 ^ 153 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 153 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g947033 : 947033 ∈ P := S2 947033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 947033 (by norm_num))
    have g4783 : 4783 ∈ P := S1 4783 (by norm_num) (by norm_num) (hnz (by norm_num)) 947033 g947033 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 4783 g4783 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2767) h  -- d = 2767: 5 | 389+1, 79+1
    rw [show (2:ℕ) ^ 2767 = (2 ^ 200) ^ 13 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g44273 : 44273 ∈ P := S2 44273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44273 (by norm_num))
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 44273 g44273 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2819) h  -- d = 2819: 5 | 2542739+1, 42379+1
    rw [show (2:ℕ) ^ 2819 = (2 ^ 200) ^ 14 * 2 ^ 19 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 19 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2542739 : 2542739 ∈ P := S2 2542739 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2542739 (by norm_num))
    have g42379 : 42379 ∈ P := S1 42379 (by norm_num) (by norm_num) (hnz (by norm_num)) 2542739 g2542739 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2542739 g2542739 42379 g42379 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2837) h  -- d = 2837: 5 | 389+1, 3709+1
    rw [show (2:ℕ) ^ 2837 = (2 ^ 200) ^ 14 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 37 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g2269601 : 2269601 ∈ P := S2 2269601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2269601 (by norm_num))
    have g7417 : 7417 ∈ P := S1 7417 (by norm_num) (by norm_num) (hnz (by norm_num)) 2269601 g2269601 (by norm_num)
    have g3709 : 3709 ∈ P := S1 3709 (by norm_num) (by norm_num) (hnz (by norm_num)) 7417 g7417 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 3709 g3709 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2851) h  -- d = 2851: 7 | 17107+1, 13+1
    rw [show (2:ℕ) ^ 2851 = (2 ^ 200) ^ 14 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17107 : 17107 ∈ P := S2 17107 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17107 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 17107 g17107 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 17107 g17107 13 g13 (by norm_num) (by norm_num)) (by norm_num)

theorem z322_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({2903, 2927, 2939, 2949, 2953, 2957, 2969, 2999, 3037, 3061, 3067, 3089, 3093, 3121, 3137, 3167, 3169, 3187, 3189, 3191, 3203, 3209, 3217, 3221, 3253} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2903) h  -- d = 2903: 5 | 17419+1, 365779+1
    rw [show (2:ℕ) ^ 2903 = (2 ^ 200) ^ 14 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17419 : 17419 ∈ P := S2 17419 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17419 (by norm_num))
    have g365779 : 365779 ∈ P := S2 365779 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 365779 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 17419 g17419 365779 g365779 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2927) h  -- d = 2927: 31 | 2851+1, 1301+1
    rw [show (2:ℕ) ^ 2927 = (2 ^ 200) ^ 14 * 2 ^ 127 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 127 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g23417 : 23417 ∈ P := S2 23417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23417 (by norm_num))
    have g1301 : 1301 ∈ P := S1 1301 (by norm_num) (by norm_num) (hnz (by norm_num)) 23417 g23417 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 1301 g1301 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2939) h  -- d = 2939: 5^2 | 94049+1
    rw [show (2:ℕ) ^ 2939 = (2 ^ 200) ^ 14 * 2 ^ 139 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 139 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g94049 : 94049 ∈ P := S2 94049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 94049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 94049 g94049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2949) h  -- d = 2949: 5 | 389+1, 229+1
    rw [show (2:ℕ) ^ 2949 = (2 ^ 200) ^ 14 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 149 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g1368337 : 1368337 ∈ P := S2 1368337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1368337 (by norm_num))
    have g8243 : 8243 ∈ P := S1 8243 (by norm_num) (by norm_num) (hnz (by norm_num)) 1368337 g1368337 (by norm_num)
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 8243 g8243 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2953) h  -- d = 2953: 5 | 59+1, 117119+1
    rw [show (2:ℕ) ^ 2953 = (2 ^ 200) ^ 14 * 2 ^ 153 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 153 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13820041 : 13820041 ∈ P := S2 13820041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13820041 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 13820041 g13820041 (by norm_num)
    have g117119 : 117119 ∈ P := S1 117119 (by norm_num) (by norm_num) (hnz (by norm_num)) 13820041 g13820041 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 117119 g117119 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2957) h  -- d = 2957: 5 | 70969+1, 389+1
    rw [show (2:ℕ) ^ 2957 = (2 ^ 200) ^ 14 * 2 ^ 157 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 157 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g70969 : 70969 ∈ P := S2 70969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 70969 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 70969 g70969 389 g389 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3037) h  -- d = 3037: 7 | 48593+1, 2599673+1
    rw [show (2:ℕ) ^ 3037 = (2 ^ 200) ^ 15 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 37 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g48593 : 48593 ∈ P := S2 48593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48593 (by norm_num))
    have g2599673 : 2599673 ∈ P := S2 2599673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2599673 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 48593 g48593 2599673 g2599673 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3061) h  -- d = 3061: 5 | 9839+1, 389+1
    rw [show (2:ℕ) ^ 3061 = (2 ^ 200) ^ 15 * 2 ^ 61 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 61 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g275491 : 275491 ∈ P := S2 275491 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 275491 (by norm_num))
    have g9839 : 9839 ∈ P := S1 9839 (by norm_num) (by norm_num) (hnz (by norm_num)) 275491 g275491 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 9839 g9839 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3067) h  -- d = 3067: 31 | 21395393+1, 2851+1
    rw [show (2:ℕ) ^ 3067 = (2 ^ 200) ^ 15 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 67 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21395393 : 21395393 ∈ P := S2 21395393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21395393 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 21395393 g21395393 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3089) h  -- d = 3089: 13 | 2521+1, 389+1
    rw [show (2:ℕ) ^ 3089 = (2 ^ 200) ^ 15 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 89 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2001673 : 2001673 ∈ P := S2 2001673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2001673 (by norm_num))
    have g2521 : 2521 ∈ P := S1 2521 (by norm_num) (by norm_num) (hnz (by norm_num)) 2001673 g2001673 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2521 g2521 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3093) h  -- d = 3093: 5 | 79+1, 389+1
    rw [show (2:ℕ) ^ 3093 = (2 ^ 200) ^ 15 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g773251 : 773251 ∈ P := S2 773251 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 773251 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 773251 g773251 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3121) h  -- d = 3121: 53^2 | 56179+1
    rw [show (2:ℕ) ^ 3121 = (2 ^ 200) ^ 15 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 121 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g56179 : 56179 ∈ P := S2 56179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 56179 (by norm_num))
    exact S6 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 56179 g56179 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3137) h  -- d = 3137: 23 | 26582939+1, 2851+1
    rw [show (2:ℕ) ^ 3137 = (2 ^ 200) ^ 15 * 2 ^ 137 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 137 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26582939 : 26582939 ∈ P := S2 26582939 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26582939 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 26582939 g26582939 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3167) h  -- d = 3167: 5 | 1596169+1, 389+1
    rw [show (2:ℕ) ^ 3167 = (2 ^ 200) ^ 15 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1596169 : 1596169 ∈ P := S2 1596169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1596169 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1596169 g1596169 389 g389 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3209) h  -- d = 3209: 389 | 25673+1, 101917+1
    rw [show (2:ℕ) ^ 3209 = (2 ^ 200) ^ 16 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25673 : 25673 ∈ P := S2 25673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25673 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 25673 g25673 101917 g101917 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3217) h  -- d = 3217: 5 | 569+1, 389+1
    rw [show (2:ℕ) ^ 3217 = (2 ^ 200) ^ 16 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 17 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7489177 : 7489177 ∈ P := S2 7489177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7489177 (by norm_num))
    have g569 : 569 ∈ P := S1 569 (by norm_num) (by norm_num) (hnz (by norm_num)) 7489177 g7489177 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 569 g569 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3221) h  -- d = 3221: 31 | 135283+1, 2851+1
    rw [show (2:ℕ) ^ 3221 = (2 ^ 200) ^ 16 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g135283 : 135283 ∈ P := S2 135283 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 135283 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 135283 g135283 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3253) h  -- d = 3253: 5 | 7229+1, 117109+1
    rw [show (2:ℕ) ^ 3253 = (2 ^ 200) ^ 16 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 53 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g130121 : 130121 ∈ P := S2 130121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 130121 (by norm_num))
    have g7229 : 7229 ∈ P := S1 7229 (by norm_num) (by norm_num) (hnz (by norm_num)) 130121 g130121 (by norm_num)
    have g234217 : 234217 ∈ P := S2 234217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 234217 (by norm_num))
    have g117109 : 117109 ∈ P := S1 117109 (by norm_num) (by norm_num) (hnz (by norm_num)) 234217 g234217 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7229 g7229 117109 g117109 (by norm_num) (by norm_num)) (by norm_num)

theorem z322_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({3261, 3273, 3307, 3323, 3329, 3331, 3347, 3361, 3369, 3371, 3373, 3389, 3407, 3413, 3449, 3457, 3489, 3491, 3511, 3533, 3547, 3581, 3583, 3593, 3631} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3307) h  -- d = 3307: 11^2 | 19843+1
    rw [show (2:ℕ) ^ 3307 = (2 ^ 200) ^ 16 * 2 ^ 107 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 107 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19843 : 19843 ∈ P := S2 19843 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19843 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 19843 g19843 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3323) h  -- d = 3323: 7 | 3877+1, 13+1
    rw [show (2:ℕ) ^ 3323 = (2 ^ 200) ^ 16 * 2 ^ 123 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 123 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g46523 : 46523 ∈ P := S2 46523 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 46523 (by norm_num))
    have g3877 : 3877 ∈ P := S1 3877 (by norm_num) (by norm_num) (hnz (by norm_num)) 46523 g46523 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3877 g3877 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3329) h  -- d = 3329: 5 | 6659+1, 389+1
    rw [show (2:ℕ) ^ 3329 = (2 ^ 200) ^ 16 * 2 ^ 129 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 129 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6659 : 6659 ∈ P := S2 6659 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6659 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6659 g6659 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3331) h  -- d = 3331: 5 | 20219+1, 389+1
    rw [show (2:ℕ) ^ 3331 = (2 ^ 200) ^ 16 * 2 ^ 131 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 131 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15609067 : 15609067 ∈ P := S2 15609067 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15609067 (by norm_num))
    have g20219 : 20219 ∈ P := S1 20219 (by norm_num) (by norm_num) (hnz (by norm_num)) 15609067 g15609067 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 20219 g20219 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3347) h  -- d = 3347: 11 | 209857+1, 131+1
    rw [show (2:ℕ) ^ 3347 = (2 ^ 200) ^ 16 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4197139 : 4197139 ∈ P := S2 4197139 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4197139 (by norm_num))
    have g209857 : 209857 ∈ P := S1 209857 (by norm_num) (by norm_num) (hnz (by norm_num)) 4197139 g4197139 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 209857 g209857 131 g131 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3371) h  -- d = 3371: 29^2 | 809041+1
    rw [show (2:ℕ) ^ 3371 = (2 ^ 200) ^ 16 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 171 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1618081 : 1618081 ∈ P := S2 1618081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1618081 (by norm_num))
    have g809041 : 809041 ∈ P := S1 809041 (by norm_num) (by norm_num) (hnz (by norm_num)) 1618081 g1618081 (by norm_num)
    exact S6 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 809041 g809041 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3373) h  -- d = 3373: 7 | 181+1, 2059217+1
    rw [show (2:ℕ) ^ 3373 = (2 ^ 200) ^ 16 * 2 ^ 173 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 173 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g647617 : 647617 ∈ P := S2 647617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 647617 (by norm_num))
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 647617 g647617 (by norm_num)
    have g8236867 : 8236867 ∈ P := S2 8236867 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8236867 (by norm_num))
    have g2059217 : 2059217 ∈ P := S1 2059217 (by norm_num) (by norm_num) (hnz (by norm_num)) 8236867 g8236867 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 2059217 g2059217 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3389) h  -- d = 3389: 7^2 | 2365523+1
    rw [show (2:ℕ) ^ 3389 = (2 ^ 200) ^ 16 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 189 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2365523 : 2365523 ∈ P := S2 2365523 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2365523 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2365523 g2365523 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3407) h  -- d = 3407: 31 | 2851+1, 130261+1
    rw [show (2:ℕ) ^ 3407 = (2 ^ 200) ^ 17 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 7 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g7815659 : 7815659 ∈ P := S2 7815659 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7815659 (by norm_num))
    have g130261 : 130261 ∈ P := S1 130261 (by norm_num) (by norm_num) (hnz (by norm_num)) 7815659 g7815659 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 130261 g130261 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3413) h  -- d = 3413: 5 | 569+1, 389+1
    rw [show (2:ℕ) ^ 3413 = (2 ^ 200) ^ 17 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 13 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6827 : 6827 ∈ P := S2 6827 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6827 (by norm_num))
    have g569 : 569 ∈ P := S1 569 (by norm_num) (by norm_num) (hnz (by norm_num)) 6827 g6827 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 569 g569 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3449) h  -- d = 3449: 5^2 | 6899+1
    rw [show (2:ℕ) ^ 3449 = (2 ^ 200) ^ 17 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 49 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6899 : 6899 ∈ P := S2 6899 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6899 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6899 g6899 (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3491) h  -- d = 3491: 7^2 | 97+1
    rw [show (2:ℕ) ^ 3491 = (2 ^ 200) ^ 17 * 2 ^ 91 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 91 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20947 : 20947 ∈ P := S2 20947 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20947 (by norm_num))
    have g5237 : 5237 ∈ P := S1 5237 (by norm_num) (by norm_num) (hnz (by norm_num)) 20947 g20947 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 5237 g5237 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3511) h  -- d = 3511: 5 | 1537819+1, 389+1
    rw [show (2:ℕ) ^ 3511 = (2 ^ 200) ^ 17 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 111 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1537819 : 1537819 ∈ P := S2 1537819 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1537819 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1537819 g1537819 389 g389 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3581) h  -- d = 3581: 23 | 23462713+1, 2851+1
    rw [show (2:ℕ) ^ 3581 = (2 ^ 200) ^ 17 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 181 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23462713 : 23462713 ∈ P := S2 23462713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23462713 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 23462713 g23462713 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3583) h  -- d = 3583: 5^2 | 21499+1
    rw [show (2:ℕ) ^ 3583 = (2 ^ 200) ^ 17 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 183 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21499 : 21499 ∈ P := S2 21499 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21499 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 21499 g21499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3593) h  -- d = 3593: 5^2 | 599+1
    rw [show (2:ℕ) ^ 3593 = (2 ^ 200) ^ 17 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7187 : 7187 ∈ P := S2 7187 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7187 (by norm_num))
    have g599 : 599 ∈ P := S1 599 (by norm_num) (by norm_num) (hnz (by norm_num)) 7187 g7187 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 599 g599 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3631) h  -- d = 3631: 7 | 13+1, 419+1
    rw [show (2:ℕ) ^ 3631 = (2 ^ 200) ^ 18 * 2 ^ 31 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 31 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21787 : 21787 ∈ P := S2 21787 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21787 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 21787 g21787 (by norm_num)
    have g419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 21787 g21787 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 419 g419 (by norm_num) (by norm_num)) (by norm_num)

theorem z322_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({3643, 3659, 3671, 3673, 3677, 3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923, 3929, 3947, 3963, 3967, 3989, 4001} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3643) h  -- d = 3643: 5 | 389+1, 21859+1
    rw [show (2:ℕ) ^ 3643 = (2 ^ 200) ^ 18 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 43 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g87433 : 87433 ∈ P := S2 87433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 87433 (by norm_num))
    have g43717 : 43717 ∈ P := S1 43717 (by norm_num) (by norm_num) (hnz (by norm_num)) 87433 g87433 (by norm_num)
    have g21859 : 21859 ∈ P := S1 21859 (by norm_num) (by norm_num) (hnz (by norm_num)) 43717 g43717 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 21859 g21859 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3659) h  -- d = 3659: 23 | 2851+1, 137+1
    rw [show (2:ℕ) ^ 3659 = (2 ^ 200) ^ 18 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 59 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g3183331 : 3183331 ∈ P := S2 3183331 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3183331 (by norm_num))
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 3183331 g3183331 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3671) h  -- d = 3671: 23 | 1989683+1, 2851+1
    rw [show (2:ℕ) ^ 3671 = (2 ^ 200) ^ 18 * 2 ^ 71 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 71 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1989683 : 1989683 ∈ P := S2 1989683 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1989683 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 1989683 g1989683 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3673) h  -- d = 3673: 5 | 19+1, 389+1
    rw [show (2:ℕ) ^ 3673 = (2 ^ 200) ^ 18 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 73 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g440761 : 440761 ∈ P := S2 440761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 440761 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 440761 g440761 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3677) h  -- d = 3677: 31 | 95603+1, 2851+1
    rw [show (2:ℕ) ^ 3677 = (2 ^ 200) ^ 18 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g95603 : 95603 ∈ P := S2 95603 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 95603 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 95603 g95603 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3691) h  -- d = 3691: 7^2 | 22147+1
    rw [show (2:ℕ) ^ 3691 = (2 ^ 200) ^ 18 * 2 ^ 91 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 91 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22147 : 22147 ∈ P := S2 22147 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22147 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 22147 g22147 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3709) h  -- d = 3709: 7^2 | 3538387+1
    rw [show (2:ℕ) ^ 3709 = (2 ^ 200) ^ 18 * 2 ^ 109 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 109 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3538387 : 3538387 ∈ P := S2 3538387 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3538387 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3538387 g3538387 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3727) h  -- d = 3727: 5 | 797579+1, 389+1
    rw [show (2:ℕ) ^ 3727 = (2 ^ 200) ^ 18 * 2 ^ 127 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 127 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g797579 : 797579 ∈ P := S2 797579 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 797579 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 797579 g797579 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3761) h  -- d = 3761: 5 | 30089+1, 19+1
    rw [show (2:ℕ) ^ 3761 = (2 ^ 200) ^ 18 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 161 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30089 : 30089 ∈ P := S2 30089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30089 (by norm_num))
    have g7523 : 7523 ∈ P := S2 7523 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7523 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 7523 g7523 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 30089 g30089 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3769) h  -- d = 3769: 5^2 | 349+1
    rw [show (2:ℕ) ^ 3769 = (2 ^ 200) ^ 18 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g37691 : 37691 ∈ P := S2 37691 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37691 (by norm_num))
    have g349 : 349 ∈ P := S1 349 (by norm_num) (by norm_num) (hnz (by norm_num)) 37691 g37691 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 349 g349 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3803) h  -- d = 3803: 5^2 | 16794049+1
    rw [show (2:ℕ) ^ 3803 = (2 ^ 200) ^ 19 * 2 ^ 3 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 3 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16794049 : 16794049 ∈ P := S2 16794049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16794049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 16794049 g16794049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3821) h  -- d = 3821: 7^2 | 7643+1
    rw [show (2:ℕ) ^ 3821 = (2 ^ 200) ^ 19 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7643 : 7643 ∈ P := S2 7643 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7643 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 7643 g7643 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3863) h  -- d = 3863: 5 | 25055419+1, 29+1
    rw [show (2:ℕ) ^ 3863 = (2 ^ 200) ^ 19 * 2 ^ 63 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 63 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25055419 : 25055419 ∈ P := S2 25055419 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25055419 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 25055419 g25055419 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 25055419 g25055419 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3877) h  -- d = 3877: 5 | 22308259+1, 239+1
    rw [show (2:ℕ) ^ 3877 = (2 ^ 200) ^ 19 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22308259 : 22308259 ∈ P := S2 22308259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22308259 (by norm_num))
    have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 22308259 g22308259 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 22308259 g22308259 239 g239 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3881) h  -- d = 3881: 5^2 | 499+1
    rw [show (2:ℕ) ^ 3881 = (2 ^ 200) ^ 19 * 2 ^ 81 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 81 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g69859 : 69859 ∈ P := S2 69859 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 69859 (by norm_num))
    have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 69859 g69859 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3919) h  -- d = 3919: 5 | 30967939+1, 29+1
    rw [show (2:ℕ) ^ 3919 = (2 ^ 200) ^ 19 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 119 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30967939 : 30967939 ∈ P := S2 30967939 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30967939 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 30967939 g30967939 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 30967939 g30967939 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3923) h  -- d = 3923: 13 | 467+1, 389+1
    rw [show (2:ℕ) ^ 3923 = (2 ^ 200) ^ 19 * 2 ^ 123 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 123 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10953017 : 10953017 ∈ P := S2 10953017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10953017 (by norm_num))
    have g467 : 467 ∈ P := S1 467 (by norm_num) (by norm_num) (hnz (by norm_num)) 10953017 g10953017 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 467 g467 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3929) h  -- d = 3929: 5 | 2640289+1, 264029+1
    rw [show (2:ℕ) ^ 3929 = (2 ^ 200) ^ 19 * 2 ^ 129 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 129 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2640289 : 2640289 ∈ P := S2 2640289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2640289 (by norm_num))
    have g264029 : 264029 ∈ P := S1 264029 (by norm_num) (by norm_num) (hnz (by norm_num)) 2640289 g2640289 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2640289 g2640289 264029 g264029 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3947) h  -- d = 3947: 131 | 1641953+1, 101917+1
    rw [show (2:ℕ) ^ 3947 = (2 ^ 200) ^ 19 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1641953 : 1641953 ∈ P := S2 1641953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1641953 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 1641953 g1641953 101917 g101917 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3989) h  -- d = 3989: 13 | 389+1, 181+1
    rw [show (2:ℕ) ^ 3989 = (2 ^ 200) ^ 19 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 189 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g295187 : 295187 ∈ P := S2 295187 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 295187 (by norm_num))
    have g1447 : 1447 ∈ P := S1 1447 (by norm_num) (by norm_num) (hnz (by norm_num)) 295187 g295187 (by norm_num)
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 1447 g1447 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 181 g181 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4001) h  -- d = 4001: 7^2 | 97+1
    rw [show (2:ℕ) ^ 4001 = (2 ^ 200) ^ 20 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 1 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g32009 : 32009 ∈ P := S2 32009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32009 (by norm_num))
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 32009 g32009 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)

theorem z322_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4099, 4111, 4139, 4143, 4157, 4177, 4201, 4229, 4259, 4269, 4271, 4273, 4287, 4327, 4349, 4357, 4373} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4007) h  -- d = 4007: 5 | 8751289+1, 875129+1
    rw [show (2:ℕ) ^ 4007 = (2 ^ 200) ^ 20 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 7 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8751289 : 8751289 ∈ P := S2 8751289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8751289 (by norm_num))
    have g875129 : 875129 ∈ P := S1 875129 (by norm_num) (by norm_num) (hnz (by norm_num)) 8751289 g8751289 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8751289 g8751289 875129 g875129 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4013) h  -- d = 4013: 19 | 2094787+1, 227+1
    rw [show (2:ℕ) ^ 4013 = (2 ^ 200) ^ 20 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 13 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2094787 : 2094787 ∈ P := S2 2094787 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2094787 (by norm_num))
    have g224729 : 224729 ∈ P := S2 224729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 224729 (by norm_num))
    have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 224729 g224729 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2094787 g2094787 227 g227 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4019) h  -- d = 4019: 5 | 59+1, 389+1
    rw [show (2:ℕ) ^ 4019 = (2 ^ 200) ^ 20 * 2 ^ 19 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 19 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1286081 : 1286081 ∈ P := S2 1286081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1286081 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 1286081 g1286081 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4027) h  -- d = 4027: 7^2 | 2673929+1
    rw [show (2:ℕ) ^ 4027 = (2 ^ 200) ^ 20 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 27 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2673929 : 2673929 ∈ P := S2 2673929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2673929 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2673929 g2673929 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4049) h  -- d = 4049: 7 | 72883+1, 3984217+1
    rw [show (2:ℕ) ^ 4049 = (2 ^ 200) ^ 20 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 49 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g72883 : 72883 ∈ P := S2 72883 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 72883 (by norm_num))
    have g3984217 : 3984217 ∈ P := S2 3984217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3984217 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 72883 g72883 3984217 g3984217 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4051) h  -- d = 4051: 7 | 89123+1, 13+1
    rw [show (2:ℕ) ^ 4051 = (2 ^ 200) ^ 20 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g89123 : 89123 ∈ P := S2 89123 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 89123 (by norm_num))
    have g64817 : 64817 ∈ P := S2 64817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 64817 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 64817 g64817 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 89123 g89123 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4073) h  -- d = 4073: 7^2 | 97+1
    rw [show (2:ℕ) ^ 4073 = (2 ^ 200) ^ 20 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 73 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8147 : 8147 ∈ P := S2 8147 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8147 (by norm_num))
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 8147 g8147 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4079) h  -- d = 4079: 47^2 | 16373107+1
    rw [show (2:ℕ) ^ 4079 = (2 ^ 200) ^ 20 * 2 ^ 79 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 79 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16373107 : 16373107 ∈ P := S2 16373107 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16373107 (by norm_num))
    exact S6 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 16373107 g16373107 (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4139) h  -- d = 4139: 11 | 57947+1, 439+1
    rw [show (2:ℕ) ^ 4139 = (2 ^ 200) ^ 20 * 2 ^ 139 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 139 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g57947 : 57947 ∈ P := S2 57947 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 57947 (by norm_num))
    have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 57947 g57947 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 57947 g57947 439 g439 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4143) h  -- d = 4143: 5^2 | 563449+1
    rw [show (2:ℕ) ^ 4143 = (2 ^ 200) ^ 20 * 2 ^ 143 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 143 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1126897 : 1126897 ∈ P := S2 1126897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1126897 (by norm_num))
    have g563449 : 563449 ∈ P := S1 563449 (by norm_num) (by norm_num) (hnz (by norm_num)) 1126897 g1126897 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 563449 g563449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4157) h  -- d = 4157: 5 | 21549889+1, 7669+1
    rw [show (2:ℕ) ^ 4157 = (2 ^ 200) ^ 20 * 2 ^ 157 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 157 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21549889 : 21549889 ∈ P := S2 21549889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21549889 (by norm_num))
    have g7669 : 7669 ∈ P := S1 7669 (by norm_num) (by norm_num) (hnz (by norm_num)) 21549889 g21549889 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 21549889 g21549889 7669 g7669 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4177) h  -- d = 4177: 11 | 27234041+1, 131+1
    rw [show (2:ℕ) ^ 4177 = (2 ^ 200) ^ 20 * 2 ^ 177 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 177 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27234041 : 27234041 ∈ P := S2 27234041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27234041 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 27234041 g27234041 131 g131 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4259) h  -- d = 4259: 5 | 51109+1, 389+1
    rw [show (2:ℕ) ^ 4259 = (2 ^ 200) ^ 21 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 59 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g102217 : 102217 ∈ P := S2 102217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 102217 (by norm_num))
    have g51109 : 51109 ∈ P := S1 51109 (by norm_num) (by norm_num) (hnz (by norm_num)) 102217 g102217 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 51109 g51109 389 g389 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4327) h  -- d = 4327: 7 | 173081+1, 13+1
    rw [show (2:ℕ) ^ 4327 = (2 ^ 200) ^ 21 * 2 ^ 127 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 127 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g173081 : 173081 ∈ P := S2 173081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 173081 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 173081 g173081 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 173081 g173081 13 g13 (by norm_num) (by norm_num)) (by norm_num)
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

theorem z322_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663, 4673, 4679, 4703} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem z322_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({4723, 4729, 4733, 4749, 4783} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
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

theorem z322_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ (({2477, 2503, 2517, 2543, 2549, 2551, 2571, 2579, 2589, 2593, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2721, 2741, 2753, 2767, 2819, 2837, 2851} : Finset ℕ) ∪
      ({2903, 2927, 2939, 2949, 2953, 2957, 2969, 2999, 3037, 3061, 3067, 3089, 3093, 3121, 3137, 3167, 3169, 3187, 3189, 3191, 3203, 3209, 3217, 3221, 3253} : Finset ℕ) ∪
      ({3261, 3273, 3307, 3323, 3329, 3331, 3347, 3361, 3369, 3371, 3373, 3389, 3407, 3413, 3449, 3457, 3489, 3491, 3511, 3533, 3547, 3581, 3583, 3593, 3631} : Finset ℕ) ∪
      ({3643, 3659, 3671, 3673, 3677, 3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923, 3929, 3947, 3963, 3967, 3989, 4001} : Finset ℕ) ∪
      ({4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4099, 4111, 4139, 4143, 4157, 4177, 4201, 4229, 4259, 4269, 4271, 4273, 4287, 4327, 4349, 4357, 4373} : Finset ℕ) ∪
      ({4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663, 4673, 4679, 4703} : Finset ℕ) ∪
      ({4723, 4729, 4733, 4749, 4783} : Finset ℕ)),
      m % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with (((((h | h) | h) | h) | h) | h) | h
  · exact z322_c0 hP h3P E d h
  · exact z322_c1 hP h3P E d h
  · exact z322_c2 hP h3P E d h
  · exact z322_c3 hP h3P E d h
  · exact z322_c4 hP h3P E d h
  · exact z322_c5 hP h3P E d h
  · exact z322_c6 hP h3P E d h

-- Section 2. The step.
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he b2 b3 b4 b5 hf b7 _ b9 b10 b11 b12 b13 b14 b15 b16 => ?_⟩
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
  have t1 := z322_sieve hP h3P E
  rw [ha] at t1
  have hsub : ∀ k ∈ ({2477, 2503, 2517, 2543, 2549, 2551, 2571, 2579, 2589, 2593, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2721, 2741, 2753, 2767, 2819, 2837, 2851, 2903, 2927, 2939, 2949, 2953, 2957, 2969, 2999, 3037, 3061, 3067, 3089, 3093, 3121, 3137} ∪
      {3167, 3169, 3187, 3189, 3191, 3203, 3209, 3217, 3221, 3253, 3261, 3273, 3307, 3323, 3329, 3331, 3347, 3361, 3369, 3371, 3373, 3389, 3407, 3413, 3449, 3457, 3489, 3491, 3511, 3533, 3547, 3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673, 3677} ∪
      {3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923, 3929, 3947, 3963, 3967, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4099, 4111, 4139, 4143, 4157, 4177, 4201, 4229, 4259, 4269, 4271, 4273} ∪
      {4287, 4327, 4349, 4357, 4373, 4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663, 4673, 4679, 4703, 4723, 4729, 4733, 4749, 4783} : Finset ℕ),
      1 * k ∈ (({2477, 2503, 2517, 2543, 2549, 2551, 2571, 2579, 2589, 2593, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2721, 2741, 2753, 2767, 2819, 2837, 2851} : Finset ℕ) ∪
      ({2903, 2927, 2939, 2949, 2953, 2957, 2969, 2999, 3037, 3061, 3067, 3089, 3093, 3121, 3137, 3167, 3169, 3187, 3189, 3191, 3203, 3209, 3217, 3221, 3253} : Finset ℕ) ∪
      ({3261, 3273, 3307, 3323, 3329, 3331, 3347, 3361, 3369, 3371, 3373, 3389, 3407, 3413, 3449, 3457, 3489, 3491, 3511, 3533, 3547, 3581, 3583, 3593, 3631} : Finset ℕ) ∪
      ({3643, 3659, 3671, 3673, 3677, 3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923, 3929, 3947, 3963, 3967, 3989, 4001} : Finset ℕ) ∪
      ({4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4099, 4111, 4139, 4143, 4157, 4177, 4201, 4229, 4259, 4269, 4271, 4273, 4287, 4327, 4349, 4357, 4373} : Finset ℕ) ∪
      ({4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663, 4673, 4679, 4703} : Finset ℕ) ∪
      ({4723, 4729, 4733, 4749, 4783} : Finset ℕ)) := by decide +kernel
  have hK : ∀ k ∈ ({2477, 2503, 2517, 2543, 2549, 2551, 2571, 2579, 2589, 2593, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2721, 2741, 2753, 2767, 2819, 2837, 2851, 2903, 2927, 2939, 2949, 2953, 2957, 2969, 2999, 3037, 3061, 3067, 3089, 3093, 3121, 3137} ∪
      {3167, 3169, 3187, 3189, 3191, 3203, 3209, 3217, 3221, 3253, 3261, 3273, 3307, 3323, 3329, 3331, 3347, 3361, 3369, 3371, 3373, 3389, 3407, 3413, 3449, 3457, 3489, 3491, 3511, 3533, 3547, 3581, 3583, 3593, 3631, 3643, 3659, 3671, 3673, 3677} ∪
      {3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923, 3929, 3947, 3963, 3967, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4099, 4111, 4139, 4143, 4157, 4177, 4201, 4229, 4259, 4269, 4271, 4273} ∪
      {4287, 4327, 4349, 4357, 4373, 4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663, 4673, 4679, 4703, 4723, 4729, 4733, 4749, 4783} : Finset ℕ),
      padicValNat 2 n % (2 * k) ≠ 1 * k := fun k hk => by
    have := t1 _ (hsub k hk)
    rwa [show 2 * (1 * k) = 2 * k by ring] at this
  by_cases hc : padicValNat 2 n % 818 = 409
  · exact (h1 n h hiff he b2 b3 b4 b5 hf hc hK b7 b9 b10 b11 b12 b13 b14 b15 b16).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 b4 b5 hf hc hK b7 b9 b10 b11 b12 b13 b14 b15 b16).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H2_R1
