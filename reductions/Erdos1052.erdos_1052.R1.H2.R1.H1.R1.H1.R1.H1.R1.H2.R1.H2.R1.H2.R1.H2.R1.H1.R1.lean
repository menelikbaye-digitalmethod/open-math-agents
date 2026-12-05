import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 7, a = padicValNat 2 n = 4 mod 8, a >= 262, and a avoids the classes excluded there)
-- by whether a = padicValNat 2 n is an odd multiple of 356 (the smallest class d = 4 mod 8 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^7 + 1) prod (p + 1) = 2^(a+1) 3^7 prod p over the simple primes p.
-- Since a = 4 mod 8, only classes d = 4 mod 8 matter. The new classes d = 4k beyond the parent's range
-- 257 are listed as k in the hypotheses below (a mod 8k <> 4k).
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   vb1_sieve: a is no odd multiple of any of 211 new values d = 4 mod 8, 52868 <= d <= 80188,
--   none of them an odd multiple of a class d <= 257 excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^7 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in a prime with two sources (107), a prime dividing both 2^d+1 and some p+1 (42), a square dividing some p+1 (62).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the new classes give every k listed (checked by decide +kernel), then the case split.
--
-- H1 (OPEN): a mod 712 = 356.   H2 (OPEN): a mod 712 <> 356.
-- Both keep all parent conditions except the parent's list of k (classes 4k up to 52748), which is dropped
-- to make room: those classes follow from the other conditions by the parent file's sieve (y86_sieve),
-- so a proof of H1 or H2 can recover them with no hypothesis. The new classes below are disjoint from them.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1 hiding H1 H2 main

-- H1: a is bounded when a mod 712 = 356.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n →
    padicValNat 2 n % 8 = 4 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 712 = 356 →
    (∀ k ∈ ({13217, 13267, 13309, 13327, 13337, 13339, 13463, 13679, 13687, 13711, 13757, 13841, 13913, 13943, 13963, 14057, 14081, 14173, 14207, 14221, 14359, 14387, 14437, 14449, 14503, 14519, 14527, 14533, 14549, 14593, 14621, 14633, 14657, 14717, 14723, 14737, 14753, 14771, 14821, 14827} ∪
      {14857, 14867, 14947, 15013, 15149, 15173, 15187, 15217, 15233, 15271, 15349, 15383, 15401, 15403, 15451, 15461, 15511, 15527, 15569, 15619, 15629, 15647, 15649, 15671, 15683, 15761, 15791, 15817, 15853, 15887, 15919, 15931, 15959, 15973, 16033, 16087, 16091, 16097, 16111, 16127} ∪
      {16139, 16229, 16231, 16381, 16427, 16447, 16481, 16519, 16561, 16573, 16603, 16619, 16631, 16633, 16651, 16657, 16703, 16717, 16741, 16747, 16889, 16901, 16921, 16927, 16937, 17041, 17077, 17093, 17107, 17117, 17123, 17159, 17167, 17177, 17257, 17291, 17299, 17317, 17327, 17383} ∪
      {17387, 17393, 17401, 17431, 17447, 17471, 17477, 17483, 17491, 17513, 17519, 17551, 17569, 17581, 17593, 17657, 17659, 17711, 17737, 17783, 17791, 17909, 17929, 17939, 17959, 17971, 17987, 18013, 18043, 18059, 18077, 18079, 18089, 18119, 18121, 18131, 18133, 18149, 18181, 18191} ∪
      {18199, 18209, 18217, 18229, 18311, 18367, 18371, 18397, 18401, 18539, 18593, 18637, 18661, 18671, 18701, 18773, 18787, 18803, 18869, 18913, 18917, 18919, 18959, 19037, 19141, 19163, 19199, 19237, 19249, 19273, 19309, 19319, 19321, 19381, 19417, 19457, 19469, 19471, 19553, 19681} ∪
      {19699, 19763, 19837, 19841, 19861, 19927, 19949, 19963, 19979, 19993, 20047} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k) →
    padicValNat 2 n % 664 = 332 →
    padicValNat 2 n % 584 ≠ 292 →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 712 <> 356.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n →
    padicValNat 2 n % 8 = 4 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 712 ≠ 356 →
    (∀ k ∈ ({13217, 13267, 13309, 13327, 13337, 13339, 13463, 13679, 13687, 13711, 13757, 13841, 13913, 13943, 13963, 14057, 14081, 14173, 14207, 14221, 14359, 14387, 14437, 14449, 14503, 14519, 14527, 14533, 14549, 14593, 14621, 14633, 14657, 14717, 14723, 14737, 14753, 14771, 14821, 14827} ∪
      {14857, 14867, 14947, 15013, 15149, 15173, 15187, 15217, 15233, 15271, 15349, 15383, 15401, 15403, 15451, 15461, 15511, 15527, 15569, 15619, 15629, 15647, 15649, 15671, 15683, 15761, 15791, 15817, 15853, 15887, 15919, 15931, 15959, 15973, 16033, 16087, 16091, 16097, 16111, 16127} ∪
      {16139, 16229, 16231, 16381, 16427, 16447, 16481, 16519, 16561, 16573, 16603, 16619, 16631, 16633, 16651, 16657, 16703, 16717, 16741, 16747, 16889, 16901, 16921, 16927, 16937, 17041, 17077, 17093, 17107, 17117, 17123, 17159, 17167, 17177, 17257, 17291, 17299, 17317, 17327, 17383} ∪
      {17387, 17393, 17401, 17431, 17447, 17471, 17477, 17483, 17491, 17513, 17519, 17551, 17569, 17581, 17593, 17657, 17659, 17711, 17737, 17783, 17791, 17909, 17929, 17939, 17959, 17971, 17987, 18013, 18043, 18059, 18077, 18079, 18089, 18119, 18121, 18131, 18133, 18149, 18181, 18191} ∪
      {18199, 18209, 18217, 18229, 18311, 18367, 18371, 18397, 18401, 18539, 18593, 18637, 18661, 18671, 18701, 18773, 18787, 18803, 18869, 18913, 18917, 18919, 18959, 19037, 19141, 19163, 19199, 19237, 19249, 19273, 19309, 19319, 19321, 19381, 19417, 19457, 19469, 19471, 19553, 19681} ∪
      {19699, 19763, 19837, 19841, 19861, 19927, 19949, 19963, 19979, 19993, 20047} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k) →
    padicValNat 2 n % 664 = 332 →
    padicValNat 2 n % 584 ≠ 292 →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem vb1_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({52868, 53068, 53236, 53308, 53348, 53356, 53852, 54716, 54748, 54844, 55028, 55364, 55652, 55772, 55852, 56228, 56324, 56692, 56828, 56884, 57436, 57548, 57748, 57796, 58012} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52868) h  -- d = 52868: 5 | 2960609+1, 29+1
    rw [show (2:ℕ) ^ 52868 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 8 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 8 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2960609 : 2960609 ∈ P := S2 2960609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2960609 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 2960609 g2960609 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2960609 g2960609 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 53068) h  -- d = 53068: 5 | 273979+1, 19+1
    rw [show (2:ℕ) ^ 53068 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 9 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 9 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23562193 : 23562193 ∈ P := S2 23562193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23562193 (by norm_num))
    have g273979 : 273979 ∈ P := S1 273979 (by norm_num) (by norm_num) (hnz (by norm_num)) 23562193 g23562193 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 273979 g273979 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 273979 g273979 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 53236) h  -- d = 53236: 5 | 12137809+1, 89+1
    rw [show (2:ℕ) ^ 53236 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24275617 : 24275617 ∈ P := S2 24275617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24275617 (by norm_num))
    have g12137809 : 12137809 ∈ P := S1 12137809 (by norm_num) (by norm_num) (hnz (by norm_num)) 24275617 g24275617 (by norm_num)
    have g1213781 : 1213781 ∈ P := S1 1213781 (by norm_num) (by norm_num) (hnz (by norm_num)) 12137809 g12137809 (by norm_num)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 1213781 g1213781 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12137809 g12137809 89 g89 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 53308) h  -- d = 53308: 5^2 | 319849+1
    rw [show (2:ℕ) ^ 53308 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g639697 : 639697 ∈ P := S2 639697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 639697 (by norm_num))
    have g319849 : 319849 ∈ P := S1 319849 (by norm_num) (by norm_num) (hnz (by norm_num)) 639697 g639697 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 319849 g319849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 53348) h  -- d = 53348: 17 | 2^53348+1, 20805721+1
    rw [show (2:ℕ) ^ 53348 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g41611441 : 41611441 ∈ P := S2 41611441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41611441 (by norm_num))
    have g20805721 : 20805721 ∈ P := S1 20805721 (by norm_num) (by norm_num) (hnz (by norm_num)) 41611441 g41611441 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 20805721 g20805721 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 53356) h  -- d = 53356: 5^2 | 3049+1
    rw [show (2:ℕ) ^ 53356 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 156 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2561089 : 2561089 ∈ P := S2 2561089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2561089 (by norm_num))
    have g36587 : 36587 ∈ P := S1 36587 (by norm_num) (by norm_num) (hnz (by norm_num)) 2561089 g2561089 (by norm_num)
    have g3049 : 3049 ∈ P := S1 3049 (by norm_num) (by norm_num) (hnz (by norm_num)) 36587 g36587 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3049 g3049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 53852) h  -- d = 53852: 5 | 7754689+1, 19+1
    rw [show (2:ℕ) ^ 53852 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 13 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 13 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7754689 : 7754689 ∈ P := S2 7754689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7754689 (by norm_num))
    have g9343 : 9343 ∈ P := S1 9343 (by norm_num) (by norm_num) (hnz (by norm_num)) 7754689 g7754689 (by norm_num)
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 9343 g9343 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7754689 g7754689 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 54716) h  -- d = 54716: 17^2 | 577+1
    rw [show (2:ℕ) ^ 54716 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 116 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22324129 : 22324129 ∈ P := S2 22324129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22324129 (by norm_num))
    have g577 : 577 ∈ P := S1 577 (by norm_num) (by norm_num) (hnz (by norm_num)) 22324129 g22324129 (by norm_num)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 577 g577 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 54748) h  -- d = 54748: 17 | 2^54748+1, 218993+1
    rw [show (2:ℕ) ^ 54748 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g218993 : 218993 ∈ P := S2 218993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 218993 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 218993 g218993 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 54844) h  -- d = 54844: 5 | 25886369+1, 862879+1
    rw [show (2:ℕ) ^ 54844 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 18 * 2 ^ 44 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 18 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25886369 : 25886369 ∈ P := S2 25886369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25886369 (by norm_num))
    have g862879 : 862879 ∈ P := S1 862879 (by norm_num) (by norm_num) (hnz (by norm_num)) 25886369 g25886369 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 25886369 g25886369 862879 g862879 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 55028) h  -- d = 55028: 17 | 2^55028+1, 101+1
    rw [show (2:ℕ) ^ 55028 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 19 * 2 ^ 28 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 19 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g660337 : 660337 ∈ P := S2 660337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 660337 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 660337 g660337 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 101 g101 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 55364) h  -- d = 55364: 5 | 664369+1, 27239089+1
    rw [show (2:ℕ) ^ 55364 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 20 * 2 ^ 164 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 20 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g664369 : 664369 ∈ P := S2 664369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 664369 (by norm_num))
    have g27239089 : 27239089 ∈ P := S2 27239089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27239089 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 664369 g664369 27239089 g27239089 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 55652) h  -- d = 55652: 5 | 2448689+1, 439+1
    rw [show (2:ℕ) ^ 55652 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 22 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 22 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2448689 : 2448689 ∈ P := S2 2448689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2448689 (by norm_num))
    have g2633 : 2633 ∈ P := S1 2633 (by norm_num) (by norm_num) (hnz (by norm_num)) 2448689 g2448689 (by norm_num)
    have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 2633 g2633 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2448689 g2448689 439 g439 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 55772) h  -- d = 55772: 5^2 | 17099+1
    rw [show (2:ℕ) ^ 55772 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 22 * 2 ^ 172 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 22 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33240113 : 33240113 ∈ P := S2 33240113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33240113 (by norm_num))
    have g1846673 : 1846673 ∈ P := S1 1846673 (by norm_num) (by norm_num) (hnz (by norm_num)) 33240113 g33240113 (by norm_num)
    have g102593 : 102593 ∈ P := S1 102593 (by norm_num) (by norm_num) (hnz (by norm_num)) 1846673 g1846673 (by norm_num)
    have g17099 : 17099 ∈ P := S1 17099 (by norm_num) (by norm_num) (hnz (by norm_num)) 102593 g102593 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 17099 g17099 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 55852) h  -- d = 55852: 11 | 2680897+1, 131+1
    rw [show (2:ℕ) ^ 55852 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 23 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 23 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2680897 : 2680897 ∈ P := S2 2680897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2680897 (by norm_num))
    have g523 : 523 ∈ P := S1 523 (by norm_num) (by norm_num) (hnz (by norm_num)) 2680897 g2680897 (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 523 g523 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2680897 g2680897 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56228) h  -- d = 56228: 5^2 | 6522449+1
    rw [show (2:ℕ) ^ 56228 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 25 * 2 ^ 28 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 25 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6522449 : 6522449 ∈ P := S2 6522449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6522449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6522449 g6522449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56324) h  -- d = 56324: 5 | 675889+1, 67589+1
    rw [show (2:ℕ) ^ 56324 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 25 * 2 ^ 124 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 25 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g675889 : 675889 ∈ P := S2 675889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 675889 (by norm_num))
    have g67589 : 67589 ∈ P := S1 67589 (by norm_num) (by norm_num) (hnz (by norm_num)) 675889 g675889 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 675889 g675889 67589 g67589 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56692) h  -- d = 56692: 5 | 226769+1, 7559+1
    rw [show (2:ℕ) ^ 56692 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 27 * 2 ^ 92 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 27 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g226769 : 226769 ∈ P := S2 226769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 226769 (by norm_num))
    have g7559 : 7559 ∈ P := S1 7559 (by norm_num) (by norm_num) (hnz (by norm_num)) 226769 g226769 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 226769 g226769 7559 g7559 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56828) h  -- d = 56828: 5^2 | 40688849+1
    rw [show (2:ℕ) ^ 56828 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 28 * 2 ^ 28 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 28 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g40688849 : 40688849 ∈ P := S2 40688849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40688849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 40688849 g40688849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56884) h  -- d = 56884: 7^2 | 12641+1
    rw [show (2:ℕ) ^ 56884 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 28 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 28 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g227537 : 227537 ∈ P := S2 227537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 227537 (by norm_num))
    have g12641 : 12641 ∈ P := S1 12641 (by norm_num) (by norm_num) (hnz (by norm_num)) 227537 g227537 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 12641 g12641 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 57436) h  -- d = 57436: 7^2 | 689233+1
    rw [show (2:ℕ) ^ 57436 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 31 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 31 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g689233 : 689233 ∈ P := S2 689233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 689233 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 689233 g689233 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 57548) h  -- d = 57548: 11^2 | 6675569+1
    rw [show (2:ℕ) ^ 57548 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 31 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 31 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6675569 : 6675569 ∈ P := S2 6675569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6675569 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 6675569 g6675569 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 57748) h  -- d = 57748: 17^2 | 577+1
    rw [show (2:ℕ) ^ 57748 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 32 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 32 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1385953 : 1385953 ∈ P := S2 1385953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1385953 (by norm_num))
    have g577 : 577 ∈ P := S1 577 (by norm_num) (by norm_num) (hnz (by norm_num)) 1385953 g1385953 (by norm_num)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 577 g577 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 57796) h  -- d = 57796: 7 | 3005393+1, 41+1
    rw [show (2:ℕ) ^ 57796 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 32 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 32 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3005393 : 3005393 ∈ P := S2 3005393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3005393 (by norm_num))
    have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 3005393 g3005393 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3005393 g3005393 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58012) h  -- d = 58012: 5^2 | 232049+1
    rw [show (2:ℕ) ^ 58012 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 34 * 2 ^ 12 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 34 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g232049 : 232049 ∈ P := S2 232049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 232049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 232049 g232049 (by norm_num)

theorem vb1_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({58076, 58108, 58132, 58196, 58372, 58484, 58532, 58628, 58868, 58892, 58948, 59012, 59084, 59284, 59308, 59428, 59468, 59788, 60052, 60596, 60692, 60748, 60868, 60932, 61084} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58076) h  -- d = 58076: 5 | 19+1, 59+1
    rw [show (2:ℕ) ^ 58076 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 34 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 34 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1858433 : 1858433 ∈ P := S2 1858433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1858433 (by norm_num))
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 1858433 g1858433 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    have g4243 : 4243 ∈ P := S1 4243 (by norm_num) (by norm_num) (hnz (by norm_num)) 1858433 g1858433 (by norm_num)
    have g1061 : 1061 ∈ P := S1 1061 (by norm_num) (by norm_num) (hnz (by norm_num)) 4243 g4243 (by norm_num)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 1061 g1061 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58108) h  -- d = 58108: 5^2 | 349+1
    rw [show (2:ℕ) ^ 58108 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 34 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 34 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g232433 : 232433 ∈ P := S2 232433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 232433 (by norm_num))
    have g349 : 349 ∈ P := S1 349 (by norm_num) (by norm_num) (hnz (by norm_num)) 232433 g232433 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 349 g349 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58132) h  -- d = 58132: 11 | 20927521+1, 135893+1
    rw [show (2:ℕ) ^ 58132 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 34 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 34 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20927521 : 20927521 ∈ P := S2 20927521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20927521 (by norm_num))
    have g135893 : 135893 ∈ P := S1 135893 (by norm_num) (by norm_num) (hnz (by norm_num)) 20927521 g20927521 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 20927521 g20927521 135893 g135893 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58196) h  -- d = 58196: 7 | 41+1, 251+1
    rw [show (2:ℕ) ^ 58196 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 34 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 34 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30029137 : 30029137 ∈ P := S2 30029137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30029137 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 30029137 g30029137 (by norm_num)
    have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 30029137 g30029137 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 251 g251 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58372) h  -- d = 58372: 7 | 181+1, 13+1
    rw [show (2:ℕ) ^ 58372 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 35 * 2 ^ 172 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 35 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g233489 : 233489 ∈ P := S2 233489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 233489 (by norm_num))
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 233489 g233489 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58484) h  -- d = 58484: 17 | 2^58484+1, 20352433+1
    rw [show (2:ℕ) ^ 58484 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 36 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 36 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20352433 : 20352433 ∈ P := S2 20352433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20352433 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 20352433 g20352433 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58532) h  -- d = 58532: 7^2 | 23029+1
    rw [show (2:ℕ) ^ 58532 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 36 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 36 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5619073 : 5619073 ∈ P := S2 5619073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5619073 (by norm_num))
    have g2809537 : 2809537 ∈ P := S1 2809537 (by norm_num) (by norm_num) (hnz (by norm_num)) 5619073 g5619073 (by norm_num)
    have g23029 : 23029 ∈ P := S1 23029 (by norm_num) (by norm_num) (hnz (by norm_num)) 2809537 g2809537 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 23029 g23029 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58628) h  -- d = 58628: 5 | 19+1, 179+1
    rw [show (2:ℕ) ^ 58628 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 37 * 2 ^ 28 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 37 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15243281 : 15243281 ∈ P := S2 15243281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15243281 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 15243281 g15243281 (by norm_num)
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 15243281 g15243281 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 179 g179 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58868) h  -- d = 58868: 5 | 89+1, 10709+1
    rw [show (2:ℕ) ^ 58868 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 38 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 38 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g40030241 : 40030241 ∈ P := S2 40030241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40030241 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 40030241 g40030241 (by norm_num)
    have g10709 : 10709 ∈ P := S1 10709 (by norm_num) (by norm_num) (hnz (by norm_num)) 40030241 g40030241 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 10709 g10709 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58892) h  -- d = 58892: 7^2 | 10600561+1
    rw [show (2:ℕ) ^ 58892 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 38 * 2 ^ 92 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 38 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10600561 : 10600561 ∈ P := S2 10600561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10600561 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 10600561 g10600561 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58948) h  -- d = 58948: 7 | 13+1, 3023+1
    rw [show (2:ℕ) ^ 58948 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 38 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 38 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g235793 : 235793 ∈ P := S2 235793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 235793 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 235793 g235793 (by norm_num)
    have g3023 : 3023 ∈ P := S1 3023 (by norm_num) (by norm_num) (hnz (by norm_num)) 235793 g235793 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 3023 g3023 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 59012) h  -- d = 59012: 17 | 2^59012+1, 1180241+1
    rw [show (2:ℕ) ^ 59012 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 39 * 2 ^ 12 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 39 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1180241 : 1180241 ∈ P := S2 1180241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1180241 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 1180241 g1180241 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 59084) h  -- d = 59084: 5 | 79+1, 139+1
    rw [show (2:ℕ) ^ 59084 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 39 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 39 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1181681 : 1181681 ∈ P := S2 1181681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1181681 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 1181681 g1181681 (by norm_num)
    have g277 : 277 ∈ P := S1 277 (by norm_num) (by norm_num) (hnz (by norm_num)) 1181681 g1181681 (by norm_num)
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 277 g277 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 139 g139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 59284) h  -- d = 59284: 7 | 711409+1, 10163+1
    rw [show (2:ℕ) ^ 59284 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 40 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 40 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g711409 : 711409 ∈ P := S2 711409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 711409 (by norm_num))
    have g10163 : 10163 ∈ P := S1 10163 (by norm_num) (by norm_num) (hnz (by norm_num)) 711409 g711409 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 711409 g711409 10163 g10163 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 59308) h  -- d = 59308: 5 | 29+1, 79+1
    rw [show (2:ℕ) ^ 59308 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 40 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 40 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26332753 : 26332753 ∈ P := S2 26332753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26332753 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 26332753 g26332753 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 26332753 g26332753 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 59428) h  -- d = 59428: 43 | 11953+1, 94513+1
    rw [show (2:ℕ) ^ 59428 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 41 * 2 ^ 28 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 41 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11953 : 11953 ∈ P := S2 11953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11953 (by norm_num))
    have g94513 : 94513 ∈ P := S2 94513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 94513 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 11953 g11953 94513 g94513 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 59468) h  -- d = 59468: 5^2 | 2140849+1
    rw [show (2:ℕ) ^ 59468 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 41 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 41 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2140849 : 2140849 ∈ P := S2 2140849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2140849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2140849 g2140849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 59788) h  -- d = 59788: 5^2 | 11718449+1
    rw [show (2:ℕ) ^ 59788 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 42 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 42 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11718449 : 11718449 ∈ P := S2 11718449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11718449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11718449 g11718449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 60052) h  -- d = 60052: 17 | 2^60052+1, 240209+1
    rw [show (2:ℕ) ^ 60052 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 44 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 44 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g240209 : 240209 ∈ P := S2 240209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 240209 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 240209 g240209 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 60596) h  -- d = 60596: 13 | 484769+1, 3635761+1
    rw [show (2:ℕ) ^ 60596 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 46 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 46 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g484769 : 484769 ∈ P := S2 484769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 484769 (by norm_num))
    have g3635761 : 3635761 ∈ P := S2 3635761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3635761 (by norm_num))
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 484769 g484769 3635761 g3635761 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 60692) h  -- d = 60692: 5^2 | 2670449+1
    rw [show (2:ℕ) ^ 60692 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 47 * 2 ^ 92 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 47 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2670449 : 2670449 ∈ P := S2 2670449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2670449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2670449 g2670449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 60748) h  -- d = 60748: 5 | 2186929+1, 9476689+1
    rw [show (2:ℕ) ^ 60748 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 47 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 47 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2186929 : 2186929 ∈ P := S2 2186929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2186929 (by norm_num))
    have g9476689 : 9476689 ∈ P := S2 9476689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9476689 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2186929 g2186929 9476689 g9476689 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 60868) h  -- d = 60868: 7 | 83+1, 41+1
    rw [show (2:ℕ) ^ 60868 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 48 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 48 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2434721 : 2434721 ∈ P := S2 2434721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2434721 (by norm_num))
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 2434721 g2434721 (by norm_num)
    have g4889 : 4889 ∈ P := S1 4889 (by norm_num) (by norm_num) (hnz (by norm_num)) 2434721 g2434721 (by norm_num)
    have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 4889 g4889 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 60932) h  -- d = 60932: 5 | 2681009+1, 29789+1
    rw [show (2:ℕ) ^ 60932 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 48 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 48 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2681009 : 2681009 ∈ P := S2 2681009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2681009 (by norm_num))
    have g29789 : 29789 ∈ P := S1 29789 (by norm_num) (by norm_num) (hnz (by norm_num)) 2681009 g2681009 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2681009 g2681009 29789 g29789 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 61084) h  -- d = 61084: 23 | 17592193+1, 137+1
    rw [show (2:ℕ) ^ 61084 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 49 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 49 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17592193 : 17592193 ∈ P := S2 17592193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17592193 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 17592193 g17592193 137 g137 (by norm_num) (by norm_num)) (by norm_num)

theorem vb1_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({61396, 61532, 61604, 61612, 61804, 61844, 62044, 62108, 62276, 62476, 62516, 62588, 62596, 62684, 62732, 63044, 63164, 63268, 63412, 63548, 63676, 63724, 63836, 63892, 64132} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 61396) h  -- d = 61396: 7 | 982337+1, 1231+1
    rw [show (2:ℕ) ^ 61396 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 50 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 50 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g982337 : 982337 ∈ P := S2 982337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 982337 (by norm_num))
    have g1231 : 1231 ∈ P := S1 1231 (by norm_num) (by norm_num) (hnz (by norm_num)) 982337 g982337 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 982337 g982337 1231 g1231 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 61532) h  -- d = 61532: 13 | 492257+1, 233+1
    rw [show (2:ℕ) ^ 61532 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 51 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 51 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g492257 : 492257 ∈ P := S2 492257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 492257 (by norm_num))
    have g24366673 : 24366673 ∈ P := S2 24366673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24366673 (by norm_num))
    have g233 : 233 ∈ P := S1 233 (by norm_num) (by norm_num) (hnz (by norm_num)) 24366673 g24366673 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 492257 g492257 233 g233 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 61604) h  -- d = 61604: 23 | 1971329+1, 137+1
    rw [show (2:ℕ) ^ 61604 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 52 * 2 ^ 4 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 52 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1971329 : 1971329 ∈ P := S2 1971329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1971329 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 1971329 g1971329 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 61612) h  -- d = 61612: 17 | 2^61612+1, 67+1
    rw [show (2:ℕ) ^ 61612 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 52 * 2 ^ 12 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 52 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2957377 : 2957377 ∈ P := S2 2957377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2957377 (by norm_num))
    have g1478689 : 1478689 ∈ P := S1 1478689 (by norm_num) (by norm_num) (hnz (by norm_num)) 2957377 g2957377 (by norm_num)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 1478689 g1478689 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 61804) h  -- d = 61804: 13^2 | 2027+1
    rw [show (2:ℕ) ^ 61804 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 53 * 2 ^ 4 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 53 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12855233 : 12855233 ∈ P := S2 12855233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12855233 (by norm_num))
    have g2027 : 2027 ∈ P := S1 2027 (by norm_num) (by norm_num) (hnz (by norm_num)) 12855233 g12855233 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2027 g2027 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 61844) h  -- d = 61844: 5 | 4452769+1, 19+1
    rw [show (2:ℕ) ^ 61844 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 53 * 2 ^ 44 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 53 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4452769 : 4452769 ∈ P := S2 4452769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4452769 (by norm_num))
    have g63611 : 63611 ∈ P := S1 63611 (by norm_num) (by norm_num) (hnz (by norm_num)) 4452769 g4452769 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 63611 g63611 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4452769 g4452769 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62044) h  -- d = 62044: 7 | 248177+1, 13+1
    rw [show (2:ℕ) ^ 62044 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 54 * 2 ^ 44 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 54 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g248177 : 248177 ∈ P := S2 248177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 248177 (by norm_num))
    have g311 : 311 ∈ P := S1 311 (by norm_num) (by norm_num) (hnz (by norm_num)) 248177 g248177 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 311 g311 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 248177 g248177 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62108) h  -- d = 62108: 17 | 2^62108+1, 101+1
    rw [show (2:ℕ) ^ 62108 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 54 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 54 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10931009 : 10931009 ∈ P := S2 10931009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10931009 (by norm_num))
    have g8887 : 8887 ∈ P := S1 8887 (by norm_num) (by norm_num) (hnz (by norm_num)) 10931009 g10931009 (by norm_num)
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 8887 g8887 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 101 g101 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62276) h  -- d = 62276: 5 | 498209+1, 26654129+1
    rw [show (2:ℕ) ^ 62276 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 55 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 55 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g498209 : 498209 ∈ P := S2 498209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 498209 (by norm_num))
    have g26654129 : 26654129 ∈ P := S2 26654129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26654129 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 498209 g498209 26654129 g26654129 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62476) h  -- d = 62476: 23 | 137+1, 367+1
    rw [show (2:ℕ) ^ 62476 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 56 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 56 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g3748561 : 3748561 ∈ P := S2 3748561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3748561 (by norm_num))
    have g733 : 733 ∈ P := S1 733 (by norm_num) (by norm_num) (hnz (by norm_num)) 3748561 g3748561 (by norm_num)
    have g367 : 367 ∈ P := S1 367 (by norm_num) (by norm_num) (hnz (by norm_num)) 733 g733 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 367 g367 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62516) h  -- d = 62516: 5 | 10502689+1, 95479+1
    rw [show (2:ℕ) ^ 62516 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 56 * 2 ^ 116 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 56 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10502689 : 10502689 ∈ P := S2 10502689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10502689 (by norm_num))
    have g95479 : 95479 ∈ P := S1 95479 (by norm_num) (by norm_num) (hnz (by norm_num)) 10502689 g10502689 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 10502689 g10502689 95479 g95479 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62588) h  -- d = 62588: 5^2 | 6008449+1
    rw [show (2:ℕ) ^ 62588 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 56 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 56 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6008449 : 6008449 ∈ P := S2 6008449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6008449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6008449 g6008449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62596) h  -- d = 62596: 5 | 40562209+1, 509+1
    rw [show (2:ℕ) ^ 62596 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 56 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 56 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g40562209 : 40562209 ∈ P := S2 40562209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40562209 (by norm_num))
    have g509 : 509 ∈ P := S1 509 (by norm_num) (by norm_num) (hnz (by norm_num)) 40562209 g40562209 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 40562209 g40562209 509 g509 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62684) h  -- d = 62684: 17 | 2^62684+1, 67+1
    rw [show (2:ℕ) ^ 62684 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 57 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 57 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1504417 : 1504417 ∈ P := S2 1504417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1504417 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 1504417 g1504417 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62732) h  -- d = 62732: 17 | 2^62732+1, 18066817+1
    rw [show (2:ℕ) ^ 62732 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 57 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 57 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18066817 : 18066817 ∈ P := S2 18066817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18066817 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 18066817 g18066817 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 63044) h  -- d = 63044: 7 | 1260881+1, 3026113+1
    rw [show (2:ℕ) ^ 63044 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 59 * 2 ^ 44 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 59 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1260881 : 1260881 ∈ P := S2 1260881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1260881 (by norm_num))
    have g3026113 : 3026113 ∈ P := S2 3026113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3026113 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1260881 g1260881 3026113 g3026113 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 63164) h  -- d = 63164: 17 | 2^63164+1, 67+1
    rw [show (2:ℕ) ^ 63164 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 59 * 2 ^ 164 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 59 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g505313 : 505313 ∈ P := S2 505313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 505313 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 505313 g505313 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 63268) h  -- d = 63268: 5^2 | 599+1
    rw [show (2:ℕ) ^ 63268 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 60 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 60 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11641313 : 11641313 ∈ P := S2 11641313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11641313 (by norm_num))
    have g1940219 : 1940219 ∈ P := S1 1940219 (by norm_num) (by norm_num) (hnz (by norm_num)) 11641313 g11641313 (by norm_num)
    have g3593 : 3593 ∈ P := S1 3593 (by norm_num) (by norm_num) (hnz (by norm_num)) 1940219 g1940219 (by norm_num)
    have g599 : 599 ∈ P := S1 599 (by norm_num) (by norm_num) (hnz (by norm_num)) 3593 g3593 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 599 g599 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 63412) h  -- d = 63412: 17 | 2^63412+1, 5326609+1
    rw [show (2:ℕ) ^ 63412 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 61 * 2 ^ 12 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 61 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5326609 : 5326609 ∈ P := S2 5326609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5326609 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 5326609 g5326609 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 63548) h  -- d = 63548: 13 | 21860513+1, 103+1
    rw [show (2:ℕ) ^ 63548 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 61 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 61 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21860513 : 21860513 ∈ P := S2 21860513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21860513 (by norm_num))
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 21860513 g21860513 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 21860513 g21860513 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 63676) h  -- d = 63676: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 63676 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 62 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 62 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23687473 : 23687473 ∈ P := S2 23687473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23687473 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 23687473 g23687473 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    have g320101 : 320101 ∈ P := S1 320101 (by norm_num) (by norm_num) (hnz (by norm_num)) 23687473 g23687473 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 320101 g320101 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 63724) h  -- d = 63724: 11 | 43+1, 1627+1
    rw [show (2:ℕ) ^ 63724 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 62 * 2 ^ 124 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 62 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g94513 : 94513 ∈ P := S2 94513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 94513 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 94513 g94513 (by norm_num)
    have g764689 : 764689 ∈ P := S2 764689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 764689 (by norm_num))
    have g1627 : 1627 ∈ P := S1 1627 (by norm_num) (by norm_num) (hnz (by norm_num)) 764689 g764689 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 1627 g1627 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 63836) h  -- d = 63836: 17 | 2^63836+1, 2042753+1
    rw [show (2:ℕ) ^ 63836 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 63 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 63 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2042753 : 2042753 ∈ P := S2 2042753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2042753 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 2042753 g2042753 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 63892) h  -- d = 63892: 17 | 2^63892+1, 32201569+1
    rw [show (2:ℕ) ^ 63892 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 63 * 2 ^ 92 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 63 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g32201569 : 32201569 ∈ P := S2 32201569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32201569 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 32201569 g32201569 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 64132) h  -- d = 64132: 17 | 2^64132+1, 2351507+1
    rw [show (2:ℕ) ^ 64132 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 64 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 64 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14109041 : 14109041 ∈ P := S2 14109041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14109041 (by norm_num))
    have g2351507 : 2351507 ∈ P := S1 2351507 (by norm_num) (by norm_num) (hnz (by norm_num)) 14109041 g14109041 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 2351507 g2351507 (by norm_num)

theorem vb1_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({64348, 64364, 64388, 64444, 64508, 64556, 64916, 64924, 65524, 65708, 65788, 65924, 66076, 66244, 66292, 66412, 66476, 66524, 66532, 66604, 66628, 66812, 66868, 66964, 66988} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 64348) h  -- d = 64348: 5^2 | 349+1
    rw [show (2:ℕ) ^ 64348 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 65 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 65 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2316529 : 2316529 ∈ P := S2 2316529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2316529 (by norm_num))
    have g2791 : 2791 ∈ P := S1 2791 (by norm_num) (by norm_num) (hnz (by norm_num)) 2316529 g2316529 (by norm_num)
    have g349 : 349 ∈ P := S1 349 (by norm_num) (by norm_num) (hnz (by norm_num)) 2791 g2791 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 349 g349 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 64364) h  -- d = 64364: 17 | 2^64364+1, 2957+1
    rw [show (2:ℕ) ^ 64364 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 65 * 2 ^ 164 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 65 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3861841 : 3861841 ∈ P := S2 3861841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3861841 (by norm_num))
    have g2957 : 2957 ∈ P := S1 2957 (by norm_num) (by norm_num) (hnz (by norm_num)) 3861841 g3861841 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 2957 g2957 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 64388) h  -- d = 64388: 5 | 386329+1, 5519+1
    rw [show (2:ℕ) ^ 64388 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 65 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 65 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g772657 : 772657 ∈ P := S2 772657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 772657 (by norm_num))
    have g386329 : 386329 ∈ P := S1 386329 (by norm_num) (by norm_num) (hnz (by norm_num)) 772657 g772657 (by norm_num)
    have g5519 : 5519 ∈ P := S1 5519 (by norm_num) (by norm_num) (hnz (by norm_num)) 386329 g386329 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 386329 g386329 5519 g5519 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 64444) h  -- d = 64444: 17 | 2^64444+1, 101+1
    rw [show (2:ℕ) ^ 64444 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 66 * 2 ^ 44 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 66 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10826593 : 10826593 ∈ P := S2 10826593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10826593 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 10826593 g10826593 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 101 g101 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 64508) h  -- d = 64508: 17^2 | 11611441+1
    rw [show (2:ℕ) ^ 64508 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 66 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 66 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11611441 : 11611441 ∈ P := S2 11611441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11611441 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 11611441 g11611441 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 64556) h  -- d = 64556: 13 | 29437537+1, 1117+1
    rw [show (2:ℕ) ^ 64556 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 66 * 2 ^ 156 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 66 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g29437537 : 29437537 ∈ P := S2 29437537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29437537 (by norm_num))
    have g4389809 : 4389809 ∈ P := S2 4389809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4389809 (by norm_num))
    have g1117 : 1117 ∈ P := S1 1117 (by norm_num) (by norm_num) (hnz (by norm_num)) 4389809 g4389809 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 29437537 g29437537 1117 g1117 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 64916) h  -- d = 64916: 7 | 181+1, 13+1
    rw [show (2:ℕ) ^ 64916 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 68 * 2 ^ 116 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 68 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17657153 : 17657153 ∈ P := S2 17657153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17657153 (by norm_num))
    have g8681 : 8681 ∈ P := S1 8681 (by norm_num) (by norm_num) (hnz (by norm_num)) 17657153 g17657153 (by norm_num)
    have g1447 : 1447 ∈ P := S1 1447 (by norm_num) (by norm_num) (hnz (by norm_num)) 8681 g8681 (by norm_num)
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 1447 g1447 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 64924) h  -- d = 64924: 7 | 4674529+1, 1553+1
    rw [show (2:ℕ) ^ 64924 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 68 * 2 ^ 124 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 68 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4674529 : 4674529 ∈ P := S2 4674529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4674529 (by norm_num))
    have g1553 : 1553 ∈ P := S1 1553 (by norm_num) (by norm_num) (hnz (by norm_num)) 4674529 g4674529 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4674529 g4674529 1553 g1553 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 65524) h  -- d = 65524: 17 | 2^65524+1, 15201569+1
    rw [show (2:ℕ) ^ 65524 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 71 * 2 ^ 124 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 71 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15201569 : 15201569 ∈ P := S2 15201569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15201569 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 15201569 g15201569 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 65708) h  -- d = 65708: 5^2 | 394249+1
    rw [show (2:ℕ) ^ 65708 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 72 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 72 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g788497 : 788497 ∈ P := S2 788497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 788497 (by norm_num))
    have g394249 : 394249 ∈ P := S1 394249 (by norm_num) (by norm_num) (hnz (by norm_num)) 788497 g788497 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 394249 g394249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 65788) h  -- d = 65788: 5 | 365489+1, 379+1
    rw [show (2:ℕ) ^ 65788 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 72 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 72 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6578801 : 6578801 ∈ P := S2 6578801 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6578801 (by norm_num))
    have g365489 : 365489 ∈ P := S1 365489 (by norm_num) (by norm_num) (hnz (by norm_num)) 6578801 g6578801 (by norm_num)
    have g4210433 : 4210433 ∈ P := S2 4210433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4210433 (by norm_num))
    have g757 : 757 ∈ P := S1 757 (by norm_num) (by norm_num) (hnz (by norm_num)) 4210433 g4210433 (by norm_num)
    have g379 : 379 ∈ P := S1 379 (by norm_num) (by norm_num) (hnz (by norm_num)) 757 g757 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 365489 g365489 379 g379 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 65924) h  -- d = 65924: 7 | 527393+1, 433+1
    rw [show (2:ℕ) ^ 65924 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 73 * 2 ^ 124 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 73 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g527393 : 527393 ∈ P := S2 527393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 527393 (by norm_num))
    have g433 : 433 ∈ P := S1 433 (by norm_num) (by norm_num) (hnz (by norm_num)) 527393 g527393 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 527393 g527393 433 g433 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 66076) h  -- d = 66076: 5^2 | 22994449+1
    rw [show (2:ℕ) ^ 66076 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 74 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 74 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22994449 : 22994449 ∈ P := S2 22994449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22994449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 22994449 g22994449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 66244) h  -- d = 66244: 7^2 | 97+1
    rw [show (2:ℕ) ^ 66244 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 75 * 2 ^ 44 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 75 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1854833 : 1854833 ∈ P := S2 1854833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1854833 (by norm_num))
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 1854833 g1854833 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 66292) h  -- d = 66292: 5 | 176779+1, 8839+1
    rw [show (2:ℕ) ^ 66292 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 75 * 2 ^ 92 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 75 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1060673 : 1060673 ∈ P := S2 1060673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1060673 (by norm_num))
    have g176779 : 176779 ∈ P := S1 176779 (by norm_num) (by norm_num) (hnz (by norm_num)) 1060673 g1060673 (by norm_num)
    have g8839 : 8839 ∈ P := S1 8839 (by norm_num) (by norm_num) (hnz (by norm_num)) 176779 g176779 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 176779 g176779 8839 g8839 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 66412) h  -- d = 66412: 7^2 | 293+1
    rw [show (2:ℕ) ^ 66412 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 76 * 2 ^ 12 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 76 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9828977 : 9828977 ∈ P := S2 9828977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9828977 (by norm_num))
    have g293 : 293 ∈ P := S1 293 (by norm_num) (by norm_num) (hnz (by norm_num)) 9828977 g9828977 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 293 g293 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 66476) h  -- d = 66476: 5 | 15156529+1, 29+1
    rw [show (2:ℕ) ^ 66476 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 76 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 76 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15156529 : 15156529 ∈ P := S2 15156529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15156529 (by norm_num))
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 15156529 g15156529 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 15156529 g15156529 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 66524) h  -- d = 66524: 7 | 13+1, 853+1
    rw [show (2:ℕ) ^ 66524 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 76 * 2 ^ 124 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 76 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g532193 : 532193 ∈ P := S2 532193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 532193 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 532193 g532193 (by norm_num)
    have g6823 : 6823 ∈ P := S1 6823 (by norm_num) (by norm_num) (hnz (by norm_num)) 532193 g532193 (by norm_num)
    have g853 : 853 ∈ P := S1 853 (by norm_num) (by norm_num) (hnz (by norm_num)) 6823 g6823 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 853 g853 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 66532) h  -- d = 66532: 17 | 2^66532+1, 2957+1
    rw [show (2:ℕ) ^ 66532 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 76 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 76 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g266129 : 266129 ∈ P := S2 266129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 266129 (by norm_num))
    have g2957 : 2957 ∈ P := S1 2957 (by norm_num) (by norm_num) (hnz (by norm_num)) 266129 g266129 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 2957 g2957 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 66604) h  -- d = 66604: 19^2 | 266417+1
    rw [show (2:ℕ) ^ 66604 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 77 * 2 ^ 4 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 77 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g266417 : 266417 ∈ P := S2 266417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 266417 (by norm_num))
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 266417 g266417 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 66628) h  -- d = 66628: 7 | 64609+1, 13+1
    rw [show (2:ℕ) ^ 66628 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 77 * 2 ^ 28 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 77 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4264193 : 4264193 ∈ P := S2 4264193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4264193 (by norm_num))
    have g64609 : 64609 ∈ P := S1 64609 (by norm_num) (by norm_num) (hnz (by norm_num)) 4264193 g4264193 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 64609 g64609 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 64609 g64609 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 66812) h  -- d = 66812: 23 | 7215697+1, 137+1
    rw [show (2:ℕ) ^ 66812 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 78 * 2 ^ 12 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 78 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7215697 : 7215697 ∈ P := S2 7215697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7215697 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 7215697 g7215697 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 66868) h  -- d = 66868: 5^2 | 199+1
    rw [show (2:ℕ) ^ 66868 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 78 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 78 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8024161 : 8024161 ∈ P := S2 8024161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8024161 (by norm_num))
    have g4012081 : 4012081 ∈ P := S1 4012081 (by norm_num) (by norm_num) (hnz (by norm_num)) 8024161 g8024161 (by norm_num)
    have g397 : 397 ∈ P := S1 397 (by norm_num) (by norm_num) (hnz (by norm_num)) 4012081 g4012081 (by norm_num)
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 397 g397 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 66964) h  -- d = 66964: 23 | 267857+1, 137+1
    rw [show (2:ℕ) ^ 66964 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 78 * 2 ^ 164 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 78 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g267857 : 267857 ∈ P := S2 267857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 267857 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 267857 g267857 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 66988) h  -- d = 66988: 5^2 | 599+1
    rw [show (2:ℕ) ^ 66988 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 78 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 78 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g803857 : 803857 ∈ P := S2 803857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 803857 (by norm_num))
    have g599 : 599 ∈ P := S1 599 (by norm_num) (by norm_num) (hnz (by norm_num)) 803857 g803857 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 599 g599 (by norm_num)

theorem vb1_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({67556, 67604, 67684, 67708, 67748, 68164, 68308, 68372, 68428, 68468, 68492, 68636, 68668, 68708, 69028, 69164, 69196, 69268, 69308, 69532, 69548, 69572, 69604, 69724, 69788} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 67556) h  -- d = 67556: 23 | 137+1, 229+1
    rw [show (2:ℕ) ^ 67556 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 81 * 2 ^ 156 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 81 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g5404481 : 5404481 ∈ P := S2 5404481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5404481 (by norm_num))
    have g457 : 457 ∈ P := S1 457 (by norm_num) (by norm_num) (hnz (by norm_num)) 5404481 g5404481 (by norm_num)
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 457 g457 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 67604) h  -- d = 67604: 47^2 | 20822033+1
    rw [show (2:ℕ) ^ 67604 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 82 * 2 ^ 4 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 82 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20822033 : 20822033 ∈ P := S2 20822033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20822033 (by norm_num))
    exact S6 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 20822033 g20822033 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 67684) h  -- d = 67684: 13^2 | 270737+1
    rw [show (2:ℕ) ^ 67684 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 82 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 82 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g270737 : 270737 ∈ P := S2 270737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 270737 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 270737 g270737 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 67708) h  -- d = 67708: 5^2 | 17333249+1
    rw [show (2:ℕ) ^ 67708 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 82 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 82 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17333249 : 17333249 ∈ P := S2 17333249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17333249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 17333249 g17333249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 67748) h  -- d = 67748: 19 | 2167937+1, 151+1
    rw [show (2:ℕ) ^ 67748 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 82 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 82 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2167937 : 2167937 ∈ P := S2 2167937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2167937 (by norm_num))
    have g2113 : 2113 ∈ P := S1 2113 (by norm_num) (by norm_num) (hnz (by norm_num)) 2167937 g2167937 (by norm_num)
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 2113 g2113 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2167937 g2167937 151 g151 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 68164) h  -- d = 68164: 17 | 2^68164+1, 2726561+1
    rw [show (2:ℕ) ^ 68164 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 84 * 2 ^ 164 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 84 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2726561 : 2726561 ∈ P := S2 2726561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2726561 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 2726561 g2726561 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 68308) h  -- d = 68308: 17 | 2^68308+1, 1092929+1
    rw [show (2:ℕ) ^ 68308 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 85 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 85 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1092929 : 1092929 ∈ P := S2 1092929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1092929 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 1092929 g1092929 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 68372) h  -- d = 68372: 5 | 79+1, 419+1
    rw [show (2:ℕ) ^ 68372 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 85 * 2 ^ 172 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 85 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33365537 : 33365537 ∈ P := S2 33365537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33365537 (by norm_num))
    have g1853641 : 1853641 ∈ P := S1 1853641 (by norm_num) (by norm_num) (hnz (by norm_num)) 33365537 g33365537 (by norm_num)
    have g132403 : 132403 ∈ P := S1 132403 (by norm_num) (by norm_num) (hnz (by norm_num)) 1853641 g1853641 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 132403 g132403 (by norm_num)
    have g419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 132403 g132403 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 419 g419 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 68428) h  -- d = 68428: 17 | 2^68428+1, 276113+1
    rw [show (2:ℕ) ^ 68428 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 86 * 2 ^ 28 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 86 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g31476881 : 31476881 ∈ P := S2 31476881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31476881 (by norm_num))
    have g276113 : 276113 ∈ P := S1 276113 (by norm_num) (by norm_num) (hnz (by norm_num)) 31476881 g31476881 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 276113 g276113 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 68468) h  -- d = 68468: 5 | 19+1, 89+1
    rw [show (2:ℕ) ^ 68468 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 86 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 86 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g32864641 : 32864641 ∈ P := S2 32864641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32864641 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 32864641 g32864641 (by norm_num)
    have g20113 : 20113 ∈ P := S1 20113 (by norm_num) (by norm_num) (hnz (by norm_num)) 32864641 g32864641 (by norm_num)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 20113 g20113 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 89 g89 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 68492) h  -- d = 68492: 17 | 2^68492+1, 271+1
    rw [show (2:ℕ) ^ 68492 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 86 * 2 ^ 92 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 86 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5753329 : 5753329 ∈ P := S2 5753329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5753329 (by norm_num))
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 5753329 g5753329 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 271 g271 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 68636) h  -- d = 68636: 7 | 853+1, 181+1
    rw [show (2:ℕ) ^ 68636 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 87 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 87 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3843617 : 3843617 ∈ P := S2 3843617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3843617 (by norm_num))
    have g853 : 853 ∈ P := S1 853 (by norm_num) (by norm_num) (hnz (by norm_num)) 3843617 g3843617 (by norm_num)
    have g4118161 : 4118161 ∈ P := S2 4118161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4118161 (by norm_num))
    have g1447 : 1447 ∈ P := S1 1447 (by norm_num) (by norm_num) (hnz (by norm_num)) 4118161 g4118161 (by norm_num)
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 1447 g1447 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 853 g853 181 g181 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 68668) h  -- d = 68668: 5 | 1098689+1, 29+1
    rw [show (2:ℕ) ^ 68668 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 87 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 87 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1098689 : 1098689 ∈ P := S2 1098689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1098689 (by norm_num))
    have g691 : 691 ∈ P := S1 691 (by norm_num) (by norm_num) (hnz (by norm_num)) 1098689 g1098689 (by norm_num)
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 691 g691 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1098689 g1098689 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 68708) h  -- d = 68708: 5^2 | 412249+1
    rw [show (2:ℕ) ^ 68708 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 87 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 87 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g824497 : 824497 ∈ P := S2 824497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 824497 (by norm_num))
    have g412249 : 412249 ∈ P := S1 412249 (by norm_num) (by norm_num) (hnz (by norm_num)) 824497 g824497 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 412249 g412249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 69028) h  -- d = 69028: 5 | 15629+1, 19+1
    rw [show (2:ℕ) ^ 69028 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 89 * 2 ^ 28 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 89 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1656673 : 1656673 ∈ P := S2 1656673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1656673 (by norm_num))
    have g15629 : 15629 ∈ P := S1 15629 (by norm_num) (by norm_num) (hnz (by norm_num)) 1656673 g1656673 (by norm_num)
    have g21536737 : 21536737 ∈ P := S2 21536737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21536737 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 21536737 g21536737 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 15629 g15629 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 69164) h  -- d = 69164: 137 | 17152673+1, 547+1
    rw [show (2:ℕ) ^ 69164 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 89 * 2 ^ 164 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 89 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17152673 : 17152673 ∈ P := S2 17152673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17152673 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 17152673 g17152673 547 g547 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 69196) h  -- d = 69196: 7^2 | 830353+1
    rw [show (2:ℕ) ^ 69196 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 89 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 89 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g830353 : 830353 ∈ P := S2 830353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 830353 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 830353 g830353 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 69268) h  -- d = 69268: 23 | 415609+1, 137+1
    rw [show (2:ℕ) ^ 69268 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 90 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 90 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g831217 : 831217 ∈ P := S2 831217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 831217 (by norm_num))
    have g415609 : 415609 ∈ P := S1 415609 (by norm_num) (by norm_num) (hnz (by norm_num)) 831217 g831217 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 415609 g415609 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 69308) h  -- d = 69308: 5 | 12659+1, 19+1
    rw [show (2:ℕ) ^ 69308 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 90 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 90 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5544641 : 5544641 ∈ P := S2 5544641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5544641 (by norm_num))
    have g12659 : 12659 ∈ P := S1 12659 (by norm_num) (by norm_num) (hnz (by norm_num)) 5544641 g5544641 (by norm_num)
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 5544641 g5544641 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12659 g12659 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 69532) h  -- d = 69532: 7 | 41719201+1, 13+1
    rw [show (2:ℕ) ^ 69532 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 91 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 91 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g41719201 : 41719201 ∈ P := S2 41719201 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41719201 (by norm_num))
    have g19190833 : 19190833 ∈ P := S2 19190833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19190833 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 19190833 g19190833 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41719201 g41719201 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 69548) h  -- d = 69548: 11^2 | 18082481+1
    rw [show (2:ℕ) ^ 69548 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 91 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 91 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18082481 : 18082481 ∈ P := S2 18082481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18082481 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 18082481 g18082481 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 69572) h  -- d = 69572: 17 | 2^69572+1, 67+1
    rw [show (2:ℕ) ^ 69572 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 91 * 2 ^ 172 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 91 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4730897 : 4730897 ∈ P := S2 4730897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4730897 (by norm_num))
    have g7369 : 7369 ∈ P := S1 7369 (by norm_num) (by norm_num) (hnz (by norm_num)) 4730897 g4730897 (by norm_num)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 7369 g7369 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 69604) h  -- d = 69604: 5^2 | 835249+1
    rw [show (2:ℕ) ^ 69604 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 92 * 2 ^ 4 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 92 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g835249 : 835249 ∈ P := S2 835249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 835249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 835249 g835249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 69724) h  -- d = 69724: 5^2 | 2699+1
    rw [show (2:ℕ) ^ 69724 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 92 * 2 ^ 124 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 92 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5020129 : 5020129 ∈ P := S2 5020129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5020129 (by norm_num))
    have g502013 : 502013 ∈ P := S1 502013 (by norm_num) (by norm_num) (hnz (by norm_num)) 5020129 g5020129 (by norm_num)
    have g2699 : 2699 ∈ P := S1 2699 (by norm_num) (by norm_num) (hnz (by norm_num)) 502013 g502013 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2699 g2699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 69788) h  -- d = 69788: 17 | 2^69788+1, 41872801+1
    rw [show (2:ℕ) ^ 69788 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 92 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 92 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g41872801 : 41872801 ∈ P := S2 41872801 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41872801 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 41872801 g41872801 (by norm_num)

theorem vb1_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({69884, 69908, 69932, 69964, 70052, 70076, 70204, 70276, 70324, 70372, 70628, 70636, 70844, 70948, 71132, 71164, 71636, 71716, 71756, 71836, 71884, 71948, 72052, 72172, 72236} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 69884) h  -- d = 69884: 7 | 13+1, 181+1
    rw [show (2:ℕ) ^ 69884 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 93 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 93 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1397681 : 1397681 ∈ P := S2 1397681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1397681 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1397681 g1397681 (by norm_num)
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 1397681 g1397681 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 181 g181 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 69908) h  -- d = 69908: 5^2 | 419449+1
    rw [show (2:ℕ) ^ 69908 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 93 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 93 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g838897 : 838897 ∈ P := S2 838897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 838897 (by norm_num))
    have g419449 : 419449 ∈ P := S1 419449 (by norm_num) (by norm_num) (hnz (by norm_num)) 838897 g838897 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 419449 g419449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 69932) h  -- d = 69932: 5 | 86179+1, 139+1
    rw [show (2:ℕ) ^ 69932 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 93 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 93 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g34126817 : 34126817 ∈ P := S2 34126817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34126817 (by norm_num))
    have g517073 : 517073 ∈ P := S1 517073 (by norm_num) (by norm_num) (hnz (by norm_num)) 34126817 g34126817 (by norm_num)
    have g86179 : 86179 ∈ P := S1 86179 (by norm_num) (by norm_num) (hnz (by norm_num)) 517073 g517073 (by norm_num)
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 86179 g86179 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 86179 g86179 139 g139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 69964) h  -- d = 69964: 13^2 | 46643+1
    rw [show (2:ℕ) ^ 69964 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 93 * 2 ^ 164 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 93 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g279857 : 279857 ∈ P := S2 279857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 279857 (by norm_num))
    have g46643 : 46643 ∈ P := S1 46643 (by norm_num) (by norm_num) (hnz (by norm_num)) 279857 g279857 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 46643 g46643 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 70052) h  -- d = 70052: 11 | 16532273+1, 43+1
    rw [show (2:ℕ) ^ 70052 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 94 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 94 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16532273 : 16532273 ∈ P := S2 16532273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16532273 (by norm_num))
    have g11953 : 11953 ∈ P := S2 11953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11953 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 11953 g11953 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 16532273 g16532273 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 70076) h  -- d = 70076: 5 | 59+1, 19+1
    rw [show (2:ℕ) ^ 70076 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 94 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 94 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6727297 : 6727297 ∈ P := S2 6727297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6727297 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 6727297 g6727297 (by norm_num)
    have g1213 : 1213 ∈ P := S1 1213 (by norm_num) (by norm_num) (hnz (by norm_num)) 6727297 g6727297 (by norm_num)
    have g607 : 607 ∈ P := S1 607 (by norm_num) (by norm_num) (hnz (by norm_num)) 1213 g1213 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 607 g607 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 70204) h  -- d = 70204: 5^2 | 842449+1
    rw [show (2:ℕ) ^ 70204 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 95 * 2 ^ 4 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 95 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g842449 : 842449 ∈ P := S2 842449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 842449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 842449 g842449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 70276) h  -- d = 70276: 5^2 | 31483649+1
    rw [show (2:ℕ) ^ 70276 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 95 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 95 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g31483649 : 31483649 ∈ P := S2 31483649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31483649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 31483649 g31483649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 70324) h  -- d = 70324: 5 | 843889+1, 84389+1
    rw [show (2:ℕ) ^ 70324 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 95 * 2 ^ 124 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 95 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g843889 : 843889 ∈ P := S2 843889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 843889 (by norm_num))
    have g84389 : 84389 ∈ P := S1 84389 (by norm_num) (by norm_num) (hnz (by norm_num)) 843889 g843889 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 843889 g843889 84389 g84389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 70372) h  -- d = 70372: 47 | 2533393+1, 281+1
    rw [show (2:ℕ) ^ 70372 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 95 * 2 ^ 172 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 95 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2533393 : 2533393 ∈ P := S2 2533393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2533393 (by norm_num))
    have g26951 : 26951 ∈ P := S1 26951 (by norm_num) (by norm_num) (hnz (by norm_num)) 2533393 g2533393 (by norm_num)
    have g1123 : 1123 ∈ P := S1 1123 (by norm_num) (by norm_num) (hnz (by norm_num)) 26951 g26951 (by norm_num)
    have g281 : 281 ∈ P := S1 281 (by norm_num) (by norm_num) (hnz (by norm_num)) 1123 g1123 (by norm_num)
    exact absurd (S3 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 2533393 g2533393 281 g281 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 70628) h  -- d = 70628: 5 | 423769+1, 19+1
    rw [show (2:ℕ) ^ 70628 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 97 * 2 ^ 28 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 97 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g847537 : 847537 ∈ P := S2 847537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 847537 (by norm_num))
    have g423769 : 423769 ∈ P := S1 423769 (by norm_num) (by norm_num) (hnz (by norm_num)) 847537 g847537 (by norm_num)
    have g1367 : 1367 ∈ P := S1 1367 (by norm_num) (by norm_num) (hnz (by norm_num)) 423769 g423769 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1367 g1367 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 423769 g423769 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 70636) h  -- d = 70636: 17 | 2^70636+1, 67+1
    rw [show (2:ℕ) ^ 70636 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 97 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 97 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3673073 : 3673073 ∈ P := S2 3673073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3673073 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 3673073 g3673073 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 70844) h  -- d = 70844: 5^2 | 2975449+1
    rw [show (2:ℕ) ^ 70844 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 98 * 2 ^ 44 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 98 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5950897 : 5950897 ∈ P := S2 5950897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5950897 (by norm_num))
    have g2975449 : 2975449 ∈ P := S1 2975449 (by norm_num) (by norm_num) (hnz (by norm_num)) 5950897 g5950897 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2975449 g2975449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 70948) h  -- d = 70948: 11^2 | 10216513+1
    rw [show (2:ℕ) ^ 70948 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 98 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 98 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10216513 : 10216513 ∈ P := S2 10216513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10216513 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 10216513 g10216513 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 71132) h  -- d = 71132: 7 | 5548297+1, 13+1
    rw [show (2:ℕ) ^ 71132 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 99 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 99 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11096593 : 11096593 ∈ P := S2 11096593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11096593 (by norm_num))
    have g5548297 : 5548297 ∈ P := S1 5548297 (by norm_num) (by norm_num) (hnz (by norm_num)) 11096593 g11096593 (by norm_num)
    have g10711 : 10711 ∈ P := S1 10711 (by norm_num) (by norm_num) (hnz (by norm_num)) 5548297 g5548297 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 10711 g10711 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 5548297 g5548297 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 71164) h  -- d = 71164: 19 | 284657+1, 227+1
    rw [show (2:ℕ) ^ 71164 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 99 * 2 ^ 164 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 99 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g284657 : 284657 ∈ P := S2 284657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 284657 (by norm_num))
    have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 284657 g284657 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 284657 g284657 227 g227 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 71636) h  -- d = 71636: 5 | 3438529+1, 29+1
    rw [show (2:ℕ) ^ 71636 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 102 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 102 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3438529 : 3438529 ∈ P := S2 3438529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3438529 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 3438529 g3438529 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3438529 g3438529 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 71716) h  -- d = 71716: 17 | 2^71716+1, 61471+1
    rw [show (2:ℕ) ^ 71716 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 102 * 2 ^ 116 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 102 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g860593 : 860593 ∈ P := S2 860593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 860593 (by norm_num))
    have g61471 : 61471 ∈ P := S1 61471 (by norm_num) (by norm_num) (hnz (by norm_num)) 860593 g860593 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 61471 g61471 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 71756) h  -- d = 71756: 13 | 1435121+1, 3067+1
    rw [show (2:ℕ) ^ 71756 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 102 * 2 ^ 156 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 102 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1435121 : 1435121 ∈ P := S2 1435121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1435121 (by norm_num))
    have g6133 : 6133 ∈ P := S1 6133 (by norm_num) (by norm_num) (hnz (by norm_num)) 1435121 g1435121 (by norm_num)
    have g3067 : 3067 ∈ P := S1 3067 (by norm_num) (by norm_num) (hnz (by norm_num)) 6133 g6133 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1435121 g1435121 3067 g3067 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 71836) h  -- d = 71836: 7 | 1483+1, 937+1
    rw [show (2:ℕ) ^ 71836 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 103 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 103 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16665953 : 16665953 ∈ P := S2 16665953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16665953 (by norm_num))
    have g1483 : 1483 ∈ P := S1 1483 (by norm_num) (by norm_num) (hnz (by norm_num)) 16665953 g16665953 (by norm_num)
    have g1873 : 1873 ∈ P := S1 1873 (by norm_num) (by norm_num) (hnz (by norm_num)) 16665953 g16665953 (by norm_num)
    have g937 : 937 ∈ P := S1 937 (by norm_num) (by norm_num) (hnz (by norm_num)) 1873 g1873 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1483 g1483 937 g937 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 71884) h  -- d = 71884: 17 | 2^71884+1, 287537+1
    rw [show (2:ℕ) ^ 71884 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 103 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 103 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g287537 : 287537 ∈ P := S2 287537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 287537 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 287537 g287537 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 71948) h  -- d = 71948: 5 | 2590129+1, 179+1
    rw [show (2:ℕ) ^ 71948 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 103 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 103 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2590129 : 2590129 ∈ P := S2 2590129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2590129 (by norm_num))
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 2590129 g2590129 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2590129 g2590129 179 g179 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72052) h  -- d = 72052: 5^2 | 1729249+1
    rw [show (2:ℕ) ^ 72052 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 104 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 104 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1729249 : 1729249 ∈ P := S2 1729249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1729249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1729249 g1729249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72172) h  -- d = 72172: 17 | 2^72172+1, 67+1
    rw [show (2:ℕ) ^ 72172 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 104 * 2 ^ 172 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 104 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g288689 : 288689 ∈ P := S2 288689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 288689 (by norm_num))
    have g9623 : 9623 ∈ P := S1 9623 (by norm_num) (by norm_num) (hnz (by norm_num)) 288689 g288689 (by norm_num)
    have g401 : 401 ∈ P := S1 401 (by norm_num) (by norm_num) (hnz (by norm_num)) 9623 g9623 (by norm_num)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 401 g401 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72236) h  -- d = 72236: 17 | 2^72236+1, 13869313+1
    rw [show (2:ℕ) ^ 72236 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 105 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 105 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13869313 : 13869313 ∈ P := S2 13869313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13869313 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 13869313 g13869313 (by norm_num)

theorem vb1_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({72308, 72316, 72356, 72476, 72484, 72524, 72532, 72596, 72724, 72764, 72796, 72836, 72868, 72916, 73244, 73468, 73484, 73588, 73604, 74156, 74372, 74548, 74644, 74684, 74804} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72308) h  -- d = 72308: 5 | 269+1, 19+1
    rw [show (2:ℕ) ^ 72308 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 105 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 105 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9544657 : 9544657 ∈ P := S2 9544657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9544657 (by norm_num))
    have g269 : 269 ∈ P := S1 269 (by norm_num) (by norm_num) (hnz (by norm_num)) 9544657 g9544657 (by norm_num)
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 9544657 g9544657 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 269 g269 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72316) h  -- d = 72316: 17 | 2^72316+1, 3760433+1
    rw [show (2:ℕ) ^ 72316 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 105 * 2 ^ 116 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 105 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3760433 : 3760433 ∈ P := S2 3760433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3760433 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 3760433 g3760433 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72356) h  -- d = 72356: 137 | 547+1, 252079+1
    rw [show (2:ℕ) ^ 72356 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 105 * 2 ^ 156 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 105 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g15628897 : 15628897 ∈ P := S2 15628897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15628897 (by norm_num))
    have g252079 : 252079 ∈ P := S1 252079 (by norm_num) (by norm_num) (hnz (by norm_num)) 15628897 g15628897 (by norm_num)
    exact absurd (S3 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 252079 g252079 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72476) h  -- d = 72476: 7 | 579809+1, 251+1
    rw [show (2:ℕ) ^ 72476 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 106 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 106 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g579809 : 579809 ∈ P := S2 579809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 579809 (by norm_num))
    have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 579809 g579809 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 579809 g579809 251 g251 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72484) h  -- d = 72484: 5 | 839+1, 12959+1
    rw [show (2:ℕ) ^ 72484 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 106 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 106 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21745201 : 21745201 ∈ P := S2 21745201 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21745201 (by norm_num))
    have g839 : 839 ∈ P := S1 839 (by norm_num) (by norm_num) (hnz (by norm_num)) 21745201 g21745201 (by norm_num)
    have g12959 : 12959 ∈ P := S1 12959 (by norm_num) (by norm_num) (hnz (by norm_num)) 21745201 g21745201 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 839 g839 12959 g12959 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72524) h  -- d = 72524: 11 | 1450481+1, 21977+1
    rw [show (2:ℕ) ^ 72524 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 106 * 2 ^ 124 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 106 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1450481 : 1450481 ∈ P := S2 1450481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1450481 (by norm_num))
    have g21977 : 21977 ∈ P := S1 21977 (by norm_num) (by norm_num) (hnz (by norm_num)) 1450481 g1450481 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1450481 g1450481 21977 g21977 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72532) h  -- d = 72532: 17 | 2^72532+1, 13055761+1
    rw [show (2:ℕ) ^ 72532 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 106 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 106 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13055761 : 13055761 ∈ P := S2 13055761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13055761 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 13055761 g13055761 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72596) h  -- d = 72596: 13 | 233+1, 727+1
    rw [show (2:ℕ) ^ 72596 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 106 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 106 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4065377 : 4065377 ∈ P := S2 4065377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4065377 (by norm_num))
    have g677563 : 677563 ∈ P := S1 677563 (by norm_num) (by norm_num) (hnz (by norm_num)) 4065377 g4065377 (by norm_num)
    have g233 : 233 ∈ P := S1 233 (by norm_num) (by norm_num) (hnz (by norm_num)) 677563 g677563 (by norm_num)
    have g727 : 727 ∈ P := S1 727 (by norm_num) (by norm_num) (hnz (by norm_num)) 677563 g677563 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 233 g233 727 g727 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72724) h  -- d = 72724: 5^2 | 449+1
    rw [show (2:ℕ) ^ 72724 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 107 * 2 ^ 124 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 107 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g290897 : 290897 ∈ P := S2 290897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 290897 (by norm_num))
    have g5387 : 5387 ∈ P := S1 5387 (by norm_num) (by norm_num) (hnz (by norm_num)) 290897 g290897 (by norm_num)
    have g449 : 449 ∈ P := S1 449 (by norm_num) (by norm_num) (hnz (by norm_num)) 5387 g5387 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 449 g449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72764) h  -- d = 72764: 7 | 3201617+1, 41+1
    rw [show (2:ℕ) ^ 72764 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 107 * 2 ^ 164 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 107 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3201617 : 3201617 ∈ P := S2 3201617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3201617 (by norm_num))
    have g2459 : 2459 ∈ P := S1 2459 (by norm_num) (by norm_num) (hnz (by norm_num)) 3201617 g3201617 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 2459 g2459 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3201617 g3201617 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72796) h  -- d = 72796: 5 | 7861969+1, 18719+1
    rw [show (2:ℕ) ^ 72796 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 107 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 107 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15723937 : 15723937 ∈ P := S2 15723937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15723937 (by norm_num))
    have g7861969 : 7861969 ∈ P := S1 7861969 (by norm_num) (by norm_num) (hnz (by norm_num)) 15723937 g15723937 (by norm_num)
    have g786197 : 786197 ∈ P := S1 786197 (by norm_num) (by norm_num) (hnz (by norm_num)) 7861969 g7861969 (by norm_num)
    have g18719 : 18719 ∈ P := S1 18719 (by norm_num) (by norm_num) (hnz (by norm_num)) 786197 g786197 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7861969 g7861969 18719 g18719 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72836) h  -- d = 72836: 5 | 582689+1, 388459+1
    rw [show (2:ℕ) ^ 72836 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 108 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 108 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g582689 : 582689 ∈ P := S2 582689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 582689 (by norm_num))
    have g2330753 : 2330753 ∈ P := S2 2330753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2330753 (by norm_num))
    have g388459 : 388459 ∈ P := S1 388459 (by norm_num) (by norm_num) (hnz (by norm_num)) 2330753 g2330753 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 582689 g582689 388459 g388459 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72868) h  -- d = 72868: 17 | 2^72868+1, 67+1
    rw [show (2:ℕ) ^ 72868 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 108 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 108 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1748833 : 1748833 ∈ P := S2 1748833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1748833 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 1748833 g1748833 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72916) h  -- d = 72916: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 72916 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 108 * 2 ^ 116 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 108 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2624977 : 2624977 ∈ P := S2 2624977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2624977 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 2624977 g2624977 (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 2624977 g2624977 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 73244) h  -- d = 73244: 7^2 | 6761+1
    rw [show (2:ℕ) ^ 73244 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 110 * 2 ^ 44 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 110 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g878929 : 878929 ∈ P := S2 878929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 878929 (by norm_num))
    have g6761 : 6761 ∈ P := S1 6761 (by norm_num) (by norm_num) (hnz (by norm_num)) 878929 g878929 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 6761 g6761 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 73468) h  -- d = 73468: 5^2 | 2644849+1
    rw [show (2:ℕ) ^ 73468 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 111 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 111 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2644849 : 2644849 ∈ P := S2 2644849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2644849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2644849 g2644849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 73484) h  -- d = 73484: 5^2 | 81649+1
    rw [show (2:ℕ) ^ 73484 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 111 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 111 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5878721 : 5878721 ∈ P := S2 5878721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5878721 (by norm_num))
    have g979787 : 979787 ∈ P := S1 979787 (by norm_num) (by norm_num) (hnz (by norm_num)) 5878721 g5878721 (by norm_num)
    have g81649 : 81649 ∈ P := S1 81649 (by norm_num) (by norm_num) (hnz (by norm_num)) 979787 g979787 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 81649 g81649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 73588) h  -- d = 73588: 23 | 294353+1, 137+1
    rw [show (2:ℕ) ^ 73588 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 111 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 111 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g294353 : 294353 ∈ P := S2 294353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 294353 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 294353 g294353 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 73604) h  -- d = 73604: 11^2 | 12365473+1
    rw [show (2:ℕ) ^ 73604 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 112 * 2 ^ 4 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 112 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12365473 : 12365473 ∈ P := S2 12365473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12365473 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 12365473 g12365473 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 74156) h  -- d = 74156: 5 | 109+1, 79+1
    rw [show (2:ℕ) ^ 74156 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 114 * 2 ^ 156 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 114 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g889873 : 889873 ∈ P := S2 889873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 889873 (by norm_num))
    have g444937 : 444937 ∈ P := S1 444937 (by norm_num) (by norm_num) (hnz (by norm_num)) 889873 g889873 (by norm_num)
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 444937 g444937 (by norm_num)
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 444937 g444937 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 109 g109 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 74372) h  -- d = 74372: 5 | 7734689+1, 59+1
    rw [show (2:ℕ) ^ 74372 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 115 * 2 ^ 172 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 115 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7734689 : 7734689 ∈ P := S2 7734689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7734689 (by norm_num))
    have g1061 : 1061 ∈ P := S1 1061 (by norm_num) (by norm_num) (hnz (by norm_num)) 7734689 g7734689 (by norm_num)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 1061 g1061 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7734689 g7734689 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 74548) h  -- d = 74548: 5 | 19+1, 239+1
    rw [show (2:ℕ) ^ 74548 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 116 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 116 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1789153 : 1789153 ∈ P := S2 1789153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1789153 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1789153 g1789153 (by norm_num)
    have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 1789153 g1789153 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 239 g239 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 74644) h  -- d = 74644: 17 | 2^74644+1, 895729+1
    rw [show (2:ℕ) ^ 74644 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 117 * 2 ^ 44 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 117 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1791457 : 1791457 ∈ P := S2 1791457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1791457 (by norm_num))
    have g895729 : 895729 ∈ P := S1 895729 (by norm_num) (by norm_num) (hnz (by norm_num)) 1791457 g1791457 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 895729 g895729 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 74684) h  -- d = 74684: 5^2 | 199+1
    rw [show (2:ℕ) ^ 74684 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 117 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 117 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4481041 : 4481041 ∈ P := S2 4481041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4481041 (by norm_num))
    have g2381 : 2381 ∈ P := S1 2381 (by norm_num) (by norm_num) (hnz (by norm_num)) 4481041 g4481041 (by norm_num)
    have g397 : 397 ∈ P := S1 397 (by norm_num) (by norm_num) (hnz (by norm_num)) 2381 g2381 (by norm_num)
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 397 g397 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 74804) h  -- d = 74804: 5^2 | 897649+1
    rw [show (2:ℕ) ^ 74804 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 118 * 2 ^ 4 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 118 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g897649 : 897649 ∈ P := S2 897649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 897649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 897649 g897649 (by norm_num)

theorem vb1_c7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({75092, 75148, 75212, 75476, 75652, 75668, 75676, 75836, 76148, 76564, 76652, 76796, 76948, 76996, 77092, 77236, 77276, 77284, 77524, 77668, 77828, 77876, 77884, 78212, 78724} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 75092) h  -- d = 75092: 7^2 | 4801+1
    rw [show (2:ℕ) ^ 75092 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 119 * 2 ^ 92 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 119 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33040481 : 33040481 ∈ P := S2 33040481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33040481 (by norm_num))
    have g4801 : 4801 ∈ P := S1 4801 (by norm_num) (by norm_num) (hnz (by norm_num)) 33040481 g33040481 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4801 g4801 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 75148) h  -- d = 75148: 17 | 2^75148+1, 300593+1
    rw [show (2:ℕ) ^ 75148 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 119 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 119 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g300593 : 300593 ∈ P := S2 300593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 300593 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 300593 g300593 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 75212) h  -- d = 75212: 17^2 | 601697+1
    rw [show (2:ℕ) ^ 75212 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 120 * 2 ^ 12 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 120 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g601697 : 601697 ∈ P := S2 601697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 601697 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 601697 g601697 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 75476) h  -- d = 75476: 5^2 | 6599+1
    rw [show (2:ℕ) ^ 75476 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 121 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 121 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2415233 : 2415233 ∈ P := S2 2415233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2415233 (by norm_num))
    have g6599 : 6599 ∈ P := S1 6599 (by norm_num) (by norm_num) (hnz (by norm_num)) 2415233 g2415233 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6599 g6599 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 75652) h  -- d = 75652: 5 | 4841729+1, 2339+1
    rw [show (2:ℕ) ^ 75652 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 122 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 122 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4841729 : 4841729 ∈ P := S2 4841729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4841729 (by norm_num))
    have g2339 : 2339 ∈ P := S1 2339 (by norm_num) (by norm_num) (hnz (by norm_num)) 4841729 g4841729 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4841729 g4841729 2339 g2339 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 75668) h  -- d = 75668: 17 | 2^75668+1, 4759+1
    rw [show (2:ℕ) ^ 75668 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 122 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 122 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1513361 : 1513361 ∈ P := S2 1513361 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1513361 (by norm_num))
    have g4759 : 4759 ∈ P := S1 4759 (by norm_num) (by norm_num) (hnz (by norm_num)) 1513361 g1513361 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 4759 g4759 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 75676) h  -- d = 75676: 7 | 5448673+1, 41+1
    rw [show (2:ℕ) ^ 75676 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 122 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 122 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5448673 : 5448673 ∈ P := S2 5448673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5448673 (by norm_num))
    have g35381 : 35381 ∈ P := S1 35381 (by norm_num) (by norm_num) (hnz (by norm_num)) 5448673 g5448673 (by norm_num)
    have g5897 : 5897 ∈ P := S1 5897 (by norm_num) (by norm_num) (hnz (by norm_num)) 35381 g35381 (by norm_num)
    have g983 : 983 ∈ P := S1 983 (by norm_num) (by norm_num) (hnz (by norm_num)) 5897 g5897 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 983 g983 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 5448673 g5448673 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 75836) h  -- d = 75836: 5^2 | 337049+1
    rw [show (2:ℕ) ^ 75836 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 123 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 123 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6066881 : 6066881 ∈ P := S2 6066881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6066881 (by norm_num))
    have g337049 : 337049 ∈ P := S1 337049 (by norm_num) (by norm_num) (hnz (by norm_num)) 6066881 g6066881 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 337049 g337049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 76148) h  -- d = 76148: 7 | 167+1, 13+1
    rw [show (2:ℕ) ^ 76148 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 124 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 124 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6396433 : 6396433 ∈ P := S2 6396433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6396433 (by norm_num))
    have g167 : 167 ∈ P := S1 167 (by norm_num) (by norm_num) (hnz (by norm_num)) 6396433 g6396433 (by norm_num)
    have g1741 : 1741 ∈ P := S1 1741 (by norm_num) (by norm_num) (hnz (by norm_num)) 6396433 g6396433 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1741 g1741 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 167 g167 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 76564) h  -- d = 76564: 5 | 5512609+1, 29+1
    rw [show (2:ℕ) ^ 76564 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 126 * 2 ^ 164 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 126 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5512609 : 5512609 ∈ P := S2 5512609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5512609 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 5512609 g5512609 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5512609 g5512609 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 76652) h  -- d = 76652: 7 | 27288113+1, 41+1
    rw [show (2:ℕ) ^ 76652 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 127 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 127 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27288113 : 27288113 ∈ P := S2 27288113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27288113 (by norm_num))
    have g649717 : 649717 ∈ P := S1 649717 (by norm_num) (by norm_num) (hnz (by norm_num)) 27288113 g27288113 (by norm_num)
    have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 649717 g649717 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 27288113 g27288113 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 76796) h  -- d = 76796: 5 | 409579+1, 20479+1
    rw [show (2:ℕ) ^ 76796 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 127 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 127 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2457473 : 2457473 ∈ P := S2 2457473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2457473 (by norm_num))
    have g409579 : 409579 ∈ P := S1 409579 (by norm_num) (by norm_num) (hnz (by norm_num)) 2457473 g2457473 (by norm_num)
    have g20479 : 20479 ∈ P := S1 20479 (by norm_num) (by norm_num) (hnz (by norm_num)) 409579 g409579 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 409579 g409579 20479 g20479 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 76948) h  -- d = 76948: 5 | 24315569+1, 19+1
    rw [show (2:ℕ) ^ 76948 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 128 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 128 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24315569 : 24315569 ∈ P := S2 24315569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24315569 (by norm_num))
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 24315569 g24315569 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 24315569 g24315569 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 76996) h  -- d = 76996: 11^2 | 461977+1
    rw [show (2:ℕ) ^ 76996 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 128 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 128 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g923953 : 923953 ∈ P := S2 923953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 923953 (by norm_num))
    have g461977 : 461977 ∈ P := S1 461977 (by norm_num) (by norm_num) (hnz (by norm_num)) 923953 g923953 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 461977 g461977 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 77092) h  -- d = 77092: 17 | 2^77092+1, 11409617+1
    rw [show (2:ℕ) ^ 77092 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 129 * 2 ^ 92 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 129 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11409617 : 11409617 ∈ P := S2 11409617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11409617 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 11409617 g11409617 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 77236) h  -- d = 77236: 7 | 223+1, 2309+1
    rw [show (2:ℕ) ^ 77236 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 130 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 130 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3089441 : 3089441 ∈ P := S2 3089441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3089441 (by norm_num))
    have g223 : 223 ∈ P := S1 223 (by norm_num) (by norm_num) (hnz (by norm_num)) 3089441 g3089441 (by norm_num)
    have g2309 : 2309 ∈ P := S1 2309 (by norm_num) (by norm_num) (hnz (by norm_num)) 3089441 g3089441 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 223 g223 2309 g2309 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 77276) h  -- d = 77276: 23 | 927313+1, 137+1
    rw [show (2:ℕ) ^ 77276 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 130 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 130 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g927313 : 927313 ∈ P := S2 927313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 927313 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 927313 g927313 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 77284) h  -- d = 77284: 17 | 2^77284+1, 67+1
    rw [show (2:ℕ) ^ 77284 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 130 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 130 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g309137 : 309137 ∈ P := S2 309137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 309137 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 309137 g309137 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 77524) h  -- d = 77524: 5 | 930289+1, 2269+1
    rw [show (2:ℕ) ^ 77524 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 131 * 2 ^ 124 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 131 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g930289 : 930289 ∈ P := S2 930289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 930289 (by norm_num))
    have g2269 : 2269 ∈ P := S1 2269 (by norm_num) (by norm_num) (hnz (by norm_num)) 930289 g930289 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 930289 g930289 2269 g2269 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 77668) h  -- d = 77668: 19^2 | 39144673+1
    rw [show (2:ℕ) ^ 77668 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 132 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 132 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39144673 : 39144673 ∈ P := S2 39144673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39144673 (by norm_num))
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 39144673 g39144673 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 77828) h  -- d = 77828: 5^2 | 33149+1
    rw [show (2:ℕ) ^ 77828 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 133 * 2 ^ 28 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 133 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7160177 : 7160177 ∈ P := S2 7160177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7160177 (by norm_num))
    have g1193363 : 1193363 ∈ P := S1 1193363 (by norm_num) (by norm_num) (hnz (by norm_num)) 7160177 g7160177 (by norm_num)
    have g33149 : 33149 ∈ P := S1 33149 (by norm_num) (by norm_num) (hnz (by norm_num)) 1193363 g1193363 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 33149 g33149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 77876) h  -- d = 77876: 5 | 623009+1, 19+1
    rw [show (2:ℕ) ^ 77876 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 133 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 133 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g623009 : 623009 ∈ P := S2 623009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 623009 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 623009 g623009 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 623009 g623009 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 77884) h  -- d = 77884: 137 | 311537+1, 547+1
    rw [show (2:ℕ) ^ 77884 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 133 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 133 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g311537 : 311537 ∈ P := S2 311537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 311537 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 311537 g311537 547 g547 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 78212) h  -- d = 78212: 7 | 27217777+1, 13+1
    rw [show (2:ℕ) ^ 78212 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 135 * 2 ^ 12 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 135 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27217777 : 27217777 ∈ P := S2 27217777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27217777 (by norm_num))
    have g6569809 : 6569809 ∈ P := S2 6569809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6569809 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 6569809 g6569809 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 27217777 g27217777 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 78724) h  -- d = 78724: 17 | 2^78724+1, 944689+1
    rw [show (2:ℕ) ^ 78724 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 137 * 2 ^ 124 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 137 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g944689 : 944689 ∈ P := S2 944689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 944689 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 944689 g944689 (by norm_num)

theorem vb1_c8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({78796, 79052, 79348, 79364, 79444, 79708, 79796, 79852, 79916, 79972, 80188} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 78796) h  -- d = 78796: 7 | 13+1, 305633+1
    rw [show (2:ℕ) ^ 78796 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 137 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 137 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4727761 : 4727761 ∈ P := S2 4727761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4727761 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 4727761 g4727761 (by norm_num)
    have g20171777 : 20171777 ∈ P := S2 20171777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20171777 (by norm_num))
    have g305633 : 305633 ∈ P := S1 305633 (by norm_num) (by norm_num) (hnz (by norm_num)) 20171777 g20171777 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 305633 g305633 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 79052) h  -- d = 79052: 5^2 | 17707649+1
    rw [show (2:ℕ) ^ 79052 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 139 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 139 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17707649 : 17707649 ∈ P := S2 17707649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17707649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 17707649 g17707649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 79348) h  -- d = 79348: 17^2 | 10473937+1
    rw [show (2:ℕ) ^ 79348 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 140 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 140 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10473937 : 10473937 ∈ P := S2 10473937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10473937 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 10473937 g10473937 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 79364) h  -- d = 79364: 17 | 2^79364+1, 64667+1
    rw [show (2:ℕ) ^ 79364 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 140 * 2 ^ 164 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 140 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3492017 : 3492017 ∈ P := S2 3492017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3492017 (by norm_num))
    have g64667 : 64667 ∈ P := S1 64667 (by norm_num) (by norm_num) (hnz (by norm_num)) 3492017 g3492017 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 64667 g64667 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 79444) h  -- d = 79444: 23 | 137+1, 2207+1
    rw [show (2:ℕ) ^ 79444 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 141 * 2 ^ 44 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 141 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g317777 : 317777 ∈ P := S2 317777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 317777 (by norm_num))
    have g52963 : 52963 ∈ P := S1 52963 (by norm_num) (by norm_num) (hnz (by norm_num)) 317777 g317777 (by norm_num)
    have g13241 : 13241 ∈ P := S1 13241 (by norm_num) (by norm_num) (hnz (by norm_num)) 52963 g52963 (by norm_num)
    have g2207 : 2207 ∈ P := S1 2207 (by norm_num) (by norm_num) (hnz (by norm_num)) 13241 g13241 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 2207 g2207 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 79708) h  -- d = 79708: 17 | 2^79708+1, 17713+1
    rw [show (2:ℕ) ^ 79708 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 142 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 142 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g318833 : 318833 ∈ P := S2 318833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 318833 (by norm_num))
    have g17713 : 17713 ∈ P := S1 17713 (by norm_num) (by norm_num) (hnz (by norm_num)) 318833 g318833 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 17713 g17713 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 79796) h  -- d = 79796: 13^2 | 957553+1
    rw [show (2:ℕ) ^ 79796 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 142 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 142 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g957553 : 957553 ∈ P := S2 957553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 957553 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 957553 g957553 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 79852) h  -- d = 79852: 5^2 | 1499+1
    rw [show (2:ℕ) ^ 79852 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 143 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 143 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11818097 : 11818097 ∈ P := S2 11818097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11818097 (by norm_num))
    have g656561 : 656561 ∈ P := S1 656561 (by norm_num) (by norm_num) (hnz (by norm_num)) 11818097 g11818097 (by norm_num)
    have g1499 : 1499 ∈ P := S1 1499 (by norm_num) (by norm_num) (hnz (by norm_num)) 656561 g656561 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1499 g1499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 79916) h  -- d = 79916: 17 | 2^79916+1, 101+1
    rw [show (2:ℕ) ^ 79916 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 143 * 2 ^ 116 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 143 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g639329 : 639329 ∈ P := S2 639329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 639329 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 639329 g639329 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 101 g101 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 79972) h  -- d = 79972: 5 | 59+1, 19+1
    rw [show (2:ℕ) ^ 79972 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 143 * 2 ^ 172 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 143 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3838657 : 3838657 ∈ P := S2 3838657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3838657 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 3838657 g3838657 (by norm_num)
    have g32531 : 32531 ∈ P := S1 32531 (by norm_num) (by norm_num) (hnz (by norm_num)) 3838657 g3838657 (by norm_num)
    have g2711 : 2711 ∈ P := S1 2711 (by norm_num) (by norm_num) (hnz (by norm_num)) 32531 g32531 (by norm_num)
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 2711 g2711 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 80188) h  -- d = 80188: 23 | 229+1, 137+1
    rw [show (2:ℕ) ^ 80188 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 144 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 144 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g962257 : 962257 ∈ P := S2 962257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 962257 (by norm_num))
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 962257 g962257 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 229 g229 137 g137 (by norm_num) (by norm_num)) (by norm_num)

theorem vb1_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ (({52868, 53068, 53236, 53308, 53348, 53356, 53852, 54716, 54748, 54844, 55028, 55364, 55652, 55772, 55852, 56228, 56324, 56692, 56828, 56884, 57436, 57548, 57748, 57796, 58012} : Finset ℕ) ∪
      ({58076, 58108, 58132, 58196, 58372, 58484, 58532, 58628, 58868, 58892, 58948, 59012, 59084, 59284, 59308, 59428, 59468, 59788, 60052, 60596, 60692, 60748, 60868, 60932, 61084} : Finset ℕ) ∪
      ({61396, 61532, 61604, 61612, 61804, 61844, 62044, 62108, 62276, 62476, 62516, 62588, 62596, 62684, 62732, 63044, 63164, 63268, 63412, 63548, 63676, 63724, 63836, 63892, 64132} : Finset ℕ) ∪
      ({64348, 64364, 64388, 64444, 64508, 64556, 64916, 64924, 65524, 65708, 65788, 65924, 66076, 66244, 66292, 66412, 66476, 66524, 66532, 66604, 66628, 66812, 66868, 66964, 66988} : Finset ℕ) ∪
      ({67556, 67604, 67684, 67708, 67748, 68164, 68308, 68372, 68428, 68468, 68492, 68636, 68668, 68708, 69028, 69164, 69196, 69268, 69308, 69532, 69548, 69572, 69604, 69724, 69788} : Finset ℕ) ∪
      ({69884, 69908, 69932, 69964, 70052, 70076, 70204, 70276, 70324, 70372, 70628, 70636, 70844, 70948, 71132, 71164, 71636, 71716, 71756, 71836, 71884, 71948, 72052, 72172, 72236} : Finset ℕ) ∪
      ({72308, 72316, 72356, 72476, 72484, 72524, 72532, 72596, 72724, 72764, 72796, 72836, 72868, 72916, 73244, 73468, 73484, 73588, 73604, 74156, 74372, 74548, 74644, 74684, 74804} : Finset ℕ) ∪
      ({75092, 75148, 75212, 75476, 75652, 75668, 75676, 75836, 76148, 76564, 76652, 76796, 76948, 76996, 77092, 77236, 77276, 77284, 77524, 77668, 77828, 77876, 77884, 78212, 78724} : Finset ℕ) ∪
      ({78796, 79052, 79348, 79364, 79444, 79708, 79796, 79852, 79916, 79972, 80188} : Finset ℕ)),
      m % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · exact vb1_c0 hP h3P E d h
  · exact vb1_c1 hP h3P E d h
  · exact vb1_c2 hP h3P E d h
  · exact vb1_c3 hP h3P E d h
  · exact vb1_c4 hP h3P E d h
  · exact vb1_c5 hP h3P E d h
  · exact vb1_c6 hP h3P E d h
  · exact vb1_c7 hP h3P E d h
  · exact vb1_c8 hP h3P E d h

-- Section 2. The step.
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he b2 b3 hf b5 _ b7 => ?_⟩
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
  have t1 := vb1_sieve hP h3P E
  rw [ha] at t1
  have hsub : ∀ k ∈ ({13217, 13267, 13309, 13327, 13337, 13339, 13463, 13679, 13687, 13711, 13757, 13841, 13913, 13943, 13963, 14057, 14081, 14173, 14207, 14221, 14359, 14387, 14437, 14449, 14503, 14519, 14527, 14533, 14549, 14593, 14621, 14633, 14657, 14717, 14723, 14737, 14753, 14771, 14821, 14827} ∪
      {14857, 14867, 14947, 15013, 15149, 15173, 15187, 15217, 15233, 15271, 15349, 15383, 15401, 15403, 15451, 15461, 15511, 15527, 15569, 15619, 15629, 15647, 15649, 15671, 15683, 15761, 15791, 15817, 15853, 15887, 15919, 15931, 15959, 15973, 16033, 16087, 16091, 16097, 16111, 16127} ∪
      {16139, 16229, 16231, 16381, 16427, 16447, 16481, 16519, 16561, 16573, 16603, 16619, 16631, 16633, 16651, 16657, 16703, 16717, 16741, 16747, 16889, 16901, 16921, 16927, 16937, 17041, 17077, 17093, 17107, 17117, 17123, 17159, 17167, 17177, 17257, 17291, 17299, 17317, 17327, 17383} ∪
      {17387, 17393, 17401, 17431, 17447, 17471, 17477, 17483, 17491, 17513, 17519, 17551, 17569, 17581, 17593, 17657, 17659, 17711, 17737, 17783, 17791, 17909, 17929, 17939, 17959, 17971, 17987, 18013, 18043, 18059, 18077, 18079, 18089, 18119, 18121, 18131, 18133, 18149, 18181, 18191} ∪
      {18199, 18209, 18217, 18229, 18311, 18367, 18371, 18397, 18401, 18539, 18593, 18637, 18661, 18671, 18701, 18773, 18787, 18803, 18869, 18913, 18917, 18919, 18959, 19037, 19141, 19163, 19199, 19237, 19249, 19273, 19309, 19319, 19321, 19381, 19417, 19457, 19469, 19471, 19553, 19681} ∪
      {19699, 19763, 19837, 19841, 19861, 19927, 19949, 19963, 19979, 19993, 20047} : Finset ℕ),
      4 * k ∈ (({52868, 53068, 53236, 53308, 53348, 53356, 53852, 54716, 54748, 54844, 55028, 55364, 55652, 55772, 55852, 56228, 56324, 56692, 56828, 56884, 57436, 57548, 57748, 57796, 58012} : Finset ℕ) ∪
      ({58076, 58108, 58132, 58196, 58372, 58484, 58532, 58628, 58868, 58892, 58948, 59012, 59084, 59284, 59308, 59428, 59468, 59788, 60052, 60596, 60692, 60748, 60868, 60932, 61084} : Finset ℕ) ∪
      ({61396, 61532, 61604, 61612, 61804, 61844, 62044, 62108, 62276, 62476, 62516, 62588, 62596, 62684, 62732, 63044, 63164, 63268, 63412, 63548, 63676, 63724, 63836, 63892, 64132} : Finset ℕ) ∪
      ({64348, 64364, 64388, 64444, 64508, 64556, 64916, 64924, 65524, 65708, 65788, 65924, 66076, 66244, 66292, 66412, 66476, 66524, 66532, 66604, 66628, 66812, 66868, 66964, 66988} : Finset ℕ) ∪
      ({67556, 67604, 67684, 67708, 67748, 68164, 68308, 68372, 68428, 68468, 68492, 68636, 68668, 68708, 69028, 69164, 69196, 69268, 69308, 69532, 69548, 69572, 69604, 69724, 69788} : Finset ℕ) ∪
      ({69884, 69908, 69932, 69964, 70052, 70076, 70204, 70276, 70324, 70372, 70628, 70636, 70844, 70948, 71132, 71164, 71636, 71716, 71756, 71836, 71884, 71948, 72052, 72172, 72236} : Finset ℕ) ∪
      ({72308, 72316, 72356, 72476, 72484, 72524, 72532, 72596, 72724, 72764, 72796, 72836, 72868, 72916, 73244, 73468, 73484, 73588, 73604, 74156, 74372, 74548, 74644, 74684, 74804} : Finset ℕ) ∪
      ({75092, 75148, 75212, 75476, 75652, 75668, 75676, 75836, 76148, 76564, 76652, 76796, 76948, 76996, 77092, 77236, 77276, 77284, 77524, 77668, 77828, 77876, 77884, 78212, 78724} : Finset ℕ) ∪
      ({78796, 79052, 79348, 79364, 79444, 79708, 79796, 79852, 79916, 79972, 80188} : Finset ℕ)) := by decide +kernel
  have hK : ∀ k ∈ ({13217, 13267, 13309, 13327, 13337, 13339, 13463, 13679, 13687, 13711, 13757, 13841, 13913, 13943, 13963, 14057, 14081, 14173, 14207, 14221, 14359, 14387, 14437, 14449, 14503, 14519, 14527, 14533, 14549, 14593, 14621, 14633, 14657, 14717, 14723, 14737, 14753, 14771, 14821, 14827} ∪
      {14857, 14867, 14947, 15013, 15149, 15173, 15187, 15217, 15233, 15271, 15349, 15383, 15401, 15403, 15451, 15461, 15511, 15527, 15569, 15619, 15629, 15647, 15649, 15671, 15683, 15761, 15791, 15817, 15853, 15887, 15919, 15931, 15959, 15973, 16033, 16087, 16091, 16097, 16111, 16127} ∪
      {16139, 16229, 16231, 16381, 16427, 16447, 16481, 16519, 16561, 16573, 16603, 16619, 16631, 16633, 16651, 16657, 16703, 16717, 16741, 16747, 16889, 16901, 16921, 16927, 16937, 17041, 17077, 17093, 17107, 17117, 17123, 17159, 17167, 17177, 17257, 17291, 17299, 17317, 17327, 17383} ∪
      {17387, 17393, 17401, 17431, 17447, 17471, 17477, 17483, 17491, 17513, 17519, 17551, 17569, 17581, 17593, 17657, 17659, 17711, 17737, 17783, 17791, 17909, 17929, 17939, 17959, 17971, 17987, 18013, 18043, 18059, 18077, 18079, 18089, 18119, 18121, 18131, 18133, 18149, 18181, 18191} ∪
      {18199, 18209, 18217, 18229, 18311, 18367, 18371, 18397, 18401, 18539, 18593, 18637, 18661, 18671, 18701, 18773, 18787, 18803, 18869, 18913, 18917, 18919, 18959, 19037, 19141, 19163, 19199, 19237, 19249, 19273, 19309, 19319, 19321, 19381, 19417, 19457, 19469, 19471, 19553, 19681} ∪
      {19699, 19763, 19837, 19841, 19861, 19927, 19949, 19963, 19979, 19993, 20047} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k := fun k hk => by
    have := t1 _ (hsub k hk)
    rwa [show 2 * (4 * k) = 8 * k by ring] at this
  by_cases hc : padicValNat 2 n % 712 = 356
  · exact (h1 n h hiff he b2 b3 hf hc hK b5 b7).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 hf hc hK b5 b7).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
