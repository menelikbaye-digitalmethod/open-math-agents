import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 19, a = padicValNat 2 n = 4 mod 8, a >= 262, and a avoids the classes excluded there)
-- by whether a = padicValNat 2 n is an odd multiple of 524 (the smallest class d = 4 mod 8 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^19 + 1) prod (p + 1) = 2^(a+1) 3^19 prod p over the simple primes p.
-- Since a = 4 mod 8, only classes d = 4 mod 8 matter. The new classes d = 4k beyond the parent's range
-- 400 are listed as k in the hypotheses below (a mod 8k <> 4k).
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   y84_sieve: a is no odd multiple of any of 237 new values d = 4 mod 8, 452 <= d <= 45748,
--   none of them an odd multiple of a class d <= 400 excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^19 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in a prime with two sources (167), a prime dividing both 2^d+1 and some p+1 (29), a square dividing some p+1 (41).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the new classes give every k listed (checked by decide +kernel), then the case split.
--
-- H1 (OPEN): a mod 1048 = 524.   H2 (OPEN): a mod 1048 <> 524.
-- Both keep all parent conditions except the parent's list of k (classes 4k up to 25892), which is dropped
-- to make room: those classes follow from the other conditions by the parent file's sieve (x53_sieve),
-- so a proof of H1 or H2 can recover them with no hypothesis. The new classes below are disjoint from them.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1 hiding H1 H2 main

-- H1: a is bounded when a mod 1048 = 524.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 8 = 4 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 1048 = 524 →
    (∀ k ∈ ({113, 179, 181, 197, 277, 313, 461, 479, 577, 599, 613, 661, 673, 691, 733, 797, 829, 839, 877, 947, 967, 1051, 1093, 1279, 1301, 1361, 1423, 1453, 1867, 2089, 2143, 2153, 2579, 2591, 2609, 2671, 2683, 2749, 2791, 2843} ∪
      {2857, 2927, 3257, 3313, 3323, 3637, 3701, 3767, 3931, 4001, 4003, 4133, 4457, 4591, 4597, 5077, 5231, 6491, 6521, 6553, 6577, 6599, 6691, 6701, 6763, 6793, 6863, 6869, 6871, 6883, 6899, 6961, 6967, 6991, 6997, 7027, 7103, 7109, 7127, 7159} ∪
      {7207, 7237, 7297, 7333, 7349, 7351, 7393, 7433, 7459, 7477, 7541, 7561, 7583, 7621, 7639, 7687, 7691, 7699, 7723, 7727, 7753, 7757, 7759, 7793, 7823, 7853, 7907, 7949, 8039, 8059, 8069, 8089, 8171, 8209, 8233, 8237, 8317, 8329, 8353, 8387} ∪
      {8443, 8461, 8521, 8539, 8543, 8627, 8641, 8647, 8663, 8681, 8693, 8707, 8713, 8731, 8737, 8741, 8747, 8753, 8761, 8831, 8837, 8839, 8867, 8887, 8923, 8969, 8971, 8999, 9029, 9049, 9067, 9091, 9103, 9151, 9157, 9203, 9221, 9239, 9277, 9293} ∪
      {9311, 9337, 9391, 9413, 9433, 9491, 9497, 9511, 9539, 9547, 9587, 9613, 9629, 9631, 9643, 9697, 9721, 9749, 9767, 9787, 9829, 9839, 9851, 9857, 9859, 9887, 9923, 9929, 9973, 10009, 10091, 10111, 10133, 10141, 10163, 10169, 10177, 10243, 10253, 10271} ∪
      {10273, 10321, 10391, 10427, 10433, 10463, 10477, 10589, 10597, 10613, 10651, 10657, 10733, 10739, 10771, 10799, 10831, 10853, 10861, 10891, 10909, 10957, 10979, 10987, 10993, 11027, 11171, 11173, 11177, 11239, 11287, 11353, 11383, 11393, 11399, 11423, 11437} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k) →
    padicValNat 2 n % 584 ≠ 292 →
    padicValNat 2 n % 808 ≠ 404 →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 1048 <> 524.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 8 = 4 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 1048 ≠ 524 →
    (∀ k ∈ ({113, 179, 181, 197, 277, 313, 461, 479, 577, 599, 613, 661, 673, 691, 733, 797, 829, 839, 877, 947, 967, 1051, 1093, 1279, 1301, 1361, 1423, 1453, 1867, 2089, 2143, 2153, 2579, 2591, 2609, 2671, 2683, 2749, 2791, 2843} ∪
      {2857, 2927, 3257, 3313, 3323, 3637, 3701, 3767, 3931, 4001, 4003, 4133, 4457, 4591, 4597, 5077, 5231, 6491, 6521, 6553, 6577, 6599, 6691, 6701, 6763, 6793, 6863, 6869, 6871, 6883, 6899, 6961, 6967, 6991, 6997, 7027, 7103, 7109, 7127, 7159} ∪
      {7207, 7237, 7297, 7333, 7349, 7351, 7393, 7433, 7459, 7477, 7541, 7561, 7583, 7621, 7639, 7687, 7691, 7699, 7723, 7727, 7753, 7757, 7759, 7793, 7823, 7853, 7907, 7949, 8039, 8059, 8069, 8089, 8171, 8209, 8233, 8237, 8317, 8329, 8353, 8387} ∪
      {8443, 8461, 8521, 8539, 8543, 8627, 8641, 8647, 8663, 8681, 8693, 8707, 8713, 8731, 8737, 8741, 8747, 8753, 8761, 8831, 8837, 8839, 8867, 8887, 8923, 8969, 8971, 8999, 9029, 9049, 9067, 9091, 9103, 9151, 9157, 9203, 9221, 9239, 9277, 9293} ∪
      {9311, 9337, 9391, 9413, 9433, 9491, 9497, 9511, 9539, 9547, 9587, 9613, 9629, 9631, 9643, 9697, 9721, 9749, 9767, 9787, 9829, 9839, 9851, 9857, 9859, 9887, 9923, 9929, 9973, 10009, 10091, 10111, 10133, 10141, 10163, 10169, 10177, 10243, 10253, 10271} ∪
      {10273, 10321, 10391, 10427, 10433, 10463, 10477, 10589, 10597, 10613, 10651, 10657, 10733, 10739, 10771, 10799, 10831, 10853, 10861, 10891, 10909, 10957, 10979, 10987, 10993, 11027, 11171, 11173, 11177, 11239, 11287, 11353, 11383, 11393, 11399, 11423, 11437} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k) →
    padicValNat 2 n % 584 ≠ 292 →
    padicValNat 2 n % 808 ≠ 404 →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem y84_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({452, 716, 724, 788, 1108, 1252, 1844, 1916, 2308, 2396, 2452, 2644, 2692, 2764, 2932, 3188, 3316, 3356, 3508, 3788, 3868, 4204, 4372, 5116, 5204} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 452) h  -- d = 452: 23 | 2851+1, 137+1
    rw [show (2:ℕ) ^ 452 = (2 ^ 200) ^ 2 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g9041 : 9041 ∈ P := S2 9041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9041 (by norm_num))
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 9041 g9041 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 716) h  -- d = 716: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 716 = (2 ^ 200) ^ 3 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g94513 : 94513 ∈ P := S2 94513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 94513 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 94513 g94513 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 724) h  -- d = 724: 23 | 2897+1, 2851+1
    rw [show (2:ℕ) ^ 724 = (2 ^ 200) ^ 3 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2897 : 2897 ∈ P := S2 2897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2897 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2897 g2897 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 788) h  -- d = 788: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 788 = (2 ^ 200) ^ 3 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g72497 : 72497 ∈ P := S2 72497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 72497 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 72497 g72497 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1108) h  -- d = 1108: 31 | 2851+1, 61+1
    rw [show (2:ℕ) ^ 1108 = (2 ^ 200) ^ 5 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g13297 : 13297 ∈ P := S2 13297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13297 (by norm_num))
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 13297 g13297 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 61 g61 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1252) h  -- d = 1252: 5 | 5009+1, 389+1
    rw [show (2:ℕ) ^ 1252 = (2 ^ 200) ^ 6 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5009 : 5009 ∈ P := S2 5009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5009 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5009 g5009 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1844) h  -- d = 1844: 5 | 22129+1, 389+1
    rw [show (2:ℕ) ^ 1844 = (2 ^ 200) ^ 9 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22129 : 22129 ∈ P := S2 22129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22129 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 22129 g22129 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1916) h  -- d = 1916: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 1916 = (2 ^ 200) ^ 9 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g459841 : 459841 ∈ P := S2 459841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 459841 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 459841 g459841 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2308) h  -- d = 2308: 11 | 27697+1, 131+1
    rw [show (2:ℕ) ^ 2308 = (2 ^ 200) ^ 11 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27697 : 27697 ∈ P := S2 27697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27697 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 27697 g27697 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2396) h  -- d = 2396: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 2396 = (2 ^ 200) ^ 11 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g1178833 : 1178833 ∈ P := S2 1178833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1178833 (by norm_num))
    have g911 : 911 ∈ P := S1 911 (by norm_num) (by norm_num) (hnz (by norm_num)) 1178833 g1178833 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 911 g911 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2452) h  -- d = 2452: 13 | 294241+1, 389+1
    rw [show (2:ℕ) ^ 2452 = (2 ^ 200) ^ 12 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g294241 : 294241 ∈ P := S2 294241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 294241 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 294241 g294241 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2644) h  -- d = 2644: 5 | 389+1, 829+1
    rw [show (2:ℕ) ^ 2644 = (2 ^ 200) ^ 13 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g1396033 : 1396033 ∈ P := S2 1396033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1396033 (by norm_num))
    have g698017 : 698017 ∈ P := S1 698017 (by norm_num) (by norm_num) (hnz (by norm_num)) 1396033 g1396033 (by norm_num)
    have g829 : 829 ∈ P := S1 829 (by norm_num) (by norm_num) (hnz (by norm_num)) 698017 g698017 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 829 g829 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2692) h  -- d = 2692: 7 | 41+1, 13+1
    rw [show (2:ℕ) ^ 2692 = (2 ^ 200) ^ 13 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g236897 : 236897 ∈ P := S2 236897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 236897 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 236897 g236897 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2764) h  -- d = 2764: 5 | 389+1, 29+1
    rw [show (2:ℕ) ^ 2764 = (2 ^ 200) ^ 13 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g243233 : 243233 ∈ P := S2 243233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 243233 (by norm_num))
    have g13513 : 13513 ∈ P := S1 13513 (by norm_num) (by norm_num) (hnz (by norm_num)) 243233 g243233 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 13513 g13513 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2932) h  -- d = 2932: 5 | 389+1, 59+1
    rw [show (2:ℕ) ^ 2932 = (2 ^ 200) ^ 14 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g785777 : 785777 ∈ P := S2 785777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 785777 (by norm_num))
    have g353 : 353 ∈ P := S1 353 (by norm_num) (by norm_num) (hnz (by norm_num)) 785777 g785777 (by norm_num)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 353 g353 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3188) h  -- d = 3188: 5 | 55259+1, 389+1
    rw [show (2:ℕ) ^ 3188 = (2 ^ 200) ^ 15 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g331553 : 331553 ∈ P := S2 331553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 331553 (by norm_num))
    have g55259 : 55259 ∈ P := S1 55259 (by norm_num) (by norm_num) (hnz (by norm_num)) 331553 g331553 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 55259 g55259 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3316) h  -- d = 3316: 11 | 1691161+1, 131+1
    rw [show (2:ℕ) ^ 3316 = (2 ^ 200) ^ 16 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3382321 : 3382321 ∈ P := S2 3382321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3382321 (by norm_num))
    have g1691161 : 1691161 ∈ P := S1 1691161 (by norm_num) (by norm_num) (hnz (by norm_num)) 3382321 g3382321 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1691161 g1691161 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3356) h  -- d = 3356: 31 | 2886161+1, 2851+1
    rw [show (2:ℕ) ^ 3356 = (2 ^ 200) ^ 16 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2886161 : 2886161 ∈ P := S2 2886161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2886161 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2886161 g2886161 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3508) h  -- d = 3508: 5 | 2339+1, 389+1
    rw [show (2:ℕ) ^ 3508 = (2 ^ 200) ^ 17 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14033 : 14033 ∈ P := S2 14033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14033 (by norm_num))
    have g2339 : 2339 ∈ P := S1 2339 (by norm_num) (by norm_num) (hnz (by norm_num)) 14033 g14033 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2339 g2339 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3788) h  -- d = 3788: 31 | 2851+1, 272737+1
    rw [show (2:ℕ) ^ 3788 = (2 ^ 200) ^ 18 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g545473 : 545473 ∈ P := S2 545473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 545473 (by norm_num))
    have g272737 : 272737 ∈ P := S1 272737 (by norm_num) (by norm_num) (hnz (by norm_num)) 545473 g545473 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 272737 g272737 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3868) h  -- d = 3868: 5 | 2579+1, 389+1
    rw [show (2:ℕ) ^ 3868 = (2 ^ 200) ^ 19 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15473 : 15473 ∈ P := S2 15473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15473 (by norm_num))
    have g2579 : 2579 ∈ P := S1 2579 (by norm_num) (by norm_num) (hnz (by norm_num)) 15473 g15473 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2579 g2579 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4204) h  -- d = 4204: 31 | 2851+1, 557+1
    rw [show (2:ℕ) ^ 4204 = (2 ^ 200) ^ 21 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g353137 : 353137 ∈ P := S2 353137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 353137 (by norm_num))
    have g557 : 557 ∈ P := S1 557 (by norm_num) (by norm_num) (hnz (by norm_num)) 353137 g353137 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 557 g557 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4372) h  -- d = 4372: 11 | 17489+1, 131+1
    rw [show (2:ℕ) ^ 4372 = (2 ^ 200) ^ 21 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17489 : 17489 ∈ P := S2 17489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17489 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 17489 g17489 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5116) h  -- d = 5116: 5 | 809+1, 389+1
    rw [show (2:ℕ) ^ 5116 = (2 ^ 200) ^ 25 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1800833 : 1800833 ∈ P := S2 1800833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1800833 (by norm_num))
    have g809 : 809 ∈ P := S1 809 (by norm_num) (by norm_num) (hnz (by norm_num)) 1800833 g1800833 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 809 g809 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5204) h  -- d = 5204: 11 | 197+1, 131+1
    rw [show (2:ℕ) ^ 5204 = (2 ^ 200) ^ 26 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g124897 : 124897 ∈ P := S2 124897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 124897 (by norm_num))
    have g197 : 197 ∈ P := S1 197 (by norm_num) (by norm_num) (hnz (by norm_num)) 124897 g124897 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 197 g197 131 g131 (by norm_num) (by norm_num)) (by norm_num)

theorem y84_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({5444, 5692, 5812, 7468, 8356, 8572, 8612, 10316, 10364, 10436, 10684, 10732, 10996, 11164, 11372, 11428, 11708, 13028, 13252, 13292, 14548, 14804, 15068, 15724, 16004} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5444) h  -- d = 5444: 23 | 108881+1, 2851+1
    rw [show (2:ℕ) ^ 5444 = (2 ^ 200) ^ 27 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g108881 : 108881 ∈ P := S2 108881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 108881 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 108881 g108881 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5692) h  -- d = 5692: 23 | 22769+1, 2851+1
    rw [show (2:ℕ) ^ 5692 = (2 ^ 200) ^ 28 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22769 : 22769 ∈ P := S2 22769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22769 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 22769 g22769 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5812) h  -- d = 5812: 11 | 92993+1, 131+1
    rw [show (2:ℕ) ^ 5812 = (2 ^ 200) ^ 29 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g92993 : 92993 ∈ P := S2 92993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 92993 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 92993 g92993 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7468) h  -- d = 7468: 13 | 29873+1, 389+1
    rw [show (2:ℕ) ^ 7468 = (2 ^ 200) ^ 37 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 37 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g29873 : 29873 ∈ P := S2 29873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29873 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 29873 g29873 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8356) h  -- d = 8356: 5 | 389+1, 619+1
    rw [show (2:ℕ) ^ 8356 = (2 ^ 200) ^ 41 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 41 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g133697 : 133697 ∈ P := S2 133697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 133697 (by norm_num))
    have g22283 : 22283 ∈ P := S1 22283 (by norm_num) (by norm_num) (hnz (by norm_num)) 133697 g133697 (by norm_num)
    have g619 : 619 ∈ P := S1 619 (by norm_num) (by norm_num) (hnz (by norm_num)) 22283 g22283 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 619 g619 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8572) h  -- d = 8572: 5 | 22859+1, 389+1
    rw [show (2:ℕ) ^ 8572 = (2 ^ 200) ^ 42 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g137153 : 137153 ∈ P := S2 137153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 137153 (by norm_num))
    have g22859 : 22859 ∈ P := S1 22859 (by norm_num) (by norm_num) (hnz (by norm_num)) 137153 g137153 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 22859 g22859 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8612) h  -- d = 8612: 11 | 11483+1, 131+1
    rw [show (2:ℕ) ^ 8612 = (2 ^ 200) ^ 43 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 43 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g68897 : 68897 ∈ P := S2 68897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 68897 (by norm_num))
    have g11483 : 11483 ∈ P := S1 11483 (by norm_num) (by norm_num) (hnz (by norm_num)) 68897 g68897 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 11483 g11483 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10316) h  -- d = 10316: 131 | 82529+1, 101917+1
    rw [show (2:ℕ) ^ 10316 = (2 ^ 200) ^ 51 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g82529 : 82529 ∈ P := S2 82529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 82529 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 82529 g82529 101917 g101917 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10364) h  -- d = 10364: 5 | 389+1, 1279+1
    rw [show (2:ℕ) ^ 10364 = (2 ^ 200) ^ 51 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g1948433 : 1948433 ∈ P := S2 1948433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1948433 (by norm_num))
    have g2557 : 2557 ∈ P := S1 2557 (by norm_num) (by norm_num) (hnz (by norm_num)) 1948433 g1948433 (by norm_num)
    have g1279 : 1279 ∈ P := S1 1279 (by norm_num) (by norm_num) (hnz (by norm_num)) 2557 g2557 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 1279 g1279 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10436) h  -- d = 10436: 5 | 21790369+1, 389+1
    rw [show (2:ℕ) ^ 10436 = (2 ^ 200) ^ 52 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21790369 : 21790369 ∈ P := S2 21790369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21790369 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 21790369 g21790369 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10684) h  -- d = 10684: 11 | 131+1, 1583+1
    rw [show (2:ℕ) ^ 10684 = (2 ^ 200) ^ 53 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 53 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g683777 : 683777 ∈ P := S2 683777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 683777 (by norm_num))
    have g113963 : 113963 ∈ P := S1 113963 (by norm_num) (by norm_num) (hnz (by norm_num)) 683777 g683777 (by norm_num)
    have g9497 : 9497 ∈ P := S1 9497 (by norm_num) (by norm_num) (hnz (by norm_num)) 113963 g113963 (by norm_num)
    have g1583 : 1583 ∈ P := S1 1583 (by norm_num) (by norm_num) (hnz (by norm_num)) 9497 g9497 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 1583 g1583 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10732) h  -- d = 10732: 5 | 42929+1, 389+1
    rw [show (2:ℕ) ^ 10732 = (2 ^ 200) ^ 53 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 53 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g42929 : 42929 ∈ P := S2 42929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42929 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 42929 g42929 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10996) h  -- d = 10996: 5 | 59+1, 389+1
    rw [show (2:ℕ) ^ 10996 = (2 ^ 200) ^ 54 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g175937 : 175937 ∈ P := S2 175937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 175937 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 175937 g175937 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11164) h  -- d = 11164: 23 | 2851+1, 827+1
    rw [show (2:ℕ) ^ 11164 = (2 ^ 200) ^ 55 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g44657 : 44657 ∈ P := S2 44657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44657 (by norm_num))
    have g827 : 827 ∈ P := S1 827 (by norm_num) (by norm_num) (hnz (by norm_num)) 44657 g44657 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 827 g827 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11372) h  -- d = 11372: 5 | 59+1, 389+1
    rw [show (2:ℕ) ^ 11372 = (2 ^ 200) ^ 56 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 56 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g90977 : 90977 ∈ P := S2 90977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 90977 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 90977 g90977 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11428) h  -- d = 11428: 5 | 411409+1, 389+1
    rw [show (2:ℕ) ^ 11428 = (2 ^ 200) ^ 57 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g411409 : 411409 ∈ P := S2 411409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 411409 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 411409 g411409 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11708) h  -- d = 11708: 5 | 13009+1, 389+1
    rw [show (2:ℕ) ^ 11708 = (2 ^ 200) ^ 58 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g234161 : 234161 ∈ P := S2 234161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 234161 (by norm_num))
    have g13009 : 13009 ∈ P := S1 13009 (by norm_num) (by norm_num) (hnz (by norm_num)) 234161 g234161 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 13009 g13009 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13028) h  -- d = 13028: 5 | 469009+1, 389+1
    rw [show (2:ℕ) ^ 13028 = (2 ^ 200) ^ 65 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 65 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g469009 : 469009 ∈ P := S2 469009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 469009 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 469009 g469009 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13252) h  -- d = 13252: 5 | 389+1, 859+1
    rw [show (2:ℕ) ^ 13252 = (2 ^ 200) ^ 66 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 66 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g371057 : 371057 ∈ P := S2 371057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 371057 (by norm_num))
    have g61843 : 61843 ∈ P := S1 61843 (by norm_num) (by norm_num) (hnz (by norm_num)) 371057 g371057 (by norm_num)
    have g15461 : 15461 ∈ P := S1 15461 (by norm_num) (by norm_num) (hnz (by norm_num)) 61843 g61843 (by norm_num)
    have g859 : 859 ∈ P := S1 859 (by norm_num) (by norm_num) (hnz (by norm_num)) 15461 g15461 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 859 g859 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13292) h  -- d = 13292: 13 | 744353+1, 389+1
    rw [show (2:ℕ) ^ 13292 = (2 ^ 200) ^ 66 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 66 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g744353 : 744353 ∈ P := S2 744353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 744353 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 744353 g744353 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14548) h  -- d = 14548: 31 | 2851+1, 61+1
    rw [show (2:ℕ) ^ 14548 = (2 ^ 200) ^ 72 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 72 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g58193 : 58193 ∈ P := S2 58193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 58193 (by norm_num))
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 58193 g58193 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 61 g61 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14804) h  -- d = 14804: 23 | 15751457+1, 2851+1
    rw [show (2:ℕ) ^ 14804 = (2 ^ 200) ^ 74 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 74 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15751457 : 15751457 ∈ P := S2 15751457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15751457 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 15751457 g15751457 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15068) h  -- d = 15068: 5 | 389+1, 29+1
    rw [show (2:ℕ) ^ 15068 = (2 ^ 200) ^ 75 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 75 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g301361 : 301361 ∈ P := S2 301361 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 301361 (by norm_num))
    have g50227 : 50227 ∈ P := S1 50227 (by norm_num) (by norm_num) (hnz (by norm_num)) 301361 g301361 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 50227 g50227 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15724) h  -- d = 15724: 11 | 62897+1, 131+1
    rw [show (2:ℕ) ^ 15724 = (2 ^ 200) ^ 78 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 78 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g62897 : 62897 ∈ P := S2 62897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 62897 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 62897 g62897 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16004) h  -- d = 16004: 11 | 131+1, 593+1
    rw [show (2:ℕ) ^ 16004 = (2 ^ 200) ^ 80 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g128033 : 128033 ∈ P := S2 128033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 128033 (by norm_num))
    have g2371 : 2371 ∈ P := S1 2371 (by norm_num) (by norm_num) (hnz (by norm_num)) 128033 g128033 (by norm_num)
    have g593 : 593 ∈ P := S1 593 (by norm_num) (by norm_num) (hnz (by norm_num)) 2371 g2371 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 593 g593 (by norm_num) (by norm_num)) (by norm_num)

theorem y84_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({16012, 16532, 17828, 18364, 18388, 20308, 20924, 25964, 26084, 26212, 26308, 26396, 26764, 26804, 27052, 27172, 27452, 27476, 27484, 27532, 27596, 27844, 27868, 27964, 27988} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16012) h  -- d = 16012: 11 | 122561+1, 131+1
    rw [show (2:ℕ) ^ 16012 = (2 ^ 200) ^ 80 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19854881 : 19854881 ∈ P := S2 19854881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19854881 (by norm_num))
    have g122561 : 122561 ∈ P := S1 122561 (by norm_num) (by norm_num) (hnz (by norm_num)) 19854881 g19854881 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 122561 g122561 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16532) h  -- d = 16532: 13 | 330641+1, 389+1
    rw [show (2:ℕ) ^ 16532 = (2 ^ 200) ^ 82 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 82 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g330641 : 330641 ∈ P := S2 330641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 330641 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 330641 g330641 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17828) h  -- d = 17828: 11 | 13477969+1, 131+1
    rw [show (2:ℕ) ^ 17828 = (2 ^ 200) ^ 89 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 89 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13477969 : 13477969 ∈ P := S2 13477969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13477969 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 13477969 g13477969 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18364) h  -- d = 18364: 5 | 220369+1, 389+1
    rw [show (2:ℕ) ^ 18364 = (2 ^ 200) ^ 91 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 91 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g220369 : 220369 ∈ P := S2 220369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 220369 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 220369 g220369 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18388) h  -- d = 18388: 131 | 1103281+1, 101917+1
    rw [show (2:ℕ) ^ 18388 = (2 ^ 200) ^ 91 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 91 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1103281 : 1103281 ∈ P := S2 1103281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1103281 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 1103281 g1103281 101917 g101917 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20308) h  -- d = 20308: 31 | 2851+1, 61+1
    rw [show (2:ℕ) ^ 20308 = (2 ^ 200) ^ 101 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 101 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g81233 : 81233 ∈ P := S2 81233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 81233 (by norm_num))
    have g4513 : 4513 ∈ P := S1 4513 (by norm_num) (by norm_num) (hnz (by norm_num)) 81233 g81233 (by norm_num)
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 4513 g4513 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 61 g61 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20924) h  -- d = 20924: 23 | 167393+1, 2851+1
    rw [show (2:ℕ) ^ 20924 = (2 ^ 200) ^ 104 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 104 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g167393 : 167393 ∈ P := S2 167393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 167393 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 167393 g167393 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25964) h  -- d = 25964: 7 | 311569+1, 4451+1
    rw [show (2:ℕ) ^ 25964 = (2 ^ 200) ^ 129 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 129 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g311569 : 311569 ∈ P := S2 311569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 311569 (by norm_num))
    have g4451 : 4451 ∈ P := S1 4451 (by norm_num) (by norm_num) (hnz (by norm_num)) 311569 g311569 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 311569 g311569 4451 g4451 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 26084) h  -- d = 26084: 5 | 29+1, 389+1
    rw [show (2:ℕ) ^ 26084 = (2 ^ 200) ^ 130 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 130 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g40378033 : 40378033 ∈ P := S2 40378033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40378033 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 40378033 g40378033 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 26212) h  -- d = 26212: 5^2 | 104849+1
    rw [show (2:ℕ) ^ 26212 = (2 ^ 200) ^ 131 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 131 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g104849 : 104849 ∈ P := S2 104849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 104849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 104849 g104849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 26308) h  -- d = 26308: 5 | 420929+1, 1559+1
    rw [show (2:ℕ) ^ 26308 = (2 ^ 200) ^ 131 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 131 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g420929 : 420929 ∈ P := S2 420929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 420929 (by norm_num))
    have g1559 : 1559 ∈ P := S1 1559 (by norm_num) (by norm_num) (hnz (by norm_num)) 420929 g420929 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 420929 g420929 1559 g1559 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 26396) h  -- d = 26396: 11 | 109+1, 131+1
    rw [show (2:ℕ) ^ 26396 = (2 ^ 200) ^ 131 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 131 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g316753 : 316753 ∈ P := S2 316753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 316753 (by norm_num))
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 316753 g316753 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 109 g109 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 26764) h  -- d = 26764: 31 | 2851+1, 1487+1
    rw [show (2:ℕ) ^ 26764 = (2 ^ 200) ^ 133 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 133 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g39824833 : 39824833 ∈ P := S2 39824833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39824833 (by norm_num))
    have g1487 : 1487 ∈ P := S1 1487 (by norm_num) (by norm_num) (hnz (by norm_num)) 39824833 g39824833 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 1487 g1487 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 26804) h  -- d = 26804: 19^2 | 214433+1
    rw [show (2:ℕ) ^ 26804 = (2 ^ 200) ^ 134 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 134 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g214433 : 214433 ∈ P := S2 214433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 214433 (by norm_num))
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 214433 g214433 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27052) h  -- d = 27052: 5 | 72139+1, 389+1
    rw [show (2:ℕ) ^ 27052 = (2 ^ 200) ^ 135 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 135 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g432833 : 432833 ∈ P := S2 432833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 432833 (by norm_num))
    have g72139 : 72139 ∈ P := S1 72139 (by norm_num) (by norm_num) (hnz (by norm_num)) 432833 g432833 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 72139 g72139 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27172) h  -- d = 27172: 17^2 | 2608513+1
    rw [show (2:ℕ) ^ 27172 = (2 ^ 200) ^ 135 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 135 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2608513 : 2608513 ∈ P := S2 2608513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2608513 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2608513 g2608513 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27452) h  -- d = 27452: 5 | 389+1, 29+1
    rw [show (2:ℕ) ^ 27452 = (2 ^ 200) ^ 137 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 137 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g1317697 : 1317697 ∈ P := S2 1317697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1317697 (by norm_num))
    have g463 : 463 ∈ P := S1 463 (by norm_num) (by norm_num) (hnz (by norm_num)) 1317697 g1317697 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 463 g463 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27476) h  -- d = 27476: 17 | 2^27476+1, 219809+1
    rw [show (2:ℕ) ^ 27476 = (2 ^ 200) ^ 137 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 137 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g219809 : 219809 ∈ P := S2 219809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 219809 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 219809 g219809 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27484) h  -- d = 27484: 5 | 389+1, 509+1
    rw [show (2:ℕ) ^ 27484 = (2 ^ 200) ^ 137 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 137 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g769553 : 769553 ∈ P := S2 769553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 769553 (by norm_num))
    have g14251 : 14251 ∈ P := S1 14251 (by norm_num) (by norm_num) (hnz (by norm_num)) 769553 g769553 (by norm_num)
    have g509 : 509 ∈ P := S1 509 (by norm_num) (by norm_num) (hnz (by norm_num)) 14251 g14251 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 509 g509 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27532) h  -- d = 27532: 5^2 | 599+1
    rw [show (2:ℕ) ^ 27532 = (2 ^ 200) ^ 137 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 137 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19492657 : 19492657 ∈ P := S2 19492657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19492657 (by norm_num))
    have g599 : 599 ∈ P := S1 599 (by norm_num) (by norm_num) (hnz (by norm_num)) 19492657 g19492657 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 599 g599 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27596) h  -- d = 27596: 11 | 2649217+1, 131+1
    rw [show (2:ℕ) ^ 27596 = (2 ^ 200) ^ 137 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 137 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2649217 : 2649217 ∈ P := S2 2649217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2649217 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2649217 g2649217 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27844) h  -- d = 27844: 5 | 11471729+1, 389+1
    rw [show (2:ℕ) ^ 27844 = (2 ^ 200) ^ 139 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 139 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11471729 : 11471729 ∈ P := S2 11471729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11471729 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11471729 g11471729 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27868) h  -- d = 27868: 5 | 29+1, 389+1
    rw [show (2:ℕ) ^ 27868 = (2 ^ 200) ^ 139 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 139 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1672081 : 1672081 ∈ P := S2 1672081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1672081 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 1672081 g1672081 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27964) h  -- d = 27964: 13 | 103+1, 181+1
    rw [show (2:ℕ) ^ 27964 = (2 ^ 200) ^ 139 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 139 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g111857 : 111857 ∈ P := S2 111857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 111857 (by norm_num))
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 111857 g111857 (by norm_num)
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 111857 g111857 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 181 g181 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27988) h  -- d = 27988: 5 | 16121089+1, 389+1
    rw [show (2:ℕ) ^ 27988 = (2 ^ 200) ^ 139 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 139 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16121089 : 16121089 ∈ P := S2 16121089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16121089 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 16121089 g16121089 389 g389 (by norm_num) (by norm_num)) (by norm_num)

theorem y84_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({28108, 28412, 28436, 28508, 28636, 28828, 28948, 29188, 29332, 29396, 29404, 29572, 29732, 29836, 29908, 30164, 30244, 30332, 30484, 30556, 30748, 30764, 30796, 30892, 30908} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 28108) h  -- d = 28108: 17 | 2^28108+1, 8431+1
    rw [show (2:ℕ) ^ 28108 = (2 ^ 200) ^ 140 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 140 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33842033 : 33842033 ∈ P := S2 33842033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33842033 (by norm_num))
    have g8431 : 8431 ∈ P := S1 8431 (by norm_num) (by norm_num) (hnz (by norm_num)) 33842033 g33842033 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 8431 g8431 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 28412) h  -- d = 28412: 11 | 1932017+1, 131+1
    rw [show (2:ℕ) ^ 28412 = (2 ^ 200) ^ 142 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 142 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1932017 : 1932017 ∈ P := S2 1932017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1932017 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1932017 g1932017 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 28436) h  -- d = 28436: 5 | 227489+1, 389+1
    rw [show (2:ℕ) ^ 28436 = (2 ^ 200) ^ 142 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 142 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g227489 : 227489 ∈ P := S2 227489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 227489 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 227489 g227489 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 28508) h  -- d = 28508: 17 | 2^28508+1, 112403+1
    rw [show (2:ℕ) ^ 28508 = (2 ^ 200) ^ 142 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 142 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7868209 : 7868209 ∈ P := S2 7868209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7868209 (by norm_num))
    have g112403 : 112403 ∈ P := S1 112403 (by norm_num) (by norm_num) (hnz (by norm_num)) 7868209 g7868209 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 112403 g112403 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 28636) h  -- d = 28636: 5^2 | 24856049+1
    rw [show (2:ℕ) ^ 28636 = (2 ^ 200) ^ 143 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 143 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24856049 : 24856049 ∈ P := S2 24856049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24856049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 24856049 g24856049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 28828) h  -- d = 28828: 7^2 | 14298689+1
    rw [show (2:ℕ) ^ 28828 = (2 ^ 200) ^ 144 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 144 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14298689 : 14298689 ∈ P := S2 14298689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14298689 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 14298689 g14298689 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 28948) h  -- d = 28948: 37 | 3821137+1, 8105441+1
    rw [show (2:ℕ) ^ 28948 = (2 ^ 200) ^ 144 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 144 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3821137 : 3821137 ∈ P := S2 3821137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3821137 (by norm_num))
    have g8105441 : 8105441 ∈ P := S2 8105441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8105441 (by norm_num))
    exact absurd (S3 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 3821137 g3821137 8105441 g8105441 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 29188) h  -- d = 29188: 17 | 2^29188+1, 1050769+1
    rw [show (2:ℕ) ^ 29188 = (2 ^ 200) ^ 145 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 145 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1050769 : 1050769 ∈ P := S2 1050769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1050769 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 1050769 g1050769 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 29332) h  -- d = 29332: 5 | 117329+1, 389+1
    rw [show (2:ℕ) ^ 29332 = (2 ^ 200) ^ 146 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 146 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g117329 : 117329 ∈ P := S2 117329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 117329 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 117329 g117329 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 29396) h  -- d = 29396: 5 | 529129+1, 389+1
    rw [show (2:ℕ) ^ 29396 = (2 ^ 200) ^ 146 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 146 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1058257 : 1058257 ∈ P := S2 1058257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1058257 (by norm_num))
    have g529129 : 529129 ∈ P := S1 529129 (by norm_num) (by norm_num) (hnz (by norm_num)) 1058257 g1058257 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 529129 g529129 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 29404) h  -- d = 29404: 13^2 | 19603+1
    rw [show (2:ℕ) ^ 29404 = (2 ^ 200) ^ 147 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 147 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g117617 : 117617 ∈ P := S2 117617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 117617 (by norm_num))
    have g19603 : 19603 ∈ P := S1 19603 (by norm_num) (by norm_num) (hnz (by norm_num)) 117617 g117617 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 19603 g19603 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 29572) h  -- d = 29572: 11 | 1774321+1, 80651+1
    rw [show (2:ℕ) ^ 29572 = (2 ^ 200) ^ 147 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 147 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1774321 : 1774321 ∈ P := S2 1774321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1774321 (by norm_num))
    have g80651 : 80651 ∈ P := S1 80651 (by norm_num) (by norm_num) (hnz (by norm_num)) 1774321 g1774321 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1774321 g1774321 80651 g80651 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 29732) h  -- d = 29732: 5 | 29+1, 389+1
    rw [show (2:ℕ) ^ 29732 = (2 ^ 200) ^ 148 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 148 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g237857 : 237857 ∈ P := S2 237857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 237857 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 237857 g237857 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 29836) h  -- d = 29836: 5^2 | 23549+1
    rw [show (2:ℕ) ^ 29836 = (2 ^ 200) ^ 149 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 149 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g38667457 : 38667457 ∈ P := S2 38667457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38667457 (by norm_num))
    have g23549 : 23549 ∈ P := S1 23549 (by norm_num) (by norm_num) (hnz (by norm_num)) 38667457 g38667457 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 23549 g23549 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 29908) h  -- d = 29908: 5 | 389+1, 79+1
    rw [show (2:ℕ) ^ 29908 = (2 ^ 200) ^ 149 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 149 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g119633 : 119633 ∈ P := S2 119633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 119633 (by norm_num))
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 119633 g119633 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30164) h  -- d = 30164: 17 | 2^30164+1, 1087+1
    rw [show (2:ℕ) ^ 30164 = (2 ^ 200) ^ 150 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 150 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g241313 : 241313 ∈ P := S2 241313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 241313 (by norm_num))
    have g1087 : 1087 ∈ P := S1 1087 (by norm_num) (by norm_num) (hnz (by norm_num)) 241313 g241313 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 1087 g1087 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30244) h  -- d = 30244: 23 | 1451713+1, 2851+1
    rw [show (2:ℕ) ^ 30244 = (2 ^ 200) ^ 151 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 151 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1451713 : 1451713 ∈ P := S2 1451713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1451713 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 1451713 g1451713 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30332) h  -- d = 30332: 17 | 2^30332+1, 10555537+1
    rw [show (2:ℕ) ^ 30332 = (2 ^ 200) ^ 151 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 151 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10555537 : 10555537 ∈ P := S2 10555537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10555537 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 10555537 g10555537 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30484) h  -- d = 30484: 11^2 | 5081+1
    rw [show (2:ℕ) ^ 30484 = (2 ^ 200) ^ 152 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 152 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g121937 : 121937 ∈ P := S2 121937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 121937 (by norm_num))
    have g20323 : 20323 ∈ P := S1 20323 (by norm_num) (by norm_num) (hnz (by norm_num)) 121937 g121937 (by norm_num)
    have g5081 : 5081 ∈ P := S1 5081 (by norm_num) (by norm_num) (hnz (by norm_num)) 20323 g20323 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 5081 g5081 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30556) h  -- d = 30556: 17 | 2^30556+1, 14551+1
    rw [show (2:ℕ) ^ 30556 = (2 ^ 200) ^ 152 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 152 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1222241 : 1222241 ∈ P := S2 1222241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1222241 (by norm_num))
    have g29101 : 29101 ∈ P := S1 29101 (by norm_num) (by norm_num) (hnz (by norm_num)) 1222241 g1222241 (by norm_num)
    have g14551 : 14551 ∈ P := S1 14551 (by norm_num) (by norm_num) (hnz (by norm_num)) 29101 g29101 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 14551 g14551 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30748) h  -- d = 30748: 23^2 | 491969+1
    rw [show (2:ℕ) ^ 30748 = (2 ^ 200) ^ 153 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 153 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g491969 : 491969 ∈ P := S2 491969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 491969 (by norm_num))
    exact S6 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 491969 g491969 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30764) h  -- d = 30764: 5 | 2215009+1, 389+1
    rw [show (2:ℕ) ^ 30764 = (2 ^ 200) ^ 153 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 153 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4430017 : 4430017 ∈ P := S2 4430017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4430017 (by norm_num))
    have g2215009 : 2215009 ∈ P := S1 2215009 (by norm_num) (by norm_num) (hnz (by norm_num)) 4430017 g4430017 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2215009 g2215009 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30796) h  -- d = 30796: 11 | 184777+1, 131+1
    rw [show (2:ℕ) ^ 30796 = (2 ^ 200) ^ 153 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 153 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g369553 : 369553 ∈ P := S2 369553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 369553 (by norm_num))
    have g184777 : 184777 ∈ P := S1 184777 (by norm_num) (by norm_num) (hnz (by norm_num)) 369553 g369553 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 184777 g184777 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30892) h  -- d = 30892: 11^2 | 1009139+1
    rw [show (2:ℕ) ^ 30892 = (2 ^ 200) ^ 154 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 154 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6054833 : 6054833 ∈ P := S2 6054833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6054833 (by norm_num))
    have g1009139 : 1009139 ∈ P := S1 1009139 (by norm_num) (by norm_num) (hnz (by norm_num)) 6054833 g6054833 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1009139 g1009139 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30908) h  -- d = 30908: 23 | 370897+1, 2851+1
    rw [show (2:ℕ) ^ 30908 = (2 ^ 200) ^ 154 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 154 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g370897 : 370897 ∈ P := S2 370897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 370897 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 370897 g370897 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)

theorem y84_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({31012, 31028, 31036, 31172, 31292, 31412, 31628, 31796, 32156, 32236, 32276, 32356, 32684, 32836, 32932, 32948, 33268, 33316, 33412, 33548, 33772, 33844, 34084, 34156, 34172} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 31012) h  -- d = 31012: 5^2 | 82699+1
    rw [show (2:ℕ) ^ 31012 = (2 ^ 200) ^ 155 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 155 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g496193 : 496193 ∈ P := S2 496193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 496193 (by norm_num))
    have g82699 : 82699 ∈ P := S1 82699 (by norm_num) (by norm_num) (hnz (by norm_num)) 496193 g496193 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 82699 g82699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 31028) h  -- d = 31028: 17 | 2^31028+1, 12287089+1
    rw [show (2:ℕ) ^ 31028 = (2 ^ 200) ^ 155 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 155 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12287089 : 12287089 ∈ P := S2 12287089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12287089 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 12287089 g12287089 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 31036) h  -- d = 31036: 5 | 1489729+1, 29+1
    rw [show (2:ℕ) ^ 31036 = (2 ^ 200) ^ 155 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 155 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1489729 : 1489729 ∈ P := S2 1489729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1489729 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 1489729 g1489729 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1489729 g1489729 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 31172) h  -- d = 31172: 5^2 | 2618449+1
    rw [show (2:ℕ) ^ 31172 = (2 ^ 200) ^ 155 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 155 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2618449 : 2618449 ∈ P := S2 2618449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2618449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2618449 g2618449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 31292) h  -- d = 31292: 7^2 | 44491+1
    rw [show (2:ℕ) ^ 31292 = (2 ^ 200) ^ 156 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 156 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18775201 : 18775201 ∈ P := S2 18775201 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18775201 (by norm_num))
    have g44491 : 44491 ∈ P := S1 44491 (by norm_num) (by norm_num) (hnz (by norm_num)) 18775201 g18775201 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 44491 g44491 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 31412) h  -- d = 31412: 17 | 2^31412+1, 1884721+1
    rw [show (2:ℕ) ^ 31412 = (2 ^ 200) ^ 157 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 157 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1884721 : 1884721 ∈ P := S2 1884721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1884721 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 1884721 g1884721 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 31628) h  -- d = 31628: 7^2 | 97+1
    rw [show (2:ℕ) ^ 31628 = (2 ^ 200) ^ 158 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 158 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1012097 : 1012097 ∈ P := S2 1012097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1012097 (by norm_num))
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 1012097 g1012097 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 31796) h  -- d = 31796: 31 | 2851+1, 61+1
    rw [show (2:ℕ) ^ 31796 = (2 ^ 200) ^ 158 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 158 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g254369 : 254369 ∈ P := S2 254369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 254369 (by norm_num))
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 254369 g254369 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 61 g61 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 32156) h  -- d = 32156: 5 | 35729+1, 389+1
    rw [show (2:ℕ) ^ 32156 = (2 ^ 200) ^ 160 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 160 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g643121 : 643121 ∈ P := S2 643121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 643121 (by norm_num))
    have g35729 : 35729 ∈ P := S1 35729 (by norm_num) (by norm_num) (hnz (by norm_num)) 643121 g643121 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 35729 g35729 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 32236) h  -- d = 32236: 31 | 515777+1, 2851+1
    rw [show (2:ℕ) ^ 32236 = (2 ^ 200) ^ 161 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 161 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g515777 : 515777 ∈ P := S2 515777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 515777 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 515777 g515777 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 32276) h  -- d = 32276: 31 | 387313+1, 2851+1
    rw [show (2:ℕ) ^ 32276 = (2 ^ 200) ^ 161 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 161 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g387313 : 387313 ∈ P := S2 387313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 387313 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 387313 g387313 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 32356) h  -- d = 32356: 5 | 2339+1, 389+1
    rw [show (2:ℕ) ^ 32356 = (2 ^ 200) ^ 161 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 161 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g388273 : 388273 ∈ P := S2 388273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 388273 (by norm_num))
    have g2339 : 2339 ∈ P := S1 2339 (by norm_num) (by norm_num) (hnz (by norm_num)) 388273 g388273 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2339 g2339 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 32684) h  -- d = 32684: 17 | 2^32684+1, 47701+1
    rw [show (2:ℕ) ^ 32684 = (2 ^ 200) ^ 163 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 163 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3529873 : 3529873 ∈ P := S2 3529873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3529873 (by norm_num))
    have g47701 : 47701 ∈ P := S1 47701 (by norm_num) (by norm_num) (hnz (by norm_num)) 3529873 g3529873 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 47701 g47701 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 32836) h  -- d = 32836: 5 | 919409+1, 19+1
    rw [show (2:ℕ) ^ 32836 = (2 ^ 200) ^ 164 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 164 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g919409 : 919409 ∈ P := S2 919409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 919409 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 919409 g919409 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 919409 g919409 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 32932) h  -- d = 32932: 5 | 139+1, 389+1
    rw [show (2:ℕ) ^ 32932 = (2 ^ 200) ^ 164 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 164 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2502833 : 2502833 ∈ P := S2 2502833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2502833 (by norm_num))
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 2502833 g2502833 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 139 g139 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 32948) h  -- d = 32948: 5 | 389+1, 197689+1
    rw [show (2:ℕ) ^ 32948 = (2 ^ 200) ^ 164 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 164 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g790753 : 790753 ∈ P := S2 790753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 790753 (by norm_num))
    have g395377 : 395377 ∈ P := S1 395377 (by norm_num) (by norm_num) (hnz (by norm_num)) 790753 g790753 (by norm_num)
    have g197689 : 197689 ∈ P := S1 197689 (by norm_num) (by norm_num) (hnz (by norm_num)) 395377 g395377 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 197689 g197689 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 33268) h  -- d = 33268: 43^2 | 3697+1
    rw [show (2:ℕ) ^ 33268 = (2 ^ 200) ^ 166 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 166 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g133073 : 133073 ∈ P := S2 133073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 133073 (by norm_num))
    have g7393 : 7393 ∈ P := S1 7393 (by norm_num) (by norm_num) (hnz (by norm_num)) 133073 g133073 (by norm_num)
    have g3697 : 3697 ∈ P := S1 3697 (by norm_num) (by norm_num) (hnz (by norm_num)) 7393 g7393 (by norm_num)
    exact S6 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 3697 g3697 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 33316) h  -- d = 33316: 31 | 2851+1, 61+1
    rw [show (2:ℕ) ^ 33316 = (2 ^ 200) ^ 166 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 166 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g399793 : 399793 ∈ P := S2 399793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 399793 (by norm_num))
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 399793 g399793 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 61 g61 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 33412) h  -- d = 33412: 5^2 | 133649+1
    rw [show (2:ℕ) ^ 33412 = (2 ^ 200) ^ 167 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 167 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g133649 : 133649 ∈ P := S2 133649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 133649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 133649 g133649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 33548) h  -- d = 33548: 17^2 | 805153+1
    rw [show (2:ℕ) ^ 33548 = (2 ^ 200) ^ 167 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 167 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g805153 : 805153 ∈ P := S2 805153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 805153 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 805153 g805153 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 33772) h  -- d = 33772: 5 | 135089+1, 19+1
    rw [show (2:ℕ) ^ 33772 = (2 ^ 200) ^ 168 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 168 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g135089 : 135089 ∈ P := S2 135089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 135089 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 135089 g135089 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 135089 g135089 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 33844) h  -- d = 33844: 23 | 9476321+1, 2851+1
    rw [show (2:ℕ) ^ 33844 = (2 ^ 200) ^ 169 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 169 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9476321 : 9476321 ∈ P := S2 9476321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9476321 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 9476321 g9476321 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34084) h  -- d = 34084: 31 | 136337+1, 2851+1
    rw [show (2:ℕ) ^ 34084 = (2 ^ 200) ^ 170 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 170 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g136337 : 136337 ∈ P := S2 136337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 136337 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 136337 g136337 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34156) h  -- d = 34156: 13 | 227707+1, 389+1
    rw [show (2:ℕ) ^ 34156 = (2 ^ 200) ^ 170 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 170 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1366241 : 1366241 ∈ P := S2 1366241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1366241 (by norm_num))
    have g227707 : 227707 ∈ P := S1 227707 (by norm_num) (by norm_num) (hnz (by norm_num)) 1366241 g1366241 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 227707 g227707 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34172) h  -- d = 34172: 5 | 161639+1, 389+1
    rw [show (2:ℕ) ^ 34172 = (2 ^ 200) ^ 170 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 170 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20366513 : 20366513 ∈ P := S2 20366513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20366513 (by norm_num))
    have g161639 : 161639 ∈ P := S1 161639 (by norm_num) (by norm_num) (hnz (by norm_num)) 20366513 g20366513 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 161639 g161639 389 g389 (by norm_num) (by norm_num)) (by norm_num)

theorem y84_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({34508, 34564, 34588, 34652, 34724, 34772, 34828, 34852, 34924, 34948, 34964, 34988, 35012, 35044, 35324, 35348, 35356, 35468, 35548, 35692, 35876, 35884, 35996, 36116, 36196} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34508) h  -- d = 34508: 31 | 2851+1, 557+1
    rw [show (2:ℕ) ^ 34508 = (2 ^ 200) ^ 172 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 172 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g10352401 : 10352401 ∈ P := S2 10352401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10352401 (by norm_num))
    have g557 : 557 ∈ P := S1 557 (by norm_num) (by norm_num) (hnz (by norm_num)) 10352401 g10352401 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 557 g557 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34564) h  -- d = 34564: 5 | 414769+1, 19+1
    rw [show (2:ℕ) ^ 34564 = (2 ^ 200) ^ 172 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 172 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g414769 : 414769 ∈ P := S2 414769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 414769 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 414769 g414769 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 414769 g414769 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34588) h  -- d = 34588: 5^2 | 156799+1
    rw [show (2:ℕ) ^ 34588 = (2 ^ 200) ^ 172 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 172 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4703969 : 4703969 ∈ P := S2 4703969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4703969 (by norm_num))
    have g156799 : 156799 ∈ P := S1 156799 (by norm_num) (by norm_num) (hnz (by norm_num)) 4703969 g4703969 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 156799 g156799 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34652) h  -- d = 34652: 5 | 1524689+1, 389+1
    rw [show (2:ℕ) ^ 34652 = (2 ^ 200) ^ 173 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 173 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1524689 : 1524689 ∈ P := S2 1524689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1524689 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1524689 g1524689 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34724) h  -- d = 34724: 23 | 277793+1, 2851+1
    rw [show (2:ℕ) ^ 34724 = (2 ^ 200) ^ 173 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 173 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g277793 : 277793 ∈ P := S2 277793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 277793 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 277793 g277793 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34772) h  -- d = 34772: 7^2 | 2086321+1
    rw [show (2:ℕ) ^ 34772 = (2 ^ 200) ^ 173 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 173 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2086321 : 2086321 ∈ P := S2 2086321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2086321 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2086321 g2086321 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34828) h  -- d = 34828: 31 | 139313+1, 2851+1
    rw [show (2:ℕ) ^ 34828 = (2 ^ 200) ^ 174 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 174 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g139313 : 139313 ∈ P := S2 139313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 139313 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 139313 g139313 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34852) h  -- d = 34852: 5^2 | 836449+1
    rw [show (2:ℕ) ^ 34852 = (2 ^ 200) ^ 174 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 174 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1672897 : 1672897 ∈ P := S2 1672897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1672897 (by norm_num))
    have g836449 : 836449 ∈ P := S1 836449 (by norm_num) (by norm_num) (hnz (by norm_num)) 1672897 g1672897 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 836449 g836449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34924) h  -- d = 34924: 31 | 5168753+1, 2851+1
    rw [show (2:ℕ) ^ 34924 = (2 ^ 200) ^ 174 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 174 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5168753 : 5168753 ∈ P := S2 5168753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5168753 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 5168753 g5168753 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34948) h  -- d = 34948: 17 | 2^34948+1, 373+1
    rw [show (2:ℕ) ^ 34948 = (2 ^ 200) ^ 174 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 174 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2516257 : 2516257 ∈ P := S2 2516257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2516257 (by norm_num))
    have g373 : 373 ∈ P := S1 373 (by norm_num) (by norm_num) (hnz (by norm_num)) 2516257 g2516257 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 373 g373 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34964) h  -- d = 34964: 31 | 2851+1, 61+1
    rw [show (2:ℕ) ^ 34964 = (2 ^ 200) ^ 174 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 174 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g5034817 : 5034817 ∈ P := S2 5034817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5034817 (by norm_num))
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 5034817 g5034817 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 61 g61 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34988) h  -- d = 34988: 7 | 699761+1, 13+1
    rw [show (2:ℕ) ^ 34988 = (2 ^ 200) ^ 174 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 174 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g699761 : 699761 ∈ P := S2 699761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 699761 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 699761 g699761 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35012) h  -- d = 35012: 5 | 840289+1, 7639+1
    rw [show (2:ℕ) ^ 35012 = (2 ^ 200) ^ 175 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 175 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g840289 : 840289 ∈ P := S2 840289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 840289 (by norm_num))
    have g7639 : 7639 ∈ P := S1 7639 (by norm_num) (by norm_num) (hnz (by norm_num)) 840289 g840289 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 840289 g840289 7639 g7639 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35044) h  -- d = 35044: 31 | 2851+1, 61+1
    rw [show (2:ℕ) ^ 35044 = (2 ^ 200) ^ 175 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 175 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g140177 : 140177 ∈ P := S2 140177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 140177 (by norm_num))
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 140177 g140177 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 61 g61 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35324) h  -- d = 35324: 7 | 1695553+1, 13+1
    rw [show (2:ℕ) ^ 35324 = (2 ^ 200) ^ 176 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 176 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1695553 : 1695553 ∈ P := S2 1695553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1695553 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1695553 g1695553 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35348) h  -- d = 35348: 17 | 2^35348+1, 706961+1
    rw [show (2:ℕ) ^ 35348 = (2 ^ 200) ^ 176 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 176 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g706961 : 706961 ∈ P := S2 706961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 706961 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 706961 g706961 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35356) h  -- d = 35356: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 35356 = (2 ^ 200) ^ 176 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 176 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g38608753 : 38608753 ∈ P := S2 38608753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38608753 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 38608753 g38608753 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35468) h  -- d = 35468: 17 | 2^35468+1, 509+1
    rw [show (2:ℕ) ^ 35468 = (2 ^ 200) ^ 177 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 177 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1560593 : 1560593 ∈ P := S2 1560593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1560593 (by norm_num))
    have g509 : 509 ∈ P := S1 509 (by norm_num) (by norm_num) (hnz (by norm_num)) 1560593 g1560593 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 509 g509 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35548) h  -- d = 35548: 11 | 26021137+1, 131+1
    rw [show (2:ℕ) ^ 35548 = (2 ^ 200) ^ 177 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 177 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26021137 : 26021137 ∈ P := S2 26021137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26021137 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 26021137 g26021137 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35692) h  -- d = 35692: 7^2 | 97+1
    rw [show (2:ℕ) ^ 35692 = (2 ^ 200) ^ 178 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 178 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7423937 : 7423937 ∈ P := S2 7423937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7423937 (by norm_num))
    have g193 : 193 ∈ P := S1 193 (by norm_num) (by norm_num) (hnz (by norm_num)) 7423937 g7423937 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 193 g193 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35876) h  -- d = 35876: 11 | 6457681+1, 131+1
    rw [show (2:ℕ) ^ 35876 = (2 ^ 200) ^ 179 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 179 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12915361 : 12915361 ∈ P := S2 12915361 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12915361 (by norm_num))
    have g6457681 : 6457681 ∈ P := S1 6457681 (by norm_num) (by norm_num) (hnz (by norm_num)) 12915361 g12915361 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 6457681 g6457681 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35884) h  -- d = 35884: 17 | 2^35884+1, 509+1
    rw [show (2:ℕ) ^ 35884 = (2 ^ 200) ^ 179 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 179 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g143537 : 143537 ∈ P := S2 143537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 143537 (by norm_num))
    have g509 : 509 ∈ P := S1 509 (by norm_num) (by norm_num) (hnz (by norm_num)) 143537 g143537 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 509 g509 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35996) h  -- d = 35996: 5 | 6047329+1, 389+1
    rw [show (2:ℕ) ^ 35996 = (2 ^ 200) ^ 179 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 179 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12094657 : 12094657 ∈ P := S2 12094657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12094657 (by norm_num))
    have g6047329 : 6047329 ∈ P := S1 6047329 (by norm_num) (by norm_num) (hnz (by norm_num)) 12094657 g12094657 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6047329 g6047329 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 36116) h  -- d = 36116: 31 | 2851+1, 61+1
    rw [show (2:ℕ) ^ 36116 = (2 ^ 200) ^ 180 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 180 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g2022497 : 2022497 ∈ P := S2 2022497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2022497 (by norm_num))
    have g112361 : 112361 ∈ P := S1 112361 (by norm_num) (by norm_num) (hnz (by norm_num)) 2022497 g2022497 (by norm_num)
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 112361 g112361 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 61 g61 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 36196) h  -- d = 36196: 13 | 389+1, 883+1
    rw [show (2:ℕ) ^ 36196 = (2 ^ 200) ^ 180 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 180 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g434353 : 434353 ∈ P := S2 434353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 434353 (by norm_num))
    have g5297 : 5297 ∈ P := S1 5297 (by norm_num) (by norm_num) (hnz (by norm_num)) 434353 g434353 (by norm_num)
    have g883 : 883 ∈ P := S1 883 (by norm_num) (by norm_num) (hnz (by norm_num)) 5297 g5297 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 883 g883 (by norm_num) (by norm_num)) (by norm_num)

theorem y84_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({36268, 36364, 36412, 36604, 36628, 36812, 36884, 36956, 37108, 37172, 37244, 37348, 37564, 37652, 37732, 37964, 37988, 38044, 38156, 38188, 38348, 38452, 38516, 38524, 38572} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 36268) h  -- d = 36268: 5^2 | 599+1
    rw [show (2:ℕ) ^ 36268 = (2 ^ 200) ^ 181 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 181 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3046513 : 3046513 ∈ P := S2 3046513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3046513 (by norm_num))
    have g599 : 599 ∈ P := S1 599 (by norm_num) (by norm_num) (hnz (by norm_num)) 3046513 g3046513 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 599 g599 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 36364) h  -- d = 36364: 7 | 251+1, 13+1
    rw [show (2:ℕ) ^ 36364 = (2 ^ 200) ^ 181 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 181 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24145697 : 24145697 ∈ P := S2 24145697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24145697 (by norm_num))
    have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 24145697 g24145697 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 251 g251 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 36412) h  -- d = 36412: 17 | 2^36412+1, 25873+1
    rw [show (2:ℕ) ^ 36412 = (2 ^ 200) ^ 182 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 182 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g37722833 : 37722833 ∈ P := S2 37722833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37722833 (by norm_num))
    have g25873 : 25873 ∈ P := S1 25873 (by norm_num) (by norm_num) (hnz (by norm_num)) 37722833 g37722833 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 25873 g25873 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 36604) h  -- d = 36604: 5^2 | 21149+1
    rw [show (2:ℕ) ^ 36604 = (2 ^ 200) ^ 183 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 183 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1903409 : 1903409 ∈ P := S2 1903409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1903409 (by norm_num))
    have g21149 : 21149 ∈ P := S1 21149 (by norm_num) (by norm_num) (hnz (by norm_num)) 1903409 g1903409 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 21149 g21149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 36628) h  -- d = 36628: 11 | 24419+1, 131+1
    rw [show (2:ℕ) ^ 36628 = (2 ^ 200) ^ 183 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 183 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g146513 : 146513 ∈ P := S2 146513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 146513 (by norm_num))
    have g24419 : 24419 ∈ P := S1 24419 (by norm_num) (by norm_num) (hnz (by norm_num)) 146513 g146513 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 24419 g24419 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 36812) h  -- d = 36812: 17 | 2^36812+1, 883489+1
    rw [show (2:ℕ) ^ 36812 = (2 ^ 200) ^ 184 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 184 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g883489 : 883489 ∈ P := S2 883489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 883489 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 883489 g883489 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 36884) h  -- d = 36884: 13^2 | 295073+1
    rw [show (2:ℕ) ^ 36884 = (2 ^ 200) ^ 184 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 184 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g295073 : 295073 ∈ P := S2 295073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 295073 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 295073 g295073 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 36956) h  -- d = 36956: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 36956 = (2 ^ 200) ^ 184 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 184 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g1182593 : 1182593 ∈ P := S2 1182593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1182593 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 1182593 g1182593 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37108) h  -- d = 37108: 5 | 10241809+1, 59+1
    rw [show (2:ℕ) ^ 37108 = (2 ^ 200) ^ 185 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 185 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10241809 : 10241809 ∈ P := S2 10241809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10241809 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 10241809 g10241809 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 10241809 g10241809 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37172) h  -- d = 37172: 5 | 389+1, 89+1
    rw [show (2:ℕ) ^ 37172 = (2 ^ 200) ^ 185 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 185 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g1784257 : 1784257 ∈ P := S2 1784257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1784257 (by norm_num))
    have g127447 : 127447 ∈ P := S1 127447 (by norm_num) (by norm_num) (hnz (by norm_num)) 1784257 g1784257 (by norm_num)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 127447 g127447 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 89 g89 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37244) h  -- d = 37244: 5 | 1191809+1, 389+1
    rw [show (2:ℕ) ^ 37244 = (2 ^ 200) ^ 186 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 186 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1191809 : 1191809 ∈ P := S2 1191809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1191809 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1191809 g1191809 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37348) h  -- d = 37348: 11 | 131+1, 593+1
    rw [show (2:ℕ) ^ 37348 = (2 ^ 200) ^ 186 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 186 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g149393 : 149393 ∈ P := S2 149393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 149393 (by norm_num))
    have g3557 : 3557 ∈ P := S1 3557 (by norm_num) (by norm_num) (hnz (by norm_num)) 149393 g149393 (by norm_num)
    have g593 : 593 ∈ P := S1 593 (by norm_num) (by norm_num) (hnz (by norm_num)) 3557 g3557 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 593 g593 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37564) h  -- d = 37564: 5 | 1129+1, 389+1
    rw [show (2:ℕ) ^ 37564 = (2 ^ 200) ^ 187 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 187 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8564593 : 8564593 ∈ P := S2 8564593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8564593 (by norm_num))
    have g1129 : 1129 ∈ P := S1 1129 (by norm_num) (by norm_num) (hnz (by norm_num)) 8564593 g8564593 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1129 g1129 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37652) h  -- d = 37652: 5^2 | 903649+1
    rw [show (2:ℕ) ^ 37652 = (2 ^ 200) ^ 188 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 188 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g903649 : 903649 ∈ P := S2 903649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 903649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 903649 g903649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37732) h  -- d = 37732: 7 | 12376097+1, 13+1
    rw [show (2:ℕ) ^ 37732 = (2 ^ 200) ^ 188 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 188 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12376097 : 12376097 ∈ P := S2 12376097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12376097 (by norm_num))
    have g150929 : 150929 ∈ P := S2 150929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 150929 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 150929 g150929 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 12376097 g12376097 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37964) h  -- d = 37964: 17 | 2^37964+1, 101+1
    rw [show (2:ℕ) ^ 37964 = (2 ^ 200) ^ 189 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 189 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16704161 : 16704161 ∈ P := S2 16704161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16704161 (by norm_num))
    have g2423 : 2423 ∈ P := S1 2423 (by norm_num) (by norm_num) (hnz (by norm_num)) 16704161 g16704161 (by norm_num)
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 2423 g2423 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 101 g101 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37988) h  -- d = 37988: 5 | 389+1, 41719+1
    rw [show (2:ℕ) ^ 37988 = (2 ^ 200) ^ 189 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 189 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g18690097 : 18690097 ∈ P := S2 18690097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18690097 (by norm_num))
    have g1335007 : 1335007 ∈ P := S1 1335007 (by norm_num) (by norm_num) (hnz (by norm_num)) 18690097 g18690097 (by norm_num)
    have g41719 : 41719 ∈ P := S1 41719 (by norm_num) (by norm_num) (hnz (by norm_num)) 1335007 g1335007 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 41719 g41719 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 38044) h  -- d = 38044: 7 | 42152753+1, 643+1
    rw [show (2:ℕ) ^ 38044 = (2 ^ 200) ^ 190 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 190 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g42152753 : 42152753 ∈ P := S2 42152753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42152753 (by norm_num))
    have g456529 : 456529 ∈ P := S2 456529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 456529 (by norm_num))
    have g643 : 643 ∈ P := S1 643 (by norm_num) (by norm_num) (hnz (by norm_num)) 456529 g456529 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 42152753 g42152753 643 g643 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 38156) h  -- d = 38156: 5 | 389+1, 3769+1
    rw [show (2:ℕ) ^ 38156 = (2 ^ 200) ^ 190 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 190 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g1220993 : 1220993 ∈ P := S2 1220993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1220993 (by norm_num))
    have g7537 : 7537 ∈ P := S1 7537 (by norm_num) (by norm_num) (hnz (by norm_num)) 1220993 g1220993 (by norm_num)
    have g3769 : 3769 ∈ P := S1 3769 (by norm_num) (by norm_num) (hnz (by norm_num)) 7537 g7537 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 3769 g3769 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 38188) h  -- d = 38188: 17 | 2^38188+1, 3637+1
    rw [show (2:ℕ) ^ 38188 = (2 ^ 200) ^ 190 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 190 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g152753 : 152753 ∈ P := S2 152753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 152753 (by norm_num))
    have g3637 : 3637 ∈ P := S1 3637 (by norm_num) (by norm_num) (hnz (by norm_num)) 152753 g152753 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 3637 g3637 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 38348) h  -- d = 38348: 5 | 2147489+1, 11351009+1
    rw [show (2:ℕ) ^ 38348 = (2 ^ 200) ^ 191 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 191 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2147489 : 2147489 ∈ P := S2 2147489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2147489 (by norm_num))
    have g11351009 : 11351009 ∈ P := S2 11351009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11351009 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2147489 g2147489 11351009 g11351009 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 38452) h  -- d = 38452: 5 | 102539+1, 389+1
    rw [show (2:ℕ) ^ 38452 = (2 ^ 200) ^ 192 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 192 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g615233 : 615233 ∈ P := S2 615233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 615233 (by norm_num))
    have g102539 : 102539 ∈ P := S1 102539 (by norm_num) (by norm_num) (hnz (by norm_num)) 615233 g615233 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 102539 g102539 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 38516) h  -- d = 38516: 131 | 15098273+1, 101917+1
    rw [show (2:ℕ) ^ 38516 = (2 ^ 200) ^ 192 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 192 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15098273 : 15098273 ∈ P := S2 15098273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15098273 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 15098273 g15098273 101917 g101917 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 38524) h  -- d = 38524: 17 | 2^38524+1, 1223+1
    rw [show (2:ℕ) ^ 38524 = (2 ^ 200) ^ 192 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 192 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g154097 : 154097 ∈ P := S2 154097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 154097 (by norm_num))
    have g1223 : 1223 ∈ P := S1 1223 (by norm_num) (by norm_num) (hnz (by norm_num)) 154097 g154097 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 1223 g1223 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 38572) h  -- d = 38572: 17 | 2^38572+1, 1388593+1
    rw [show (2:ℕ) ^ 38572 = (2 ^ 200) ^ 192 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 192 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1388593 : 1388593 ∈ P := S2 1388593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1388593 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 1388593 g1388593 (by norm_num)

theorem y84_c7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({38788, 38884, 38996, 39068, 39148, 39316, 39356, 39404, 39428, 39436, 39548, 39692, 39716, 39892, 40036, 40364, 40444, 40532, 40564, 40652, 40676, 40708, 40972, 41012, 41084} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 38788) h  -- d = 38788: 5 | 19+1, 389+1
    rw [show (2:ℕ) ^ 38788 = (2 ^ 200) ^ 193 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 193 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g155153 : 155153 ∈ P := S2 155153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 155153 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 155153 g155153 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 38884) h  -- d = 38884: 13^2 | 933217+1
    rw [show (2:ℕ) ^ 38884 = (2 ^ 200) ^ 194 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 194 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g933217 : 933217 ∈ P := S2 933217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 933217 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 933217 g933217 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 38996) h  -- d = 38996: 5 | 2819+1, 389+1
    rw [show (2:ℕ) ^ 38996 = (2 ^ 200) ^ 194 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 194 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g467953 : 467953 ∈ P := S2 467953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 467953 (by norm_num))
    have g2819 : 2819 ∈ P := S1 2819 (by norm_num) (by norm_num) (hnz (by norm_num)) 467953 g467953 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2819 g2819 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39068) h  -- d = 39068: 17 | 2^39068+1, 101+1
    rw [show (2:ℕ) ^ 39068 = (2 ^ 200) ^ 195 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 195 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1250177 : 1250177 ∈ P := S2 1250177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1250177 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 1250177 g1250177 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 101 g101 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39148) h  -- d = 39148: 5^2 | 26099+1
    rw [show (2:ℕ) ^ 39148 = (2 ^ 200) ^ 195 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 195 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g156593 : 156593 ∈ P := S2 156593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 156593 (by norm_num))
    have g26099 : 26099 ∈ P := S1 26099 (by norm_num) (by norm_num) (hnz (by norm_num)) 156593 g156593 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 26099 g26099 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39316) h  -- d = 39316: 5 | 29+1, 389+1
    rw [show (2:ℕ) ^ 39316 = (2 ^ 200) ^ 196 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 196 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35069873 : 35069873 ∈ P := S2 35069873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35069873 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 35069873 g35069873 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39356) h  -- d = 39356: 17 | 2^39356+1, 1259393+1
    rw [show (2:ℕ) ^ 39356 = (2 ^ 200) ^ 196 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 196 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1259393 : 1259393 ∈ P := S2 1259393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1259393 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 1259393 g1259393 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39404) h  -- d = 39404: 5 | 29+1, 389+1
    rw [show (2:ℕ) ^ 39404 = (2 ^ 200) ^ 197 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 197 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8826497 : 8826497 ∈ P := S2 8826497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8826497 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 8826497 g8826497 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39428) h  -- d = 39428: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 39428 = (2 ^ 200) ^ 197 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 197 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g8358737 : 8358737 ∈ P := S2 8358737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8358737 (by norm_num))
    have g1393123 : 1393123 ∈ P := S1 1393123 (by norm_num) (by norm_num) (hnz (by norm_num)) 8358737 g8358737 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 1393123 g1393123 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39436) h  -- d = 39436: 23 | 1419697+1, 2851+1
    rw [show (2:ℕ) ^ 39436 = (2 ^ 200) ^ 197 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 197 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1419697 : 1419697 ∈ P := S2 1419697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1419697 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 1419697 g1419697 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39548) h  -- d = 39548: 59^2 | 2847457+1
    rw [show (2:ℕ) ^ 39548 = (2 ^ 200) ^ 197 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 197 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2847457 : 2847457 ∈ P := S2 2847457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2847457 (by norm_num))
    exact S6 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 2847457 g2847457 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39692) h  -- d = 39692: 7 | 793841+1, 41+1
    rw [show (2:ℕ) ^ 39692 = (2 ^ 200) ^ 198 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 198 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g793841 : 793841 ∈ P := S2 793841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 793841 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 793841 g793841 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 793841 g793841 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39716) h  -- d = 39716: 17 | 2^39716+1, 317729+1
    rw [show (2:ℕ) ^ 39716 = (2 ^ 200) ^ 198 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 198 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g317729 : 317729 ∈ P := S2 317729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 317729 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 317729 g317729 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39892) h  -- d = 39892: 7^2 | 16275937+1
    rw [show (2:ℕ) ^ 39892 = (2 ^ 200) ^ 199 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 199 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16275937 : 16275937 ∈ P := S2 16275937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16275937 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 16275937 g16275937 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 40036) h  -- d = 40036: 5^2 | 18736849+1
    rw [show (2:ℕ) ^ 40036 = (2 ^ 200) ^ 200 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 200 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18736849 : 18736849 ∈ P := S2 18736849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18736849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 18736849 g18736849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 40364) h  -- d = 40364: 31 | 2851+1, 1210921+1
    rw [show (2:ℕ) ^ 40364 = (2 ^ 200) ^ 201 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 201 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g2421841 : 2421841 ∈ P := S2 2421841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2421841 (by norm_num))
    have g1210921 : 1210921 ∈ P := S1 1210921 (by norm_num) (by norm_num) (hnz (by norm_num)) 2421841 g2421841 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 1210921 g1210921 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 40444) h  -- d = 40444: 5 | 1009+1, 389+1
    rw [show (2:ℕ) ^ 40444 = (2 ^ 200) ^ 202 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 202 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g970657 : 970657 ∈ P := S2 970657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 970657 (by norm_num))
    have g1009 : 1009 ∈ P := S1 1009 (by norm_num) (by norm_num) (hnz (by norm_num)) 970657 g970657 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1009 g1009 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 40532) h  -- d = 40532: 5 | 1783409+1, 389+1
    rw [show (2:ℕ) ^ 40532 = (2 ^ 200) ^ 202 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 202 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1783409 : 1783409 ∈ P := S2 1783409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1783409 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1783409 g1783409 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 40564) h  -- d = 40564: 5 | 486769+1, 389+1
    rw [show (2:ℕ) ^ 40564 = (2 ^ 200) ^ 202 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 202 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g486769 : 486769 ∈ P := S2 486769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 486769 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 486769 g486769 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 40652) h  -- d = 40652: 5 | 3414769+1, 389+1
    rw [show (2:ℕ) ^ 40652 = (2 ^ 200) ^ 203 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 203 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3414769 : 3414769 ∈ P := S2 3414769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3414769 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3414769 g3414769 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 40676) h  -- d = 40676: 17 | 2^40676+1, 10250353+1
    rw [show (2:ℕ) ^ 40676 = (2 ^ 200) ^ 203 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 203 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10250353 : 10250353 ∈ P := S2 10250353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10250353 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 10250353 g10250353 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 40708) h  -- d = 40708: 13 | 389+1, 103+1
    rw [show (2:ℕ) ^ 40708 = (2 ^ 200) ^ 203 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 203 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g9444257 : 9444257 ∈ P := S2 9444257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9444257 (by norm_num))
    have g524681 : 524681 ∈ P := S1 524681 (by norm_num) (by norm_num) (hnz (by norm_num)) 9444257 g9444257 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 524681 g524681 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 40972) h  -- d = 40972: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 40972 = (2 ^ 200) ^ 204 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 204 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g4424977 : 4424977 ∈ P := S2 4424977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4424977 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 4424977 g4424977 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 41012) h  -- d = 41012: 11 | 2460721+1, 131+1
    rw [show (2:ℕ) ^ 41012 = (2 ^ 200) ^ 205 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 205 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2460721 : 2460721 ∈ P := S2 2460721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2460721 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2460721 g2460721 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 41084) h  -- d = 41084: 5 | 1698139+1, 389+1
    rw [show (2:ℕ) ^ 41084 = (2 ^ 200) ^ 205 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 205 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10188833 : 10188833 ∈ P := S2 10188833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10188833 (by norm_num))
    have g1698139 : 1698139 ∈ P := S1 1698139 (by norm_num) (by norm_num) (hnz (by norm_num)) 10188833 g10188833 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1698139 g1698139 389 g389 (by norm_num) (by norm_num)) (by norm_num)

theorem y84_c8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({41092, 41284, 41564, 41708, 41732, 41852, 41908, 42356, 42388, 42452, 42604, 42628, 42932, 42956, 43084, 43196, 43324, 43412, 43444, 43564, 43636, 43828, 43916, 43948, 43972} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 41092) h  -- d = 41092: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 41092 = (2 ^ 200) ^ 205 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 205 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g4109201 : 4109201 ∈ P := S2 4109201 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4109201 (by norm_num))
    have g1367 : 1367 ∈ P := S1 1367 (by norm_num) (by norm_num) (hnz (by norm_num)) 4109201 g4109201 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1367 g1367 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 41284) h  -- d = 41284: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 41284 = (2 ^ 200) ^ 206 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 206 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g1155953 : 1155953 ∈ P := S2 1155953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1155953 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 1155953 g1155953 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 41564) h  -- d = 41564: 31 | 3325121+1, 2851+1
    rw [show (2:ℕ) ^ 41564 = (2 ^ 200) ^ 207 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 207 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3325121 : 3325121 ∈ P := S2 3325121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3325121 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 3325121 g3325121 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 41708) h  -- d = 41708: 47^2 | 3503473+1
    rw [show (2:ℕ) ^ 41708 = (2 ^ 200) ^ 208 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 208 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3503473 : 3503473 ∈ P := S2 3503473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3503473 (by norm_num))
    exact S6 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 3503473 g3503473 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 41732) h  -- d = 41732: 11^2 | 2336993+1
    rw [show (2:ℕ) ^ 41732 = (2 ^ 200) ^ 208 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 208 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2336993 : 2336993 ∈ P := S2 2336993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2336993 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2336993 g2336993 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 41852) h  -- d = 41852: 5^2 | 1004449+1
    rw [show (2:ℕ) ^ 41852 = (2 ^ 200) ^ 209 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 209 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1004449 : 1004449 ∈ P := S2 1004449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1004449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1004449 g1004449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 41908) h  -- d = 41908: 17 | 2^41908+1, 67+1
    rw [show (2:ℕ) ^ 41908 = (2 ^ 200) ^ 209 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 209 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g167633 : 167633 ∈ P := S2 167633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 167633 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 167633 g167633 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42356) h  -- d = 42356: 17 | 2^42356+1, 5303+1
    rw [show (2:ℕ) ^ 42356 = (2 ^ 200) ^ 211 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 211 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6607537 : 6607537 ∈ P := S2 6607537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6607537 (by norm_num))
    have g5303 : 5303 ∈ P := S1 5303 (by norm_num) (by norm_num) (hnz (by norm_num)) 6607537 g6607537 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 5303 g5303 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42388) h  -- d = 42388: 23 | 2851+1, 367+1
    rw [show (2:ℕ) ^ 42388 = (2 ^ 200) ^ 211 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 211 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g169553 : 169553 ∈ P := S2 169553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 169553 (by norm_num))
    have g367 : 367 ∈ P := S1 367 (by norm_num) (by norm_num) (hnz (by norm_num)) 169553 g169553 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 367 g367 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42452) h  -- d = 42452: 7 | 13+1, 181+1
    rw [show (2:ℕ) ^ 42452 = (2 ^ 200) ^ 212 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 212 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2037697 : 2037697 ∈ P := S2 2037697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2037697 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2037697 g2037697 (by norm_num)
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 2037697 g2037697 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 181 g181 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42604) h  -- d = 42604: 5^2 | 1050899+1
    rw [show (2:ℕ) ^ 42604 = (2 ^ 200) ^ 213 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 213 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6305393 : 6305393 ∈ P := S2 6305393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6305393 (by norm_num))
    have g1050899 : 1050899 ∈ P := S1 1050899 (by norm_num) (by norm_num) (hnz (by norm_num)) 6305393 g6305393 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1050899 g1050899 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42628) h  -- d = 42628: 5^2 | 682049+1
    rw [show (2:ℕ) ^ 42628 = (2 ^ 200) ^ 213 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 213 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g682049 : 682049 ∈ P := S2 682049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 682049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 682049 g682049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42932) h  -- d = 42932: 5 | 1889009+1, 139+1
    rw [show (2:ℕ) ^ 42932 = (2 ^ 200) ^ 214 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 214 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1889009 : 1889009 ∈ P := S2 1889009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1889009 (by norm_num))
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 1889009 g1889009 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1889009 g1889009 139 g139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42956) h  -- d = 42956: 5^2 | 343649+1
    rw [show (2:ℕ) ^ 42956 = (2 ^ 200) ^ 214 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 214 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g343649 : 343649 ∈ P := S2 343649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 343649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 343649 g343649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43084) h  -- d = 43084: 17 | 2^43084+1, 1206353+1
    rw [show (2:ℕ) ^ 43084 = (2 ^ 200) ^ 215 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 215 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1206353 : 1206353 ∈ P := S2 1206353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1206353 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 1206353 g1206353 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43196) h  -- d = 43196: 5 | 4665169+1, 5529089+1
    rw [show (2:ℕ) ^ 43196 = (2 ^ 200) ^ 215 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 215 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4665169 : 4665169 ∈ P := S2 4665169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4665169 (by norm_num))
    have g5529089 : 5529089 ∈ P := S2 5529089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5529089 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4665169 g4665169 5529089 g5529089 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43324) h  -- d = 43324: 17 | 2^43324+1, 173297+1
    rw [show (2:ℕ) ^ 43324 = (2 ^ 200) ^ 216 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 216 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g173297 : 173297 ∈ P := S2 173297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 173297 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 173297 g173297 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43412) h  -- d = 43412: 5 | 8269+1, 389+1
    rw [show (2:ℕ) ^ 43412 = (2 ^ 200) ^ 217 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 217 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g347297 : 347297 ∈ P := S2 347297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 347297 (by norm_num))
    have g8269 : 8269 ∈ P := S1 8269 (by norm_num) (by norm_num) (hnz (by norm_num)) 347297 g347297 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8269 g8269 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43444) h  -- d = 43444: 5 | 521329+1, 1409+1
    rw [show (2:ℕ) ^ 43444 = (2 ^ 200) ^ 217 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 217 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g521329 : 521329 ∈ P := S2 521329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 521329 (by norm_num))
    have g1409 : 1409 ∈ P := S1 1409 (by norm_num) (by norm_num) (hnz (by norm_num)) 521329 g521329 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 521329 g521329 1409 g1409 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43564) h  -- d = 43564: 7 | 174257+1, 461+1
    rw [show (2:ℕ) ^ 43564 = (2 ^ 200) ^ 217 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 217 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g174257 : 174257 ∈ P := S2 174257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 174257 (by norm_num))
    have g461 : 461 ∈ P := S1 461 (by norm_num) (by norm_num) (hnz (by norm_num)) 174257 g174257 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 174257 g174257 461 g461 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43636) h  -- d = 43636: 7 | 1570897+1, 7013+1
    rw [show (2:ℕ) ^ 43636 = (2 ^ 200) ^ 218 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 218 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1570897 : 1570897 ∈ P := S2 1570897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1570897 (by norm_num))
    have g112207 : 112207 ∈ P := S1 112207 (by norm_num) (by norm_num) (hnz (by norm_num)) 1570897 g1570897 (by norm_num)
    have g7013 : 7013 ∈ P := S1 7013 (by norm_num) (by norm_num) (hnz (by norm_num)) 112207 g112207 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1570897 g1570897 7013 g7013 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43828) h  -- d = 43828: 7^2 | 587+1
    rw [show (2:ℕ) ^ 43828 = (2 ^ 200) ^ 219 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 219 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g525937 : 525937 ∈ P := S2 525937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 525937 (by norm_num))
    have g37567 : 37567 ∈ P := S1 37567 (by norm_num) (by norm_num) (hnz (by norm_num)) 525937 g525937 (by norm_num)
    have g587 : 587 ∈ P := S1 587 (by norm_num) (by norm_num) (hnz (by norm_num)) 37567 g37567 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 587 g587 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43916) h  -- d = 43916: 5 | 20269+1, 389+1
    rw [show (2:ℕ) ^ 43916 = (2 ^ 200) ^ 219 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 219 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g526993 : 526993 ∈ P := S2 526993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 526993 (by norm_num))
    have g20269 : 20269 ∈ P := S1 20269 (by norm_num) (by norm_num) (hnz (by norm_num)) 526993 g526993 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 20269 g20269 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43948) h  -- d = 43948: 17^2 | 577+1
    rw [show (2:ℕ) ^ 43948 = (2 ^ 200) ^ 219 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 219 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g527377 : 527377 ∈ P := S2 527377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 527377 (by norm_num))
    have g577 : 577 ∈ P := S1 577 (by norm_num) (by norm_num) (hnz (by norm_num)) 527377 g527377 (by norm_num)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 577 g577 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43972) h  -- d = 43972: 5 | 1279+1, 389+1
    rw [show (2:ℕ) ^ 43972 = (2 ^ 200) ^ 219 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 219 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4397201 : 4397201 ∈ P := S2 4397201 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4397201 (by norm_num))
    have g1279 : 1279 ∈ P := S1 1279 (by norm_num) (by norm_num) (hnz (by norm_num)) 4397201 g4397201 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1279 g1279 389 g389 (by norm_num) (by norm_num)) (by norm_num)

theorem y84_c9 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({44108, 44684, 44692, 44708, 44956, 45148, 45412, 45532, 45572, 45596, 45692, 45748} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 44108) h  -- d = 44108: 17 | 2^44108+1, 1940753+1
    rw [show (2:ℕ) ^ 44108 = (2 ^ 200) ^ 220 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 220 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1940753 : 1940753 ∈ P := S2 1940753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1940753 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 1940753 g1940753 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 44684) h  -- d = 44684: 13 | 357473+1, 389+1
    rw [show (2:ℕ) ^ 44684 = (2 ^ 200) ^ 223 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 223 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g357473 : 357473 ∈ P := S2 357473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 357473 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 357473 g357473 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 44692) h  -- d = 44692: 5^2 | 10904849+1
    rw [show (2:ℕ) ^ 44692 = (2 ^ 200) ^ 223 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 223 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10904849 : 10904849 ∈ P := S2 10904849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10904849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 10904849 g10904849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 44708) h  -- d = 44708: 5 | 13233569+1, 29+1
    rw [show (2:ℕ) ^ 44708 = (2 ^ 200) ^ 223 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 223 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13233569 : 13233569 ∈ P := S2 13233569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13233569 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 13233569 g13233569 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 13233569 g13233569 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 44956) h  -- d = 44956: 5 | 389+1, 59+1
    rw [show (2:ℕ) ^ 44956 = (2 ^ 200) ^ 224 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 224 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g4315777 : 4315777 ∈ P := S2 4315777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4315777 (by norm_num))
    have g353 : 353 ∈ P := S1 353 (by norm_num) (by norm_num) (hnz (by norm_num)) 4315777 g4315777 (by norm_num)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 353 g353 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45148) h  -- d = 45148: 11^2 | 722369+1
    rw [show (2:ℕ) ^ 45148 = (2 ^ 200) ^ 225 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 225 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g722369 : 722369 ∈ P := S2 722369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 722369 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 722369 g722369 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45412) h  -- d = 45412: 5 | 389+1, 29+1
    rw [show (2:ℕ) ^ 45412 = (2 ^ 200) ^ 227 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 227 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g31606753 : 31606753 ∈ P := S2 31606753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31606753 (by norm_num))
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 31606753 g31606753 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45532) h  -- d = 45532: 11 | 1639153+1, 131+1
    rw [show (2:ℕ) ^ 45532 = (2 ^ 200) ^ 227 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 227 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1639153 : 1639153 ∈ P := S2 1639153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1639153 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1639153 g1639153 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45572) h  -- d = 45572: 7 | 83+1, 181+1
    rw [show (2:ℕ) ^ 45572 = (2 ^ 200) ^ 227 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 227 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g40832513 : 40832513 ∈ P := S2 40832513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40832513 (by norm_num))
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 40832513 g40832513 (by norm_num)
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 40832513 g40832513 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 181 g181 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45596) h  -- d = 45596: 11 | 28999057+1, 131+1
    rw [show (2:ℕ) ^ 45596 = (2 ^ 200) ^ 227 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 227 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28999057 : 28999057 ∈ P := S2 28999057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28999057 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 28999057 g28999057 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45692) h  -- d = 45692: 5 | 389+1, 2539+1
    rw [show (2:ℕ) ^ 45692 = (2 ^ 200) ^ 228 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 228 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g365537 : 365537 ∈ P := S2 365537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 365537 (by norm_num))
    have g60923 : 60923 ∈ P := S1 60923 (by norm_num) (by norm_num) (hnz (by norm_num)) 365537 g365537 (by norm_num)
    have g5077 : 5077 ∈ P := S1 5077 (by norm_num) (by norm_num) (hnz (by norm_num)) 60923 g60923 (by norm_num)
    have g2539 : 2539 ∈ P := S1 2539 (by norm_num) (by norm_num) (hnz (by norm_num)) 5077 g5077 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 2539 g2539 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45748) h  -- d = 45748: 5 | 29+1, 389+1
    rw [show (2:ℕ) ^ 45748 = (2 ^ 200) ^ 228 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 228 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21044081 : 21044081 ∈ P := S2 21044081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21044081 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 21044081 g21044081 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 389 g389 (by norm_num) (by norm_num)) (by norm_num)

theorem y84_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ (({452, 716, 724, 788, 1108, 1252, 1844, 1916, 2308, 2396, 2452, 2644, 2692, 2764, 2932, 3188, 3316, 3356, 3508, 3788, 3868, 4204, 4372, 5116, 5204} : Finset ℕ) ∪
      ({5444, 5692, 5812, 7468, 8356, 8572, 8612, 10316, 10364, 10436, 10684, 10732, 10996, 11164, 11372, 11428, 11708, 13028, 13252, 13292, 14548, 14804, 15068, 15724, 16004} : Finset ℕ) ∪
      ({16012, 16532, 17828, 18364, 18388, 20308, 20924, 25964, 26084, 26212, 26308, 26396, 26764, 26804, 27052, 27172, 27452, 27476, 27484, 27532, 27596, 27844, 27868, 27964, 27988} : Finset ℕ) ∪
      ({28108, 28412, 28436, 28508, 28636, 28828, 28948, 29188, 29332, 29396, 29404, 29572, 29732, 29836, 29908, 30164, 30244, 30332, 30484, 30556, 30748, 30764, 30796, 30892, 30908} : Finset ℕ) ∪
      ({31012, 31028, 31036, 31172, 31292, 31412, 31628, 31796, 32156, 32236, 32276, 32356, 32684, 32836, 32932, 32948, 33268, 33316, 33412, 33548, 33772, 33844, 34084, 34156, 34172} : Finset ℕ) ∪
      ({34508, 34564, 34588, 34652, 34724, 34772, 34828, 34852, 34924, 34948, 34964, 34988, 35012, 35044, 35324, 35348, 35356, 35468, 35548, 35692, 35876, 35884, 35996, 36116, 36196} : Finset ℕ) ∪
      ({36268, 36364, 36412, 36604, 36628, 36812, 36884, 36956, 37108, 37172, 37244, 37348, 37564, 37652, 37732, 37964, 37988, 38044, 38156, 38188, 38348, 38452, 38516, 38524, 38572} : Finset ℕ) ∪
      ({38788, 38884, 38996, 39068, 39148, 39316, 39356, 39404, 39428, 39436, 39548, 39692, 39716, 39892, 40036, 40364, 40444, 40532, 40564, 40652, 40676, 40708, 40972, 41012, 41084} : Finset ℕ) ∪
      ({41092, 41284, 41564, 41708, 41732, 41852, 41908, 42356, 42388, 42452, 42604, 42628, 42932, 42956, 43084, 43196, 43324, 43412, 43444, 43564, 43636, 43828, 43916, 43948, 43972} : Finset ℕ) ∪
      ({44108, 44684, 44692, 44708, 44956, 45148, 45412, 45532, 45572, 45596, 45692, 45748} : Finset ℕ)),
      m % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact y84_c0 hP h3P E d h
  · exact y84_c1 hP h3P E d h
  · exact y84_c2 hP h3P E d h
  · exact y84_c3 hP h3P E d h
  · exact y84_c4 hP h3P E d h
  · exact y84_c5 hP h3P E d h
  · exact y84_c6 hP h3P E d h
  · exact y84_c7 hP h3P E d h
  · exact y84_c8 hP h3P E d h
  · exact y84_c9 hP h3P E d h

-- Section 2. The step.
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he b2 b3 hf b5 b6 _ => ?_⟩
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
  have t1 := y84_sieve hP h3P E
  rw [ha] at t1
  have hsub : ∀ k ∈ ({113, 179, 181, 197, 277, 313, 461, 479, 577, 599, 613, 661, 673, 691, 733, 797, 829, 839, 877, 947, 967, 1051, 1093, 1279, 1301, 1361, 1423, 1453, 1867, 2089, 2143, 2153, 2579, 2591, 2609, 2671, 2683, 2749, 2791, 2843} ∪
      {2857, 2927, 3257, 3313, 3323, 3637, 3701, 3767, 3931, 4001, 4003, 4133, 4457, 4591, 4597, 5077, 5231, 6491, 6521, 6553, 6577, 6599, 6691, 6701, 6763, 6793, 6863, 6869, 6871, 6883, 6899, 6961, 6967, 6991, 6997, 7027, 7103, 7109, 7127, 7159} ∪
      {7207, 7237, 7297, 7333, 7349, 7351, 7393, 7433, 7459, 7477, 7541, 7561, 7583, 7621, 7639, 7687, 7691, 7699, 7723, 7727, 7753, 7757, 7759, 7793, 7823, 7853, 7907, 7949, 8039, 8059, 8069, 8089, 8171, 8209, 8233, 8237, 8317, 8329, 8353, 8387} ∪
      {8443, 8461, 8521, 8539, 8543, 8627, 8641, 8647, 8663, 8681, 8693, 8707, 8713, 8731, 8737, 8741, 8747, 8753, 8761, 8831, 8837, 8839, 8867, 8887, 8923, 8969, 8971, 8999, 9029, 9049, 9067, 9091, 9103, 9151, 9157, 9203, 9221, 9239, 9277, 9293} ∪
      {9311, 9337, 9391, 9413, 9433, 9491, 9497, 9511, 9539, 9547, 9587, 9613, 9629, 9631, 9643, 9697, 9721, 9749, 9767, 9787, 9829, 9839, 9851, 9857, 9859, 9887, 9923, 9929, 9973, 10009, 10091, 10111, 10133, 10141, 10163, 10169, 10177, 10243, 10253, 10271} ∪
      {10273, 10321, 10391, 10427, 10433, 10463, 10477, 10589, 10597, 10613, 10651, 10657, 10733, 10739, 10771, 10799, 10831, 10853, 10861, 10891, 10909, 10957, 10979, 10987, 10993, 11027, 11171, 11173, 11177, 11239, 11287, 11353, 11383, 11393, 11399, 11423, 11437} : Finset ℕ),
      4 * k ∈ (({452, 716, 724, 788, 1108, 1252, 1844, 1916, 2308, 2396, 2452, 2644, 2692, 2764, 2932, 3188, 3316, 3356, 3508, 3788, 3868, 4204, 4372, 5116, 5204} : Finset ℕ) ∪
      ({5444, 5692, 5812, 7468, 8356, 8572, 8612, 10316, 10364, 10436, 10684, 10732, 10996, 11164, 11372, 11428, 11708, 13028, 13252, 13292, 14548, 14804, 15068, 15724, 16004} : Finset ℕ) ∪
      ({16012, 16532, 17828, 18364, 18388, 20308, 20924, 25964, 26084, 26212, 26308, 26396, 26764, 26804, 27052, 27172, 27452, 27476, 27484, 27532, 27596, 27844, 27868, 27964, 27988} : Finset ℕ) ∪
      ({28108, 28412, 28436, 28508, 28636, 28828, 28948, 29188, 29332, 29396, 29404, 29572, 29732, 29836, 29908, 30164, 30244, 30332, 30484, 30556, 30748, 30764, 30796, 30892, 30908} : Finset ℕ) ∪
      ({31012, 31028, 31036, 31172, 31292, 31412, 31628, 31796, 32156, 32236, 32276, 32356, 32684, 32836, 32932, 32948, 33268, 33316, 33412, 33548, 33772, 33844, 34084, 34156, 34172} : Finset ℕ) ∪
      ({34508, 34564, 34588, 34652, 34724, 34772, 34828, 34852, 34924, 34948, 34964, 34988, 35012, 35044, 35324, 35348, 35356, 35468, 35548, 35692, 35876, 35884, 35996, 36116, 36196} : Finset ℕ) ∪
      ({36268, 36364, 36412, 36604, 36628, 36812, 36884, 36956, 37108, 37172, 37244, 37348, 37564, 37652, 37732, 37964, 37988, 38044, 38156, 38188, 38348, 38452, 38516, 38524, 38572} : Finset ℕ) ∪
      ({38788, 38884, 38996, 39068, 39148, 39316, 39356, 39404, 39428, 39436, 39548, 39692, 39716, 39892, 40036, 40364, 40444, 40532, 40564, 40652, 40676, 40708, 40972, 41012, 41084} : Finset ℕ) ∪
      ({41092, 41284, 41564, 41708, 41732, 41852, 41908, 42356, 42388, 42452, 42604, 42628, 42932, 42956, 43084, 43196, 43324, 43412, 43444, 43564, 43636, 43828, 43916, 43948, 43972} : Finset ℕ) ∪
      ({44108, 44684, 44692, 44708, 44956, 45148, 45412, 45532, 45572, 45596, 45692, 45748} : Finset ℕ)) := by decide +kernel
  have hK : ∀ k ∈ ({113, 179, 181, 197, 277, 313, 461, 479, 577, 599, 613, 661, 673, 691, 733, 797, 829, 839, 877, 947, 967, 1051, 1093, 1279, 1301, 1361, 1423, 1453, 1867, 2089, 2143, 2153, 2579, 2591, 2609, 2671, 2683, 2749, 2791, 2843} ∪
      {2857, 2927, 3257, 3313, 3323, 3637, 3701, 3767, 3931, 4001, 4003, 4133, 4457, 4591, 4597, 5077, 5231, 6491, 6521, 6553, 6577, 6599, 6691, 6701, 6763, 6793, 6863, 6869, 6871, 6883, 6899, 6961, 6967, 6991, 6997, 7027, 7103, 7109, 7127, 7159} ∪
      {7207, 7237, 7297, 7333, 7349, 7351, 7393, 7433, 7459, 7477, 7541, 7561, 7583, 7621, 7639, 7687, 7691, 7699, 7723, 7727, 7753, 7757, 7759, 7793, 7823, 7853, 7907, 7949, 8039, 8059, 8069, 8089, 8171, 8209, 8233, 8237, 8317, 8329, 8353, 8387} ∪
      {8443, 8461, 8521, 8539, 8543, 8627, 8641, 8647, 8663, 8681, 8693, 8707, 8713, 8731, 8737, 8741, 8747, 8753, 8761, 8831, 8837, 8839, 8867, 8887, 8923, 8969, 8971, 8999, 9029, 9049, 9067, 9091, 9103, 9151, 9157, 9203, 9221, 9239, 9277, 9293} ∪
      {9311, 9337, 9391, 9413, 9433, 9491, 9497, 9511, 9539, 9547, 9587, 9613, 9629, 9631, 9643, 9697, 9721, 9749, 9767, 9787, 9829, 9839, 9851, 9857, 9859, 9887, 9923, 9929, 9973, 10009, 10091, 10111, 10133, 10141, 10163, 10169, 10177, 10243, 10253, 10271} ∪
      {10273, 10321, 10391, 10427, 10433, 10463, 10477, 10589, 10597, 10613, 10651, 10657, 10733, 10739, 10771, 10799, 10831, 10853, 10861, 10891, 10909, 10957, 10979, 10987, 10993, 11027, 11171, 11173, 11177, 11239, 11287, 11353, 11383, 11393, 11399, 11423, 11437} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k := fun k hk => by
    have := t1 _ (hsub k hk)
    rwa [show 2 * (4 * k) = 8 * k by ring] at this
  by_cases hc : padicValNat 2 n % 1048 = 524
  · exact (h1 n h hiff he b2 b3 hf hc hK b5 b6).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 hf hc hK b5 b6).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
