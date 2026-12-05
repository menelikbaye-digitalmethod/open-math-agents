import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1
-- Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 19, a = padicValNat 2 n is odd, a >= 262, a is no odd multiple of any d <= 400 outside {1, 3, 4, 269, 292, 347, 353, 383}, at most 13 primes = 2 mod 3 divide a, 3 divides a, and the parent's list of excluded values holds)
-- by whether 353 divides a = padicValNat 2 n (the smallest prime still allowed to divide a), with new excluded
-- values proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- For odd a and odd d this says d divides a. Balance equation:
-- (2^a + 1)(3^19 + 1) prod (p + 1) = 2^(a+1) 3^19 prod p over the simple primes p.
-- The hypotheses state the excluded primes by their SURVIVORS: a prime q with 400 < q <= 7026 divides a only if q
-- is in the listed set. Since 3 divides a here, q divides a exactly when 3q does (q prime to 3), so q is excluded
-- when the chain of q or of 3q closes. This contains the parent's list (every d there is q or 3q for such a q).
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   x55_sieve: a is no odd multiple of any of 385 new values d, 421 <= d <= 20991.
--   Each case: primes q of 2^d + 1 (and of 3^19 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in a prime with two sources (311), a square dividing some p+1 (74).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   x55_v*: a kernel computation that every prime 400 < q <= 7026 outside the survivor list has q or 3q excluded.
--   main: the new form of the conditions, then the case split.
--
-- H1 (OPEN): a mod 706 = 353 (353 divides a).   H2 (OPEN): a mod 706 <> 353.
-- Both keep all parent conditions (the parent's list is implied) and add the new values.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1 hiding H1 H2 main

-- H1: a is bounded when 353 divides a.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 13) →
    padicValNat 2 n % 3 = 0 →
    padicValNat 2 n % 706 = 353 →
    (∀ q, q.Prime → 400 < q → q ≤ 7026 → q ∉ ([401, 457, 463, 491, 547, 563, 643, 673, 691, 761, 811, 827, 829, 953, 1019, 1033, 1051, 1061, 1069, 1109, 1117, 1129,
      1187, 1213, 1217, 1231, 1259, 1297, 1303, 1373, 1433, 1447, 1453, 1459, 1543, 1607, 1619, 1637, 1663, 1693, 1709, 1741, 1747, 1801,
      1867, 1877, 1879, 1907, 1993, 1999, 2003, 2039, 2053, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2297, 2309, 2311, 2417,
      2423, 2467, 2557, 2621, 2659, 2663, 2677, 2683, 2713, 2731, 2749, 2777, 2789, 2801, 2833, 2843, 2887, 2917, 2963, 3001, 3023, 3079,
      3083, 3109, 3119, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3359, 3391, 3461, 3463, 3517, 3529, 3539, 3541, 3557, 3559, 3571,
      3697, 3701, 3719, 3779, 3793, 3797, 3823, 3833, 3851, 3853, 3907, 3911, 3931, 3943, 4093, 4133, 4211, 4241, 4289, 4337, 4339, 4457,
      4523, 4567, 4583, 4591, 4597, 4637, 4651, 4751, 4759, 4871, 4909, 4937, 4973, 5003, 5009, 5051, 5059, 5077, 5099, 5101, 5119, 5153,
      5171, 5179, 5189, 5227, 5237, 5261, 5297, 5413, 5443, 5449, 5471, 5477, 5483, 5503, 5527, 5563, 5573, 5581, 5639, 5641, 5653, 5657,
      5683, 5693, 5701, 5717, 5743, 5749, 5857, 5861, 5953, 6007, 6037, 6043, 6047, 6073, 6121, 6133, 6203, 6221, 6257, 6277, 6301, 6311,
      6323, 6359, 6373, 6389, 6421, 6427, 6473, 6481, 6491, 6547, 6551, 6577, 6607, 6637, 6679, 6703, 6733, 6791, 6829, 6841, 6857, 6899,
      6917, 6971, 7013] : List ℕ) →
      ¬ q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

-- H2: a is bounded when 353 does not divide a.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 13) →
    padicValNat 2 n % 3 = 0 →
    padicValNat 2 n % 706 ≠ 353 →
    (∀ q, q.Prime → 400 < q → q ≤ 7026 → q ∉ ([401, 457, 463, 491, 547, 563, 643, 673, 691, 761, 811, 827, 829, 953, 1019, 1033, 1051, 1061, 1069, 1109, 1117, 1129,
      1187, 1213, 1217, 1231, 1259, 1297, 1303, 1373, 1433, 1447, 1453, 1459, 1543, 1607, 1619, 1637, 1663, 1693, 1709, 1741, 1747, 1801,
      1867, 1877, 1879, 1907, 1993, 1999, 2003, 2039, 2053, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2297, 2309, 2311, 2417,
      2423, 2467, 2557, 2621, 2659, 2663, 2677, 2683, 2713, 2731, 2749, 2777, 2789, 2801, 2833, 2843, 2887, 2917, 2963, 3001, 3023, 3079,
      3083, 3109, 3119, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3359, 3391, 3461, 3463, 3517, 3529, 3539, 3541, 3557, 3559, 3571,
      3697, 3701, 3719, 3779, 3793, 3797, 3823, 3833, 3851, 3853, 3907, 3911, 3931, 3943, 4093, 4133, 4211, 4241, 4289, 4337, 4339, 4457,
      4523, 4567, 4583, 4591, 4597, 4637, 4651, 4751, 4759, 4871, 4909, 4937, 4973, 5003, 5009, 5051, 5059, 5077, 5099, 5101, 5119, 5153,
      5171, 5179, 5189, 5227, 5237, 5261, 5297, 5413, 5443, 5449, 5471, 5477, 5483, 5503, 5527, 5563, 5573, 5581, 5639, 5641, 5653, 5657,
      5683, 5693, 5701, 5717, 5743, 5749, 5857, 5861, 5953, 6007, 6037, 6043, 6047, 6073, 6121, 6133, 6203, 6221, 6257, 6277, 6301, 6311,
      6323, 6359, 6373, 6389, 6421, 6427, 6473, 6481, 6491, 6547, 6551, 6577, 6607, 6637, 6679, 6703, 6733, 6791, 6829, 6841, 6857, 6899,
      6917, 6971, 7013] : List ℕ) →
      ¬ q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem x55_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ([421, 449, 521, 617, 653, 709, 773, 877, 1153, 1201, 1291, 1409, 1483, 1511, 1523, 1531, 1559, 1601, 1667, 1669, 1699, 1713,
      1759, 1797, 1823] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 421) h  -- d = 421: 13 | 4211+1, 389+1
    rw [show (2:ℕ) ^ 421 = (2 ^ 200) ^ 2 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4211 : 4211 ∈ P := S2 4211 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4211 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 4211 g4211 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 449) h  -- d = 449: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 449 = (2 ^ 200) ^ 2 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 49 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4332851 : 4332851 ∈ P := S2 4332851 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4332851 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 4332851 g4332851 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 521) h  -- d = 521: 11 | 501203+1, 131+1
    rw [show (2:ℕ) ^ 521 = (2 ^ 200) ^ 2 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 121 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g501203 : 501203 ∈ P := S2 501203 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 501203 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 501203 g501203 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 617) h  -- d = 617: 13 | 389+1, 103+1
    rw [show (2:ℕ) ^ 617 = (2 ^ 200) ^ 3 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 17 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g4937 : 4937 ∈ P := S2 4937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4937 (by norm_num))
    have g823 : 823 ∈ P := S1 823 (by norm_num) (by norm_num) (hnz (by norm_num)) 4937 g4937 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 823 g823 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 653) h  -- d = 653: 11 | 109+1, 131+1
    rw [show (2:ℕ) ^ 653 = (2 ^ 200) ^ 3 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 53 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1307 : 1307 ∈ P := S2 1307 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1307 (by norm_num))
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 1307 g1307 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 109 g109 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 709) h  -- d = 709: 11 | 263+1, 131+1
    rw [show (2:ℕ) ^ 709 = (2 ^ 200) ^ 3 * 2 ^ 109 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 109 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g340321 : 340321 ∈ P := S2 340321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 340321 (by norm_num))
    have g263 : 263 ∈ P := S1 263 (by norm_num) (by norm_num) (hnz (by norm_num)) 340321 g340321 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 263 g263 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 773) h  -- d = 773: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 773 = (2 ^ 200) ^ 3 * 2 ^ 173 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 173 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g533371 : 533371 ∈ P := S2 533371 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 533371 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 533371 g533371 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 877) h  -- d = 877: 5 | 29819+1, 389+1
    rw [show (2:ℕ) ^ 877 = (2 ^ 200) ^ 4 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g29819 : 29819 ∈ P := S2 29819 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29819 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29819 g29819 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1153) h  -- d = 1153: 23 | 2851+1, 137+1
    rw [show (2:ℕ) ^ 1153 = (2 ^ 200) ^ 5 * 2 ^ 153 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 153 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g27673 : 27673 ∈ P := S2 27673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27673 (by norm_num))
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 27673 g27673 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1201) h  -- d = 1201: 11 | 131+1, 80167+1
    rw [show (2:ℕ) ^ 1201 = (2 ^ 200) ^ 6 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 1 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g1924003 : 1924003 ∈ P := S2 1924003 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1924003 (by norm_num))
    have g481001 : 481001 ∈ P := S1 481001 (by norm_num) (by norm_num) (hnz (by norm_num)) 1924003 g1924003 (by norm_num)
    have g80167 : 80167 ∈ P := S1 80167 (by norm_num) (by norm_num) (hnz (by norm_num)) 481001 g481001 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 80167 g80167 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1291) h  -- d = 1291: 11 | 263+1, 131+1
    rw [show (2:ℕ) ^ 1291 = (2 ^ 200) ^ 6 * 2 ^ 91 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 91 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28403 : 28403 ∈ P := S2 28403 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28403 (by norm_num))
    have g263 : 263 ∈ P := S1 263 (by norm_num) (by norm_num) (hnz (by norm_num)) 28403 g28403 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 263 g263 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1409) h  -- d = 1409: 5 | 2819+1, 389+1
    rw [show (2:ℕ) ^ 1409 = (2 ^ 200) ^ 7 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2819 : 2819 ∈ P := S2 2819 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2819 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2819 g2819 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1483) h  -- d = 1483: 13 | 296243+1, 389+1
    rw [show (2:ℕ) ^ 1483 = (2 ^ 200) ^ 7 * 2 ^ 83 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 83 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g31994243 : 31994243 ∈ P := S2 31994243 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31994243 (by norm_num))
    have g296243 : 296243 ∈ P := S1 296243 (by norm_num) (by norm_num) (hnz (by norm_num)) 31994243 g31994243 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 296243 g296243 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1511) h  -- d = 1511: 7 | 2267+1, 13+1
    rw [show (2:ℕ) ^ 1511 = (2 ^ 200) ^ 7 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 111 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9067 : 9067 ∈ P := S2 9067 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9067 (by norm_num))
    have g2267 : 2267 ∈ P := S1 2267 (by norm_num) (by norm_num) (hnz (by norm_num)) 9067 g9067 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2267 g2267 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1523) h  -- d = 1523: 7 | 1777+1, 13+1
    rw [show (2:ℕ) ^ 1523 = (2 ^ 200) ^ 7 * 2 ^ 123 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 123 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21323 : 21323 ∈ P := S2 21323 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21323 (by norm_num))
    have g1777 : 1777 ∈ P := S1 1777 (by norm_num) (by norm_num) (hnz (by norm_num)) 21323 g21323 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1777 g1777 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1531) h  -- d = 1531: 31 | 24260227+1, 2851+1
    rw [show (2:ℕ) ^ 1531 = (2 ^ 200) ^ 7 * 2 ^ 131 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 131 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24260227 : 24260227 ∈ P := S2 24260227 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24260227 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 24260227 g24260227 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1559) h  -- d = 1559: 11 | 12473+1, 131+1
    rw [show (2:ℕ) ^ 1559 = (2 ^ 200) ^ 7 * 2 ^ 159 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 159 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12473 : 12473 ∈ P := S2 12473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12473 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 12473 g12473 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1601) h  -- d = 1601: 5 | 89+1, 389+1
    rw [show (2:ℕ) ^ 1601 = (2 ^ 200) ^ 8 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 1 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3203 : 3203 ∈ P := S2 3203 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3203 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 3203 g3203 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1667) h  -- d = 1667: 23 | 6064547+1, 2851+1
    rw [show (2:ℕ) ^ 1667 = (2 ^ 200) ^ 8 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 67 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6064547 : 6064547 ∈ P := S2 6064547 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6064547 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 6064547 g6064547 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1669) h  -- d = 1669: 13 | 16691+1, 389+1
    rw [show (2:ℕ) ^ 1669 = (2 ^ 200) ^ 8 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16691 : 16691 ∈ P := S2 16691 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16691 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 16691 g16691 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1699) h  -- d = 1699: 11 | 118931+1, 131+1
    rw [show (2:ℕ) ^ 1699 = (2 ^ 200) ^ 8 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g118931 : 118931 ∈ P := S2 118931 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 118931 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 118931 g118931 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1713) h  -- d = 1713: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 1713 = (2 ^ 200) ^ 8 * 2 ^ 113 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 113 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g274081 : 274081 ∈ P := S2 274081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 274081 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 274081 g274081 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1759) h  -- d = 1759: 11 | 131+1, 43+1
    rw [show (2:ℕ) ^ 1759 = (2 ^ 200) ^ 8 * 2 ^ 159 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 159 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g15099257 : 15099257 ∈ P := S2 15099257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15099257 (by norm_num))
    have g2516543 : 2516543 ∈ P := S1 2516543 (by norm_num) (by norm_num) (hnz (by norm_num)) 15099257 g15099257 (by norm_num)
    have g257 : 257 ∈ P := S1 257 (by norm_num) (by norm_num) (hnz (by norm_num)) 2516543 g2516543 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1797) h  -- d = 1797: 7 | 4493+1, 13+1
    rw [show (2:ℕ) ^ 1797 = (2 ^ 200) ^ 8 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 197 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17971 : 17971 ∈ P := S2 17971 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17971 (by norm_num))
    have g4493 : 4493 ∈ P := S1 4493 (by norm_num) (by norm_num) (hnz (by norm_num)) 17971 g17971 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4493 g4493 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1823) h  -- d = 1823: 131 | 43753+1, 101917+1
    rw [show (2:ℕ) ^ 1823 = (2 ^ 200) ^ 9 * 2 ^ 23 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 23 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43753 : 43753 ∈ P := S2 43753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43753 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 43753 g43753 101917 g101917 (by norm_num) (by norm_num)) (by norm_num)

theorem x55_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ([1889, 1933, 1979, 1987, 2129, 2141, 2203, 2237, 2251, 2281, 2339, 2377, 2381, 2393, 2551, 2593, 2721, 2767, 2837, 2927, 2949, 2969,
      2999, 3093, 3169] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1889) h  -- d = 1889: 5 | 3779+1, 389+1
    rw [show (2:ℕ) ^ 1889 = (2 ^ 200) ^ 9 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 89 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3779 : 3779 ∈ P := S2 3779 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3779 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3779 g3779 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1933) h  -- d = 1933: 13 | 139177+1, 389+1
    rw [show (2:ℕ) ^ 1933 = (2 ^ 200) ^ 9 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g278353 : 278353 ∈ P := S2 278353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 278353 (by norm_num))
    have g139177 : 139177 ∈ P := S1 139177 (by norm_num) (by norm_num) (hnz (by norm_num)) 278353 g278353 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 139177 g139177 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1979) h  -- d = 1979: 5 | 389+1, 29+1
    rw [show (2:ℕ) ^ 1979 = (2 ^ 200) ^ 9 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 179 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g8802593 : 8802593 ∈ P := S2 8802593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8802593 (by norm_num))
    have g811 : 811 ∈ P := S1 811 (by norm_num) (by norm_num) (hnz (by norm_num)) 8802593 g8802593 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 811 g811 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1987) h  -- d = 1987: 11 | 11923+1, 131+1
    rw [show (2:ℕ) ^ 1987 = (2 ^ 200) ^ 9 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 187 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11923 : 11923 ∈ P := S2 11923 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11923 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 11923 g11923 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2129) h  -- d = 2129: 5 | 4259+1, 389+1
    rw [show (2:ℕ) ^ 2129 = (2 ^ 200) ^ 10 * 2 ^ 129 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 129 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4259 : 4259 ∈ P := S2 4259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4259 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4259 g4259 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2141) h  -- d = 2141: 7 | 4283+1, 13+1
    rw [show (2:ℕ) ^ 2141 = (2 ^ 200) ^ 10 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4283 : 4283 ∈ P := S2 4283 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4283 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4283 g4283 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2203) h  -- d = 2203: 5 | 13219+1, 389+1
    rw [show (2:ℕ) ^ 2203 = (2 ^ 200) ^ 11 * 2 ^ 3 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 3 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13219 : 13219 ∈ P := S2 13219 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13219 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 13219 g13219 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2237) h  -- d = 2237: 11 | 131+1, 43+1
    rw [show (2:ℕ) ^ 2237 = (2 ^ 200) ^ 11 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 37 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g4670857 : 4670857 ∈ P := S2 4670857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4670857 (by norm_num))
    have g4643 : 4643 ∈ P := S1 4643 (by norm_num) (by norm_num) (hnz (by norm_num)) 4670857 g4670857 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 4643 g4643 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2251) h  -- d = 2251: 23 | 36017+1, 2851+1
    rw [show (2:ℕ) ^ 2251 = (2 ^ 200) ^ 11 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36017 : 36017 ∈ P := S2 36017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36017 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 36017 g36017 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2281) h  -- d = 2281: 31 | 2851+1, 557+1
    rw [show (2:ℕ) ^ 2281 = (2 ^ 200) ^ 11 * 2 ^ 81 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 81 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g95803 : 95803 ∈ P := S2 95803 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 95803 (by norm_num))
    have g557 : 557 ∈ P := S1 557 (by norm_num) (by norm_num) (hnz (by norm_num)) 95803 g95803 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 557 g557 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2339) h  -- d = 2339: 5 | 3119+1, 389+1
    rw [show (2:ℕ) ^ 2339 = (2 ^ 200) ^ 11 * 2 ^ 139 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 139 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18713 : 18713 ∈ P := S2 18713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18713 (by norm_num))
    have g3119 : 3119 ∈ P := S1 3119 (by norm_num) (by norm_num) (hnz (by norm_num)) 18713 g18713 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3119 g3119 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2377) h  -- d = 2377: 5 | 11489+1, 389+1
    rw [show (2:ℕ) ^ 2377 = (2 ^ 200) ^ 11 * 2 ^ 177 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 177 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g137867 : 137867 ∈ P := S2 137867 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 137867 (by norm_num))
    have g11489 : 11489 ∈ P := S1 11489 (by norm_num) (by norm_num) (hnz (by norm_num)) 137867 g137867 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11489 g11489 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2381) h  -- d = 2381: 5 | 29+1, 389+1
    rw [show (2:ℕ) ^ 2381 = (2 ^ 200) ^ 11 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 181 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g228577 : 228577 ∈ P := S2 228577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 228577 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 228577 g228577 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2393) h  -- d = 2393: 5 | 19+1, 389+1
    rw [show (2:ℕ) ^ 2393 = (2 ^ 200) ^ 11 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4787 : 4787 ∈ P := S2 4787 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4787 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 4787 g4787 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2551) h  -- d = 2551: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 2551 = (2 ^ 200) ^ 12 * 2 ^ 151 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 151 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15307 : 15307 ∈ P := S2 15307 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15307 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 15307 g15307 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2593) h  -- d = 2593: 5 | 1069+1, 389+1
    rw [show (2:ℕ) ^ 2593 = (2 ^ 200) ^ 12 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8821387 : 8821387 ∈ P := S2 8821387 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8821387 (by norm_num))
    have g1069 : 1069 ∈ P := S1 1069 (by norm_num) (by norm_num) (hnz (by norm_num)) 8821387 g8821387 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1069 g1069 389 g389 (by norm_num) (by norm_num)) (by norm_num)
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

theorem x55_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ([3187, 3191, 3203, 3261, 3361, 3407, 3457, 3533, 3547, 3671, 3677, 3727, 3917, 3963, 3967, 4099, 4111, 4201, 4229, 4269, 4271, 4273,
      4349, 4357, 4373] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3187) h  -- d = 3187: 23 | 2851+1, 50461+1
    rw [show (2:ℕ) ^ 3187 = (2 ^ 200) ^ 15 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 187 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g605531 : 605531 ∈ P := S2 605531 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 605531 (by norm_num))
    have g50461 : 50461 ∈ P := S1 50461 (by norm_num) (by norm_num) (hnz (by norm_num)) 605531 g605531 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 50461 g50461 (by norm_num) (by norm_num)) (by norm_num)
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

theorem x55_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ([4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663,
      4673, 4679, 4703] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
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

theorem x55_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ([4723, 4729, 4733, 4749, 4783, 4791, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4967, 4971, 5011, 5021, 5039, 5081,
      5091, 5113, 5147] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem x55_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ([5167, 5169, 5197, 5209, 5259, 5279, 5303, 5309, 5331, 5333, 5349, 5361, 5381, 5387, 5393, 5399, 5407, 5433, 5437, 5441, 5493, 5501,
      5507, 5519, 5521] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem x55_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ([5531, 5541, 5569, 5583, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5791, 5793, 5801, 5813, 5827, 5839, 5843,
      5849, 5851, 5853] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem x55_c7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ([5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6101, 6113, 6151, 6163, 6173, 6189, 6197, 6199, 6247, 6263,
      6269, 6287, 6299] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem x55_c8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ([6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6521, 6537, 6563, 6569, 6571, 6581, 6621, 6639, 6653, 6661, 6673, 6689,
      6691, 6709, 6737] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem x55_c9 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ([6761, 6793, 6801, 6803, 6823, 6861, 6863, 6871, 6883, 6911, 6947, 6949, 6961, 6967, 6991, 7001, 7019, 7053, 7113, 7167, 7233, 7311,
      7377, 7419, 7563] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7113) h  -- d = 7113: 5 | 113809+1, 19+1
    rw [show (2:ℕ) ^ 7113 = (2 ^ 200) ^ 35 * 2 ^ 113 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 113 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g113809 : 113809 ∈ P := S2 113809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 113809 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113809 g113809 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 113809 g113809 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7167) h  -- d = 7167: 23 | 2851+1, 827+1
    rw [show (2:ℕ) ^ 7167 = (2 ^ 200) ^ 35 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g43003 : 43003 ∈ P := S2 43003 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43003 (by norm_num))
    have g827 : 827 ∈ P := S1 827 (by norm_num) (by norm_num) (hnz (by norm_num)) 43003 g43003 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 827 g827 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7233) h  -- d = 7233: 7 | 13+1, 1355353+1
    rw [show (2:ℕ) ^ 7233 = (2 ^ 200) ^ 36 * 2 ^ 33 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 36 * 2 ^ 33 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35239177 : 35239177 ∈ P := S2 35239177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35239177 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 35239177 g35239177 (by norm_num)
    have g1355353 : 1355353 ∈ P := S1 1355353 (by norm_num) (by norm_num) (hnz (by norm_num)) 35239177 g35239177 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 1355353 g1355353 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7311) h  -- d = 7311: 11 | 43867+1, 131+1
    rw [show (2:ℕ) ^ 7311 = (2 ^ 200) ^ 36 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 36 * 2 ^ 111 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43867 : 43867 ∈ P := S2 43867 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43867 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43867 g43867 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7377) h  -- d = 7377: 11 | 8970433+1, 407747+1
    rw [show (2:ℕ) ^ 7377 = (2 ^ 200) ^ 36 * 2 ^ 177 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 36 * 2 ^ 177 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8970433 : 8970433 ∈ P := S2 8970433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8970433 (by norm_num))
    have g407747 : 407747 ∈ P := S1 407747 (by norm_num) (by norm_num) (hnz (by norm_num)) 8970433 g8970433 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 8970433 g8970433 407747 g407747 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7419) h  -- d = 7419: 5 | 732769+1, 389+1
    rw [show (2:ℕ) ^ 7419 = (2 ^ 200) ^ 37 * 2 ^ 19 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 37 * 2 ^ 19 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19051993 : 19051993 ∈ P := S2 19051993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19051993 (by norm_num))
    have g732769 : 732769 ∈ P := S1 732769 (by norm_num) (by norm_num) (hnz (by norm_num)) 19051993 g19051993 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 732769 g732769 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7563) h  -- d = 7563: 5^2 | 11314249+1
    rw [show (2:ℕ) ^ 7563 = (2 ^ 200) ^ 37 * 2 ^ 163 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 37 * 2 ^ 163 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11314249 : 11314249 ∈ P := S2 11314249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11314249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11314249 g11314249 (by norm_num)

theorem x55_c10 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ([7593, 7617, 7773, 7851, 7899, 7971, 8013, 8061, 8187, 8373, 8391, 8409, 8571, 8583, 8637, 8691, 8727, 8913, 9033, 9057, 9123, 9147,
      9489, 9543, 9687] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7593) h  -- d = 7593: 5 | 197419+1, 389+1
    rw [show (2:ℕ) ^ 7593 = (2 ^ 200) ^ 37 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 37 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g197419 : 197419 ∈ P := S2 197419 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 197419 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 197419 g197419 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7617) h  -- d = 7617: 23 | 1660507+1, 2851+1
    rw [show (2:ℕ) ^ 7617 = (2 ^ 200) ^ 38 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 17 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1660507 : 1660507 ∈ P := S2 1660507 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1660507 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 1660507 g1660507 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7773) h  -- d = 7773: 23 | 2851+1, 827+1
    rw [show (2:ℕ) ^ 7773 = (2 ^ 200) ^ 38 * 2 ^ 173 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 173 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g932761 : 932761 ∈ P := S2 932761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 932761 (by norm_num))
    have g9923 : 9923 ∈ P := S1 9923 (by norm_num) (by norm_num) (hnz (by norm_num)) 932761 g932761 (by norm_num)
    have g827 : 827 ∈ P := S1 827 (by norm_num) (by norm_num) (hnz (by norm_num)) 9923 g9923 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 827 g827 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7851) h  -- d = 7851: 11 | 1299341+1, 131+1
    rw [show (2:ℕ) ^ 7851 = (2 ^ 200) ^ 39 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 39 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5197363 : 5197363 ∈ P := S2 5197363 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5197363 (by norm_num))
    have g1299341 : 1299341 ∈ P := S1 1299341 (by norm_num) (by norm_num) (hnz (by norm_num)) 5197363 g5197363 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1299341 g1299341 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7899) h  -- d = 7899: 7^2 | 293+1
    rw [show (2:ℕ) ^ 7899 = (2 ^ 200) ^ 39 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 39 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2701459 : 2701459 ∈ P := S2 2701459 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2701459 (by norm_num))
    have g293 : 293 ∈ P := S1 293 (by norm_num) (by norm_num) (hnz (by norm_num)) 2701459 g2701459 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 293 g293 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7971) h  -- d = 7971: 23 | 1211593+1, 2851+1
    rw [show (2:ℕ) ^ 7971 = (2 ^ 200) ^ 39 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 39 * 2 ^ 171 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1211593 : 1211593 ∈ P := S2 1211593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1211593 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 1211593 g1211593 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8013) h  -- d = 8013: 5 | 19+1, 33739+1
    rw [show (2:ℕ) ^ 8013 = (2 ^ 200) ^ 40 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 13 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1282081 : 1282081 ∈ P := S2 1282081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1282081 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1282081 g1282081 (by norm_num)
    have g33739 : 33739 ∈ P := S1 33739 (by norm_num) (by norm_num) (hnz (by norm_num)) 1282081 g1282081 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 33739 g33739 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8061) h  -- d = 8061: 5^2 | 6449+1
    rw [show (2:ℕ) ^ 8061 = (2 ^ 200) ^ 40 * 2 ^ 61 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 61 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g64489 : 64489 ∈ P := S2 64489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 64489 (by norm_num))
    have g6449 : 6449 ∈ P := S1 6449 (by norm_num) (by norm_num) (hnz (by norm_num)) 64489 g64489 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6449 g6449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8187) h  -- d = 8187: 5 | 6336739+1, 179+1
    rw [show (2:ℕ) ^ 8187 = (2 ^ 200) ^ 40 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 187 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6336739 : 6336739 ∈ P := S2 6336739 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6336739 (by norm_num))
    have g1309921 : 1309921 ∈ P := S2 1309921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1309921 (by norm_num))
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 1309921 g1309921 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6336739 g6336739 179 g179 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8373) h  -- d = 8373: 5 | 79+1, 389+1
    rw [show (2:ℕ) ^ 8373 = (2 ^ 200) ^ 41 * 2 ^ 173 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 41 * 2 ^ 173 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16747 : 16747 ∈ P := S2 16747 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16747 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 16747 g16747 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8391) h  -- d = 8391: 5 | 59+1, 244619+1
    rw [show (2:ℕ) ^ 8391 = (2 ^ 200) ^ 41 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 41 * 2 ^ 191 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28865041 : 28865041 ∈ P := S2 28865041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28865041 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 28865041 g28865041 (by norm_num)
    have g244619 : 244619 ∈ P := S1 244619 (by norm_num) (by norm_num) (hnz (by norm_num)) 28865041 g28865041 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 244619 g244619 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8409) h  -- d = 8409: 5 | 353179+1, 17659+1
    rw [show (2:ℕ) ^ 8409 = (2 ^ 200) ^ 42 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g353179 : 353179 ∈ P := S2 353179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 353179 (by norm_num))
    have g17659 : 17659 ∈ P := S1 17659 (by norm_num) (by norm_num) (hnz (by norm_num)) 353179 g353179 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 353179 g353179 17659 g17659 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8571) h  -- d = 8571: 19 | 37+1, 113+1
    rw [show (2:ℕ) ^ 8571 = (2 ^ 200) ^ 42 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 171 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g342841 : 342841 ∈ P := S2 342841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 342841 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 342841 g342841 (by norm_num)
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 342841 g342841 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 113 g113 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8583) h  -- d = 8583: 7 | 83+1, 49223+1
    rw [show (2:ℕ) ^ 8583 = (2 ^ 200) ^ 42 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 183 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8171017 : 8171017 ∈ P := S2 8171017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8171017 (by norm_num))
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 8171017 g8171017 (by norm_num)
    have g49223 : 49223 ∈ P := S1 49223 (by norm_num) (by norm_num) (hnz (by norm_num)) 8171017 g8171017 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 49223 g49223 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8637) h  -- d = 8637: 11 | 86371+1, 131+1
    rw [show (2:ℕ) ^ 8637 = (2 ^ 200) ^ 43 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 43 * 2 ^ 37 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g86371 : 86371 ∈ P := S2 86371 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 86371 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 86371 g86371 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8691) h  -- d = 8691: 23 | 2851+1, 6577+1
    rw [show (2:ℕ) ^ 8691 = (2 ^ 200) ^ 43 * 2 ^ 91 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 43 * 2 ^ 91 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g486697 : 486697 ∈ P := S2 486697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 486697 (by norm_num))
    have g6577 : 6577 ∈ P := S1 6577 (by norm_num) (by norm_num) (hnz (by norm_num)) 486697 g486697 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 6577 g6577 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8727) h  -- d = 8727: 5 | 19+1, 389+1
    rw [show (2:ℕ) ^ 8727 = (2 ^ 200) ^ 43 * 2 ^ 127 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 43 * 2 ^ 127 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g52363 : 52363 ∈ P := S2 52363 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 52363 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 52363 g52363 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8913) h  -- d = 8913: 31 | 2851+1, 743+1
    rw [show (2:ℕ) ^ 8913 = (2 ^ 200) ^ 44 * 2 ^ 113 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 44 * 2 ^ 113 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g17827 : 17827 ∈ P := S2 17827 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17827 (by norm_num))
    have g4457 : 4457 ∈ P := S1 4457 (by norm_num) (by norm_num) (hnz (by norm_num)) 17827 g17827 (by norm_num)
    have g743 : 743 ∈ P := S1 743 (by norm_num) (by norm_num) (hnz (by norm_num)) 4457 g4457 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 743 g743 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9033) h  -- d = 9033: 31 | 2851+1, 2293+1
    rw [show (2:ℕ) ^ 9033 = (2 ^ 200) ^ 45 * 2 ^ 33 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 33 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g596179 : 596179 ∈ P := S2 596179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 596179 (by norm_num))
    have g2293 : 2293 ∈ P := S1 2293 (by norm_num) (by norm_num) (hnz (by norm_num)) 596179 g596179 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 2293 g2293 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9057) h  -- d = 9057: 7 | 27026089+1, 13+1
    rw [show (2:ℕ) ^ 9057 = (2 ^ 200) ^ 45 * 2 ^ 57 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 57 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27026089 : 27026089 ∈ P := S2 27026089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27026089 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 27026089 g27026089 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 27026089 g27026089 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9123) h  -- d = 9123: 17^2 | 506327+1
    rw [show (2:ℕ) ^ 9123 = (2 ^ 200) ^ 45 * 2 ^ 123 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 123 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2025307 : 2025307 ∈ P := S2 2025307 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2025307 (by norm_num))
    have g506327 : 506327 ∈ P := S1 506327 (by norm_num) (by norm_num) (hnz (by norm_num)) 2025307 g2025307 (by norm_num)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 506327 g506327 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9147) h  -- d = 9147: 11 | 769+1, 131+1
    rw [show (2:ℕ) ^ 9147 = (2 ^ 200) ^ 45 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g347587 : 347587 ∈ P := S2 347587 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 347587 (by norm_num))
    have g769 : 769 ∈ P := S1 769 (by norm_num) (by norm_num) (hnz (by norm_num)) 347587 g347587 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 769 g769 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9489) h  -- d = 9489: 5 | 18979+1, 389+1
    rw [show (2:ℕ) ^ 9489 = (2 ^ 200) ^ 47 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 47 * 2 ^ 89 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18979 : 18979 ∈ P := S2 18979 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18979 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 18979 g18979 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9543) h  -- d = 9543: 13^2 | 337+1
    rw [show (2:ℕ) ^ 9543 = (2 ^ 200) ^ 47 * 2 ^ 143 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 47 * 2 ^ 143 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11661547 : 11661547 ∈ P := S2 11661547 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11661547 (by norm_num))
    have g337 : 337 ∈ P := S1 337 (by norm_num) (by norm_num) (hnz (by norm_num)) 11661547 g11661547 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 337 g337 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9687) h  -- d = 9687: 7^2 | 587+1
    rw [show (2:ℕ) ^ 9687 = (2 ^ 200) ^ 48 * 2 ^ 87 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 48 * 2 ^ 87 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3777931 : 3777931 ∈ P := S2 3777931 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3777931 (by norm_num))
    have g587 : 587 ∈ P := S1 587 (by norm_num) (by norm_num) (hnz (by norm_num)) 3777931 g3777931 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 587 g587 (by norm_num)

theorem x55_c11 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ([10029, 10299, 10401, 10407, 10497, 10581, 10821, 10839, 10851, 10869, 10911, 11199, 11217, 11301, 11541, 11667, 12009, 12063, 12171, 12273, 12381, 12387,
      12459, 12477, 12651] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10029) h  -- d = 10029: 5^2 | 199+1
    rw [show (2:ℕ) ^ 10029 = (2 ^ 200) ^ 50 * 2 ^ 29 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 50 * 2 ^ 29 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g100291 : 100291 ∈ P := S2 100291 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 100291 (by norm_num))
    have g25073 : 25073 ∈ P := S1 25073 (by norm_num) (by norm_num) (hnz (by norm_num)) 100291 g100291 (by norm_num)
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 25073 g25073 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10299) h  -- d = 10299: 5 | 3169+1, 389+1
    rw [show (2:ℕ) ^ 10299 = (2 ^ 200) ^ 51 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g82393 : 82393 ∈ P := S2 82393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 82393 (by norm_num))
    have g3169 : 3169 ∈ P := S1 3169 (by norm_num) (by norm_num) (hnz (by norm_num)) 82393 g82393 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3169 g3169 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10401) h  -- d = 10401: 5 | 389+1, 1109+1
    rw [show (2:ℕ) ^ 10401 = (2 ^ 200) ^ 52 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 1 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g5429323 : 5429323 ∈ P := S2 5429323 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5429323 (by norm_num))
    have g79843 : 79843 ∈ P := S1 79843 (by norm_num) (by norm_num) (hnz (by norm_num)) 5429323 g5429323 (by norm_num)
    have g19961 : 19961 ∈ P := S1 19961 (by norm_num) (by norm_num) (hnz (by norm_num)) 79843 g79843 (by norm_num)
    have g1109 : 1109 ∈ P := S1 1109 (by norm_num) (by norm_num) (hnz (by norm_num)) 19961 g19961 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 1109 g1109 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10407) h  -- d = 10407: 31 | 4662337+1, 2851+1
    rw [show (2:ℕ) ^ 10407 = (2 ^ 200) ^ 52 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 7 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4662337 : 4662337 ∈ P := S2 4662337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4662337 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 4662337 g4662337 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10497) h  -- d = 10497: 7 | 1063+1, 23057+1
    rw [show (2:ℕ) ^ 10497 = (2 ^ 200) ^ 52 * 2 ^ 97 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 97 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g167953 : 167953 ∈ P := S2 167953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 167953 (by norm_num))
    have g1063 : 1063 ∈ P := S1 1063 (by norm_num) (by norm_num) (hnz (by norm_num)) 167953 g167953 (by norm_num)
    have g7977721 : 7977721 ∈ P := S2 7977721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7977721 (by norm_num))
    have g23057 : 23057 ∈ P := S1 23057 (by norm_num) (by norm_num) (hnz (by norm_num)) 7977721 g7977721 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1063 g1063 23057 g23057 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10581) h  -- d = 10581: 5^2 | 84649+1
    rw [show (2:ℕ) ^ 10581 = (2 ^ 200) ^ 52 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 181 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g84649 : 84649 ∈ P := S2 84649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 84649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 84649 g84649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10821) h  -- d = 10821: 7 | 173137+1, 83+1
    rw [show (2:ℕ) ^ 10821 = (2 ^ 200) ^ 54 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g173137 : 173137 ∈ P := S2 173137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 173137 (by norm_num))
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 173137 g173137 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 173137 g173137 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10839) h  -- d = 10839: 13 | 758731+1, 389+1
    rw [show (2:ℕ) ^ 10839 = (2 ^ 200) ^ 54 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g758731 : 758731 ∈ P := S2 758731 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 758731 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 758731 g758731 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10851) h  -- d = 10851: 11 | 1847+1, 131+1
    rw [show (2:ℕ) ^ 10851 = (2 ^ 200) ^ 54 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g173617 : 173617 ∈ P := S2 173617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 173617 (by norm_num))
    have g1847 : 1847 ∈ P := S1 1847 (by norm_num) (by norm_num) (hnz (by norm_num)) 173617 g173617 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1847 g1847 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10869) h  -- d = 10869: 5 | 21739+1, 1652089+1
    rw [show (2:ℕ) ^ 10869 = (2 ^ 200) ^ 54 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21739 : 21739 ∈ P := S2 21739 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21739 (by norm_num))
    have g1652089 : 1652089 ∈ P := S2 1652089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1652089 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 21739 g21739 1652089 g1652089 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10911) h  -- d = 10911: 5 | 389+1, 1429+1
    rw [show (2:ℕ) ^ 10911 = (2 ^ 200) ^ 54 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 111 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g240043 : 240043 ∈ P := S2 240043 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 240043 (by norm_num))
    have g8573 : 8573 ∈ P := S1 8573 (by norm_num) (by norm_num) (hnz (by norm_num)) 240043 g240043 (by norm_num)
    have g1429 : 1429 ∈ P := S1 1429 (by norm_num) (by norm_num) (hnz (by norm_num)) 8573 g8573 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 1429 g1429 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11199) h  -- d = 11199: 31 | 2851+1, 106391+1
    rw [show (2:ℕ) ^ 11199 = (2 ^ 200) ^ 55 * 2 ^ 199 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 199 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g425563 : 425563 ∈ P := S2 425563 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 425563 (by norm_num))
    have g106391 : 106391 ∈ P := S1 106391 (by norm_num) (by norm_num) (hnz (by norm_num)) 425563 g425563 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 106391 g106391 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11217) h  -- d = 11217: 11 | 252383+1, 131+1
    rw [show (2:ℕ) ^ 11217 = (2 ^ 200) ^ 56 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 56 * 2 ^ 17 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1009531 : 1009531 ∈ P := S2 1009531 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1009531 (by norm_num))
    have g252383 : 252383 ∈ P := S1 252383 (by norm_num) (by norm_num) (hnz (by norm_num)) 1009531 g1009531 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 252383 g252383 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11301) h  -- d = 11301: 5^2 | 199+1
    rw [show (2:ℕ) ^ 11301 = (2 ^ 200) ^ 56 * 2 ^ 101 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 56 * 2 ^ 101 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2463619 : 2463619 ∈ P := S2 2463619 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2463619 (by norm_num))
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 2463619 g2463619 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11541) h  -- d = 11541: 5 | 1938889+1, 4729+1
    rw [show (2:ℕ) ^ 11541 = (2 ^ 200) ^ 57 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1938889 : 1938889 ∈ P := S2 1938889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1938889 (by norm_num))
    have g4729 : 4729 ∈ P := S1 4729 (by norm_num) (by norm_num) (hnz (by norm_num)) 1938889 g1938889 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1938889 g1938889 4729 g4729 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11667) h  -- d = 11667: 23 | 443347+1, 2851+1
    rw [show (2:ℕ) ^ 11667 = (2 ^ 200) ^ 58 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 67 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g443347 : 443347 ∈ P := S2 443347 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 443347 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 443347 g443347 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12009) h  -- d = 12009: 5 | 24019+1, 389+1
    rw [show (2:ℕ) ^ 12009 = (2 ^ 200) ^ 60 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24019 : 24019 ∈ P := S2 24019 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24019 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 24019 g24019 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12063) h  -- d = 12063: 5^2 | 554899+1
    rw [show (2:ℕ) ^ 12063 = (2 ^ 200) ^ 60 * 2 ^ 63 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 63 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g554899 : 554899 ∈ P := S2 554899 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 554899 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 554899 g554899 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12171) h  -- d = 12171: 11 | 505097+1, 131+1
    rw [show (2:ℕ) ^ 12171 = (2 ^ 200) ^ 60 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 171 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2020387 : 2020387 ∈ P := S2 2020387 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2020387 (by norm_num))
    have g505097 : 505097 ∈ P := S1 505097 (by norm_num) (by norm_num) (hnz (by norm_num)) 2020387 g2020387 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 505097 g505097 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12273) h  -- d = 12273: 19^2 | 24547+1
    rw [show (2:ℕ) ^ 12273 = (2 ^ 200) ^ 61 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 61 * 2 ^ 73 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24547 : 24547 ∈ P := S2 24547 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24547 (by norm_num))
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 24547 g24547 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12381) h  -- d = 12381: 19 | 1683817+1, 151+1
    rw [show (2:ℕ) ^ 12381 = (2 ^ 200) ^ 61 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 61 * 2 ^ 181 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1683817 : 1683817 ∈ P := S2 1683817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1683817 (by norm_num))
    have g24763 : 24763 ∈ P := S2 24763 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24763 (by norm_num))
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 24763 g24763 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1683817 g1683817 151 g151 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12387) h  -- d = 12387: 23 | 2851+1, 137+1
    rw [show (2:ℕ) ^ 12387 = (2 ^ 200) ^ 61 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 61 * 2 ^ 187 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g74323 : 74323 ∈ P := S2 74323 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 74323 (by norm_num))
    have g1093 : 1093 ∈ P := S1 1093 (by norm_num) (by norm_num) (hnz (by norm_num)) 74323 g74323 (by norm_num)
    have g547 : 547 ∈ P := S1 547 (by norm_num) (by norm_num) (hnz (by norm_num)) 1093 g1093 (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12459) h  -- d = 12459: 5 | 19+1, 389+1
    rw [show (2:ℕ) ^ 12459 = (2 ^ 200) ^ 62 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 62 * 2 ^ 59 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2466883 : 2466883 ∈ P := S2 2466883 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2466883 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2466883 g2466883 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12477) h  -- d = 12477: 5 | 29+1, 389+1
    rw [show (2:ℕ) ^ 12477 = (2 ^ 200) ^ 62 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 62 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g99817 : 99817 ∈ P := S2 99817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 99817 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 99817 g99817 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12651) h  -- d = 12651: 5 | 101209+1, 29+1
    rw [show (2:ℕ) ^ 12651 = (2 ^ 200) ^ 63 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101209 : 101209 ∈ P := S2 101209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 101209 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 101209 g101209 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 101209 g101209 29 g29 (by norm_num) (by norm_num)) (by norm_num)

theorem x55_c12 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ([12657, 12693, 12729, 12759, 12783, 12849, 12891, 13089, 13191, 13269, 13341, 13521, 13557, 13647, 13863, 13947, 14073, 14163, 14361, 14367, 14379, 14397,
      14493, 14583, 14709] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12657) h  -- d = 12657: 7^2 | 329083+1
    rw [show (2:ℕ) ^ 12657 = (2 ^ 200) ^ 63 * 2 ^ 57 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 57 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g329083 : 329083 ∈ P := S2 329083 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 329083 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 329083 g329083 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12693) h  -- d = 12693: 5 | 330019+1, 29+1
    rw [show (2:ℕ) ^ 12693 = (2 ^ 200) ^ 63 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g330019 : 330019 ∈ P := S2 330019 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 330019 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 330019 g330019 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 330019 g330019 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12729) h  -- d = 12729: 11^2 | 127291+1
    rw [show (2:ℕ) ^ 12729 = (2 ^ 200) ^ 63 * 2 ^ 129 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 129 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g127291 : 127291 ∈ P := S2 127291 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 127291 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 127291 g127291 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12759) h  -- d = 12759: 23 | 2851+1, 827+1
    rw [show (2:ℕ) ^ 12759 = (2 ^ 200) ^ 63 * 2 ^ 159 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 159 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g178627 : 178627 ∈ P := S2 178627 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 178627 (by norm_num))
    have g44657 : 44657 ∈ P := S1 44657 (by norm_num) (by norm_num) (hnz (by norm_num)) 178627 g178627 (by norm_num)
    have g827 : 827 ∈ P := S1 827 (by norm_num) (by norm_num) (hnz (by norm_num)) 44657 g44657 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 827 g827 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12783) h  -- d = 12783: 31 | 2851+1, 61+1
    rw [show (2:ℕ) ^ 12783 = (2 ^ 200) ^ 63 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 183 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g13805641 : 13805641 ∈ P := S2 13805641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13805641 (by norm_num))
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 13805641 g13805641 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 61 g61 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12849) h  -- d = 12849: 5^2 | 499+1
    rw [show (2:ℕ) ^ 12849 = (2 ^ 200) ^ 64 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 64 * 2 ^ 49 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g102793 : 102793 ∈ P := S2 102793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 102793 (by norm_num))
    have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 102793 g102793 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 12891) h  -- d = 12891: 31 | 2851+1, 61+1
    rw [show (2:ℕ) ^ 12891 = (2 ^ 200) ^ 64 * 2 ^ 91 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 64 * 2 ^ 91 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g77347 : 77347 ∈ P := S2 77347 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 77347 (by norm_num))
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 77347 g77347 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 61 g61 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13089) h  -- d = 13089: 131 | 314137+1, 101917+1
    rw [show (2:ℕ) ^ 13089 = (2 ^ 200) ^ 65 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 65 * 2 ^ 89 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g314137 : 314137 ∈ P := S2 314137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 314137 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 314137 g314137 101917 g101917 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13191) h  -- d = 13191: 5 | 19+1, 389+1
    rw [show (2:ℕ) ^ 13191 = (2 ^ 200) ^ 65 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 65 * 2 ^ 191 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23954857 : 23954857 ∈ P := S2 23954857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23954857 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 23954857 g23954857 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13269) h  -- d = 13269: 5 | 26539+1, 389+1
    rw [show (2:ℕ) ^ 13269 = (2 ^ 200) ^ 66 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 66 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26539 : 26539 ∈ P := S2 26539 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26539 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 26539 g26539 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13341) h  -- d = 13341: 5 | 640369+1, 389+1
    rw [show (2:ℕ) ^ 13341 = (2 ^ 200) ^ 66 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 66 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g640369 : 640369 ∈ P := S2 640369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 640369 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 640369 g640369 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13521) h  -- d = 13521: 7^2 | 6761+1
    rw [show (2:ℕ) ^ 13521 = (2 ^ 200) ^ 67 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 67 * 2 ^ 121 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27043 : 27043 ∈ P := S2 27043 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27043 (by norm_num))
    have g6761 : 6761 ∈ P := S1 6761 (by norm_num) (by norm_num) (hnz (by norm_num)) 27043 g27043 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 6761 g6761 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13557) h  -- d = 13557: 5 | 389+1, 269+1
    rw [show (2:ℕ) ^ 13557 = (2 ^ 200) ^ 67 * 2 ^ 157 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 67 * 2 ^ 157 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g135571 : 135571 ∈ P := S2 135571 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 135571 (by norm_num))
    have g33893 : 33893 ∈ P := S1 33893 (by norm_num) (by norm_num) (hnz (by norm_num)) 135571 g135571 (by norm_num)
    have g269 : 269 ∈ P := S1 269 (by norm_num) (by norm_num) (hnz (by norm_num)) 33893 g33893 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 269 g269 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13647) h  -- d = 13647: 7^2 | 1861+1
    rw [show (2:ℕ) ^ 13647 = (2 ^ 200) ^ 68 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 47 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g81883 : 81883 ∈ P := S2 81883 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 81883 (by norm_num))
    have g1861 : 1861 ∈ P := S1 1861 (by norm_num) (by norm_num) (hnz (by norm_num)) 81883 g81883 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1861 g1861 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13863) h  -- d = 13863: 5^2 | 637699+1
    rw [show (2:ℕ) ^ 13863 = (2 ^ 200) ^ 69 * 2 ^ 63 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 69 * 2 ^ 63 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g637699 : 637699 ∈ P := S2 637699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 637699 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 637699 g637699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 13947) h  -- d = 13947: 7^2 | 3570433+1
    rw [show (2:ℕ) ^ 13947 = (2 ^ 200) ^ 69 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 69 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3570433 : 3570433 ∈ P := S2 3570433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3570433 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3570433 g3570433 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14073) h  -- d = 14073: 31 | 2851+1, 61+1
    rw [show (2:ℕ) ^ 14073 = (2 ^ 200) ^ 70 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 70 * 2 ^ 73 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g478483 : 478483 ∈ P := S2 478483 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 478483 (by norm_num))
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 478483 g478483 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 61 g61 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14163) h  -- d = 14163: 5 | 389+1, 139+1
    rw [show (2:ℕ) ^ 14163 = (2 ^ 200) ^ 70 * 2 ^ 163 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 70 * 2 ^ 163 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g2832601 : 2832601 ∈ P := S2 2832601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2832601 (by norm_num))
    have g277 : 277 ∈ P := S1 277 (by norm_num) (by norm_num) (hnz (by norm_num)) 2832601 g2832601 (by norm_num)
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 277 g277 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 139 g139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14361) h  -- d = 14361: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 14361 = (2 ^ 200) ^ 71 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 71 * 2 ^ 161 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28723 : 28723 ∈ P := S2 28723 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28723 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 28723 g28723 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14367) h  -- d = 14367: 11 | 131+1, 373+1
    rw [show (2:ℕ) ^ 14367 = (2 ^ 200) ^ 71 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 71 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g4108963 : 4108963 ∈ P := S2 4108963 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4108963 (by norm_num))
    have g1027241 : 1027241 ∈ P := S1 1027241 (by norm_num) (by norm_num) (hnz (by norm_num)) 4108963 g4108963 (by norm_num)
    have g373 : 373 ∈ P := S1 373 (by norm_num) (by norm_num) (hnz (by norm_num)) 1027241 g1027241 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 373 g373 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14379) h  -- d = 14379: 7 | 83+1, 13+1
    rw [show (2:ℕ) ^ 14379 = (2 ^ 200) ^ 71 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 71 * 2 ^ 179 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g40692571 : 40692571 ∈ P := S2 40692571 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40692571 (by norm_num))
    have g10173143 : 10173143 ∈ P := S1 10173143 (by norm_num) (by norm_num) (hnz (by norm_num)) 40692571 g40692571 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 10173143 g10173143 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14397) h  -- d = 14397: 11 | 131+1, 857+1
    rw [show (2:ℕ) ^ 14397 = (2 ^ 200) ^ 71 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 71 * 2 ^ 197 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g143971 : 143971 ∈ P := S2 143971 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 143971 (by norm_num))
    have g35993 : 35993 ∈ P := S1 35993 (by norm_num) (by norm_num) (hnz (by norm_num)) 143971 g143971 (by norm_num)
    have g857 : 857 ∈ P := S1 857 (by norm_num) (by norm_num) (hnz (by norm_num)) 35993 g35993 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 857 g857 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14493) h  -- d = 14493: 7 | 83+1, 41+1
    rw [show (2:ℕ) ^ 14493 = (2 ^ 200) ^ 72 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 72 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g376819 : 376819 ∈ P := S2 376819 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 376819 (by norm_num))
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 376819 g376819 (by norm_num)
    have g3623251 : 3623251 ∈ P := S2 3623251 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3623251 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 3623251 g3623251 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14583) h  -- d = 14583: 5 | 29+1, 839+1
    rw [show (2:ℕ) ^ 14583 = (2 ^ 200) ^ 72 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 72 * 2 ^ 183 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9099793 : 9099793 ∈ P := S2 9099793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9099793 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 9099793 g9099793 (by norm_num)
    have g839 : 839 ∈ P := S1 839 (by norm_num) (by norm_num) (hnz (by norm_num)) 9099793 g9099793 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 839 g839 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14709) h  -- d = 14709: 5^2 | 20399+1
    rw [show (2:ℕ) ^ 14709 = (2 ^ 200) ^ 73 * 2 ^ 109 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 73 * 2 ^ 109 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25417153 : 25417153 ∈ P := S2 25417153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25417153 (by norm_num))
    have g20399 : 20399 ∈ P := S1 20399 (by norm_num) (by norm_num) (hnz (by norm_num)) 25417153 g25417153 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 20399 g20399 (by norm_num)

theorem x55_c13 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ([14793, 14907, 14961, 14979, 14997, 15069, 15261, 15321, 15693, 15699, 15819, 15843, 15969, 16041, 16053, 16251, 16257, 16293, 16437, 16671, 16773, 16869,
      17067, 17133, 17421] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14793) h  -- d = 14793: 5 | 569+1, 389+1
    rw [show (2:ℕ) ^ 14793 = (2 ^ 200) ^ 73 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 73 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g29587 : 29587 ∈ P := S2 29587 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29587 (by norm_num))
    have g569 : 569 ∈ P := S1 569 (by norm_num) (by norm_num) (hnz (by norm_num)) 29587 g29587 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 569 g569 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14907) h  -- d = 14907: 5^2 | 208699+1
    rw [show (2:ℕ) ^ 14907 = (2 ^ 200) ^ 74 * 2 ^ 107 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 74 * 2 ^ 107 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g208699 : 208699 ∈ P := S2 208699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 208699 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 208699 g208699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14961) h  -- d = 14961: 11 | 628363+1, 43+1
    rw [show (2:ℕ) ^ 14961 = (2 ^ 200) ^ 74 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 74 * 2 ^ 161 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g628363 : 628363 ∈ P := S2 628363 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 628363 (by norm_num))
    have g36893827 : 36893827 ∈ P := S2 36893827 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36893827 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 36893827 g36893827 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 628363 g628363 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14979) h  -- d = 14979: 17^2 | 1767523+1
    rw [show (2:ℕ) ^ 14979 = (2 ^ 200) ^ 74 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 74 * 2 ^ 179 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1767523 : 1767523 ∈ P := S2 1767523 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1767523 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1767523 g1767523 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 14997) h  -- d = 14997: 5 | 389+1, 29+1
    rw [show (2:ℕ) ^ 14997 = (2 ^ 200) ^ 74 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 74 * 2 ^ 197 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g149971 : 149971 ∈ P := S2 149971 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 149971 (by norm_num))
    have g37493 : 37493 ∈ P := S1 37493 (by norm_num) (by norm_num) (hnz (by norm_num)) 149971 g149971 (by norm_num)
    have g2083 : 2083 ∈ P := S1 2083 (by norm_num) (by norm_num) (hnz (by norm_num)) 37493 g37493 (by norm_num)
    have g521 : 521 ∈ P := S1 521 (by norm_num) (by norm_num) (hnz (by norm_num)) 2083 g2083 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 521 g521 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15069) h  -- d = 15069: 23 | 2851+1, 137+1
    rw [show (2:ℕ) ^ 15069 = (2 ^ 200) ^ 75 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 75 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g30139 : 30139 ∈ P := S2 30139 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30139 (by norm_num))
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 30139 g30139 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15261) h  -- d = 15261: 11^2 | 244177+1
    rw [show (2:ℕ) ^ 15261 = (2 ^ 200) ^ 76 * 2 ^ 61 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 76 * 2 ^ 61 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g244177 : 244177 ∈ P := S2 244177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 244177 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 244177 g244177 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15321) h  -- d = 15321: 7 | 41+1, 13+1
    rw [show (2:ℕ) ^ 15321 = (2 ^ 200) ^ 76 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 76 * 2 ^ 121 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30643 : 30643 ∈ P := S2 30643 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30643 (by norm_num))
    have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 30643 g30643 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15693) h  -- d = 15693: 5 | 19+1, 59+1
    rw [show (2:ℕ) ^ 15693 = (2 ^ 200) ^ 78 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 78 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g31387 : 31387 ∈ P := S2 31387 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31387 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 31387 g31387 (by norm_num)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 31387 g31387 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15699) h  -- d = 15699: 5 | 345379+1, 389+1
    rw [show (2:ℕ) ^ 15699 = (2 ^ 200) ^ 78 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 78 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g345379 : 345379 ∈ P := S2 345379 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 345379 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 345379 g345379 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15819) h  -- d = 15819: 5 | 4144579+1, 19+1
    rw [show (2:ℕ) ^ 15819 = (2 ^ 200) ^ 79 * 2 ^ 19 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 79 * 2 ^ 19 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4144579 : 4144579 ∈ P := S2 4144579 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4144579 (by norm_num))
    have g3385267 : 3385267 ∈ P := S2 3385267 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3385267 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 3385267 g3385267 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4144579 g4144579 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15843) h  -- d = 15843: 5 | 40653139+1, 79+1
    rw [show (2:ℕ) ^ 15843 = (2 ^ 200) ^ 79 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 79 * 2 ^ 43 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g40653139 : 40653139 ∈ P := S2 40653139 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40653139 (by norm_num))
    have g348547 : 348547 ∈ P := S2 348547 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 348547 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 348547 g348547 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 40653139 g40653139 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 15969) h  -- d = 15969: 5 | 5940469+1, 389+1
    rw [show (2:ℕ) ^ 15969 = (2 ^ 200) ^ 79 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 79 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11880937 : 11880937 ∈ P := S2 11880937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11880937 (by norm_num))
    have g5940469 : 5940469 ∈ P := S1 5940469 (by norm_num) (by norm_num) (hnz (by norm_num)) 11880937 g11880937 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5940469 g5940469 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16041) h  -- d = 16041: 13 | 32083+1, 389+1
    rw [show (2:ℕ) ^ 16041 = (2 ^ 200) ^ 80 * 2 ^ 41 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 41 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g32083 : 32083 ∈ P := S2 32083 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32083 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 32083 g32083 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16053) h  -- d = 16053: 11 | 2309+1, 131+1
    rw [show (2:ℕ) ^ 16053 = (2 ^ 200) ^ 80 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 53 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g674227 : 674227 ∈ P := S2 674227 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 674227 (by norm_num))
    have g2309 : 2309 ∈ P := S1 2309 (by norm_num) (by norm_num) (hnz (by norm_num)) 674227 g674227 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2309 g2309 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16251) h  -- d = 16251: 11 | 2047627+1, 131+1
    rw [show (2:ℕ) ^ 16251 = (2 ^ 200) ^ 81 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 81 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2047627 : 2047627 ∈ P := S2 2047627 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2047627 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2047627 g2047627 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16257) h  -- d = 16257: 5 | 65029+1, 389+1
    rw [show (2:ℕ) ^ 16257 = (2 ^ 200) ^ 81 * 2 ^ 57 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 81 * 2 ^ 57 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g130057 : 130057 ∈ P := S2 130057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 130057 (by norm_num))
    have g65029 : 65029 ∈ P := S1 65029 (by norm_num) (by norm_num) (hnz (by norm_num)) 130057 g130057 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 65029 g65029 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16293) h  -- d = 16293: 7^2 | 97+1
    rw [show (2:ℕ) ^ 16293 = (2 ^ 200) ^ 81 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 81 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g32587 : 32587 ∈ P := S2 32587 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32587 (by norm_num))
    have g8147 : 8147 ∈ P := S1 8147 (by norm_num) (by norm_num) (hnz (by norm_num)) 32587 g32587 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 8147 g8147 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16437) h  -- d = 16437: 5 | 29+1, 109+1
    rw [show (2:ℕ) ^ 16437 = (2 ^ 200) ^ 82 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 82 * 2 ^ 37 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g164371 : 164371 ∈ P := S2 164371 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 164371 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 164371 g164371 (by norm_num)
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 164371 g164371 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 109 g109 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16671) h  -- d = 16671: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 16671 = (2 ^ 200) ^ 83 * 2 ^ 71 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 83 * 2 ^ 71 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g766867 : 766867 ∈ P := S2 766867 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 766867 (by norm_num))
    have g191717 : 191717 ∈ P := S1 191717 (by norm_num) (by norm_num) (hnz (by norm_num)) 766867 g766867 (by norm_num)
    have g10651 : 10651 ∈ P := S1 10651 (by norm_num) (by norm_num) (hnz (by norm_num)) 191717 g191717 (by norm_num)
    have g2663 : 2663 ∈ P := S1 2663 (by norm_num) (by norm_num) (hnz (by norm_num)) 10651 g10651 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 2663 g2663 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16773) h  -- d = 16773: 13 | 389+1, 233+1
    rw [show (2:ℕ) ^ 16773 = (2 ^ 200) ^ 83 * 2 ^ 173 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 83 * 2 ^ 173 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g33547 : 33547 ∈ P := S2 33547 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33547 (by norm_num))
    have g8387 : 8387 ∈ P := S1 8387 (by norm_num) (by norm_num) (hnz (by norm_num)) 33547 g33547 (by norm_num)
    have g233 : 233 ∈ P := S1 233 (by norm_num) (by norm_num) (hnz (by norm_num)) 8387 g8387 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 233 g233 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16869) h  -- d = 16869: 11^2 | 241+1
    rw [show (2:ℕ) ^ 16869 = (2 ^ 200) ^ 84 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 84 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33739 : 33739 ∈ P := S2 33739 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33739 (by norm_num))
    have g241 : 241 ∈ P := S1 241 (by norm_num) (by norm_num) (hnz (by norm_num)) 33739 g33739 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 241 g241 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17067) h  -- d = 17067: 5 | 19+1, 389+1
    rw [show (2:ℕ) ^ 17067 = (2 ^ 200) ^ 85 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 85 * 2 ^ 67 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g512011 : 512011 ∈ P := S2 512011 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 512011 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 512011 g512011 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17133) h  -- d = 17133: 11 | 659+1, 131+1
    rw [show (2:ℕ) ^ 17133 = (2 ^ 200) ^ 85 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 85 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g34267 : 34267 ∈ P := S2 34267 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34267 (by norm_num))
    have g659 : 659 ∈ P := S1 659 (by norm_num) (by norm_num) (hnz (by norm_num)) 34267 g34267 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 659 g659 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17421) h  -- d = 17421: 31 | 34843+1, 2851+1
    rw [show (2:ℕ) ^ 17421 = (2 ^ 200) ^ 87 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 87 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g34843 : 34843 ∈ P := S2 34843 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34843 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 34843 g34843 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)

theorem x55_c14 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ([17463, 17643, 17691, 17769, 17943, 17961, 18087, 18267, 18273, 18393, 18429, 18633, 18651, 18687, 18813, 19059, 19407, 19587, 19659, 19797, 19857, 19977,
      20103, 20157, 20289] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17463) h  -- d = 17463: 13^2 | 104779+1
    rw [show (2:ℕ) ^ 17463 = (2 ^ 200) ^ 87 * 2 ^ 63 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 87 * 2 ^ 63 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g104779 : 104779 ∈ P := S2 104779 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 104779 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 104779 g104779 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17643) h  -- d = 17643: 5 | 4340179+1, 389+1
    rw [show (2:ℕ) ^ 17643 = (2 ^ 200) ^ 88 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 88 * 2 ^ 43 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4340179 : 4340179 ∈ P := S2 4340179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4340179 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4340179 g4340179 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17691) h  -- d = 17691: 31 | 2851+1, 2293+1
    rw [show (2:ℕ) ^ 17691 = (2 ^ 200) ^ 88 * 2 ^ 91 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 88 * 2 ^ 91 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g21618403 : 21618403 ∈ P := S2 21618403 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21618403 (by norm_num))
    have g2293 : 2293 ∈ P := S1 2293 (by norm_num) (by norm_num) (hnz (by norm_num)) 21618403 g21618403 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 2293 g2293 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17769) h  -- d = 17769: 13 | 103+1, 389+1
    rw [show (2:ℕ) ^ 17769 = (2 ^ 200) ^ 88 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 88 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17058241 : 17058241 ∈ P := S2 17058241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17058241 (by norm_num))
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 17058241 g17058241 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17943) h  -- d = 17943: 11 | 593+1, 131+1
    rw [show (2:ℕ) ^ 17943 = (2 ^ 200) ^ 89 * 2 ^ 143 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 89 * 2 ^ 143 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1112467 : 1112467 ∈ P := S2 1112467 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1112467 (by norm_num))
    have g593 : 593 ∈ P := S1 593 (by norm_num) (by norm_num) (hnz (by norm_num)) 1112467 g1112467 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 593 g593 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17961) h  -- d = 17961: 7 | 35923+1, 13+1
    rw [show (2:ℕ) ^ 17961 = (2 ^ 200) ^ 89 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 89 * 2 ^ 161 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35923 : 35923 ∈ P := S2 35923 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35923 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 35923 g35923 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18087) h  -- d = 18087: 5 | 35703739+1, 389+1
    rw [show (2:ℕ) ^ 18087 = (2 ^ 200) ^ 90 * 2 ^ 87 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 90 * 2 ^ 87 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35703739 : 35703739 ∈ P := S2 35703739 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35703739 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 35703739 g35703739 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18267) h  -- d = 18267: 5 | 438409+1, 389+1
    rw [show (2:ℕ) ^ 18267 = (2 ^ 200) ^ 91 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 91 * 2 ^ 67 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g876817 : 876817 ∈ P := S2 876817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 876817 (by norm_num))
    have g438409 : 438409 ∈ P := S1 438409 (by norm_num) (by norm_num) (hnz (by norm_num)) 876817 g876817 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 438409 g438409 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18273) h  -- d = 18273: 23 | 1754209+1, 2851+1
    rw [show (2:ℕ) ^ 18273 = (2 ^ 200) ^ 91 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 91 * 2 ^ 73 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1754209 : 1754209 ∈ P := S2 1754209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1754209 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 1754209 g1754209 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18393) h  -- d = 18393: 17 | 36787+1, 271+1
    rw [show (2:ℕ) ^ 18393 = (2 ^ 200) ^ 91 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 91 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36787 : 36787 ∈ P := S2 36787 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36787 (by norm_num))
    have g541 : 541 ∈ P := S1 541 (by norm_num) (by norm_num) (hnz (by norm_num)) 36787 g36787 (by norm_num)
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 541 g541 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 36787 g36787 271 g271 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18429) h  -- d = 18429: 7 | 46073+1, 13+1
    rw [show (2:ℕ) ^ 18429 = (2 ^ 200) ^ 92 * 2 ^ 29 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 92 * 2 ^ 29 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g184291 : 184291 ∈ P := S2 184291 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 184291 (by norm_num))
    have g46073 : 46073 ∈ P := S1 46073 (by norm_num) (by norm_num) (hnz (by norm_num)) 184291 g184291 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 46073 g46073 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18633) h  -- d = 18633: 11^2 | 20327+1
    rw [show (2:ℕ) ^ 18633 = (2 ^ 200) ^ 93 * 2 ^ 33 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 93 * 2 ^ 33 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g447193 : 447193 ∈ P := S2 447193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 447193 (by norm_num))
    have g20327 : 20327 ∈ P := S1 20327 (by norm_num) (by norm_num) (hnz (by norm_num)) 447193 g447193 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 20327 g20327 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18651) h  -- d = 18651: 5^2 | 5399+1
    rw [show (2:ℕ) ^ 18651 = (2 ^ 200) ^ 93 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 93 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g410323 : 410323 ∈ P := S2 410323 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 410323 (by norm_num))
    have g5399 : 5399 ∈ P := S1 5399 (by norm_num) (by norm_num) (hnz (by norm_num)) 410323 g410323 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5399 g5399 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18687) h  -- d = 18687: 5 | 261619+1, 389+1
    rw [show (2:ℕ) ^ 18687 = (2 ^ 200) ^ 93 * 2 ^ 87 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 93 * 2 ^ 87 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g261619 : 261619 ∈ P := S2 261619 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 261619 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 261619 g261619 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18813) h  -- d = 18813: 5 | 11588809+1, 389+1
    rw [show (2:ℕ) ^ 18813 = (2 ^ 200) ^ 94 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 94 * 2 ^ 13 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11588809 : 11588809 ∈ P := S2 11588809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11588809 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11588809 g11588809 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19059) h  -- d = 19059: 5 | 2134609+1, 389+1
    rw [show (2:ℕ) ^ 19059 = (2 ^ 200) ^ 95 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 95 * 2 ^ 59 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2134609 : 2134609 ∈ P := S2 2134609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2134609 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2134609 g2134609 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19407) h  -- d = 19407: 13 | 16418323+1, 389+1
    rw [show (2:ℕ) ^ 19407 = (2 ^ 200) ^ 97 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 97 * 2 ^ 7 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16418323 : 16418323 ∈ P := S2 16418323 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16418323 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 16418323 g16418323 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19587) h  -- d = 19587: 5^2 | 1057699+1
    rw [show (2:ℕ) ^ 19587 = (2 ^ 200) ^ 97 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 97 * 2 ^ 187 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1057699 : 1057699 ∈ P := S2 1057699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1057699 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1057699 g1057699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19659) h  -- d = 19659: 23 | 157273+1, 2851+1
    rw [show (2:ℕ) ^ 19659 = (2 ^ 200) ^ 98 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 98 * 2 ^ 59 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g157273 : 157273 ∈ P := S2 157273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 157273 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 157273 g157273 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19797) h  -- d = 19797: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 19797 = (2 ^ 200) ^ 98 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 98 * 2 ^ 197 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g197971 : 197971 ∈ P := S2 197971 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 197971 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 197971 g197971 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19857) h  -- d = 19857: 7^2 | 8623+1
    rw [show (2:ℕ) ^ 19857 = (2 ^ 200) ^ 99 * 2 ^ 57 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 99 * 2 ^ 57 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25575817 : 25575817 ∈ P := S2 25575817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25575817 (by norm_num))
    have g8623 : 8623 ∈ P := S1 8623 (by norm_num) (by norm_num) (hnz (by norm_num)) 25575817 g25575817 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 8623 g8623 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19977) h  -- d = 19977: 7 | 13+1, 937+1
    rw [show (2:ℕ) ^ 19977 = (2 ^ 200) ^ 99 * 2 ^ 177 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 99 * 2 ^ 177 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    have g359587 : 359587 ∈ P := S2 359587 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 359587 (by norm_num))
    have g89897 : 89897 ∈ P := S1 89897 (by norm_num) (by norm_num) (hnz (by norm_num)) 359587 g359587 (by norm_num)
    have g14983 : 14983 ∈ P := S1 14983 (by norm_num) (by norm_num) (hnz (by norm_num)) 89897 g89897 (by norm_num)
    have g1873 : 1873 ∈ P := S1 1873 (by norm_num) (by norm_num) (hnz (by norm_num)) 14983 g14983 (by norm_num)
    have g937 : 937 ∈ P := S1 937 (by norm_num) (by norm_num) (hnz (by norm_num)) 1873 g1873 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 937 g937 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20103) h  -- d = 20103: 5 | 120619+1, 109+1
    rw [show (2:ℕ) ^ 20103 = (2 ^ 200) ^ 100 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 100 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g120619 : 120619 ∈ P := S2 120619 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 120619 (by norm_num))
    have g2050507 : 2050507 ∈ P := S2 2050507 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2050507 (by norm_num))
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 2050507 g2050507 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 120619 g120619 109 g109 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20157) h  -- d = 20157: 13 | 9876931+1, 389+1
    rw [show (2:ℕ) ^ 20157 = (2 ^ 200) ^ 100 * 2 ^ 157 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 100 * 2 ^ 157 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9876931 : 9876931 ∈ P := S2 9876931 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9876931 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 9876931 g9876931 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20289) h  -- d = 20289: 5 | 2539+1, 3779+1
    rw [show (2:ℕ) ^ 20289 = (2 ^ 200) ^ 101 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 101 * 2 ^ 89 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22399057 : 22399057 ∈ P := S2 22399057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22399057 (by norm_num))
    have g2539 : 2539 ∈ P := S1 2539 (by norm_num) (by norm_num) (hnz (by norm_num)) 22399057 g22399057 (by norm_num)
    have g23210617 : 23210617 ∈ P := S2 23210617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23210617 (by norm_num))
    have g3779 : 3779 ∈ P := S1 3779 (by norm_num) (by norm_num) (hnz (by norm_num)) 23210617 g23210617 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2539 g2539 3779 g3779 (by norm_num) (by norm_num)) (by norm_num)

theorem x55_c15 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ([20337, 20343, 20481, 20499, 20607, 20721, 20877, 20931, 20949, 20991] : List ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20337) h  -- d = 20337: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 20337 = (2 ^ 200) ^ 101 * 2 ^ 137 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 101 * 2 ^ 137 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11388721 : 11388721 ∈ P := S2 11388721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11388721 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 11388721 g11388721 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20343) h  -- d = 20343: 31 | 2851+1, 2555081+1
    rw [show (2:ℕ) ^ 20343 = (2 ^ 200) ^ 101 * 2 ^ 143 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 101 * 2 ^ 143 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g25550809 : 25550809 ∈ P := S2 25550809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25550809 (by norm_num))
    have g2555081 : 2555081 ∈ P := S1 2555081 (by norm_num) (by norm_num) (hnz (by norm_num)) 25550809 g25550809 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 2555081 g2555081 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20481) h  -- d = 20481: 5^2 | 349+1
    rw [show (2:ℕ) ^ 20481 = (2 ^ 200) ^ 102 * 2 ^ 81 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 102 * 2 ^ 81 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2990227 : 2990227 ∈ P := S2 2990227 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2990227 (by norm_num))
    have g747557 : 747557 ∈ P := S1 747557 (by norm_num) (by norm_num) (hnz (by norm_num)) 2990227 g2990227 (by norm_num)
    have g349 : 349 ∈ P := S1 349 (by norm_num) (by norm_num) (hnz (by norm_num)) 747557 g747557 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 349 g349 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20499) h  -- d = 20499: 7 | 4386787+1, 13+1
    rw [show (2:ℕ) ^ 20499 = (2 ^ 200) ^ 102 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 102 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4386787 : 4386787 ∈ P := S2 4386787 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4386787 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4386787 g4386787 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20607) h  -- d = 20607: 11 | 3080747+1, 131+1
    rw [show (2:ℕ) ^ 20607 = (2 ^ 200) ^ 103 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 103 * 2 ^ 7 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12322987 : 12322987 ∈ P := S2 12322987 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12322987 (by norm_num))
    have g3080747 : 3080747 ∈ P := S1 3080747 (by norm_num) (by norm_num) (hnz (by norm_num)) 12322987 g12322987 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3080747 g3080747 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20721) h  -- d = 20721: 7 | 13+1, 797+1
    rw [show (2:ℕ) ^ 20721 = (2 ^ 200) ^ 103 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 103 * 2 ^ 121 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g41443 : 41443 ∈ P := S2 41443 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41443 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 41443 g41443 (by norm_num)
    have g797 : 797 ∈ P := S1 797 (by norm_num) (by norm_num) (hnz (by norm_num)) 41443 g41443 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 797 g797 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20877) h  -- d = 20877: 13 | 1670161+1, 389+1
    rw [show (2:ℕ) ^ 20877 = (2 ^ 200) ^ 104 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 104 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1670161 : 1670161 ∈ P := S2 1670161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1670161 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1670161 g1670161 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20931) h  -- d = 20931: 5^2 | 167449+1
    rw [show (2:ℕ) ^ 20931 = (2 ^ 200) ^ 104 * 2 ^ 131 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 104 * 2 ^ 131 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g334897 : 334897 ∈ P := S2 334897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 334897 (by norm_num))
    have g167449 : 167449 ∈ P := S1 167449 (by norm_num) (by norm_num) (hnz (by norm_num)) 334897 g334897 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 167449 g167449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20949) h  -- d = 20949: 5^2 | 246899+1
    rw [show (2:ℕ) ^ 20949 = (2 ^ 200) ^ 104 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 104 * 2 ^ 149 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6913171 : 6913171 ∈ P := S2 6913171 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6913171 (by norm_num))
    have g246899 : 246899 ∈ P := S1 246899 (by norm_num) (by norm_num) (hnz (by norm_num)) 6913171 g6913171 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 246899 g246899 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20991) h  -- d = 20991: 5^2 | 2749+1
    rw [show (2:ℕ) ^ 20991 = (2 ^ 200) ^ 104 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 104 * 2 ^ 191 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g461803 : 461803 ∈ P := S2 461803 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 461803 (by norm_num))
    have g16493 : 16493 ∈ P := S1 16493 (by norm_num) (by norm_num) (hnz (by norm_num)) 461803 g461803 (by norm_num)
    have g2749 : 2749 ∈ P := S1 2749 (by norm_num) (by norm_num) (hnz (by norm_num)) 16493 g16493 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2749 g2749 (by norm_num)

theorem x55_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ (([421, 449, 521, 617, 653, 709, 773, 877, 1153, 1201, 1291, 1409, 1483, 1511, 1523, 1531, 1559, 1601, 1667, 1669, 1699, 1713,
      1759, 1797, 1823] : List ℕ) ++
  ([1889, 1933, 1979, 1987, 2129, 2141, 2203, 2237, 2251, 2281, 2339, 2377, 2381, 2393, 2551, 2593, 2721, 2767, 2837, 2927, 2949, 2969,
      2999, 3093, 3169] : List ℕ) ++
  ([3187, 3191, 3203, 3261, 3361, 3407, 3457, 3533, 3547, 3671, 3677, 3727, 3917, 3963, 3967, 4099, 4111, 4201, 4229, 4269, 4271, 4273,
      4349, 4357, 4373] : List ℕ) ++
  ([4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663,
      4673, 4679, 4703] : List ℕ) ++
  ([4723, 4729, 4733, 4749, 4783, 4791, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4967, 4971, 5011, 5021, 5039, 5081,
      5091, 5113, 5147] : List ℕ) ++
  ([5167, 5169, 5197, 5209, 5259, 5279, 5303, 5309, 5331, 5333, 5349, 5361, 5381, 5387, 5393, 5399, 5407, 5433, 5437, 5441, 5493, 5501,
      5507, 5519, 5521] : List ℕ) ++
  ([5531, 5541, 5569, 5583, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5791, 5793, 5801, 5813, 5827, 5839, 5843,
      5849, 5851, 5853] : List ℕ) ++
  ([5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6101, 6113, 6151, 6163, 6173, 6189, 6197, 6199, 6247, 6263,
      6269, 6287, 6299] : List ℕ) ++
  ([6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6521, 6537, 6563, 6569, 6571, 6581, 6621, 6639, 6653, 6661, 6673, 6689,
      6691, 6709, 6737] : List ℕ) ++
  ([6761, 6793, 6801, 6803, 6823, 6861, 6863, 6871, 6883, 6911, 6947, 6949, 6961, 6967, 6991, 7001, 7019, 7053, 7113, 7167, 7233, 7311,
      7377, 7419, 7563] : List ℕ) ++
  ([7593, 7617, 7773, 7851, 7899, 7971, 8013, 8061, 8187, 8373, 8391, 8409, 8571, 8583, 8637, 8691, 8727, 8913, 9033, 9057, 9123, 9147,
      9489, 9543, 9687] : List ℕ) ++
  ([10029, 10299, 10401, 10407, 10497, 10581, 10821, 10839, 10851, 10869, 10911, 11199, 11217, 11301, 11541, 11667, 12009, 12063, 12171, 12273, 12381, 12387,
      12459, 12477, 12651] : List ℕ) ++
  ([12657, 12693, 12729, 12759, 12783, 12849, 12891, 13089, 13191, 13269, 13341, 13521, 13557, 13647, 13863, 13947, 14073, 14163, 14361, 14367, 14379, 14397,
      14493, 14583, 14709] : List ℕ) ++
  ([14793, 14907, 14961, 14979, 14997, 15069, 15261, 15321, 15693, 15699, 15819, 15843, 15969, 16041, 16053, 16251, 16257, 16293, 16437, 16671, 16773, 16869,
      17067, 17133, 17421] : List ℕ) ++
  ([17463, 17643, 17691, 17769, 17943, 17961, 18087, 18267, 18273, 18393, 18429, 18633, 18651, 18687, 18813, 19059, 19407, 19587, 19659, 19797, 19857, 19977,
      20103, 20157, 20289] : List ℕ) ++
  ([20337, 20343, 20481, 20499, 20607, 20721, 20877, 20931, 20949, 20991] : List ℕ)), m % (2 * d) ≠ d := by
  intro d hd
  simp only [List.mem_append] at hd
  rcases hd with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact x55_c0 hP h3P E d h
  · exact x55_c1 hP h3P E d h
  · exact x55_c2 hP h3P E d h
  · exact x55_c3 hP h3P E d h
  · exact x55_c4 hP h3P E d h
  · exact x55_c5 hP h3P E d h
  · exact x55_c6 hP h3P E d h
  · exact x55_c7 hP h3P E d h
  · exact x55_c8 hP h3P E d h
  · exact x55_c9 hP h3P E d h
  · exact x55_c10 hP h3P E d h
  · exact x55_c11 hP h3P E d h
  · exact x55_c12 hP h3P E d h
  · exact x55_c13 hP h3P E d h
  · exact x55_c14 hP h3P E d h
  · exact x55_c15 hP h3P E d h

-- Section 2. Helper lemmas and the kernel computation for the survivor form.
-- For odd a: d divides a exactly when a is an odd multiple of d.
theorem x55_od {a d : ℕ} (hd : d ∣ a) (ha : a % 2 = 1) : a % (2 * d) = d := by
  obtain ⟨e, rfl⟩ := hd
  have hde := Nat.odd_mul.mp (Nat.odd_iff.mpr ha)
  have h1 : d % 2 = 1 := Nat.odd_iff.mp hde.1
  have h2 : e % 2 = 1 := Nat.odd_iff.mp hde.2
  obtain ⟨s, rfl⟩ : ∃ s, e = 2 * s + 1 := ⟨e / 2, by omega⟩
  rw [show d * (2 * s + 1) = d + 2 * d * s by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

-- Every prime k in a range, outside the survivor list, has c k excluded for some listed c (kernel computation).
theorem x55_cov {S DL CL : List ℕ} {lo len F : ℕ} (hF : 2 + F ≤ lo)
    (h : (List.range' lo len).all (fun k => (List.range' 2 F).any (fun f => k % f == 0) || S.elem k ||
      CL.any (fun c => DL.elem (c * k))) = true) :
    ∀ k, k.Prime → lo ≤ k → k < lo + len → k ∉ S → ∃ c ∈ CL, c * k ∈ DL := by
  intro k hk h1 h2 hS
  have hb := List.all_eq_true.mp h k (List.mem_range'_1.mpr ⟨h1, h2⟩)
  simp only [Bool.or_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq, List.any_eq_true] at hb
  rcases hb with (⟨f, hf, h0⟩ | h0) | h0
  · have hf' := List.mem_range'_1.mp hf
    rcases hk.eq_one_or_self_of_dvd f (Nat.dvd_of_mod_eq_zero h0) with rfl | rfl <;> omega
  · exact absurd h0 hS
  · exact h0

set_option maxRecDepth 100000 in
theorem x55_v0 : (List.range' 401 500).all (fun k => (List.range' 2 84).any (fun f => k % f == 0) ||
    ([401, 457, 463, 491, 547, 563, 643, 673, 691, 761, 811, 827, 829, 953, 1019, 1033, 1051, 1061, 1069, 1109, 1117, 1129,
      1187, 1213, 1217, 1231, 1259, 1297, 1303, 1373, 1433, 1447, 1453, 1459, 1543, 1607, 1619, 1637, 1663, 1693, 1709, 1741, 1747, 1801,
      1867, 1877, 1879, 1907, 1993, 1999, 2003, 2039, 2053, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2297, 2309, 2311, 2417,
      2423, 2467, 2557, 2621, 2659, 2663, 2677, 2683, 2713, 2731, 2749, 2777, 2789, 2801, 2833, 2843, 2887, 2917, 2963, 3001, 3023, 3079,
      3083, 3109, 3119, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3359, 3391, 3461, 3463, 3517, 3529, 3539, 3541, 3557, 3559, 3571,
      3697, 3701, 3719, 3779, 3793, 3797, 3823, 3833, 3851, 3853, 3907, 3911, 3931, 3943, 4093, 4133, 4211, 4241, 4289, 4337, 4339, 4457,
      4523, 4567, 4583, 4591, 4597, 4637, 4651, 4751, 4759, 4871, 4909, 4937, 4973, 5003, 5009, 5051, 5059, 5077, 5099, 5101, 5119, 5153,
      5171, 5179, 5189, 5227, 5237, 5261, 5297, 5413, 5443, 5449, 5471, 5477, 5483, 5503, 5527, 5563, 5573, 5581, 5639, 5641, 5653, 5657,
      5683, 5693, 5701, 5717, 5743, 5749, 5857, 5861, 5953, 6007, 6037, 6043, 6047, 6073, 6121, 6133, 6203, 6221, 6257, 6277, 6301, 6311,
      6323, 6359, 6373, 6389, 6421, 6427, 6473, 6481, 6491, 6547, 6551, 6577, 6607, 6637, 6679, 6703, 6733, 6791, 6829, 6841, 6857, 6899,
      6917, 6971, 7013] : List ℕ).elem k ||
    ([1, 3] : List ℕ).any (fun c => (([433, 439, 461, 467, 479, 499, 557, 587, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 807, 809, 821,
      823, 859, 881, 883, 887, 919, 929, 937, 941, 971, 977, 991, 997, 1009, 1013, 1021, 1041, 1049, 1093, 1097, 1151, 1171,
      1181, 1193, 1223, 1227, 1237, 1249, 1257, 1277, 1279, 1283, 1289, 1293, 1307, 1319, 1327, 1329, 1361, 1367, 1399, 1427, 1439, 1451,
      1461, 1481, 1487, 1493, 1499, 1509, 1527, 1567, 1569, 1571, 1579, 1609, 1613, 1621, 1623, 1627, 1707, 1721, 1731, 1733, 1779, 1789,
      1803, 1821, 1839, 1857, 1871, 1949, 1973, 2017, 2027, 2029, 2069, 2081, 2099, 2103, 2153, 2157, 2199, 2217, 2221, 2239, 2243, 2269,
      2271, 2273, 2293, 2307, 2333, 2341, 2347, 2357, 2383, 2391, 2399, 2441, 2447, 2477, 2503, 2517, 2543, 2549, 2559, 2571, 2579, 2589,
      2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2733, 2741, 2753, 2819, 2841, 2851, 2901, 2903, 2939, 2953, 2957, 3037, 3061, 3067,
      3089, 3117, 3121, 3137, 3167, 3189, 3209, 3217, 3221, 3253, 3273, 3307, 3309, 3323, 3329, 3331, 3347, 3369, 3371, 3373, 3389, 3413,
      3449, 3489, 3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3687, 3691, 3709, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903,
      3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4143, 4157, 4177, 4259, 4287, 4327] : List ℕ) ++
      (([421, 449, 521, 617, 653, 709, 773, 877, 1153, 1201, 1291, 1409, 1483, 1511, 1523, 1531, 1559, 1601, 1667, 1669, 1699, 1713,
      1759, 1797, 1823] : List ℕ) ++
  ([1889, 1933, 1979, 1987, 2129, 2141, 2203, 2237, 2251, 2281, 2339, 2377, 2381, 2393, 2551, 2593, 2721, 2767, 2837, 2927, 2949, 2969,
      2999, 3093, 3169] : List ℕ) ++
  ([3187, 3191, 3203, 3261, 3361, 3407, 3457, 3533, 3547, 3671, 3677, 3727, 3917, 3963, 3967, 4099, 4111, 4201, 4229, 4269, 4271, 4273,
      4349, 4357, 4373] : List ℕ) ++
  ([4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663,
      4673, 4679, 4703] : List ℕ) ++
  ([4723, 4729, 4733, 4749, 4783, 4791, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4967, 4971, 5011, 5021, 5039, 5081,
      5091, 5113, 5147] : List ℕ) ++
  ([5167, 5169, 5197, 5209, 5259, 5279, 5303, 5309, 5331, 5333, 5349, 5361, 5381, 5387, 5393, 5399, 5407, 5433, 5437, 5441, 5493, 5501,
      5507, 5519, 5521] : List ℕ) ++
  ([5531, 5541, 5569, 5583, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5791, 5793, 5801, 5813, 5827, 5839, 5843,
      5849, 5851, 5853] : List ℕ) ++
  ([5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6101, 6113, 6151, 6163, 6173, 6189, 6197, 6199, 6247, 6263,
      6269, 6287, 6299] : List ℕ) ++
  ([6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6521, 6537, 6563, 6569, 6571, 6581, 6621, 6639, 6653, 6661, 6673, 6689,
      6691, 6709, 6737] : List ℕ) ++
  ([6761, 6793, 6801, 6803, 6823, 6861, 6863, 6871, 6883, 6911, 6947, 6949, 6961, 6967, 6991, 7001, 7019, 7053, 7113, 7167, 7233, 7311,
      7377, 7419, 7563] : List ℕ) ++
  ([7593, 7617, 7773, 7851, 7899, 7971, 8013, 8061, 8187, 8373, 8391, 8409, 8571, 8583, 8637, 8691, 8727, 8913, 9033, 9057, 9123, 9147,
      9489, 9543, 9687] : List ℕ) ++
  ([10029, 10299, 10401, 10407, 10497, 10581, 10821, 10839, 10851, 10869, 10911, 11199, 11217, 11301, 11541, 11667, 12009, 12063, 12171, 12273, 12381, 12387,
      12459, 12477, 12651] : List ℕ) ++
  ([12657, 12693, 12729, 12759, 12783, 12849, 12891, 13089, 13191, 13269, 13341, 13521, 13557, 13647, 13863, 13947, 14073, 14163, 14361, 14367, 14379, 14397,
      14493, 14583, 14709] : List ℕ) ++
  ([14793, 14907, 14961, 14979, 14997, 15069, 15261, 15321, 15693, 15699, 15819, 15843, 15969, 16041, 16053, 16251, 16257, 16293, 16437, 16671, 16773, 16869,
      17067, 17133, 17421] : List ℕ) ++
  ([17463, 17643, 17691, 17769, 17943, 17961, 18087, 18267, 18273, 18393, 18429, 18633, 18651, 18687, 18813, 19059, 19407, 19587, 19659, 19797, 19857, 19977,
      20103, 20157, 20289] : List ℕ) ++
  ([20337, 20343, 20481, 20499, 20607, 20721, 20877, 20931, 20949, 20991] : List ℕ))).elem (c * k))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem x55_v1 : (List.range' 901 500).all (fun k => (List.range' 2 84).any (fun f => k % f == 0) ||
    ([401, 457, 463, 491, 547, 563, 643, 673, 691, 761, 811, 827, 829, 953, 1019, 1033, 1051, 1061, 1069, 1109, 1117, 1129,
      1187, 1213, 1217, 1231, 1259, 1297, 1303, 1373, 1433, 1447, 1453, 1459, 1543, 1607, 1619, 1637, 1663, 1693, 1709, 1741, 1747, 1801,
      1867, 1877, 1879, 1907, 1993, 1999, 2003, 2039, 2053, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2297, 2309, 2311, 2417,
      2423, 2467, 2557, 2621, 2659, 2663, 2677, 2683, 2713, 2731, 2749, 2777, 2789, 2801, 2833, 2843, 2887, 2917, 2963, 3001, 3023, 3079,
      3083, 3109, 3119, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3359, 3391, 3461, 3463, 3517, 3529, 3539, 3541, 3557, 3559, 3571,
      3697, 3701, 3719, 3779, 3793, 3797, 3823, 3833, 3851, 3853, 3907, 3911, 3931, 3943, 4093, 4133, 4211, 4241, 4289, 4337, 4339, 4457,
      4523, 4567, 4583, 4591, 4597, 4637, 4651, 4751, 4759, 4871, 4909, 4937, 4973, 5003, 5009, 5051, 5059, 5077, 5099, 5101, 5119, 5153,
      5171, 5179, 5189, 5227, 5237, 5261, 5297, 5413, 5443, 5449, 5471, 5477, 5483, 5503, 5527, 5563, 5573, 5581, 5639, 5641, 5653, 5657,
      5683, 5693, 5701, 5717, 5743, 5749, 5857, 5861, 5953, 6007, 6037, 6043, 6047, 6073, 6121, 6133, 6203, 6221, 6257, 6277, 6301, 6311,
      6323, 6359, 6373, 6389, 6421, 6427, 6473, 6481, 6491, 6547, 6551, 6577, 6607, 6637, 6679, 6703, 6733, 6791, 6829, 6841, 6857, 6899,
      6917, 6971, 7013] : List ℕ).elem k ||
    ([1, 3] : List ℕ).any (fun c => (([433, 439, 461, 467, 479, 499, 557, 587, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 807, 809, 821,
      823, 859, 881, 883, 887, 919, 929, 937, 941, 971, 977, 991, 997, 1009, 1013, 1021, 1041, 1049, 1093, 1097, 1151, 1171,
      1181, 1193, 1223, 1227, 1237, 1249, 1257, 1277, 1279, 1283, 1289, 1293, 1307, 1319, 1327, 1329, 1361, 1367, 1399, 1427, 1439, 1451,
      1461, 1481, 1487, 1493, 1499, 1509, 1527, 1567, 1569, 1571, 1579, 1609, 1613, 1621, 1623, 1627, 1707, 1721, 1731, 1733, 1779, 1789,
      1803, 1821, 1839, 1857, 1871, 1949, 1973, 2017, 2027, 2029, 2069, 2081, 2099, 2103, 2153, 2157, 2199, 2217, 2221, 2239, 2243, 2269,
      2271, 2273, 2293, 2307, 2333, 2341, 2347, 2357, 2383, 2391, 2399, 2441, 2447, 2477, 2503, 2517, 2543, 2549, 2559, 2571, 2579, 2589,
      2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2733, 2741, 2753, 2819, 2841, 2851, 2901, 2903, 2939, 2953, 2957, 3037, 3061, 3067,
      3089, 3117, 3121, 3137, 3167, 3189, 3209, 3217, 3221, 3253, 3273, 3307, 3309, 3323, 3329, 3331, 3347, 3369, 3371, 3373, 3389, 3413,
      3449, 3489, 3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3687, 3691, 3709, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903,
      3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4143, 4157, 4177, 4259, 4287, 4327] : List ℕ) ++
      (([421, 449, 521, 617, 653, 709, 773, 877, 1153, 1201, 1291, 1409, 1483, 1511, 1523, 1531, 1559, 1601, 1667, 1669, 1699, 1713,
      1759, 1797, 1823] : List ℕ) ++
  ([1889, 1933, 1979, 1987, 2129, 2141, 2203, 2237, 2251, 2281, 2339, 2377, 2381, 2393, 2551, 2593, 2721, 2767, 2837, 2927, 2949, 2969,
      2999, 3093, 3169] : List ℕ) ++
  ([3187, 3191, 3203, 3261, 3361, 3407, 3457, 3533, 3547, 3671, 3677, 3727, 3917, 3963, 3967, 4099, 4111, 4201, 4229, 4269, 4271, 4273,
      4349, 4357, 4373] : List ℕ) ++
  ([4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663,
      4673, 4679, 4703] : List ℕ) ++
  ([4723, 4729, 4733, 4749, 4783, 4791, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4967, 4971, 5011, 5021, 5039, 5081,
      5091, 5113, 5147] : List ℕ) ++
  ([5167, 5169, 5197, 5209, 5259, 5279, 5303, 5309, 5331, 5333, 5349, 5361, 5381, 5387, 5393, 5399, 5407, 5433, 5437, 5441, 5493, 5501,
      5507, 5519, 5521] : List ℕ) ++
  ([5531, 5541, 5569, 5583, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5791, 5793, 5801, 5813, 5827, 5839, 5843,
      5849, 5851, 5853] : List ℕ) ++
  ([5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6101, 6113, 6151, 6163, 6173, 6189, 6197, 6199, 6247, 6263,
      6269, 6287, 6299] : List ℕ) ++
  ([6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6521, 6537, 6563, 6569, 6571, 6581, 6621, 6639, 6653, 6661, 6673, 6689,
      6691, 6709, 6737] : List ℕ) ++
  ([6761, 6793, 6801, 6803, 6823, 6861, 6863, 6871, 6883, 6911, 6947, 6949, 6961, 6967, 6991, 7001, 7019, 7053, 7113, 7167, 7233, 7311,
      7377, 7419, 7563] : List ℕ) ++
  ([7593, 7617, 7773, 7851, 7899, 7971, 8013, 8061, 8187, 8373, 8391, 8409, 8571, 8583, 8637, 8691, 8727, 8913, 9033, 9057, 9123, 9147,
      9489, 9543, 9687] : List ℕ) ++
  ([10029, 10299, 10401, 10407, 10497, 10581, 10821, 10839, 10851, 10869, 10911, 11199, 11217, 11301, 11541, 11667, 12009, 12063, 12171, 12273, 12381, 12387,
      12459, 12477, 12651] : List ℕ) ++
  ([12657, 12693, 12729, 12759, 12783, 12849, 12891, 13089, 13191, 13269, 13341, 13521, 13557, 13647, 13863, 13947, 14073, 14163, 14361, 14367, 14379, 14397,
      14493, 14583, 14709] : List ℕ) ++
  ([14793, 14907, 14961, 14979, 14997, 15069, 15261, 15321, 15693, 15699, 15819, 15843, 15969, 16041, 16053, 16251, 16257, 16293, 16437, 16671, 16773, 16869,
      17067, 17133, 17421] : List ℕ) ++
  ([17463, 17643, 17691, 17769, 17943, 17961, 18087, 18267, 18273, 18393, 18429, 18633, 18651, 18687, 18813, 19059, 19407, 19587, 19659, 19797, 19857, 19977,
      20103, 20157, 20289] : List ℕ) ++
  ([20337, 20343, 20481, 20499, 20607, 20721, 20877, 20931, 20949, 20991] : List ℕ))).elem (c * k))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem x55_v2 : (List.range' 1401 500).all (fun k => (List.range' 2 84).any (fun f => k % f == 0) ||
    ([401, 457, 463, 491, 547, 563, 643, 673, 691, 761, 811, 827, 829, 953, 1019, 1033, 1051, 1061, 1069, 1109, 1117, 1129,
      1187, 1213, 1217, 1231, 1259, 1297, 1303, 1373, 1433, 1447, 1453, 1459, 1543, 1607, 1619, 1637, 1663, 1693, 1709, 1741, 1747, 1801,
      1867, 1877, 1879, 1907, 1993, 1999, 2003, 2039, 2053, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2297, 2309, 2311, 2417,
      2423, 2467, 2557, 2621, 2659, 2663, 2677, 2683, 2713, 2731, 2749, 2777, 2789, 2801, 2833, 2843, 2887, 2917, 2963, 3001, 3023, 3079,
      3083, 3109, 3119, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3359, 3391, 3461, 3463, 3517, 3529, 3539, 3541, 3557, 3559, 3571,
      3697, 3701, 3719, 3779, 3793, 3797, 3823, 3833, 3851, 3853, 3907, 3911, 3931, 3943, 4093, 4133, 4211, 4241, 4289, 4337, 4339, 4457,
      4523, 4567, 4583, 4591, 4597, 4637, 4651, 4751, 4759, 4871, 4909, 4937, 4973, 5003, 5009, 5051, 5059, 5077, 5099, 5101, 5119, 5153,
      5171, 5179, 5189, 5227, 5237, 5261, 5297, 5413, 5443, 5449, 5471, 5477, 5483, 5503, 5527, 5563, 5573, 5581, 5639, 5641, 5653, 5657,
      5683, 5693, 5701, 5717, 5743, 5749, 5857, 5861, 5953, 6007, 6037, 6043, 6047, 6073, 6121, 6133, 6203, 6221, 6257, 6277, 6301, 6311,
      6323, 6359, 6373, 6389, 6421, 6427, 6473, 6481, 6491, 6547, 6551, 6577, 6607, 6637, 6679, 6703, 6733, 6791, 6829, 6841, 6857, 6899,
      6917, 6971, 7013] : List ℕ).elem k ||
    ([1, 3] : List ℕ).any (fun c => (([433, 439, 461, 467, 479, 499, 557, 587, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 807, 809, 821,
      823, 859, 881, 883, 887, 919, 929, 937, 941, 971, 977, 991, 997, 1009, 1013, 1021, 1041, 1049, 1093, 1097, 1151, 1171,
      1181, 1193, 1223, 1227, 1237, 1249, 1257, 1277, 1279, 1283, 1289, 1293, 1307, 1319, 1327, 1329, 1361, 1367, 1399, 1427, 1439, 1451,
      1461, 1481, 1487, 1493, 1499, 1509, 1527, 1567, 1569, 1571, 1579, 1609, 1613, 1621, 1623, 1627, 1707, 1721, 1731, 1733, 1779, 1789,
      1803, 1821, 1839, 1857, 1871, 1949, 1973, 2017, 2027, 2029, 2069, 2081, 2099, 2103, 2153, 2157, 2199, 2217, 2221, 2239, 2243, 2269,
      2271, 2273, 2293, 2307, 2333, 2341, 2347, 2357, 2383, 2391, 2399, 2441, 2447, 2477, 2503, 2517, 2543, 2549, 2559, 2571, 2579, 2589,
      2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2733, 2741, 2753, 2819, 2841, 2851, 2901, 2903, 2939, 2953, 2957, 3037, 3061, 3067,
      3089, 3117, 3121, 3137, 3167, 3189, 3209, 3217, 3221, 3253, 3273, 3307, 3309, 3323, 3329, 3331, 3347, 3369, 3371, 3373, 3389, 3413,
      3449, 3489, 3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3687, 3691, 3709, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903,
      3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4143, 4157, 4177, 4259, 4287, 4327] : List ℕ) ++
      (([421, 449, 521, 617, 653, 709, 773, 877, 1153, 1201, 1291, 1409, 1483, 1511, 1523, 1531, 1559, 1601, 1667, 1669, 1699, 1713,
      1759, 1797, 1823] : List ℕ) ++
  ([1889, 1933, 1979, 1987, 2129, 2141, 2203, 2237, 2251, 2281, 2339, 2377, 2381, 2393, 2551, 2593, 2721, 2767, 2837, 2927, 2949, 2969,
      2999, 3093, 3169] : List ℕ) ++
  ([3187, 3191, 3203, 3261, 3361, 3407, 3457, 3533, 3547, 3671, 3677, 3727, 3917, 3963, 3967, 4099, 4111, 4201, 4229, 4269, 4271, 4273,
      4349, 4357, 4373] : List ℕ) ++
  ([4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663,
      4673, 4679, 4703] : List ℕ) ++
  ([4723, 4729, 4733, 4749, 4783, 4791, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4967, 4971, 5011, 5021, 5039, 5081,
      5091, 5113, 5147] : List ℕ) ++
  ([5167, 5169, 5197, 5209, 5259, 5279, 5303, 5309, 5331, 5333, 5349, 5361, 5381, 5387, 5393, 5399, 5407, 5433, 5437, 5441, 5493, 5501,
      5507, 5519, 5521] : List ℕ) ++
  ([5531, 5541, 5569, 5583, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5791, 5793, 5801, 5813, 5827, 5839, 5843,
      5849, 5851, 5853] : List ℕ) ++
  ([5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6101, 6113, 6151, 6163, 6173, 6189, 6197, 6199, 6247, 6263,
      6269, 6287, 6299] : List ℕ) ++
  ([6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6521, 6537, 6563, 6569, 6571, 6581, 6621, 6639, 6653, 6661, 6673, 6689,
      6691, 6709, 6737] : List ℕ) ++
  ([6761, 6793, 6801, 6803, 6823, 6861, 6863, 6871, 6883, 6911, 6947, 6949, 6961, 6967, 6991, 7001, 7019, 7053, 7113, 7167, 7233, 7311,
      7377, 7419, 7563] : List ℕ) ++
  ([7593, 7617, 7773, 7851, 7899, 7971, 8013, 8061, 8187, 8373, 8391, 8409, 8571, 8583, 8637, 8691, 8727, 8913, 9033, 9057, 9123, 9147,
      9489, 9543, 9687] : List ℕ) ++
  ([10029, 10299, 10401, 10407, 10497, 10581, 10821, 10839, 10851, 10869, 10911, 11199, 11217, 11301, 11541, 11667, 12009, 12063, 12171, 12273, 12381, 12387,
      12459, 12477, 12651] : List ℕ) ++
  ([12657, 12693, 12729, 12759, 12783, 12849, 12891, 13089, 13191, 13269, 13341, 13521, 13557, 13647, 13863, 13947, 14073, 14163, 14361, 14367, 14379, 14397,
      14493, 14583, 14709] : List ℕ) ++
  ([14793, 14907, 14961, 14979, 14997, 15069, 15261, 15321, 15693, 15699, 15819, 15843, 15969, 16041, 16053, 16251, 16257, 16293, 16437, 16671, 16773, 16869,
      17067, 17133, 17421] : List ℕ) ++
  ([17463, 17643, 17691, 17769, 17943, 17961, 18087, 18267, 18273, 18393, 18429, 18633, 18651, 18687, 18813, 19059, 19407, 19587, 19659, 19797, 19857, 19977,
      20103, 20157, 20289] : List ℕ) ++
  ([20337, 20343, 20481, 20499, 20607, 20721, 20877, 20931, 20949, 20991] : List ℕ))).elem (c * k))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem x55_v3 : (List.range' 1901 500).all (fun k => (List.range' 2 84).any (fun f => k % f == 0) ||
    ([401, 457, 463, 491, 547, 563, 643, 673, 691, 761, 811, 827, 829, 953, 1019, 1033, 1051, 1061, 1069, 1109, 1117, 1129,
      1187, 1213, 1217, 1231, 1259, 1297, 1303, 1373, 1433, 1447, 1453, 1459, 1543, 1607, 1619, 1637, 1663, 1693, 1709, 1741, 1747, 1801,
      1867, 1877, 1879, 1907, 1993, 1999, 2003, 2039, 2053, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2297, 2309, 2311, 2417,
      2423, 2467, 2557, 2621, 2659, 2663, 2677, 2683, 2713, 2731, 2749, 2777, 2789, 2801, 2833, 2843, 2887, 2917, 2963, 3001, 3023, 3079,
      3083, 3109, 3119, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3359, 3391, 3461, 3463, 3517, 3529, 3539, 3541, 3557, 3559, 3571,
      3697, 3701, 3719, 3779, 3793, 3797, 3823, 3833, 3851, 3853, 3907, 3911, 3931, 3943, 4093, 4133, 4211, 4241, 4289, 4337, 4339, 4457,
      4523, 4567, 4583, 4591, 4597, 4637, 4651, 4751, 4759, 4871, 4909, 4937, 4973, 5003, 5009, 5051, 5059, 5077, 5099, 5101, 5119, 5153,
      5171, 5179, 5189, 5227, 5237, 5261, 5297, 5413, 5443, 5449, 5471, 5477, 5483, 5503, 5527, 5563, 5573, 5581, 5639, 5641, 5653, 5657,
      5683, 5693, 5701, 5717, 5743, 5749, 5857, 5861, 5953, 6007, 6037, 6043, 6047, 6073, 6121, 6133, 6203, 6221, 6257, 6277, 6301, 6311,
      6323, 6359, 6373, 6389, 6421, 6427, 6473, 6481, 6491, 6547, 6551, 6577, 6607, 6637, 6679, 6703, 6733, 6791, 6829, 6841, 6857, 6899,
      6917, 6971, 7013] : List ℕ).elem k ||
    ([1, 3] : List ℕ).any (fun c => (([433, 439, 461, 467, 479, 499, 557, 587, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 807, 809, 821,
      823, 859, 881, 883, 887, 919, 929, 937, 941, 971, 977, 991, 997, 1009, 1013, 1021, 1041, 1049, 1093, 1097, 1151, 1171,
      1181, 1193, 1223, 1227, 1237, 1249, 1257, 1277, 1279, 1283, 1289, 1293, 1307, 1319, 1327, 1329, 1361, 1367, 1399, 1427, 1439, 1451,
      1461, 1481, 1487, 1493, 1499, 1509, 1527, 1567, 1569, 1571, 1579, 1609, 1613, 1621, 1623, 1627, 1707, 1721, 1731, 1733, 1779, 1789,
      1803, 1821, 1839, 1857, 1871, 1949, 1973, 2017, 2027, 2029, 2069, 2081, 2099, 2103, 2153, 2157, 2199, 2217, 2221, 2239, 2243, 2269,
      2271, 2273, 2293, 2307, 2333, 2341, 2347, 2357, 2383, 2391, 2399, 2441, 2447, 2477, 2503, 2517, 2543, 2549, 2559, 2571, 2579, 2589,
      2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2733, 2741, 2753, 2819, 2841, 2851, 2901, 2903, 2939, 2953, 2957, 3037, 3061, 3067,
      3089, 3117, 3121, 3137, 3167, 3189, 3209, 3217, 3221, 3253, 3273, 3307, 3309, 3323, 3329, 3331, 3347, 3369, 3371, 3373, 3389, 3413,
      3449, 3489, 3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3687, 3691, 3709, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903,
      3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4143, 4157, 4177, 4259, 4287, 4327] : List ℕ) ++
      (([421, 449, 521, 617, 653, 709, 773, 877, 1153, 1201, 1291, 1409, 1483, 1511, 1523, 1531, 1559, 1601, 1667, 1669, 1699, 1713,
      1759, 1797, 1823] : List ℕ) ++
  ([1889, 1933, 1979, 1987, 2129, 2141, 2203, 2237, 2251, 2281, 2339, 2377, 2381, 2393, 2551, 2593, 2721, 2767, 2837, 2927, 2949, 2969,
      2999, 3093, 3169] : List ℕ) ++
  ([3187, 3191, 3203, 3261, 3361, 3407, 3457, 3533, 3547, 3671, 3677, 3727, 3917, 3963, 3967, 4099, 4111, 4201, 4229, 4269, 4271, 4273,
      4349, 4357, 4373] : List ℕ) ++
  ([4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663,
      4673, 4679, 4703] : List ℕ) ++
  ([4723, 4729, 4733, 4749, 4783, 4791, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4967, 4971, 5011, 5021, 5039, 5081,
      5091, 5113, 5147] : List ℕ) ++
  ([5167, 5169, 5197, 5209, 5259, 5279, 5303, 5309, 5331, 5333, 5349, 5361, 5381, 5387, 5393, 5399, 5407, 5433, 5437, 5441, 5493, 5501,
      5507, 5519, 5521] : List ℕ) ++
  ([5531, 5541, 5569, 5583, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5791, 5793, 5801, 5813, 5827, 5839, 5843,
      5849, 5851, 5853] : List ℕ) ++
  ([5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6101, 6113, 6151, 6163, 6173, 6189, 6197, 6199, 6247, 6263,
      6269, 6287, 6299] : List ℕ) ++
  ([6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6521, 6537, 6563, 6569, 6571, 6581, 6621, 6639, 6653, 6661, 6673, 6689,
      6691, 6709, 6737] : List ℕ) ++
  ([6761, 6793, 6801, 6803, 6823, 6861, 6863, 6871, 6883, 6911, 6947, 6949, 6961, 6967, 6991, 7001, 7019, 7053, 7113, 7167, 7233, 7311,
      7377, 7419, 7563] : List ℕ) ++
  ([7593, 7617, 7773, 7851, 7899, 7971, 8013, 8061, 8187, 8373, 8391, 8409, 8571, 8583, 8637, 8691, 8727, 8913, 9033, 9057, 9123, 9147,
      9489, 9543, 9687] : List ℕ) ++
  ([10029, 10299, 10401, 10407, 10497, 10581, 10821, 10839, 10851, 10869, 10911, 11199, 11217, 11301, 11541, 11667, 12009, 12063, 12171, 12273, 12381, 12387,
      12459, 12477, 12651] : List ℕ) ++
  ([12657, 12693, 12729, 12759, 12783, 12849, 12891, 13089, 13191, 13269, 13341, 13521, 13557, 13647, 13863, 13947, 14073, 14163, 14361, 14367, 14379, 14397,
      14493, 14583, 14709] : List ℕ) ++
  ([14793, 14907, 14961, 14979, 14997, 15069, 15261, 15321, 15693, 15699, 15819, 15843, 15969, 16041, 16053, 16251, 16257, 16293, 16437, 16671, 16773, 16869,
      17067, 17133, 17421] : List ℕ) ++
  ([17463, 17643, 17691, 17769, 17943, 17961, 18087, 18267, 18273, 18393, 18429, 18633, 18651, 18687, 18813, 19059, 19407, 19587, 19659, 19797, 19857, 19977,
      20103, 20157, 20289] : List ℕ) ++
  ([20337, 20343, 20481, 20499, 20607, 20721, 20877, 20931, 20949, 20991] : List ℕ))).elem (c * k))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem x55_v4 : (List.range' 2401 500).all (fun k => (List.range' 2 84).any (fun f => k % f == 0) ||
    ([401, 457, 463, 491, 547, 563, 643, 673, 691, 761, 811, 827, 829, 953, 1019, 1033, 1051, 1061, 1069, 1109, 1117, 1129,
      1187, 1213, 1217, 1231, 1259, 1297, 1303, 1373, 1433, 1447, 1453, 1459, 1543, 1607, 1619, 1637, 1663, 1693, 1709, 1741, 1747, 1801,
      1867, 1877, 1879, 1907, 1993, 1999, 2003, 2039, 2053, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2297, 2309, 2311, 2417,
      2423, 2467, 2557, 2621, 2659, 2663, 2677, 2683, 2713, 2731, 2749, 2777, 2789, 2801, 2833, 2843, 2887, 2917, 2963, 3001, 3023, 3079,
      3083, 3109, 3119, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3359, 3391, 3461, 3463, 3517, 3529, 3539, 3541, 3557, 3559, 3571,
      3697, 3701, 3719, 3779, 3793, 3797, 3823, 3833, 3851, 3853, 3907, 3911, 3931, 3943, 4093, 4133, 4211, 4241, 4289, 4337, 4339, 4457,
      4523, 4567, 4583, 4591, 4597, 4637, 4651, 4751, 4759, 4871, 4909, 4937, 4973, 5003, 5009, 5051, 5059, 5077, 5099, 5101, 5119, 5153,
      5171, 5179, 5189, 5227, 5237, 5261, 5297, 5413, 5443, 5449, 5471, 5477, 5483, 5503, 5527, 5563, 5573, 5581, 5639, 5641, 5653, 5657,
      5683, 5693, 5701, 5717, 5743, 5749, 5857, 5861, 5953, 6007, 6037, 6043, 6047, 6073, 6121, 6133, 6203, 6221, 6257, 6277, 6301, 6311,
      6323, 6359, 6373, 6389, 6421, 6427, 6473, 6481, 6491, 6547, 6551, 6577, 6607, 6637, 6679, 6703, 6733, 6791, 6829, 6841, 6857, 6899,
      6917, 6971, 7013] : List ℕ).elem k ||
    ([1, 3] : List ℕ).any (fun c => (([433, 439, 461, 467, 479, 499, 557, 587, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 807, 809, 821,
      823, 859, 881, 883, 887, 919, 929, 937, 941, 971, 977, 991, 997, 1009, 1013, 1021, 1041, 1049, 1093, 1097, 1151, 1171,
      1181, 1193, 1223, 1227, 1237, 1249, 1257, 1277, 1279, 1283, 1289, 1293, 1307, 1319, 1327, 1329, 1361, 1367, 1399, 1427, 1439, 1451,
      1461, 1481, 1487, 1493, 1499, 1509, 1527, 1567, 1569, 1571, 1579, 1609, 1613, 1621, 1623, 1627, 1707, 1721, 1731, 1733, 1779, 1789,
      1803, 1821, 1839, 1857, 1871, 1949, 1973, 2017, 2027, 2029, 2069, 2081, 2099, 2103, 2153, 2157, 2199, 2217, 2221, 2239, 2243, 2269,
      2271, 2273, 2293, 2307, 2333, 2341, 2347, 2357, 2383, 2391, 2399, 2441, 2447, 2477, 2503, 2517, 2543, 2549, 2559, 2571, 2579, 2589,
      2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2733, 2741, 2753, 2819, 2841, 2851, 2901, 2903, 2939, 2953, 2957, 3037, 3061, 3067,
      3089, 3117, 3121, 3137, 3167, 3189, 3209, 3217, 3221, 3253, 3273, 3307, 3309, 3323, 3329, 3331, 3347, 3369, 3371, 3373, 3389, 3413,
      3449, 3489, 3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3687, 3691, 3709, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903,
      3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4143, 4157, 4177, 4259, 4287, 4327] : List ℕ) ++
      (([421, 449, 521, 617, 653, 709, 773, 877, 1153, 1201, 1291, 1409, 1483, 1511, 1523, 1531, 1559, 1601, 1667, 1669, 1699, 1713,
      1759, 1797, 1823] : List ℕ) ++
  ([1889, 1933, 1979, 1987, 2129, 2141, 2203, 2237, 2251, 2281, 2339, 2377, 2381, 2393, 2551, 2593, 2721, 2767, 2837, 2927, 2949, 2969,
      2999, 3093, 3169] : List ℕ) ++
  ([3187, 3191, 3203, 3261, 3361, 3407, 3457, 3533, 3547, 3671, 3677, 3727, 3917, 3963, 3967, 4099, 4111, 4201, 4229, 4269, 4271, 4273,
      4349, 4357, 4373] : List ℕ) ++
  ([4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663,
      4673, 4679, 4703] : List ℕ) ++
  ([4723, 4729, 4733, 4749, 4783, 4791, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4967, 4971, 5011, 5021, 5039, 5081,
      5091, 5113, 5147] : List ℕ) ++
  ([5167, 5169, 5197, 5209, 5259, 5279, 5303, 5309, 5331, 5333, 5349, 5361, 5381, 5387, 5393, 5399, 5407, 5433, 5437, 5441, 5493, 5501,
      5507, 5519, 5521] : List ℕ) ++
  ([5531, 5541, 5569, 5583, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5791, 5793, 5801, 5813, 5827, 5839, 5843,
      5849, 5851, 5853] : List ℕ) ++
  ([5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6101, 6113, 6151, 6163, 6173, 6189, 6197, 6199, 6247, 6263,
      6269, 6287, 6299] : List ℕ) ++
  ([6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6521, 6537, 6563, 6569, 6571, 6581, 6621, 6639, 6653, 6661, 6673, 6689,
      6691, 6709, 6737] : List ℕ) ++
  ([6761, 6793, 6801, 6803, 6823, 6861, 6863, 6871, 6883, 6911, 6947, 6949, 6961, 6967, 6991, 7001, 7019, 7053, 7113, 7167, 7233, 7311,
      7377, 7419, 7563] : List ℕ) ++
  ([7593, 7617, 7773, 7851, 7899, 7971, 8013, 8061, 8187, 8373, 8391, 8409, 8571, 8583, 8637, 8691, 8727, 8913, 9033, 9057, 9123, 9147,
      9489, 9543, 9687] : List ℕ) ++
  ([10029, 10299, 10401, 10407, 10497, 10581, 10821, 10839, 10851, 10869, 10911, 11199, 11217, 11301, 11541, 11667, 12009, 12063, 12171, 12273, 12381, 12387,
      12459, 12477, 12651] : List ℕ) ++
  ([12657, 12693, 12729, 12759, 12783, 12849, 12891, 13089, 13191, 13269, 13341, 13521, 13557, 13647, 13863, 13947, 14073, 14163, 14361, 14367, 14379, 14397,
      14493, 14583, 14709] : List ℕ) ++
  ([14793, 14907, 14961, 14979, 14997, 15069, 15261, 15321, 15693, 15699, 15819, 15843, 15969, 16041, 16053, 16251, 16257, 16293, 16437, 16671, 16773, 16869,
      17067, 17133, 17421] : List ℕ) ++
  ([17463, 17643, 17691, 17769, 17943, 17961, 18087, 18267, 18273, 18393, 18429, 18633, 18651, 18687, 18813, 19059, 19407, 19587, 19659, 19797, 19857, 19977,
      20103, 20157, 20289] : List ℕ) ++
  ([20337, 20343, 20481, 20499, 20607, 20721, 20877, 20931, 20949, 20991] : List ℕ))).elem (c * k))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem x55_v5 : (List.range' 2901 500).all (fun k => (List.range' 2 84).any (fun f => k % f == 0) ||
    ([401, 457, 463, 491, 547, 563, 643, 673, 691, 761, 811, 827, 829, 953, 1019, 1033, 1051, 1061, 1069, 1109, 1117, 1129,
      1187, 1213, 1217, 1231, 1259, 1297, 1303, 1373, 1433, 1447, 1453, 1459, 1543, 1607, 1619, 1637, 1663, 1693, 1709, 1741, 1747, 1801,
      1867, 1877, 1879, 1907, 1993, 1999, 2003, 2039, 2053, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2297, 2309, 2311, 2417,
      2423, 2467, 2557, 2621, 2659, 2663, 2677, 2683, 2713, 2731, 2749, 2777, 2789, 2801, 2833, 2843, 2887, 2917, 2963, 3001, 3023, 3079,
      3083, 3109, 3119, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3359, 3391, 3461, 3463, 3517, 3529, 3539, 3541, 3557, 3559, 3571,
      3697, 3701, 3719, 3779, 3793, 3797, 3823, 3833, 3851, 3853, 3907, 3911, 3931, 3943, 4093, 4133, 4211, 4241, 4289, 4337, 4339, 4457,
      4523, 4567, 4583, 4591, 4597, 4637, 4651, 4751, 4759, 4871, 4909, 4937, 4973, 5003, 5009, 5051, 5059, 5077, 5099, 5101, 5119, 5153,
      5171, 5179, 5189, 5227, 5237, 5261, 5297, 5413, 5443, 5449, 5471, 5477, 5483, 5503, 5527, 5563, 5573, 5581, 5639, 5641, 5653, 5657,
      5683, 5693, 5701, 5717, 5743, 5749, 5857, 5861, 5953, 6007, 6037, 6043, 6047, 6073, 6121, 6133, 6203, 6221, 6257, 6277, 6301, 6311,
      6323, 6359, 6373, 6389, 6421, 6427, 6473, 6481, 6491, 6547, 6551, 6577, 6607, 6637, 6679, 6703, 6733, 6791, 6829, 6841, 6857, 6899,
      6917, 6971, 7013] : List ℕ).elem k ||
    ([1, 3] : List ℕ).any (fun c => (([433, 439, 461, 467, 479, 499, 557, 587, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 807, 809, 821,
      823, 859, 881, 883, 887, 919, 929, 937, 941, 971, 977, 991, 997, 1009, 1013, 1021, 1041, 1049, 1093, 1097, 1151, 1171,
      1181, 1193, 1223, 1227, 1237, 1249, 1257, 1277, 1279, 1283, 1289, 1293, 1307, 1319, 1327, 1329, 1361, 1367, 1399, 1427, 1439, 1451,
      1461, 1481, 1487, 1493, 1499, 1509, 1527, 1567, 1569, 1571, 1579, 1609, 1613, 1621, 1623, 1627, 1707, 1721, 1731, 1733, 1779, 1789,
      1803, 1821, 1839, 1857, 1871, 1949, 1973, 2017, 2027, 2029, 2069, 2081, 2099, 2103, 2153, 2157, 2199, 2217, 2221, 2239, 2243, 2269,
      2271, 2273, 2293, 2307, 2333, 2341, 2347, 2357, 2383, 2391, 2399, 2441, 2447, 2477, 2503, 2517, 2543, 2549, 2559, 2571, 2579, 2589,
      2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2733, 2741, 2753, 2819, 2841, 2851, 2901, 2903, 2939, 2953, 2957, 3037, 3061, 3067,
      3089, 3117, 3121, 3137, 3167, 3189, 3209, 3217, 3221, 3253, 3273, 3307, 3309, 3323, 3329, 3331, 3347, 3369, 3371, 3373, 3389, 3413,
      3449, 3489, 3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3687, 3691, 3709, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903,
      3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4143, 4157, 4177, 4259, 4287, 4327] : List ℕ) ++
      (([421, 449, 521, 617, 653, 709, 773, 877, 1153, 1201, 1291, 1409, 1483, 1511, 1523, 1531, 1559, 1601, 1667, 1669, 1699, 1713,
      1759, 1797, 1823] : List ℕ) ++
  ([1889, 1933, 1979, 1987, 2129, 2141, 2203, 2237, 2251, 2281, 2339, 2377, 2381, 2393, 2551, 2593, 2721, 2767, 2837, 2927, 2949, 2969,
      2999, 3093, 3169] : List ℕ) ++
  ([3187, 3191, 3203, 3261, 3361, 3407, 3457, 3533, 3547, 3671, 3677, 3727, 3917, 3963, 3967, 4099, 4111, 4201, 4229, 4269, 4271, 4273,
      4349, 4357, 4373] : List ℕ) ++
  ([4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663,
      4673, 4679, 4703] : List ℕ) ++
  ([4723, 4729, 4733, 4749, 4783, 4791, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4967, 4971, 5011, 5021, 5039, 5081,
      5091, 5113, 5147] : List ℕ) ++
  ([5167, 5169, 5197, 5209, 5259, 5279, 5303, 5309, 5331, 5333, 5349, 5361, 5381, 5387, 5393, 5399, 5407, 5433, 5437, 5441, 5493, 5501,
      5507, 5519, 5521] : List ℕ) ++
  ([5531, 5541, 5569, 5583, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5791, 5793, 5801, 5813, 5827, 5839, 5843,
      5849, 5851, 5853] : List ℕ) ++
  ([5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6101, 6113, 6151, 6163, 6173, 6189, 6197, 6199, 6247, 6263,
      6269, 6287, 6299] : List ℕ) ++
  ([6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6521, 6537, 6563, 6569, 6571, 6581, 6621, 6639, 6653, 6661, 6673, 6689,
      6691, 6709, 6737] : List ℕ) ++
  ([6761, 6793, 6801, 6803, 6823, 6861, 6863, 6871, 6883, 6911, 6947, 6949, 6961, 6967, 6991, 7001, 7019, 7053, 7113, 7167, 7233, 7311,
      7377, 7419, 7563] : List ℕ) ++
  ([7593, 7617, 7773, 7851, 7899, 7971, 8013, 8061, 8187, 8373, 8391, 8409, 8571, 8583, 8637, 8691, 8727, 8913, 9033, 9057, 9123, 9147,
      9489, 9543, 9687] : List ℕ) ++
  ([10029, 10299, 10401, 10407, 10497, 10581, 10821, 10839, 10851, 10869, 10911, 11199, 11217, 11301, 11541, 11667, 12009, 12063, 12171, 12273, 12381, 12387,
      12459, 12477, 12651] : List ℕ) ++
  ([12657, 12693, 12729, 12759, 12783, 12849, 12891, 13089, 13191, 13269, 13341, 13521, 13557, 13647, 13863, 13947, 14073, 14163, 14361, 14367, 14379, 14397,
      14493, 14583, 14709] : List ℕ) ++
  ([14793, 14907, 14961, 14979, 14997, 15069, 15261, 15321, 15693, 15699, 15819, 15843, 15969, 16041, 16053, 16251, 16257, 16293, 16437, 16671, 16773, 16869,
      17067, 17133, 17421] : List ℕ) ++
  ([17463, 17643, 17691, 17769, 17943, 17961, 18087, 18267, 18273, 18393, 18429, 18633, 18651, 18687, 18813, 19059, 19407, 19587, 19659, 19797, 19857, 19977,
      20103, 20157, 20289] : List ℕ) ++
  ([20337, 20343, 20481, 20499, 20607, 20721, 20877, 20931, 20949, 20991] : List ℕ))).elem (c * k))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem x55_v6 : (List.range' 3401 500).all (fun k => (List.range' 2 84).any (fun f => k % f == 0) ||
    ([401, 457, 463, 491, 547, 563, 643, 673, 691, 761, 811, 827, 829, 953, 1019, 1033, 1051, 1061, 1069, 1109, 1117, 1129,
      1187, 1213, 1217, 1231, 1259, 1297, 1303, 1373, 1433, 1447, 1453, 1459, 1543, 1607, 1619, 1637, 1663, 1693, 1709, 1741, 1747, 1801,
      1867, 1877, 1879, 1907, 1993, 1999, 2003, 2039, 2053, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2297, 2309, 2311, 2417,
      2423, 2467, 2557, 2621, 2659, 2663, 2677, 2683, 2713, 2731, 2749, 2777, 2789, 2801, 2833, 2843, 2887, 2917, 2963, 3001, 3023, 3079,
      3083, 3109, 3119, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3359, 3391, 3461, 3463, 3517, 3529, 3539, 3541, 3557, 3559, 3571,
      3697, 3701, 3719, 3779, 3793, 3797, 3823, 3833, 3851, 3853, 3907, 3911, 3931, 3943, 4093, 4133, 4211, 4241, 4289, 4337, 4339, 4457,
      4523, 4567, 4583, 4591, 4597, 4637, 4651, 4751, 4759, 4871, 4909, 4937, 4973, 5003, 5009, 5051, 5059, 5077, 5099, 5101, 5119, 5153,
      5171, 5179, 5189, 5227, 5237, 5261, 5297, 5413, 5443, 5449, 5471, 5477, 5483, 5503, 5527, 5563, 5573, 5581, 5639, 5641, 5653, 5657,
      5683, 5693, 5701, 5717, 5743, 5749, 5857, 5861, 5953, 6007, 6037, 6043, 6047, 6073, 6121, 6133, 6203, 6221, 6257, 6277, 6301, 6311,
      6323, 6359, 6373, 6389, 6421, 6427, 6473, 6481, 6491, 6547, 6551, 6577, 6607, 6637, 6679, 6703, 6733, 6791, 6829, 6841, 6857, 6899,
      6917, 6971, 7013] : List ℕ).elem k ||
    ([1, 3] : List ℕ).any (fun c => (([433, 439, 461, 467, 479, 499, 557, 587, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 807, 809, 821,
      823, 859, 881, 883, 887, 919, 929, 937, 941, 971, 977, 991, 997, 1009, 1013, 1021, 1041, 1049, 1093, 1097, 1151, 1171,
      1181, 1193, 1223, 1227, 1237, 1249, 1257, 1277, 1279, 1283, 1289, 1293, 1307, 1319, 1327, 1329, 1361, 1367, 1399, 1427, 1439, 1451,
      1461, 1481, 1487, 1493, 1499, 1509, 1527, 1567, 1569, 1571, 1579, 1609, 1613, 1621, 1623, 1627, 1707, 1721, 1731, 1733, 1779, 1789,
      1803, 1821, 1839, 1857, 1871, 1949, 1973, 2017, 2027, 2029, 2069, 2081, 2099, 2103, 2153, 2157, 2199, 2217, 2221, 2239, 2243, 2269,
      2271, 2273, 2293, 2307, 2333, 2341, 2347, 2357, 2383, 2391, 2399, 2441, 2447, 2477, 2503, 2517, 2543, 2549, 2559, 2571, 2579, 2589,
      2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2733, 2741, 2753, 2819, 2841, 2851, 2901, 2903, 2939, 2953, 2957, 3037, 3061, 3067,
      3089, 3117, 3121, 3137, 3167, 3189, 3209, 3217, 3221, 3253, 3273, 3307, 3309, 3323, 3329, 3331, 3347, 3369, 3371, 3373, 3389, 3413,
      3449, 3489, 3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3687, 3691, 3709, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903,
      3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4143, 4157, 4177, 4259, 4287, 4327] : List ℕ) ++
      (([421, 449, 521, 617, 653, 709, 773, 877, 1153, 1201, 1291, 1409, 1483, 1511, 1523, 1531, 1559, 1601, 1667, 1669, 1699, 1713,
      1759, 1797, 1823] : List ℕ) ++
  ([1889, 1933, 1979, 1987, 2129, 2141, 2203, 2237, 2251, 2281, 2339, 2377, 2381, 2393, 2551, 2593, 2721, 2767, 2837, 2927, 2949, 2969,
      2999, 3093, 3169] : List ℕ) ++
  ([3187, 3191, 3203, 3261, 3361, 3407, 3457, 3533, 3547, 3671, 3677, 3727, 3917, 3963, 3967, 4099, 4111, 4201, 4229, 4269, 4271, 4273,
      4349, 4357, 4373] : List ℕ) ++
  ([4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663,
      4673, 4679, 4703] : List ℕ) ++
  ([4723, 4729, 4733, 4749, 4783, 4791, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4967, 4971, 5011, 5021, 5039, 5081,
      5091, 5113, 5147] : List ℕ) ++
  ([5167, 5169, 5197, 5209, 5259, 5279, 5303, 5309, 5331, 5333, 5349, 5361, 5381, 5387, 5393, 5399, 5407, 5433, 5437, 5441, 5493, 5501,
      5507, 5519, 5521] : List ℕ) ++
  ([5531, 5541, 5569, 5583, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5791, 5793, 5801, 5813, 5827, 5839, 5843,
      5849, 5851, 5853] : List ℕ) ++
  ([5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6101, 6113, 6151, 6163, 6173, 6189, 6197, 6199, 6247, 6263,
      6269, 6287, 6299] : List ℕ) ++
  ([6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6521, 6537, 6563, 6569, 6571, 6581, 6621, 6639, 6653, 6661, 6673, 6689,
      6691, 6709, 6737] : List ℕ) ++
  ([6761, 6793, 6801, 6803, 6823, 6861, 6863, 6871, 6883, 6911, 6947, 6949, 6961, 6967, 6991, 7001, 7019, 7053, 7113, 7167, 7233, 7311,
      7377, 7419, 7563] : List ℕ) ++
  ([7593, 7617, 7773, 7851, 7899, 7971, 8013, 8061, 8187, 8373, 8391, 8409, 8571, 8583, 8637, 8691, 8727, 8913, 9033, 9057, 9123, 9147,
      9489, 9543, 9687] : List ℕ) ++
  ([10029, 10299, 10401, 10407, 10497, 10581, 10821, 10839, 10851, 10869, 10911, 11199, 11217, 11301, 11541, 11667, 12009, 12063, 12171, 12273, 12381, 12387,
      12459, 12477, 12651] : List ℕ) ++
  ([12657, 12693, 12729, 12759, 12783, 12849, 12891, 13089, 13191, 13269, 13341, 13521, 13557, 13647, 13863, 13947, 14073, 14163, 14361, 14367, 14379, 14397,
      14493, 14583, 14709] : List ℕ) ++
  ([14793, 14907, 14961, 14979, 14997, 15069, 15261, 15321, 15693, 15699, 15819, 15843, 15969, 16041, 16053, 16251, 16257, 16293, 16437, 16671, 16773, 16869,
      17067, 17133, 17421] : List ℕ) ++
  ([17463, 17643, 17691, 17769, 17943, 17961, 18087, 18267, 18273, 18393, 18429, 18633, 18651, 18687, 18813, 19059, 19407, 19587, 19659, 19797, 19857, 19977,
      20103, 20157, 20289] : List ℕ) ++
  ([20337, 20343, 20481, 20499, 20607, 20721, 20877, 20931, 20949, 20991] : List ℕ))).elem (c * k))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem x55_v7 : (List.range' 3901 500).all (fun k => (List.range' 2 84).any (fun f => k % f == 0) ||
    ([401, 457, 463, 491, 547, 563, 643, 673, 691, 761, 811, 827, 829, 953, 1019, 1033, 1051, 1061, 1069, 1109, 1117, 1129,
      1187, 1213, 1217, 1231, 1259, 1297, 1303, 1373, 1433, 1447, 1453, 1459, 1543, 1607, 1619, 1637, 1663, 1693, 1709, 1741, 1747, 1801,
      1867, 1877, 1879, 1907, 1993, 1999, 2003, 2039, 2053, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2297, 2309, 2311, 2417,
      2423, 2467, 2557, 2621, 2659, 2663, 2677, 2683, 2713, 2731, 2749, 2777, 2789, 2801, 2833, 2843, 2887, 2917, 2963, 3001, 3023, 3079,
      3083, 3109, 3119, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3359, 3391, 3461, 3463, 3517, 3529, 3539, 3541, 3557, 3559, 3571,
      3697, 3701, 3719, 3779, 3793, 3797, 3823, 3833, 3851, 3853, 3907, 3911, 3931, 3943, 4093, 4133, 4211, 4241, 4289, 4337, 4339, 4457,
      4523, 4567, 4583, 4591, 4597, 4637, 4651, 4751, 4759, 4871, 4909, 4937, 4973, 5003, 5009, 5051, 5059, 5077, 5099, 5101, 5119, 5153,
      5171, 5179, 5189, 5227, 5237, 5261, 5297, 5413, 5443, 5449, 5471, 5477, 5483, 5503, 5527, 5563, 5573, 5581, 5639, 5641, 5653, 5657,
      5683, 5693, 5701, 5717, 5743, 5749, 5857, 5861, 5953, 6007, 6037, 6043, 6047, 6073, 6121, 6133, 6203, 6221, 6257, 6277, 6301, 6311,
      6323, 6359, 6373, 6389, 6421, 6427, 6473, 6481, 6491, 6547, 6551, 6577, 6607, 6637, 6679, 6703, 6733, 6791, 6829, 6841, 6857, 6899,
      6917, 6971, 7013] : List ℕ).elem k ||
    ([1, 3] : List ℕ).any (fun c => (([433, 439, 461, 467, 479, 499, 557, 587, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 807, 809, 821,
      823, 859, 881, 883, 887, 919, 929, 937, 941, 971, 977, 991, 997, 1009, 1013, 1021, 1041, 1049, 1093, 1097, 1151, 1171,
      1181, 1193, 1223, 1227, 1237, 1249, 1257, 1277, 1279, 1283, 1289, 1293, 1307, 1319, 1327, 1329, 1361, 1367, 1399, 1427, 1439, 1451,
      1461, 1481, 1487, 1493, 1499, 1509, 1527, 1567, 1569, 1571, 1579, 1609, 1613, 1621, 1623, 1627, 1707, 1721, 1731, 1733, 1779, 1789,
      1803, 1821, 1839, 1857, 1871, 1949, 1973, 2017, 2027, 2029, 2069, 2081, 2099, 2103, 2153, 2157, 2199, 2217, 2221, 2239, 2243, 2269,
      2271, 2273, 2293, 2307, 2333, 2341, 2347, 2357, 2383, 2391, 2399, 2441, 2447, 2477, 2503, 2517, 2543, 2549, 2559, 2571, 2579, 2589,
      2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2733, 2741, 2753, 2819, 2841, 2851, 2901, 2903, 2939, 2953, 2957, 3037, 3061, 3067,
      3089, 3117, 3121, 3137, 3167, 3189, 3209, 3217, 3221, 3253, 3273, 3307, 3309, 3323, 3329, 3331, 3347, 3369, 3371, 3373, 3389, 3413,
      3449, 3489, 3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3687, 3691, 3709, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903,
      3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4143, 4157, 4177, 4259, 4287, 4327] : List ℕ) ++
      (([421, 449, 521, 617, 653, 709, 773, 877, 1153, 1201, 1291, 1409, 1483, 1511, 1523, 1531, 1559, 1601, 1667, 1669, 1699, 1713,
      1759, 1797, 1823] : List ℕ) ++
  ([1889, 1933, 1979, 1987, 2129, 2141, 2203, 2237, 2251, 2281, 2339, 2377, 2381, 2393, 2551, 2593, 2721, 2767, 2837, 2927, 2949, 2969,
      2999, 3093, 3169] : List ℕ) ++
  ([3187, 3191, 3203, 3261, 3361, 3407, 3457, 3533, 3547, 3671, 3677, 3727, 3917, 3963, 3967, 4099, 4111, 4201, 4229, 4269, 4271, 4273,
      4349, 4357, 4373] : List ℕ) ++
  ([4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663,
      4673, 4679, 4703] : List ℕ) ++
  ([4723, 4729, 4733, 4749, 4783, 4791, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4967, 4971, 5011, 5021, 5039, 5081,
      5091, 5113, 5147] : List ℕ) ++
  ([5167, 5169, 5197, 5209, 5259, 5279, 5303, 5309, 5331, 5333, 5349, 5361, 5381, 5387, 5393, 5399, 5407, 5433, 5437, 5441, 5493, 5501,
      5507, 5519, 5521] : List ℕ) ++
  ([5531, 5541, 5569, 5583, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5791, 5793, 5801, 5813, 5827, 5839, 5843,
      5849, 5851, 5853] : List ℕ) ++
  ([5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6101, 6113, 6151, 6163, 6173, 6189, 6197, 6199, 6247, 6263,
      6269, 6287, 6299] : List ℕ) ++
  ([6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6521, 6537, 6563, 6569, 6571, 6581, 6621, 6639, 6653, 6661, 6673, 6689,
      6691, 6709, 6737] : List ℕ) ++
  ([6761, 6793, 6801, 6803, 6823, 6861, 6863, 6871, 6883, 6911, 6947, 6949, 6961, 6967, 6991, 7001, 7019, 7053, 7113, 7167, 7233, 7311,
      7377, 7419, 7563] : List ℕ) ++
  ([7593, 7617, 7773, 7851, 7899, 7971, 8013, 8061, 8187, 8373, 8391, 8409, 8571, 8583, 8637, 8691, 8727, 8913, 9033, 9057, 9123, 9147,
      9489, 9543, 9687] : List ℕ) ++
  ([10029, 10299, 10401, 10407, 10497, 10581, 10821, 10839, 10851, 10869, 10911, 11199, 11217, 11301, 11541, 11667, 12009, 12063, 12171, 12273, 12381, 12387,
      12459, 12477, 12651] : List ℕ) ++
  ([12657, 12693, 12729, 12759, 12783, 12849, 12891, 13089, 13191, 13269, 13341, 13521, 13557, 13647, 13863, 13947, 14073, 14163, 14361, 14367, 14379, 14397,
      14493, 14583, 14709] : List ℕ) ++
  ([14793, 14907, 14961, 14979, 14997, 15069, 15261, 15321, 15693, 15699, 15819, 15843, 15969, 16041, 16053, 16251, 16257, 16293, 16437, 16671, 16773, 16869,
      17067, 17133, 17421] : List ℕ) ++
  ([17463, 17643, 17691, 17769, 17943, 17961, 18087, 18267, 18273, 18393, 18429, 18633, 18651, 18687, 18813, 19059, 19407, 19587, 19659, 19797, 19857, 19977,
      20103, 20157, 20289] : List ℕ) ++
  ([20337, 20343, 20481, 20499, 20607, 20721, 20877, 20931, 20949, 20991] : List ℕ))).elem (c * k))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem x55_v8 : (List.range' 4401 500).all (fun k => (List.range' 2 84).any (fun f => k % f == 0) ||
    ([401, 457, 463, 491, 547, 563, 643, 673, 691, 761, 811, 827, 829, 953, 1019, 1033, 1051, 1061, 1069, 1109, 1117, 1129,
      1187, 1213, 1217, 1231, 1259, 1297, 1303, 1373, 1433, 1447, 1453, 1459, 1543, 1607, 1619, 1637, 1663, 1693, 1709, 1741, 1747, 1801,
      1867, 1877, 1879, 1907, 1993, 1999, 2003, 2039, 2053, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2297, 2309, 2311, 2417,
      2423, 2467, 2557, 2621, 2659, 2663, 2677, 2683, 2713, 2731, 2749, 2777, 2789, 2801, 2833, 2843, 2887, 2917, 2963, 3001, 3023, 3079,
      3083, 3109, 3119, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3359, 3391, 3461, 3463, 3517, 3529, 3539, 3541, 3557, 3559, 3571,
      3697, 3701, 3719, 3779, 3793, 3797, 3823, 3833, 3851, 3853, 3907, 3911, 3931, 3943, 4093, 4133, 4211, 4241, 4289, 4337, 4339, 4457,
      4523, 4567, 4583, 4591, 4597, 4637, 4651, 4751, 4759, 4871, 4909, 4937, 4973, 5003, 5009, 5051, 5059, 5077, 5099, 5101, 5119, 5153,
      5171, 5179, 5189, 5227, 5237, 5261, 5297, 5413, 5443, 5449, 5471, 5477, 5483, 5503, 5527, 5563, 5573, 5581, 5639, 5641, 5653, 5657,
      5683, 5693, 5701, 5717, 5743, 5749, 5857, 5861, 5953, 6007, 6037, 6043, 6047, 6073, 6121, 6133, 6203, 6221, 6257, 6277, 6301, 6311,
      6323, 6359, 6373, 6389, 6421, 6427, 6473, 6481, 6491, 6547, 6551, 6577, 6607, 6637, 6679, 6703, 6733, 6791, 6829, 6841, 6857, 6899,
      6917, 6971, 7013] : List ℕ).elem k ||
    ([1, 3] : List ℕ).any (fun c => (([433, 439, 461, 467, 479, 499, 557, 587, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 807, 809, 821,
      823, 859, 881, 883, 887, 919, 929, 937, 941, 971, 977, 991, 997, 1009, 1013, 1021, 1041, 1049, 1093, 1097, 1151, 1171,
      1181, 1193, 1223, 1227, 1237, 1249, 1257, 1277, 1279, 1283, 1289, 1293, 1307, 1319, 1327, 1329, 1361, 1367, 1399, 1427, 1439, 1451,
      1461, 1481, 1487, 1493, 1499, 1509, 1527, 1567, 1569, 1571, 1579, 1609, 1613, 1621, 1623, 1627, 1707, 1721, 1731, 1733, 1779, 1789,
      1803, 1821, 1839, 1857, 1871, 1949, 1973, 2017, 2027, 2029, 2069, 2081, 2099, 2103, 2153, 2157, 2199, 2217, 2221, 2239, 2243, 2269,
      2271, 2273, 2293, 2307, 2333, 2341, 2347, 2357, 2383, 2391, 2399, 2441, 2447, 2477, 2503, 2517, 2543, 2549, 2559, 2571, 2579, 2589,
      2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2733, 2741, 2753, 2819, 2841, 2851, 2901, 2903, 2939, 2953, 2957, 3037, 3061, 3067,
      3089, 3117, 3121, 3137, 3167, 3189, 3209, 3217, 3221, 3253, 3273, 3307, 3309, 3323, 3329, 3331, 3347, 3369, 3371, 3373, 3389, 3413,
      3449, 3489, 3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3687, 3691, 3709, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903,
      3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4143, 4157, 4177, 4259, 4287, 4327] : List ℕ) ++
      (([421, 449, 521, 617, 653, 709, 773, 877, 1153, 1201, 1291, 1409, 1483, 1511, 1523, 1531, 1559, 1601, 1667, 1669, 1699, 1713,
      1759, 1797, 1823] : List ℕ) ++
  ([1889, 1933, 1979, 1987, 2129, 2141, 2203, 2237, 2251, 2281, 2339, 2377, 2381, 2393, 2551, 2593, 2721, 2767, 2837, 2927, 2949, 2969,
      2999, 3093, 3169] : List ℕ) ++
  ([3187, 3191, 3203, 3261, 3361, 3407, 3457, 3533, 3547, 3671, 3677, 3727, 3917, 3963, 3967, 4099, 4111, 4201, 4229, 4269, 4271, 4273,
      4349, 4357, 4373] : List ℕ) ++
  ([4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663,
      4673, 4679, 4703] : List ℕ) ++
  ([4723, 4729, 4733, 4749, 4783, 4791, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4967, 4971, 5011, 5021, 5039, 5081,
      5091, 5113, 5147] : List ℕ) ++
  ([5167, 5169, 5197, 5209, 5259, 5279, 5303, 5309, 5331, 5333, 5349, 5361, 5381, 5387, 5393, 5399, 5407, 5433, 5437, 5441, 5493, 5501,
      5507, 5519, 5521] : List ℕ) ++
  ([5531, 5541, 5569, 5583, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5791, 5793, 5801, 5813, 5827, 5839, 5843,
      5849, 5851, 5853] : List ℕ) ++
  ([5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6101, 6113, 6151, 6163, 6173, 6189, 6197, 6199, 6247, 6263,
      6269, 6287, 6299] : List ℕ) ++
  ([6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6521, 6537, 6563, 6569, 6571, 6581, 6621, 6639, 6653, 6661, 6673, 6689,
      6691, 6709, 6737] : List ℕ) ++
  ([6761, 6793, 6801, 6803, 6823, 6861, 6863, 6871, 6883, 6911, 6947, 6949, 6961, 6967, 6991, 7001, 7019, 7053, 7113, 7167, 7233, 7311,
      7377, 7419, 7563] : List ℕ) ++
  ([7593, 7617, 7773, 7851, 7899, 7971, 8013, 8061, 8187, 8373, 8391, 8409, 8571, 8583, 8637, 8691, 8727, 8913, 9033, 9057, 9123, 9147,
      9489, 9543, 9687] : List ℕ) ++
  ([10029, 10299, 10401, 10407, 10497, 10581, 10821, 10839, 10851, 10869, 10911, 11199, 11217, 11301, 11541, 11667, 12009, 12063, 12171, 12273, 12381, 12387,
      12459, 12477, 12651] : List ℕ) ++
  ([12657, 12693, 12729, 12759, 12783, 12849, 12891, 13089, 13191, 13269, 13341, 13521, 13557, 13647, 13863, 13947, 14073, 14163, 14361, 14367, 14379, 14397,
      14493, 14583, 14709] : List ℕ) ++
  ([14793, 14907, 14961, 14979, 14997, 15069, 15261, 15321, 15693, 15699, 15819, 15843, 15969, 16041, 16053, 16251, 16257, 16293, 16437, 16671, 16773, 16869,
      17067, 17133, 17421] : List ℕ) ++
  ([17463, 17643, 17691, 17769, 17943, 17961, 18087, 18267, 18273, 18393, 18429, 18633, 18651, 18687, 18813, 19059, 19407, 19587, 19659, 19797, 19857, 19977,
      20103, 20157, 20289] : List ℕ) ++
  ([20337, 20343, 20481, 20499, 20607, 20721, 20877, 20931, 20949, 20991] : List ℕ))).elem (c * k))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem x55_v9 : (List.range' 4901 500).all (fun k => (List.range' 2 84).any (fun f => k % f == 0) ||
    ([401, 457, 463, 491, 547, 563, 643, 673, 691, 761, 811, 827, 829, 953, 1019, 1033, 1051, 1061, 1069, 1109, 1117, 1129,
      1187, 1213, 1217, 1231, 1259, 1297, 1303, 1373, 1433, 1447, 1453, 1459, 1543, 1607, 1619, 1637, 1663, 1693, 1709, 1741, 1747, 1801,
      1867, 1877, 1879, 1907, 1993, 1999, 2003, 2039, 2053, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2297, 2309, 2311, 2417,
      2423, 2467, 2557, 2621, 2659, 2663, 2677, 2683, 2713, 2731, 2749, 2777, 2789, 2801, 2833, 2843, 2887, 2917, 2963, 3001, 3023, 3079,
      3083, 3109, 3119, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3359, 3391, 3461, 3463, 3517, 3529, 3539, 3541, 3557, 3559, 3571,
      3697, 3701, 3719, 3779, 3793, 3797, 3823, 3833, 3851, 3853, 3907, 3911, 3931, 3943, 4093, 4133, 4211, 4241, 4289, 4337, 4339, 4457,
      4523, 4567, 4583, 4591, 4597, 4637, 4651, 4751, 4759, 4871, 4909, 4937, 4973, 5003, 5009, 5051, 5059, 5077, 5099, 5101, 5119, 5153,
      5171, 5179, 5189, 5227, 5237, 5261, 5297, 5413, 5443, 5449, 5471, 5477, 5483, 5503, 5527, 5563, 5573, 5581, 5639, 5641, 5653, 5657,
      5683, 5693, 5701, 5717, 5743, 5749, 5857, 5861, 5953, 6007, 6037, 6043, 6047, 6073, 6121, 6133, 6203, 6221, 6257, 6277, 6301, 6311,
      6323, 6359, 6373, 6389, 6421, 6427, 6473, 6481, 6491, 6547, 6551, 6577, 6607, 6637, 6679, 6703, 6733, 6791, 6829, 6841, 6857, 6899,
      6917, 6971, 7013] : List ℕ).elem k ||
    ([1, 3] : List ℕ).any (fun c => (([433, 439, 461, 467, 479, 499, 557, 587, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 807, 809, 821,
      823, 859, 881, 883, 887, 919, 929, 937, 941, 971, 977, 991, 997, 1009, 1013, 1021, 1041, 1049, 1093, 1097, 1151, 1171,
      1181, 1193, 1223, 1227, 1237, 1249, 1257, 1277, 1279, 1283, 1289, 1293, 1307, 1319, 1327, 1329, 1361, 1367, 1399, 1427, 1439, 1451,
      1461, 1481, 1487, 1493, 1499, 1509, 1527, 1567, 1569, 1571, 1579, 1609, 1613, 1621, 1623, 1627, 1707, 1721, 1731, 1733, 1779, 1789,
      1803, 1821, 1839, 1857, 1871, 1949, 1973, 2017, 2027, 2029, 2069, 2081, 2099, 2103, 2153, 2157, 2199, 2217, 2221, 2239, 2243, 2269,
      2271, 2273, 2293, 2307, 2333, 2341, 2347, 2357, 2383, 2391, 2399, 2441, 2447, 2477, 2503, 2517, 2543, 2549, 2559, 2571, 2579, 2589,
      2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2733, 2741, 2753, 2819, 2841, 2851, 2901, 2903, 2939, 2953, 2957, 3037, 3061, 3067,
      3089, 3117, 3121, 3137, 3167, 3189, 3209, 3217, 3221, 3253, 3273, 3307, 3309, 3323, 3329, 3331, 3347, 3369, 3371, 3373, 3389, 3413,
      3449, 3489, 3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3687, 3691, 3709, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903,
      3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4143, 4157, 4177, 4259, 4287, 4327] : List ℕ) ++
      (([421, 449, 521, 617, 653, 709, 773, 877, 1153, 1201, 1291, 1409, 1483, 1511, 1523, 1531, 1559, 1601, 1667, 1669, 1699, 1713,
      1759, 1797, 1823] : List ℕ) ++
  ([1889, 1933, 1979, 1987, 2129, 2141, 2203, 2237, 2251, 2281, 2339, 2377, 2381, 2393, 2551, 2593, 2721, 2767, 2837, 2927, 2949, 2969,
      2999, 3093, 3169] : List ℕ) ++
  ([3187, 3191, 3203, 3261, 3361, 3407, 3457, 3533, 3547, 3671, 3677, 3727, 3917, 3963, 3967, 4099, 4111, 4201, 4229, 4269, 4271, 4273,
      4349, 4357, 4373] : List ℕ) ++
  ([4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663,
      4673, 4679, 4703] : List ℕ) ++
  ([4723, 4729, 4733, 4749, 4783, 4791, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4967, 4971, 5011, 5021, 5039, 5081,
      5091, 5113, 5147] : List ℕ) ++
  ([5167, 5169, 5197, 5209, 5259, 5279, 5303, 5309, 5331, 5333, 5349, 5361, 5381, 5387, 5393, 5399, 5407, 5433, 5437, 5441, 5493, 5501,
      5507, 5519, 5521] : List ℕ) ++
  ([5531, 5541, 5569, 5583, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5791, 5793, 5801, 5813, 5827, 5839, 5843,
      5849, 5851, 5853] : List ℕ) ++
  ([5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6101, 6113, 6151, 6163, 6173, 6189, 6197, 6199, 6247, 6263,
      6269, 6287, 6299] : List ℕ) ++
  ([6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6521, 6537, 6563, 6569, 6571, 6581, 6621, 6639, 6653, 6661, 6673, 6689,
      6691, 6709, 6737] : List ℕ) ++
  ([6761, 6793, 6801, 6803, 6823, 6861, 6863, 6871, 6883, 6911, 6947, 6949, 6961, 6967, 6991, 7001, 7019, 7053, 7113, 7167, 7233, 7311,
      7377, 7419, 7563] : List ℕ) ++
  ([7593, 7617, 7773, 7851, 7899, 7971, 8013, 8061, 8187, 8373, 8391, 8409, 8571, 8583, 8637, 8691, 8727, 8913, 9033, 9057, 9123, 9147,
      9489, 9543, 9687] : List ℕ) ++
  ([10029, 10299, 10401, 10407, 10497, 10581, 10821, 10839, 10851, 10869, 10911, 11199, 11217, 11301, 11541, 11667, 12009, 12063, 12171, 12273, 12381, 12387,
      12459, 12477, 12651] : List ℕ) ++
  ([12657, 12693, 12729, 12759, 12783, 12849, 12891, 13089, 13191, 13269, 13341, 13521, 13557, 13647, 13863, 13947, 14073, 14163, 14361, 14367, 14379, 14397,
      14493, 14583, 14709] : List ℕ) ++
  ([14793, 14907, 14961, 14979, 14997, 15069, 15261, 15321, 15693, 15699, 15819, 15843, 15969, 16041, 16053, 16251, 16257, 16293, 16437, 16671, 16773, 16869,
      17067, 17133, 17421] : List ℕ) ++
  ([17463, 17643, 17691, 17769, 17943, 17961, 18087, 18267, 18273, 18393, 18429, 18633, 18651, 18687, 18813, 19059, 19407, 19587, 19659, 19797, 19857, 19977,
      20103, 20157, 20289] : List ℕ) ++
  ([20337, 20343, 20481, 20499, 20607, 20721, 20877, 20931, 20949, 20991] : List ℕ))).elem (c * k))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem x55_v10 : (List.range' 5401 500).all (fun k => (List.range' 2 84).any (fun f => k % f == 0) ||
    ([401, 457, 463, 491, 547, 563, 643, 673, 691, 761, 811, 827, 829, 953, 1019, 1033, 1051, 1061, 1069, 1109, 1117, 1129,
      1187, 1213, 1217, 1231, 1259, 1297, 1303, 1373, 1433, 1447, 1453, 1459, 1543, 1607, 1619, 1637, 1663, 1693, 1709, 1741, 1747, 1801,
      1867, 1877, 1879, 1907, 1993, 1999, 2003, 2039, 2053, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2297, 2309, 2311, 2417,
      2423, 2467, 2557, 2621, 2659, 2663, 2677, 2683, 2713, 2731, 2749, 2777, 2789, 2801, 2833, 2843, 2887, 2917, 2963, 3001, 3023, 3079,
      3083, 3109, 3119, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3359, 3391, 3461, 3463, 3517, 3529, 3539, 3541, 3557, 3559, 3571,
      3697, 3701, 3719, 3779, 3793, 3797, 3823, 3833, 3851, 3853, 3907, 3911, 3931, 3943, 4093, 4133, 4211, 4241, 4289, 4337, 4339, 4457,
      4523, 4567, 4583, 4591, 4597, 4637, 4651, 4751, 4759, 4871, 4909, 4937, 4973, 5003, 5009, 5051, 5059, 5077, 5099, 5101, 5119, 5153,
      5171, 5179, 5189, 5227, 5237, 5261, 5297, 5413, 5443, 5449, 5471, 5477, 5483, 5503, 5527, 5563, 5573, 5581, 5639, 5641, 5653, 5657,
      5683, 5693, 5701, 5717, 5743, 5749, 5857, 5861, 5953, 6007, 6037, 6043, 6047, 6073, 6121, 6133, 6203, 6221, 6257, 6277, 6301, 6311,
      6323, 6359, 6373, 6389, 6421, 6427, 6473, 6481, 6491, 6547, 6551, 6577, 6607, 6637, 6679, 6703, 6733, 6791, 6829, 6841, 6857, 6899,
      6917, 6971, 7013] : List ℕ).elem k ||
    ([1, 3] : List ℕ).any (fun c => (([433, 439, 461, 467, 479, 499, 557, 587, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 807, 809, 821,
      823, 859, 881, 883, 887, 919, 929, 937, 941, 971, 977, 991, 997, 1009, 1013, 1021, 1041, 1049, 1093, 1097, 1151, 1171,
      1181, 1193, 1223, 1227, 1237, 1249, 1257, 1277, 1279, 1283, 1289, 1293, 1307, 1319, 1327, 1329, 1361, 1367, 1399, 1427, 1439, 1451,
      1461, 1481, 1487, 1493, 1499, 1509, 1527, 1567, 1569, 1571, 1579, 1609, 1613, 1621, 1623, 1627, 1707, 1721, 1731, 1733, 1779, 1789,
      1803, 1821, 1839, 1857, 1871, 1949, 1973, 2017, 2027, 2029, 2069, 2081, 2099, 2103, 2153, 2157, 2199, 2217, 2221, 2239, 2243, 2269,
      2271, 2273, 2293, 2307, 2333, 2341, 2347, 2357, 2383, 2391, 2399, 2441, 2447, 2477, 2503, 2517, 2543, 2549, 2559, 2571, 2579, 2589,
      2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2733, 2741, 2753, 2819, 2841, 2851, 2901, 2903, 2939, 2953, 2957, 3037, 3061, 3067,
      3089, 3117, 3121, 3137, 3167, 3189, 3209, 3217, 3221, 3253, 3273, 3307, 3309, 3323, 3329, 3331, 3347, 3369, 3371, 3373, 3389, 3413,
      3449, 3489, 3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3687, 3691, 3709, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903,
      3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4143, 4157, 4177, 4259, 4287, 4327] : List ℕ) ++
      (([421, 449, 521, 617, 653, 709, 773, 877, 1153, 1201, 1291, 1409, 1483, 1511, 1523, 1531, 1559, 1601, 1667, 1669, 1699, 1713,
      1759, 1797, 1823] : List ℕ) ++
  ([1889, 1933, 1979, 1987, 2129, 2141, 2203, 2237, 2251, 2281, 2339, 2377, 2381, 2393, 2551, 2593, 2721, 2767, 2837, 2927, 2949, 2969,
      2999, 3093, 3169] : List ℕ) ++
  ([3187, 3191, 3203, 3261, 3361, 3407, 3457, 3533, 3547, 3671, 3677, 3727, 3917, 3963, 3967, 4099, 4111, 4201, 4229, 4269, 4271, 4273,
      4349, 4357, 4373] : List ℕ) ++
  ([4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663,
      4673, 4679, 4703] : List ℕ) ++
  ([4723, 4729, 4733, 4749, 4783, 4791, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4967, 4971, 5011, 5021, 5039, 5081,
      5091, 5113, 5147] : List ℕ) ++
  ([5167, 5169, 5197, 5209, 5259, 5279, 5303, 5309, 5331, 5333, 5349, 5361, 5381, 5387, 5393, 5399, 5407, 5433, 5437, 5441, 5493, 5501,
      5507, 5519, 5521] : List ℕ) ++
  ([5531, 5541, 5569, 5583, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5791, 5793, 5801, 5813, 5827, 5839, 5843,
      5849, 5851, 5853] : List ℕ) ++
  ([5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6101, 6113, 6151, 6163, 6173, 6189, 6197, 6199, 6247, 6263,
      6269, 6287, 6299] : List ℕ) ++
  ([6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6521, 6537, 6563, 6569, 6571, 6581, 6621, 6639, 6653, 6661, 6673, 6689,
      6691, 6709, 6737] : List ℕ) ++
  ([6761, 6793, 6801, 6803, 6823, 6861, 6863, 6871, 6883, 6911, 6947, 6949, 6961, 6967, 6991, 7001, 7019, 7053, 7113, 7167, 7233, 7311,
      7377, 7419, 7563] : List ℕ) ++
  ([7593, 7617, 7773, 7851, 7899, 7971, 8013, 8061, 8187, 8373, 8391, 8409, 8571, 8583, 8637, 8691, 8727, 8913, 9033, 9057, 9123, 9147,
      9489, 9543, 9687] : List ℕ) ++
  ([10029, 10299, 10401, 10407, 10497, 10581, 10821, 10839, 10851, 10869, 10911, 11199, 11217, 11301, 11541, 11667, 12009, 12063, 12171, 12273, 12381, 12387,
      12459, 12477, 12651] : List ℕ) ++
  ([12657, 12693, 12729, 12759, 12783, 12849, 12891, 13089, 13191, 13269, 13341, 13521, 13557, 13647, 13863, 13947, 14073, 14163, 14361, 14367, 14379, 14397,
      14493, 14583, 14709] : List ℕ) ++
  ([14793, 14907, 14961, 14979, 14997, 15069, 15261, 15321, 15693, 15699, 15819, 15843, 15969, 16041, 16053, 16251, 16257, 16293, 16437, 16671, 16773, 16869,
      17067, 17133, 17421] : List ℕ) ++
  ([17463, 17643, 17691, 17769, 17943, 17961, 18087, 18267, 18273, 18393, 18429, 18633, 18651, 18687, 18813, 19059, 19407, 19587, 19659, 19797, 19857, 19977,
      20103, 20157, 20289] : List ℕ) ++
  ([20337, 20343, 20481, 20499, 20607, 20721, 20877, 20931, 20949, 20991] : List ℕ))).elem (c * k))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem x55_v11 : (List.range' 5901 500).all (fun k => (List.range' 2 84).any (fun f => k % f == 0) ||
    ([401, 457, 463, 491, 547, 563, 643, 673, 691, 761, 811, 827, 829, 953, 1019, 1033, 1051, 1061, 1069, 1109, 1117, 1129,
      1187, 1213, 1217, 1231, 1259, 1297, 1303, 1373, 1433, 1447, 1453, 1459, 1543, 1607, 1619, 1637, 1663, 1693, 1709, 1741, 1747, 1801,
      1867, 1877, 1879, 1907, 1993, 1999, 2003, 2039, 2053, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2297, 2309, 2311, 2417,
      2423, 2467, 2557, 2621, 2659, 2663, 2677, 2683, 2713, 2731, 2749, 2777, 2789, 2801, 2833, 2843, 2887, 2917, 2963, 3001, 3023, 3079,
      3083, 3109, 3119, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3359, 3391, 3461, 3463, 3517, 3529, 3539, 3541, 3557, 3559, 3571,
      3697, 3701, 3719, 3779, 3793, 3797, 3823, 3833, 3851, 3853, 3907, 3911, 3931, 3943, 4093, 4133, 4211, 4241, 4289, 4337, 4339, 4457,
      4523, 4567, 4583, 4591, 4597, 4637, 4651, 4751, 4759, 4871, 4909, 4937, 4973, 5003, 5009, 5051, 5059, 5077, 5099, 5101, 5119, 5153,
      5171, 5179, 5189, 5227, 5237, 5261, 5297, 5413, 5443, 5449, 5471, 5477, 5483, 5503, 5527, 5563, 5573, 5581, 5639, 5641, 5653, 5657,
      5683, 5693, 5701, 5717, 5743, 5749, 5857, 5861, 5953, 6007, 6037, 6043, 6047, 6073, 6121, 6133, 6203, 6221, 6257, 6277, 6301, 6311,
      6323, 6359, 6373, 6389, 6421, 6427, 6473, 6481, 6491, 6547, 6551, 6577, 6607, 6637, 6679, 6703, 6733, 6791, 6829, 6841, 6857, 6899,
      6917, 6971, 7013] : List ℕ).elem k ||
    ([1, 3] : List ℕ).any (fun c => (([433, 439, 461, 467, 479, 499, 557, 587, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 807, 809, 821,
      823, 859, 881, 883, 887, 919, 929, 937, 941, 971, 977, 991, 997, 1009, 1013, 1021, 1041, 1049, 1093, 1097, 1151, 1171,
      1181, 1193, 1223, 1227, 1237, 1249, 1257, 1277, 1279, 1283, 1289, 1293, 1307, 1319, 1327, 1329, 1361, 1367, 1399, 1427, 1439, 1451,
      1461, 1481, 1487, 1493, 1499, 1509, 1527, 1567, 1569, 1571, 1579, 1609, 1613, 1621, 1623, 1627, 1707, 1721, 1731, 1733, 1779, 1789,
      1803, 1821, 1839, 1857, 1871, 1949, 1973, 2017, 2027, 2029, 2069, 2081, 2099, 2103, 2153, 2157, 2199, 2217, 2221, 2239, 2243, 2269,
      2271, 2273, 2293, 2307, 2333, 2341, 2347, 2357, 2383, 2391, 2399, 2441, 2447, 2477, 2503, 2517, 2543, 2549, 2559, 2571, 2579, 2589,
      2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2733, 2741, 2753, 2819, 2841, 2851, 2901, 2903, 2939, 2953, 2957, 3037, 3061, 3067,
      3089, 3117, 3121, 3137, 3167, 3189, 3209, 3217, 3221, 3253, 3273, 3307, 3309, 3323, 3329, 3331, 3347, 3369, 3371, 3373, 3389, 3413,
      3449, 3489, 3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3687, 3691, 3709, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903,
      3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4143, 4157, 4177, 4259, 4287, 4327] : List ℕ) ++
      (([421, 449, 521, 617, 653, 709, 773, 877, 1153, 1201, 1291, 1409, 1483, 1511, 1523, 1531, 1559, 1601, 1667, 1669, 1699, 1713,
      1759, 1797, 1823] : List ℕ) ++
  ([1889, 1933, 1979, 1987, 2129, 2141, 2203, 2237, 2251, 2281, 2339, 2377, 2381, 2393, 2551, 2593, 2721, 2767, 2837, 2927, 2949, 2969,
      2999, 3093, 3169] : List ℕ) ++
  ([3187, 3191, 3203, 3261, 3361, 3407, 3457, 3533, 3547, 3671, 3677, 3727, 3917, 3963, 3967, 4099, 4111, 4201, 4229, 4269, 4271, 4273,
      4349, 4357, 4373] : List ℕ) ++
  ([4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663,
      4673, 4679, 4703] : List ℕ) ++
  ([4723, 4729, 4733, 4749, 4783, 4791, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4967, 4971, 5011, 5021, 5039, 5081,
      5091, 5113, 5147] : List ℕ) ++
  ([5167, 5169, 5197, 5209, 5259, 5279, 5303, 5309, 5331, 5333, 5349, 5361, 5381, 5387, 5393, 5399, 5407, 5433, 5437, 5441, 5493, 5501,
      5507, 5519, 5521] : List ℕ) ++
  ([5531, 5541, 5569, 5583, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5791, 5793, 5801, 5813, 5827, 5839, 5843,
      5849, 5851, 5853] : List ℕ) ++
  ([5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6101, 6113, 6151, 6163, 6173, 6189, 6197, 6199, 6247, 6263,
      6269, 6287, 6299] : List ℕ) ++
  ([6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6521, 6537, 6563, 6569, 6571, 6581, 6621, 6639, 6653, 6661, 6673, 6689,
      6691, 6709, 6737] : List ℕ) ++
  ([6761, 6793, 6801, 6803, 6823, 6861, 6863, 6871, 6883, 6911, 6947, 6949, 6961, 6967, 6991, 7001, 7019, 7053, 7113, 7167, 7233, 7311,
      7377, 7419, 7563] : List ℕ) ++
  ([7593, 7617, 7773, 7851, 7899, 7971, 8013, 8061, 8187, 8373, 8391, 8409, 8571, 8583, 8637, 8691, 8727, 8913, 9033, 9057, 9123, 9147,
      9489, 9543, 9687] : List ℕ) ++
  ([10029, 10299, 10401, 10407, 10497, 10581, 10821, 10839, 10851, 10869, 10911, 11199, 11217, 11301, 11541, 11667, 12009, 12063, 12171, 12273, 12381, 12387,
      12459, 12477, 12651] : List ℕ) ++
  ([12657, 12693, 12729, 12759, 12783, 12849, 12891, 13089, 13191, 13269, 13341, 13521, 13557, 13647, 13863, 13947, 14073, 14163, 14361, 14367, 14379, 14397,
      14493, 14583, 14709] : List ℕ) ++
  ([14793, 14907, 14961, 14979, 14997, 15069, 15261, 15321, 15693, 15699, 15819, 15843, 15969, 16041, 16053, 16251, 16257, 16293, 16437, 16671, 16773, 16869,
      17067, 17133, 17421] : List ℕ) ++
  ([17463, 17643, 17691, 17769, 17943, 17961, 18087, 18267, 18273, 18393, 18429, 18633, 18651, 18687, 18813, 19059, 19407, 19587, 19659, 19797, 19857, 19977,
      20103, 20157, 20289] : List ℕ) ++
  ([20337, 20343, 20481, 20499, 20607, 20721, 20877, 20931, 20949, 20991] : List ℕ))).elem (c * k))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem x55_v12 : (List.range' 6401 500).all (fun k => (List.range' 2 84).any (fun f => k % f == 0) ||
    ([401, 457, 463, 491, 547, 563, 643, 673, 691, 761, 811, 827, 829, 953, 1019, 1033, 1051, 1061, 1069, 1109, 1117, 1129,
      1187, 1213, 1217, 1231, 1259, 1297, 1303, 1373, 1433, 1447, 1453, 1459, 1543, 1607, 1619, 1637, 1663, 1693, 1709, 1741, 1747, 1801,
      1867, 1877, 1879, 1907, 1993, 1999, 2003, 2039, 2053, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2297, 2309, 2311, 2417,
      2423, 2467, 2557, 2621, 2659, 2663, 2677, 2683, 2713, 2731, 2749, 2777, 2789, 2801, 2833, 2843, 2887, 2917, 2963, 3001, 3023, 3079,
      3083, 3109, 3119, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3359, 3391, 3461, 3463, 3517, 3529, 3539, 3541, 3557, 3559, 3571,
      3697, 3701, 3719, 3779, 3793, 3797, 3823, 3833, 3851, 3853, 3907, 3911, 3931, 3943, 4093, 4133, 4211, 4241, 4289, 4337, 4339, 4457,
      4523, 4567, 4583, 4591, 4597, 4637, 4651, 4751, 4759, 4871, 4909, 4937, 4973, 5003, 5009, 5051, 5059, 5077, 5099, 5101, 5119, 5153,
      5171, 5179, 5189, 5227, 5237, 5261, 5297, 5413, 5443, 5449, 5471, 5477, 5483, 5503, 5527, 5563, 5573, 5581, 5639, 5641, 5653, 5657,
      5683, 5693, 5701, 5717, 5743, 5749, 5857, 5861, 5953, 6007, 6037, 6043, 6047, 6073, 6121, 6133, 6203, 6221, 6257, 6277, 6301, 6311,
      6323, 6359, 6373, 6389, 6421, 6427, 6473, 6481, 6491, 6547, 6551, 6577, 6607, 6637, 6679, 6703, 6733, 6791, 6829, 6841, 6857, 6899,
      6917, 6971, 7013] : List ℕ).elem k ||
    ([1, 3] : List ℕ).any (fun c => (([433, 439, 461, 467, 479, 499, 557, 587, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 807, 809, 821,
      823, 859, 881, 883, 887, 919, 929, 937, 941, 971, 977, 991, 997, 1009, 1013, 1021, 1041, 1049, 1093, 1097, 1151, 1171,
      1181, 1193, 1223, 1227, 1237, 1249, 1257, 1277, 1279, 1283, 1289, 1293, 1307, 1319, 1327, 1329, 1361, 1367, 1399, 1427, 1439, 1451,
      1461, 1481, 1487, 1493, 1499, 1509, 1527, 1567, 1569, 1571, 1579, 1609, 1613, 1621, 1623, 1627, 1707, 1721, 1731, 1733, 1779, 1789,
      1803, 1821, 1839, 1857, 1871, 1949, 1973, 2017, 2027, 2029, 2069, 2081, 2099, 2103, 2153, 2157, 2199, 2217, 2221, 2239, 2243, 2269,
      2271, 2273, 2293, 2307, 2333, 2341, 2347, 2357, 2383, 2391, 2399, 2441, 2447, 2477, 2503, 2517, 2543, 2549, 2559, 2571, 2579, 2589,
      2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2733, 2741, 2753, 2819, 2841, 2851, 2901, 2903, 2939, 2953, 2957, 3037, 3061, 3067,
      3089, 3117, 3121, 3137, 3167, 3189, 3209, 3217, 3221, 3253, 3273, 3307, 3309, 3323, 3329, 3331, 3347, 3369, 3371, 3373, 3389, 3413,
      3449, 3489, 3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3687, 3691, 3709, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903,
      3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4143, 4157, 4177, 4259, 4287, 4327] : List ℕ) ++
      (([421, 449, 521, 617, 653, 709, 773, 877, 1153, 1201, 1291, 1409, 1483, 1511, 1523, 1531, 1559, 1601, 1667, 1669, 1699, 1713,
      1759, 1797, 1823] : List ℕ) ++
  ([1889, 1933, 1979, 1987, 2129, 2141, 2203, 2237, 2251, 2281, 2339, 2377, 2381, 2393, 2551, 2593, 2721, 2767, 2837, 2927, 2949, 2969,
      2999, 3093, 3169] : List ℕ) ++
  ([3187, 3191, 3203, 3261, 3361, 3407, 3457, 3533, 3547, 3671, 3677, 3727, 3917, 3963, 3967, 4099, 4111, 4201, 4229, 4269, 4271, 4273,
      4349, 4357, 4373] : List ℕ) ++
  ([4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663,
      4673, 4679, 4703] : List ℕ) ++
  ([4723, 4729, 4733, 4749, 4783, 4791, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4967, 4971, 5011, 5021, 5039, 5081,
      5091, 5113, 5147] : List ℕ) ++
  ([5167, 5169, 5197, 5209, 5259, 5279, 5303, 5309, 5331, 5333, 5349, 5361, 5381, 5387, 5393, 5399, 5407, 5433, 5437, 5441, 5493, 5501,
      5507, 5519, 5521] : List ℕ) ++
  ([5531, 5541, 5569, 5583, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5791, 5793, 5801, 5813, 5827, 5839, 5843,
      5849, 5851, 5853] : List ℕ) ++
  ([5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6101, 6113, 6151, 6163, 6173, 6189, 6197, 6199, 6247, 6263,
      6269, 6287, 6299] : List ℕ) ++
  ([6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6521, 6537, 6563, 6569, 6571, 6581, 6621, 6639, 6653, 6661, 6673, 6689,
      6691, 6709, 6737] : List ℕ) ++
  ([6761, 6793, 6801, 6803, 6823, 6861, 6863, 6871, 6883, 6911, 6947, 6949, 6961, 6967, 6991, 7001, 7019, 7053, 7113, 7167, 7233, 7311,
      7377, 7419, 7563] : List ℕ) ++
  ([7593, 7617, 7773, 7851, 7899, 7971, 8013, 8061, 8187, 8373, 8391, 8409, 8571, 8583, 8637, 8691, 8727, 8913, 9033, 9057, 9123, 9147,
      9489, 9543, 9687] : List ℕ) ++
  ([10029, 10299, 10401, 10407, 10497, 10581, 10821, 10839, 10851, 10869, 10911, 11199, 11217, 11301, 11541, 11667, 12009, 12063, 12171, 12273, 12381, 12387,
      12459, 12477, 12651] : List ℕ) ++
  ([12657, 12693, 12729, 12759, 12783, 12849, 12891, 13089, 13191, 13269, 13341, 13521, 13557, 13647, 13863, 13947, 14073, 14163, 14361, 14367, 14379, 14397,
      14493, 14583, 14709] : List ℕ) ++
  ([14793, 14907, 14961, 14979, 14997, 15069, 15261, 15321, 15693, 15699, 15819, 15843, 15969, 16041, 16053, 16251, 16257, 16293, 16437, 16671, 16773, 16869,
      17067, 17133, 17421] : List ℕ) ++
  ([17463, 17643, 17691, 17769, 17943, 17961, 18087, 18267, 18273, 18393, 18429, 18633, 18651, 18687, 18813, 19059, 19407, 19587, 19659, 19797, 19857, 19977,
      20103, 20157, 20289] : List ℕ) ++
  ([20337, 20343, 20481, 20499, 20607, 20721, 20877, 20931, 20949, 20991] : List ℕ))).elem (c * k))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem x55_v13 : (List.range' 6901 126).all (fun k => (List.range' 2 84).any (fun f => k % f == 0) ||
    ([401, 457, 463, 491, 547, 563, 643, 673, 691, 761, 811, 827, 829, 953, 1019, 1033, 1051, 1061, 1069, 1109, 1117, 1129,
      1187, 1213, 1217, 1231, 1259, 1297, 1303, 1373, 1433, 1447, 1453, 1459, 1543, 1607, 1619, 1637, 1663, 1693, 1709, 1741, 1747, 1801,
      1867, 1877, 1879, 1907, 1993, 1999, 2003, 2039, 2053, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2297, 2309, 2311, 2417,
      2423, 2467, 2557, 2621, 2659, 2663, 2677, 2683, 2713, 2731, 2749, 2777, 2789, 2801, 2833, 2843, 2887, 2917, 2963, 3001, 3023, 3079,
      3083, 3109, 3119, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3359, 3391, 3461, 3463, 3517, 3529, 3539, 3541, 3557, 3559, 3571,
      3697, 3701, 3719, 3779, 3793, 3797, 3823, 3833, 3851, 3853, 3907, 3911, 3931, 3943, 4093, 4133, 4211, 4241, 4289, 4337, 4339, 4457,
      4523, 4567, 4583, 4591, 4597, 4637, 4651, 4751, 4759, 4871, 4909, 4937, 4973, 5003, 5009, 5051, 5059, 5077, 5099, 5101, 5119, 5153,
      5171, 5179, 5189, 5227, 5237, 5261, 5297, 5413, 5443, 5449, 5471, 5477, 5483, 5503, 5527, 5563, 5573, 5581, 5639, 5641, 5653, 5657,
      5683, 5693, 5701, 5717, 5743, 5749, 5857, 5861, 5953, 6007, 6037, 6043, 6047, 6073, 6121, 6133, 6203, 6221, 6257, 6277, 6301, 6311,
      6323, 6359, 6373, 6389, 6421, 6427, 6473, 6481, 6491, 6547, 6551, 6577, 6607, 6637, 6679, 6703, 6733, 6791, 6829, 6841, 6857, 6899,
      6917, 6971, 7013] : List ℕ).elem k ||
    ([1, 3] : List ℕ).any (fun c => (([433, 439, 461, 467, 479, 499, 557, 587, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 807, 809, 821,
      823, 859, 881, 883, 887, 919, 929, 937, 941, 971, 977, 991, 997, 1009, 1013, 1021, 1041, 1049, 1093, 1097, 1151, 1171,
      1181, 1193, 1223, 1227, 1237, 1249, 1257, 1277, 1279, 1283, 1289, 1293, 1307, 1319, 1327, 1329, 1361, 1367, 1399, 1427, 1439, 1451,
      1461, 1481, 1487, 1493, 1499, 1509, 1527, 1567, 1569, 1571, 1579, 1609, 1613, 1621, 1623, 1627, 1707, 1721, 1731, 1733, 1779, 1789,
      1803, 1821, 1839, 1857, 1871, 1949, 1973, 2017, 2027, 2029, 2069, 2081, 2099, 2103, 2153, 2157, 2199, 2217, 2221, 2239, 2243, 2269,
      2271, 2273, 2293, 2307, 2333, 2341, 2347, 2357, 2383, 2391, 2399, 2441, 2447, 2477, 2503, 2517, 2543, 2549, 2559, 2571, 2579, 2589,
      2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2733, 2741, 2753, 2819, 2841, 2851, 2901, 2903, 2939, 2953, 2957, 3037, 3061, 3067,
      3089, 3117, 3121, 3137, 3167, 3189, 3209, 3217, 3221, 3253, 3273, 3307, 3309, 3323, 3329, 3331, 3347, 3369, 3371, 3373, 3389, 3413,
      3449, 3489, 3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3687, 3691, 3709, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903,
      3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4143, 4157, 4177, 4259, 4287, 4327] : List ℕ) ++
      (([421, 449, 521, 617, 653, 709, 773, 877, 1153, 1201, 1291, 1409, 1483, 1511, 1523, 1531, 1559, 1601, 1667, 1669, 1699, 1713,
      1759, 1797, 1823] : List ℕ) ++
  ([1889, 1933, 1979, 1987, 2129, 2141, 2203, 2237, 2251, 2281, 2339, 2377, 2381, 2393, 2551, 2593, 2721, 2767, 2837, 2927, 2949, 2969,
      2999, 3093, 3169] : List ℕ) ++
  ([3187, 3191, 3203, 3261, 3361, 3407, 3457, 3533, 3547, 3671, 3677, 3727, 3917, 3963, 3967, 4099, 4111, 4201, 4229, 4269, 4271, 4273,
      4349, 4357, 4373] : List ℕ) ++
  ([4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663,
      4673, 4679, 4703] : List ℕ) ++
  ([4723, 4729, 4733, 4749, 4783, 4791, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4967, 4971, 5011, 5021, 5039, 5081,
      5091, 5113, 5147] : List ℕ) ++
  ([5167, 5169, 5197, 5209, 5259, 5279, 5303, 5309, 5331, 5333, 5349, 5361, 5381, 5387, 5393, 5399, 5407, 5433, 5437, 5441, 5493, 5501,
      5507, 5519, 5521] : List ℕ) ++
  ([5531, 5541, 5569, 5583, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5791, 5793, 5801, 5813, 5827, 5839, 5843,
      5849, 5851, 5853] : List ℕ) ++
  ([5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6101, 6113, 6151, 6163, 6173, 6189, 6197, 6199, 6247, 6263,
      6269, 6287, 6299] : List ℕ) ++
  ([6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6521, 6537, 6563, 6569, 6571, 6581, 6621, 6639, 6653, 6661, 6673, 6689,
      6691, 6709, 6737] : List ℕ) ++
  ([6761, 6793, 6801, 6803, 6823, 6861, 6863, 6871, 6883, 6911, 6947, 6949, 6961, 6967, 6991, 7001, 7019, 7053, 7113, 7167, 7233, 7311,
      7377, 7419, 7563] : List ℕ) ++
  ([7593, 7617, 7773, 7851, 7899, 7971, 8013, 8061, 8187, 8373, 8391, 8409, 8571, 8583, 8637, 8691, 8727, 8913, 9033, 9057, 9123, 9147,
      9489, 9543, 9687] : List ℕ) ++
  ([10029, 10299, 10401, 10407, 10497, 10581, 10821, 10839, 10851, 10869, 10911, 11199, 11217, 11301, 11541, 11667, 12009, 12063, 12171, 12273, 12381, 12387,
      12459, 12477, 12651] : List ℕ) ++
  ([12657, 12693, 12729, 12759, 12783, 12849, 12891, 13089, 13191, 13269, 13341, 13521, 13557, 13647, 13863, 13947, 14073, 14163, 14361, 14367, 14379, 14397,
      14493, 14583, 14709] : List ℕ) ++
  ([14793, 14907, 14961, 14979, 14997, 15069, 15261, 15321, 15693, 15699, 15819, 15843, 15969, 16041, 16053, 16251, 16257, 16293, 16437, 16671, 16773, 16869,
      17067, 17133, 17421] : List ℕ) ++
  ([17463, 17643, 17691, 17769, 17943, 17961, 18087, 18267, 18273, 18393, 18429, 18633, 18651, 18687, 18813, 19059, 19407, 19587, 19659, 19797, 19857, 19977,
      20103, 20157, 20289] : List ℕ) ++
  ([20337, 20343, 20481, 20499, 20607, 20721, 20877, 20931, 20949, 20991] : List ℕ))).elem (c * k))) = true := by decide +kernel

-- Section 3. The step.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he hodd b3 hb b5 h3 hf => ?_⟩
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
  have t1 := x55_sieve hP h3P E
  rw [ha] at t1
  have hPP : ∀ d ∈ ([433, 439, 461, 467, 479, 499, 557, 587, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 807, 809, 821,
      823, 859, 881, 883, 887, 919, 929, 937, 941, 971, 977, 991, 997, 1009, 1013, 1021, 1041, 1049, 1093, 1097, 1151, 1171,
      1181, 1193, 1223, 1227, 1237, 1249, 1257, 1277, 1279, 1283, 1289, 1293, 1307, 1319, 1327, 1329, 1361, 1367, 1399, 1427, 1439, 1451,
      1461, 1481, 1487, 1493, 1499, 1509, 1527, 1567, 1569, 1571, 1579, 1609, 1613, 1621, 1623, 1627, 1707, 1721, 1731, 1733, 1779, 1789,
      1803, 1821, 1839, 1857, 1871, 1949, 1973, 2017, 2027, 2029, 2069, 2081, 2099, 2103, 2153, 2157, 2199, 2217, 2221, 2239, 2243, 2269,
      2271, 2273, 2293, 2307, 2333, 2341, 2347, 2357, 2383, 2391, 2399, 2441, 2447, 2477, 2503, 2517, 2543, 2549, 2559, 2571, 2579, 2589,
      2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2733, 2741, 2753, 2819, 2841, 2851, 2901, 2903, 2939, 2953, 2957, 3037, 3061, 3067,
      3089, 3117, 3121, 3137, 3167, 3189, 3209, 3217, 3221, 3253, 3273, 3307, 3309, 3323, 3329, 3331, 3347, 3369, 3371, 3373, 3389, 3413,
      3449, 3489, 3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3687, 3691, 3709, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903,
      3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4143, 4157, 4177, 4259, 4287, 4327] : List ℕ), d ∈ (({433, 439, 461, 467, 479, 499, 557, 587, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 809, 821, 823, 859, 881, 883} : Finset ℕ) ∪
      ({887, 919, 929, 937, 941, 971, 977, 991, 997, 1009, 1013, 1021, 1049, 1093, 1097, 1151, 1171, 1181, 1193, 1223, 1237, 1249, 1277, 1279, 1283} : Finset ℕ) ∪
      ({1289, 1307, 1319, 1327, 1361, 1367, 1399, 1427, 1439, 1451, 1481, 1487, 1493, 1499, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1721, 1733, 1789, 1871} : Finset ℕ) ∪
      ({1949, 1973, 2017, 2027, 2029, 2069, 2081, 2099, 2153, 2221, 2239, 2243, 2269, 2273, 2293, 2333, 2341, 2347, 2357, 2383, 2399, 2441, 2447, 2477, 2503} : Finset ℕ) ∪
      ({2543, 2549, 2579, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2819, 2851, 2903, 2939, 2953, 2957, 3037, 3061, 3067, 3089, 3121, 3137} : Finset ℕ) ∪
      ({3167, 3209, 3217, 3221, 3253, 3307, 3323, 3329, 3331, 3347, 3371, 3373, 3389, 3413, 3449, 3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3691} : Finset ℕ) ∪
      ({3709, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4157, 4177} : Finset ℕ) ∪
      ({4259, 4327} : Finset ℕ) ∪
      ({807, 1041, 1227, 1257, 1293, 1329, 1461, 1509, 1527, 1569, 1623, 1707, 1731, 1779, 1803, 1821, 1839, 1857, 2103, 2157, 2199, 2217, 2271, 2307, 2391} : Finset ℕ) ∪
      ({2517, 2559, 2571, 2589, 2733, 2841, 2901, 3117, 3189, 3273, 3309, 3369, 3489, 3687, 3903, 4143, 4287} : Finset ℕ)) := by decide +kernel
  have hD : ∀ d ∈ (([433, 439, 461, 467, 479, 499, 557, 587, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 807, 809, 821,
      823, 859, 881, 883, 887, 919, 929, 937, 941, 971, 977, 991, 997, 1009, 1013, 1021, 1041, 1049, 1093, 1097, 1151, 1171,
      1181, 1193, 1223, 1227, 1237, 1249, 1257, 1277, 1279, 1283, 1289, 1293, 1307, 1319, 1327, 1329, 1361, 1367, 1399, 1427, 1439, 1451,
      1461, 1481, 1487, 1493, 1499, 1509, 1527, 1567, 1569, 1571, 1579, 1609, 1613, 1621, 1623, 1627, 1707, 1721, 1731, 1733, 1779, 1789,
      1803, 1821, 1839, 1857, 1871, 1949, 1973, 2017, 2027, 2029, 2069, 2081, 2099, 2103, 2153, 2157, 2199, 2217, 2221, 2239, 2243, 2269,
      2271, 2273, 2293, 2307, 2333, 2341, 2347, 2357, 2383, 2391, 2399, 2441, 2447, 2477, 2503, 2517, 2543, 2549, 2559, 2571, 2579, 2589,
      2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2733, 2741, 2753, 2819, 2841, 2851, 2901, 2903, 2939, 2953, 2957, 3037, 3061, 3067,
      3089, 3117, 3121, 3137, 3167, 3189, 3209, 3217, 3221, 3253, 3273, 3307, 3309, 3323, 3329, 3331, 3347, 3369, 3371, 3373, 3389, 3413,
      3449, 3489, 3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3687, 3691, 3709, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903,
      3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4143, 4157, 4177, 4259, 4287, 4327] : List ℕ) ++
      (([421, 449, 521, 617, 653, 709, 773, 877, 1153, 1201, 1291, 1409, 1483, 1511, 1523, 1531, 1559, 1601, 1667, 1669, 1699, 1713,
      1759, 1797, 1823] : List ℕ) ++
  ([1889, 1933, 1979, 1987, 2129, 2141, 2203, 2237, 2251, 2281, 2339, 2377, 2381, 2393, 2551, 2593, 2721, 2767, 2837, 2927, 2949, 2969,
      2999, 3093, 3169] : List ℕ) ++
  ([3187, 3191, 3203, 3261, 3361, 3407, 3457, 3533, 3547, 3671, 3677, 3727, 3917, 3963, 3967, 4099, 4111, 4201, 4229, 4269, 4271, 4273,
      4349, 4357, 4373] : List ℕ) ++
  ([4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663,
      4673, 4679, 4703] : List ℕ) ++
  ([4723, 4729, 4733, 4749, 4783, 4791, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4967, 4971, 5011, 5021, 5039, 5081,
      5091, 5113, 5147] : List ℕ) ++
  ([5167, 5169, 5197, 5209, 5259, 5279, 5303, 5309, 5331, 5333, 5349, 5361, 5381, 5387, 5393, 5399, 5407, 5433, 5437, 5441, 5493, 5501,
      5507, 5519, 5521] : List ℕ) ++
  ([5531, 5541, 5569, 5583, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5791, 5793, 5801, 5813, 5827, 5839, 5843,
      5849, 5851, 5853] : List ℕ) ++
  ([5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6101, 6113, 6151, 6163, 6173, 6189, 6197, 6199, 6247, 6263,
      6269, 6287, 6299] : List ℕ) ++
  ([6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6521, 6537, 6563, 6569, 6571, 6581, 6621, 6639, 6653, 6661, 6673, 6689,
      6691, 6709, 6737] : List ℕ) ++
  ([6761, 6793, 6801, 6803, 6823, 6861, 6863, 6871, 6883, 6911, 6947, 6949, 6961, 6967, 6991, 7001, 7019, 7053, 7113, 7167, 7233, 7311,
      7377, 7419, 7563] : List ℕ) ++
  ([7593, 7617, 7773, 7851, 7899, 7971, 8013, 8061, 8187, 8373, 8391, 8409, 8571, 8583, 8637, 8691, 8727, 8913, 9033, 9057, 9123, 9147,
      9489, 9543, 9687] : List ℕ) ++
  ([10029, 10299, 10401, 10407, 10497, 10581, 10821, 10839, 10851, 10869, 10911, 11199, 11217, 11301, 11541, 11667, 12009, 12063, 12171, 12273, 12381, 12387,
      12459, 12477, 12651] : List ℕ) ++
  ([12657, 12693, 12729, 12759, 12783, 12849, 12891, 13089, 13191, 13269, 13341, 13521, 13557, 13647, 13863, 13947, 14073, 14163, 14361, 14367, 14379, 14397,
      14493, 14583, 14709] : List ℕ) ++
  ([14793, 14907, 14961, 14979, 14997, 15069, 15261, 15321, 15693, 15699, 15819, 15843, 15969, 16041, 16053, 16251, 16257, 16293, 16437, 16671, 16773, 16869,
      17067, 17133, 17421] : List ℕ) ++
  ([17463, 17643, 17691, 17769, 17943, 17961, 18087, 18267, 18273, 18393, 18429, 18633, 18651, 18687, 18813, 19059, 19407, 19587, 19659, 19797, 19857, 19977,
      20103, 20157, 20289] : List ℕ) ++
  ([20337, 20343, 20481, 20499, 20607, 20721, 20877, 20931, 20949, 20991] : List ℕ))), padicValNat 2 n % (2 * d) ≠ d := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hf d (hPP d hd)
    · exact t1 d hd
  have hK : ∀ q, q.Prime → 400 < q → q ≤ 7026 → q ∉ ([401, 457, 463, 491, 547, 563, 643, 673, 691, 761, 811, 827, 829, 953, 1019, 1033, 1051, 1061, 1069, 1109, 1117, 1129,
      1187, 1213, 1217, 1231, 1259, 1297, 1303, 1373, 1433, 1447, 1453, 1459, 1543, 1607, 1619, 1637, 1663, 1693, 1709, 1741, 1747, 1801,
      1867, 1877, 1879, 1907, 1993, 1999, 2003, 2039, 2053, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2297, 2309, 2311, 2417,
      2423, 2467, 2557, 2621, 2659, 2663, 2677, 2683, 2713, 2731, 2749, 2777, 2789, 2801, 2833, 2843, 2887, 2917, 2963, 3001, 3023, 3079,
      3083, 3109, 3119, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3359, 3391, 3461, 3463, 3517, 3529, 3539, 3541, 3557, 3559, 3571,
      3697, 3701, 3719, 3779, 3793, 3797, 3823, 3833, 3851, 3853, 3907, 3911, 3931, 3943, 4093, 4133, 4211, 4241, 4289, 4337, 4339, 4457,
      4523, 4567, 4583, 4591, 4597, 4637, 4651, 4751, 4759, 4871, 4909, 4937, 4973, 5003, 5009, 5051, 5059, 5077, 5099, 5101, 5119, 5153,
      5171, 5179, 5189, 5227, 5237, 5261, 5297, 5413, 5443, 5449, 5471, 5477, 5483, 5503, 5527, 5563, 5573, 5581, 5639, 5641, 5653, 5657,
      5683, 5693, 5701, 5717, 5743, 5749, 5857, 5861, 5953, 6007, 6037, 6043, 6047, 6073, 6121, 6133, 6203, 6221, 6257, 6277, 6301, 6311,
      6323, 6359, 6373, 6389, 6421, 6427, 6473, 6481, 6491, 6547, 6551, 6577, 6607, 6637, 6679, 6703, 6733, 6791, 6829, 6841, 6857, 6899,
      6917, 6971, 7013] : List ℕ) →
      ¬ q ∣ padicValNat 2 n := by
    intro q hq hlo hX hS hdvd
    obtain ⟨c, hc, hcd⟩ : ∃ c ∈ ([1, 3] : List ℕ), c * q ∈ (([433, 439, 461, 467, 479, 499, 557, 587, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 807, 809, 821,
      823, 859, 881, 883, 887, 919, 929, 937, 941, 971, 977, 991, 997, 1009, 1013, 1021, 1041, 1049, 1093, 1097, 1151, 1171,
      1181, 1193, 1223, 1227, 1237, 1249, 1257, 1277, 1279, 1283, 1289, 1293, 1307, 1319, 1327, 1329, 1361, 1367, 1399, 1427, 1439, 1451,
      1461, 1481, 1487, 1493, 1499, 1509, 1527, 1567, 1569, 1571, 1579, 1609, 1613, 1621, 1623, 1627, 1707, 1721, 1731, 1733, 1779, 1789,
      1803, 1821, 1839, 1857, 1871, 1949, 1973, 2017, 2027, 2029, 2069, 2081, 2099, 2103, 2153, 2157, 2199, 2217, 2221, 2239, 2243, 2269,
      2271, 2273, 2293, 2307, 2333, 2341, 2347, 2357, 2383, 2391, 2399, 2441, 2447, 2477, 2503, 2517, 2543, 2549, 2559, 2571, 2579, 2589,
      2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2733, 2741, 2753, 2819, 2841, 2851, 2901, 2903, 2939, 2953, 2957, 3037, 3061, 3067,
      3089, 3117, 3121, 3137, 3167, 3189, 3209, 3217, 3221, 3253, 3273, 3307, 3309, 3323, 3329, 3331, 3347, 3369, 3371, 3373, 3389, 3413,
      3449, 3489, 3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3687, 3691, 3709, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903,
      3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4143, 4157, 4177, 4259, 4287, 4327] : List ℕ) ++
      (([421, 449, 521, 617, 653, 709, 773, 877, 1153, 1201, 1291, 1409, 1483, 1511, 1523, 1531, 1559, 1601, 1667, 1669, 1699, 1713,
      1759, 1797, 1823] : List ℕ) ++
  ([1889, 1933, 1979, 1987, 2129, 2141, 2203, 2237, 2251, 2281, 2339, 2377, 2381, 2393, 2551, 2593, 2721, 2767, 2837, 2927, 2949, 2969,
      2999, 3093, 3169] : List ℕ) ++
  ([3187, 3191, 3203, 3261, 3361, 3407, 3457, 3533, 3547, 3671, 3677, 3727, 3917, 3963, 3967, 4099, 4111, 4201, 4229, 4269, 4271, 4273,
      4349, 4357, 4373] : List ℕ) ++
  ([4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663,
      4673, 4679, 4703] : List ℕ) ++
  ([4723, 4729, 4733, 4749, 4783, 4791, 4801, 4813, 4817, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4967, 4971, 5011, 5021, 5039, 5081,
      5091, 5113, 5147] : List ℕ) ++
  ([5167, 5169, 5197, 5209, 5259, 5279, 5303, 5309, 5331, 5333, 5349, 5361, 5381, 5387, 5393, 5399, 5407, 5433, 5437, 5441, 5493, 5501,
      5507, 5519, 5521] : List ℕ) ++
  ([5531, 5541, 5569, 5583, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5791, 5793, 5801, 5813, 5827, 5839, 5843,
      5849, 5851, 5853] : List ℕ) ++
  ([5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6101, 6113, 6151, 6163, 6173, 6189, 6197, 6199, 6247, 6263,
      6269, 6287, 6299] : List ℕ) ++
  ([6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6521, 6537, 6563, 6569, 6571, 6581, 6621, 6639, 6653, 6661, 6673, 6689,
      6691, 6709, 6737] : List ℕ) ++
  ([6761, 6793, 6801, 6803, 6823, 6861, 6863, 6871, 6883, 6911, 6947, 6949, 6961, 6967, 6991, 7001, 7019, 7053, 7113, 7167, 7233, 7311,
      7377, 7419, 7563] : List ℕ) ++
  ([7593, 7617, 7773, 7851, 7899, 7971, 8013, 8061, 8187, 8373, 8391, 8409, 8571, 8583, 8637, 8691, 8727, 8913, 9033, 9057, 9123, 9147,
      9489, 9543, 9687] : List ℕ) ++
  ([10029, 10299, 10401, 10407, 10497, 10581, 10821, 10839, 10851, 10869, 10911, 11199, 11217, 11301, 11541, 11667, 12009, 12063, 12171, 12273, 12381, 12387,
      12459, 12477, 12651] : List ℕ) ++
  ([12657, 12693, 12729, 12759, 12783, 12849, 12891, 13089, 13191, 13269, 13341, 13521, 13557, 13647, 13863, 13947, 14073, 14163, 14361, 14367, 14379, 14397,
      14493, 14583, 14709] : List ℕ) ++
  ([14793, 14907, 14961, 14979, 14997, 15069, 15261, 15321, 15693, 15699, 15819, 15843, 15969, 16041, 16053, 16251, 16257, 16293, 16437, 16671, 16773, 16869,
      17067, 17133, 17421] : List ℕ) ++
  ([17463, 17643, 17691, 17769, 17943, 17961, 18087, 18267, 18273, 18393, 18429, 18633, 18651, 18687, 18813, 19059, 19407, 19587, 19659, 19797, 19857, 19977,
      20103, 20157, 20289] : List ℕ) ++
  ([20337, 20343, 20481, 20499, 20607, 20721, 20877, 20931, 20949, 20991] : List ℕ))) := by
      rcases (by omega : q < 901 ∨ (901 ≤ q ∧ q < 1401) ∨ (1401 ≤ q ∧ q < 1901) ∨ (1901 ≤ q ∧ q < 2401) ∨ (2401 ≤ q ∧ q < 2901) ∨ (2901 ≤ q ∧ q < 3401) ∨ (3401 ≤ q ∧ q < 3901) ∨ (3901 ≤ q ∧ q < 4401) ∨ (4401 ≤ q ∧ q < 4901) ∨ (4901 ≤ q ∧ q < 5401) ∨ (5401 ≤ q ∧ q < 5901) ∨ (5901 ≤ q ∧ q < 6401) ∨ (6401 ≤ q ∧ q < 6901) ∨ 6901 ≤ q) with h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact x55_cov (by norm_num) x55_v0 q hq (by omega) (by omega) hS
      · exact x55_cov (by norm_num) x55_v1 q hq (by omega) (by omega) hS
      · exact x55_cov (by norm_num) x55_v2 q hq (by omega) (by omega) hS
      · exact x55_cov (by norm_num) x55_v3 q hq (by omega) (by omega) hS
      · exact x55_cov (by norm_num) x55_v4 q hq (by omega) (by omega) hS
      · exact x55_cov (by norm_num) x55_v5 q hq (by omega) (by omega) hS
      · exact x55_cov (by norm_num) x55_v6 q hq (by omega) (by omega) hS
      · exact x55_cov (by norm_num) x55_v7 q hq (by omega) (by omega) hS
      · exact x55_cov (by norm_num) x55_v8 q hq (by omega) (by omega) hS
      · exact x55_cov (by norm_num) x55_v9 q hq (by omega) (by omega) hS
      · exact x55_cov (by norm_num) x55_v10 q hq (by omega) (by omega) hS
      · exact x55_cov (by norm_num) x55_v11 q hq (by omega) (by omega) hS
      · exact x55_cov (by norm_num) x55_v12 q hq (by omega) (by omega) hS
      · exact x55_cov (by norm_num) x55_v13 q hq (by omega) (by omega) hS
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl
    · exact hD _ hcd (x55_od (by simpa using hdvd) hodd)
    · exact hD _ hcd (x55_od (Nat.Coprime.mul_dvd_of_dvd_of_dvd
        ((Nat.coprime_primes Nat.prime_three hq).mpr (by omega)) (Nat.dvd_of_mod_eq_zero h3) hdvd) hodd)
  by_cases hc : padicValNat 2 n % 706 = 353
  · exact (h1 n h hiff he hodd b3 hb b5 h3 hc hK).trans (le_max_left _ _)
  · exact (h2 n h hiff he hodd b3 hb b5 h3 hc hK).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
