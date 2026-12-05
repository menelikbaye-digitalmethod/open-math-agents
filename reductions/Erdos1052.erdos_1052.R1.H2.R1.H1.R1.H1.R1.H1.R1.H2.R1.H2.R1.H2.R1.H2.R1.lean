import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 7, a = padicValNat 2 n = 4 mod 8, a >= 262, and a avoids the classes excluded there)
-- by whether a = padicValNat 2 n is an odd multiple of 332 (the smallest class d = 4 mod 8 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^7 + 1) prod (p + 1) = 2^(a+1) 3^7 prod p over the simple primes p.
-- Since a = 4 mod 8, only classes d = 4 mod 8 matter. The new classes d = 4k beyond the parent's range
-- 257 are listed as k in the hypotheses below (a mod 8k <> 4k).
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   y86_sieve: a is no odd multiple of any of 236 new values d = 4 mod 8, 5444 <= d <= 52748,
--   none of them an odd multiple of a class d <= 257 excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^7 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in a prime with two sources (112), a prime dividing both 2^d+1 and some p+1 (48), a square dividing some p+1 (74), a prime dividing both 3^7+1 and some p+1 (2).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the new classes give every k listed (checked by decide +kernel), then the case split.
--
-- H1 (OPEN): a mod 664 = 332.   H2 (OPEN): a mod 664 <> 332.
-- Both keep all parent conditions except the parent's list of k (classes 4k up to 24268), which is dropped
-- to make room: those classes follow from the other conditions by the parent file's sieve (x53_sieve),
-- so a proof of H1 or H2 can recover them with no hypothesis. The new classes below are disjoint from them.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1 hiding H1 H2 main

-- H1: a is bounded when a mod 664 = 332.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n →
    padicValNat 2 n % 8 = 4 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 664 = 332 →
    (∀ k ∈ ({1361, 1423, 2609, 6101, 6113, 6131, 6133, 6197, 6211, 6217, 6247, 6323, 6343, 6373, 6389, 6449, 6451, 6473, 6491, 6521, 6553, 6577, 6599, 6701, 6793, 6863, 6869, 6871, 6883, 6889, 6899, 6961, 6967, 6991, 6997, 7027, 7103, 7109, 7127, 7159} ∪
      {7207, 7237, 7297, 7349, 7351, 7393, 7433, 7459, 7541, 7561, 7583, 7621, 7639, 7687, 7691, 7699, 7723, 7727, 7753, 7757, 7759, 7793, 7823, 7853, 7907, 7949, 8039, 8089, 8171, 8209, 8233, 8237, 8317, 8329, 8353, 8383, 8387, 8443, 8461, 8521} ∪
      {8539, 8543, 8627, 8641, 8647, 8663, 8681, 8693, 8713, 8731, 8737, 8753, 8837, 8839, 8867, 8887, 8923, 8969, 8971, 8999, 9049, 9067, 9103, 9151, 9157, 9203, 9221, 9239, 9277, 9293, 9311, 9391, 9413, 9433, 9491, 9497, 9511, 9539, 9547, 9587} ∪
      {9613, 9629, 9631, 9643, 9697, 9721, 9767, 9787, 9829, 9839, 9851, 9859, 9887, 9923, 9929, 9973, 10009, 10111, 10133, 10141, 10169, 10243, 10391, 10427, 10433, 10463, 10477, 10589, 10597, 10613, 10651, 10657, 10733, 10739, 10771, 10799, 10831, 10853, 10861, 10873} ∪
      {10891, 10909, 10957, 10979, 10987, 11027, 11173, 11177, 11239, 11287, 11353, 11393, 11399, 11437, 11443, 11467, 11483, 11489, 11491, 11503, 11549, 11617, 11699, 11717, 11719, 11779, 11807, 11833, 11863, 11867, 11909, 11923, 11927, 11941, 11959, 12007, 12011, 12113, 12119, 12157} ∪
      {12203, 12227, 12263, 12301, 12371, 12373, 12413, 12437, 12511, 12527, 12547, 12553, 12611, 12613, 12653, 12659, 12671, 12689, 12703, 12739, 12743, 12809, 12829, 12841, 12853, 12899, 12967, 12973, 13007, 13009, 13033, 13121, 13127, 13151, 13183, 13187} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k) →
    padicValNat 2 n % 584 ≠ 292 →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 664 <> 332.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n →
    padicValNat 2 n % 8 = 4 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 664 ≠ 332 →
    (∀ k ∈ ({1361, 1423, 2609, 6101, 6113, 6131, 6133, 6197, 6211, 6217, 6247, 6323, 6343, 6373, 6389, 6449, 6451, 6473, 6491, 6521, 6553, 6577, 6599, 6701, 6793, 6863, 6869, 6871, 6883, 6889, 6899, 6961, 6967, 6991, 6997, 7027, 7103, 7109, 7127, 7159} ∪
      {7207, 7237, 7297, 7349, 7351, 7393, 7433, 7459, 7541, 7561, 7583, 7621, 7639, 7687, 7691, 7699, 7723, 7727, 7753, 7757, 7759, 7793, 7823, 7853, 7907, 7949, 8039, 8089, 8171, 8209, 8233, 8237, 8317, 8329, 8353, 8383, 8387, 8443, 8461, 8521} ∪
      {8539, 8543, 8627, 8641, 8647, 8663, 8681, 8693, 8713, 8731, 8737, 8753, 8837, 8839, 8867, 8887, 8923, 8969, 8971, 8999, 9049, 9067, 9103, 9151, 9157, 9203, 9221, 9239, 9277, 9293, 9311, 9391, 9413, 9433, 9491, 9497, 9511, 9539, 9547, 9587} ∪
      {9613, 9629, 9631, 9643, 9697, 9721, 9767, 9787, 9829, 9839, 9851, 9859, 9887, 9923, 9929, 9973, 10009, 10111, 10133, 10141, 10169, 10243, 10391, 10427, 10433, 10463, 10477, 10589, 10597, 10613, 10651, 10657, 10733, 10739, 10771, 10799, 10831, 10853, 10861, 10873} ∪
      {10891, 10909, 10957, 10979, 10987, 11027, 11173, 11177, 11239, 11287, 11353, 11393, 11399, 11437, 11443, 11467, 11483, 11489, 11491, 11503, 11549, 11617, 11699, 11717, 11719, 11779, 11807, 11833, 11863, 11867, 11909, 11923, 11927, 11941, 11959, 12007, 12011, 12113, 12119, 12157} ∪
      {12203, 12227, 12263, 12301, 12371, 12373, 12413, 12437, 12511, 12527, 12547, 12553, 12611, 12613, 12653, 12659, 12671, 12689, 12703, 12739, 12743, 12809, 12829, 12841, 12853, 12899, 12967, 12973, 13007, 13009, 13033, 13121, 13127, 13151, 13183, 13187} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k) →
    padicValNat 2 n % 584 ≠ 292 →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem y86_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({5444, 5692, 10436, 24404, 24452, 24524, 24532, 24788, 24844, 24868, 24988, 25292, 25372, 25492, 25556, 25796, 25804, 25892, 25964, 26084, 26212, 26308, 26396, 26804, 27172} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5444) h  -- d = 5444: 23 | 108881+1, 137+1
    rw [show (2:ℕ) ^ 5444 = (2 ^ 200) ^ 27 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g108881 : 108881 ∈ P := S2 108881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 108881 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 108881 g108881 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5692) h  -- d = 5692: 23 | 22769+1, 137+1
    rw [show (2:ℕ) ^ 5692 = (2 ^ 200) ^ 28 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22769 : 22769 ∈ P := S2 22769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22769 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 22769 g22769 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10436) h  -- d = 10436: 23 | 137+1, 8647+1
    rw [show (2:ℕ) ^ 10436 = (2 ^ 200) ^ 52 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g21790369 : 21790369 ∈ P := S2 21790369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21790369 (by norm_num))
    have g311291 : 311291 ∈ P := S1 311291 (by norm_num) (by norm_num) (hnz (by norm_num)) 21790369 g21790369 (by norm_num)
    have g8647 : 8647 ∈ P := S1 8647 (by norm_num) (by norm_num) (hnz (by norm_num)) 311291 g311291 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 8647 g8647 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24404) h  -- d = 24404: 5^2 | 292849+1
    rw [show (2:ℕ) ^ 24404 = (2 ^ 200) ^ 122 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 122 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g292849 : 292849 ∈ P := S2 292849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 292849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 292849 g292849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24452) h  -- d = 24452: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 24452 = (2 ^ 200) ^ 122 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 122 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19561601 : 19561601 ∈ P := S2 19561601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19561601 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 19561601 g19561601 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 19561601 g19561601 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24524) h  -- d = 24524: 7^2 | 293+1
    rw [show (2:ℕ) ^ 24524 = (2 ^ 200) ^ 122 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 122 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g490481 : 490481 ∈ P := S2 490481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 490481 (by norm_num))
    have g293 : 293 ∈ P := S1 293 (by norm_num) (by norm_num) (hnz (by norm_num)) 490481 g490481 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 293 g293 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24532) h  -- d = 24532: 5 | 98129+1, 409+1
    rw [show (2:ℕ) ^ 24532 = (2 ^ 200) ^ 122 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 122 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g98129 : 98129 ∈ P := S2 98129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 98129 (by norm_num))
    have g3271 : 3271 ∈ P := S1 3271 (by norm_num) (by norm_num) (hnz (by norm_num)) 98129 g98129 (by norm_num)
    have g409 : 409 ∈ P := S1 409 (by norm_num) (by norm_num) (hnz (by norm_num)) 3271 g3271 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 98129 g98129 409 g409 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24788) h  -- d = 24788: 13^2 | 6246577+1
    rw [show (2:ℕ) ^ 24788 = (2 ^ 200) ^ 123 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 123 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6246577 : 6246577 ∈ P := S2 6246577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6246577 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 6246577 g6246577 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24844) h  -- d = 24844: 7 | 167+1, 251+1
    rw [show (2:ℕ) ^ 24844 = (2 ^ 200) ^ 124 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 124 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1490641 : 1490641 ∈ P := S2 1490641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1490641 (by norm_num))
    have g167 : 167 ∈ P := S1 167 (by norm_num) (by norm_num) (hnz (by norm_num)) 1490641 g1490641 (by norm_num)
    have g99377 : 99377 ∈ P := S2 99377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 99377 (by norm_num))
    have g5521 : 5521 ∈ P := S1 5521 (by norm_num) (by norm_num) (hnz (by norm_num)) 99377 g99377 (by norm_num)
    have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 5521 g5521 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 167 g167 251 g251 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24868) h  -- d = 24868: 7 | 29841601+1, 13+1
    rw [show (2:ℕ) ^ 24868 = (2 ^ 200) ^ 124 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 124 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g29841601 : 29841601 ∈ P := S2 29841601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29841601 (by norm_num))
    have g571 : 571 ∈ P := S1 571 (by norm_num) (by norm_num) (hnz (by norm_num)) 29841601 g29841601 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 571 g571 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 29841601 g29841601 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24988) h  -- d = 24988: 5^2 | 2398849+1
    rw [show (2:ℕ) ^ 24988 = (2 ^ 200) ^ 124 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 124 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2398849 : 2398849 ∈ P := S2 2398849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2398849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2398849 g2398849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25292) h  -- d = 25292: 7 | 23673313+1, 13+1
    rw [show (2:ℕ) ^ 25292 = (2 ^ 200) ^ 126 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 126 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23673313 : 23673313 ∈ P := S2 23673313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23673313 (by norm_num))
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 23673313 g23673313 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 23673313 g23673313 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25372) h  -- d = 25372: 17 | 2^25372+1, 101489+1
    rw [show (2:ℕ) ^ 25372 = (2 ^ 200) ^ 126 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 126 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101489 : 101489 ∈ P := S2 101489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 101489 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 101489 g101489 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25492) h  -- d = 25492: 17 | 2^25492+1, 65551+1
    rw [show (2:ℕ) ^ 25492 = (2 ^ 200) ^ 127 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 127 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g917713 : 917713 ∈ P := S2 917713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 917713 (by norm_num))
    have g65551 : 65551 ∈ P := S1 65551 (by norm_num) (by norm_num) (hnz (by norm_num)) 917713 g917713 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 65551 g65551 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25556) h  -- d = 25556: 7^2 | 3986737+1
    rw [show (2:ℕ) ^ 25556 = (2 ^ 200) ^ 127 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 127 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3986737 : 3986737 ∈ P := S2 3986737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3986737 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3986737 g3986737 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25796) h  -- d = 25796: 5 | 206369+1, 19+1
    rw [show (2:ℕ) ^ 25796 = (2 ^ 200) ^ 128 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 128 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g206369 : 206369 ∈ P := S2 206369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 206369 (by norm_num))
    have g2293 : 2293 ∈ P := S1 2293 (by norm_num) (by norm_num) (hnz (by norm_num)) 206369 g206369 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 2293 g2293 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 206369 g206369 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25804) h  -- d = 25804: 17 | 2^25804+1, 17203+1
    rw [show (2:ℕ) ^ 25804 = (2 ^ 200) ^ 129 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 129 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g103217 : 103217 ∈ P := S2 103217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 103217 (by norm_num))
    have g17203 : 17203 ∈ P := S1 17203 (by norm_num) (by norm_num) (hnz (by norm_num)) 103217 g103217 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 17203 g17203 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25892) h  -- d = 25892: 11 | 1449953+1, 2441+1
    rw [show (2:ℕ) ^ 25892 = (2 ^ 200) ^ 129 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 129 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1449953 : 1449953 ∈ P := S2 1449953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1449953 (by norm_num))
    have g2441 : 2441 ∈ P := S1 2441 (by norm_num) (by norm_num) (hnz (by norm_num)) 1449953 g1449953 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1449953 g1449953 2441 g2441 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 25964) h  -- d = 25964: 7 | 311569+1, 4451+1
    rw [show (2:ℕ) ^ 25964 = (2 ^ 200) ^ 129 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 129 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g311569 : 311569 ∈ P := S2 311569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 311569 (by norm_num))
    have g4451 : 4451 ∈ P := S1 4451 (by norm_num) (by norm_num) (hnz (by norm_num)) 311569 g311569 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 311569 g311569 4451 g4451 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 26084) h  -- d = 26084: 5 | 29+1, 89+1
    rw [show (2:ℕ) ^ 26084 = (2 ^ 200) ^ 130 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 130 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g40378033 : 40378033 ∈ P := S2 40378033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40378033 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 40378033 g40378033 (by norm_num)
    have g4271 : 4271 ∈ P := S1 4271 (by norm_num) (by norm_num) (hnz (by norm_num)) 40378033 g40378033 (by norm_num)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 4271 g4271 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 89 g89 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 26396) h  -- d = 26396: 7 | 727+1, 13+1
    rw [show (2:ℕ) ^ 26396 = (2 ^ 200) ^ 131 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 131 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g316753 : 316753 ∈ P := S2 316753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 316753 (by norm_num))
    have g1453 : 1453 ∈ P := S1 1453 (by norm_num) (by norm_num) (hnz (by norm_num)) 316753 g316753 (by norm_num)
    have g727 : 727 ∈ P := S1 727 (by norm_num) (by norm_num) (hnz (by norm_num)) 1453 g1453 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 727 g727 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 727 g727 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 26804) h  -- d = 26804: 19^2 | 214433+1
    rw [show (2:ℕ) ^ 26804 = (2 ^ 200) ^ 134 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 134 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g214433 : 214433 ∈ P := S2 214433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 214433 (by norm_num))
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 214433 g214433 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27172) h  -- d = 27172: 17^2 | 2608513+1
    rw [show (2:ℕ) ^ 27172 = (2 ^ 200) ^ 135 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 135 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2608513 : 2608513 ∈ P := S2 2608513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2608513 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2608513 g2608513 (by norm_num)

theorem y86_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({27452, 27476, 27484, 27532, 27556, 27596, 27844, 27868, 27964, 27988, 28108, 28412, 28436, 28508, 28636, 28828, 28948, 29188, 29396, 29404, 29572, 29732, 29836, 30164, 30244} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27452) h  -- d = 27452: 5 | 29+1, 89+1
    rw [show (2:ℕ) ^ 27452 = (2 ^ 200) ^ 137 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 137 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1317697 : 1317697 ∈ P := S2 1317697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1317697 (by norm_num))
    have g463 : 463 ∈ P := S1 463 (by norm_num) (by norm_num) (hnz (by norm_num)) 1317697 g1317697 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 463 g463 (by norm_num)
    have g1423 : 1423 ∈ P := S1 1423 (by norm_num) (by norm_num) (hnz (by norm_num)) 1317697 g1317697 (by norm_num)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 1423 g1423 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 89 g89 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27476) h  -- d = 27476: 17 | 2^27476+1, 219809+1
    rw [show (2:ℕ) ^ 27476 = (2 ^ 200) ^ 137 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 137 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g219809 : 219809 ∈ P := S2 219809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 219809 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 219809 g219809 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27484) h  -- d = 27484: 17 | 2^27484+1, 509+1
    rw [show (2:ℕ) ^ 27484 = (2 ^ 200) ^ 137 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 137 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g769553 : 769553 ∈ P := S2 769553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 769553 (by norm_num))
    have g14251 : 14251 ∈ P := S1 14251 (by norm_num) (by norm_num) (hnz (by norm_num)) 769553 g769553 (by norm_num)
    have g509 : 509 ∈ P := S1 509 (by norm_num) (by norm_num) (hnz (by norm_num)) 14251 g14251 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 509 g509 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27532) h  -- d = 27532: 5^2 | 599+1
    rw [show (2:ℕ) ^ 27532 = (2 ^ 200) ^ 137 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 137 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19492657 : 19492657 ∈ P := S2 19492657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19492657 (by norm_num))
    have g599 : 599 ∈ P := S1 599 (by norm_num) (by norm_num) (hnz (by norm_num)) 19492657 g19492657 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 599 g599 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27556) h  -- d = 27556: 5 | 139+1, 153089+1
    rw [show (2:ℕ) ^ 27556 = (2 ^ 200) ^ 137 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 137 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11953 : 11953 ∈ P := S2 11953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11953 (by norm_num))
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 11953 g11953 (by norm_num)
    have g2755601 : 2755601 ∈ P := S2 2755601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2755601 (by norm_num))
    have g153089 : 153089 ∈ P := S1 153089 (by norm_num) (by norm_num) (hnz (by norm_num)) 2755601 g2755601 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 139 g139 153089 g153089 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27596) h  -- d = 27596: 5 | 59+1, 79+1
    rw [show (2:ℕ) ^ 27596 = (2 ^ 200) ^ 137 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 137 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2649217 : 2649217 ∈ P := S2 2649217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2649217 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 2649217 g2649217 (by norm_num)
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 2649217 g2649217 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27844) h  -- d = 27844: 5 | 11471729+1, 19+1
    rw [show (2:ℕ) ^ 27844 = (2 ^ 200) ^ 139 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 139 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11471729 : 11471729 ∈ P := S2 11471729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11471729 (by norm_num))
    have g382391 : 382391 ∈ P := S1 382391 (by norm_num) (by norm_num) (hnz (by norm_num)) 11471729 g11471729 (by norm_num)
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 382391 g382391 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11471729 g11471729 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27868) h  -- d = 27868: 5 | 29+1, 19+1
    rw [show (2:ℕ) ^ 27868 = (2 ^ 200) ^ 139 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 139 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1672081 : 1672081 ∈ P := S2 1672081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1672081 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 1672081 g1672081 (by norm_num)
    have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 1672081 g1672081 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 227 g227 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27964) h  -- d = 27964: 13 | 103+1, 181+1
    rw [show (2:ℕ) ^ 27964 = (2 ^ 200) ^ 139 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 139 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g111857 : 111857 ∈ P := S2 111857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 111857 (by norm_num))
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 111857 g111857 (by norm_num)
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 111857 g111857 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 181 g181 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 27988) h  -- d = 27988: 5^2 | 199+1
    rw [show (2:ℕ) ^ 27988 = (2 ^ 200) ^ 139 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 139 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g111953 : 111953 ∈ P := S2 111953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 111953 (by norm_num))
    have g397 : 397 ∈ P := S1 397 (by norm_num) (by norm_num) (hnz (by norm_num)) 111953 g111953 (by norm_num)
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 397 g397 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 28108) h  -- d = 28108: 17 | 2^28108+1, 8431+1
    rw [show (2:ℕ) ^ 28108 = (2 ^ 200) ^ 140 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 140 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33842033 : 33842033 ∈ P := S2 33842033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33842033 (by norm_num))
    have g8431 : 8431 ∈ P := S1 8431 (by norm_num) (by norm_num) (hnz (by norm_num)) 33842033 g33842033 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 8431 g8431 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 28412) h  -- d = 28412: 17 | 2^28412+1, 67+1
    rw [show (2:ℕ) ^ 28412 = (2 ^ 200) ^ 142 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 142 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1932017 : 1932017 ∈ P := S2 1932017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1932017 (by norm_num))
    have g401 : 401 ∈ P := S1 401 (by norm_num) (by norm_num) (hnz (by norm_num)) 1932017 g1932017 (by norm_num)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 401 g401 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 28436) h  -- d = 28436: 5 | 227489+1, 79+1
    rw [show (2:ℕ) ^ 28436 = (2 ^ 200) ^ 142 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 142 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g227489 : 227489 ∈ P := S2 227489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 227489 (by norm_num))
    have g7583 : 7583 ∈ P := S1 7583 (by norm_num) (by norm_num) (hnz (by norm_num)) 227489 g227489 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 7583 g7583 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 227489 g227489 79 g79 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 29396) h  -- d = 29396: 5 | 529129+1, 7559+1
    rw [show (2:ℕ) ^ 29396 = (2 ^ 200) ^ 146 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 146 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1058257 : 1058257 ∈ P := S2 1058257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1058257 (by norm_num))
    have g529129 : 529129 ∈ P := S1 529129 (by norm_num) (by norm_num) (hnz (by norm_num)) 1058257 g1058257 (by norm_num)
    have g7559 : 7559 ∈ P := S1 7559 (by norm_num) (by norm_num) (hnz (by norm_num)) 529129 g529129 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 529129 g529129 7559 g7559 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 29732) h  -- d = 29732: 5 | 29+1, 19+1
    rw [show (2:ℕ) ^ 29732 = (2 ^ 200) ^ 148 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 148 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g237857 : 237857 ∈ P := S2 237857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 237857 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 237857 g237857 (by norm_num)
    have g1367 : 1367 ∈ P := S1 1367 (by norm_num) (by norm_num) (hnz (by norm_num)) 237857 g237857 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1367 g1367 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 29836) h  -- d = 29836: 137 | 547+1, 821+1
    rw [show (2:ℕ) ^ 29836 = (2 ^ 200) ^ 149 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 149 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g38667457 : 38667457 ∈ P := S2 38667457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38667457 (by norm_num))
    have g821 : 821 ∈ P := S1 821 (by norm_num) (by norm_num) (hnz (by norm_num)) 38667457 g38667457 (by norm_num)
    exact absurd (S3 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 821 g821 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30164) h  -- d = 30164: 17 | 2^30164+1, 1087+1
    rw [show (2:ℕ) ^ 30164 = (2 ^ 200) ^ 150 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 150 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g241313 : 241313 ∈ P := S2 241313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 241313 (by norm_num))
    have g1087 : 1087 ∈ P := S1 1087 (by norm_num) (by norm_num) (hnz (by norm_num)) 241313 g241313 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 1087 g1087 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30244) h  -- d = 30244: 19 | 1451713+1, 151+1
    rw [show (2:ℕ) ^ 30244 = (2 ^ 200) ^ 151 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 151 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1451713 : 1451713 ∈ P := S2 1451713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1451713 (by norm_num))
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 1451713 g1451713 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1451713 g1451713 151 g151 (by norm_num) (by norm_num)) (by norm_num)

theorem y86_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({30332, 30484, 30556, 30748, 30764, 30796, 30892, 30908, 31012, 31028, 31036, 31172, 31292, 31412, 31628, 31796, 32156, 32356, 32684, 32836, 32932, 32948, 33268, 33316, 33412} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30764) h  -- d = 30764: 7^2 | 293+1
    rw [show (2:ℕ) ^ 30764 = (2 ^ 200) ^ 153 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 153 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4430017 : 4430017 ∈ P := S2 4430017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4430017 (by norm_num))
    have g2215009 : 2215009 ∈ P := S1 2215009 (by norm_num) (by norm_num) (hnz (by norm_num)) 4430017 g4430017 (by norm_num)
    have g31643 : 31643 ∈ P := S1 31643 (by norm_num) (by norm_num) (hnz (by norm_num)) 2215009 g2215009 (by norm_num)
    have g293 : 293 ∈ P := S1 293 (by norm_num) (by norm_num) (hnz (by norm_num)) 31643 g31643 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 293 g293 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30796) h  -- d = 30796: 19 | 37+1, 227+1
    rw [show (2:ℕ) ^ 30796 = (2 ^ 200) ^ 153 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 153 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g369553 : 369553 ∈ P := S2 369553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 369553 (by norm_num))
    have g184777 : 184777 ∈ P := S1 184777 (by norm_num) (by norm_num) (hnz (by norm_num)) 369553 g369553 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 184777 g184777 (by norm_num)
    have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 184777 g184777 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 227 g227 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30892) h  -- d = 30892: 11^2 | 1009139+1
    rw [show (2:ℕ) ^ 30892 = (2 ^ 200) ^ 154 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 154 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6054833 : 6054833 ∈ P := S2 6054833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6054833 (by norm_num))
    have g1009139 : 1009139 ∈ P := S1 1009139 (by norm_num) (by norm_num) (hnz (by norm_num)) 6054833 g6054833 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1009139 g1009139 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 30908) h  -- d = 30908: 23 | 370897+1, 137+1
    rw [show (2:ℕ) ^ 30908 = (2 ^ 200) ^ 154 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 154 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g370897 : 370897 ∈ P := S2 370897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 370897 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 370897 g370897 137 g137 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 31796) h  -- d = 31796: 5 | 254369+1, 139+1
    rw [show (2:ℕ) ^ 31796 = (2 ^ 200) ^ 158 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 158 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g254369 : 254369 ∈ P := S2 254369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 254369 (by norm_num))
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 254369 g254369 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 254369 g254369 139 g139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 32156) h  -- d = 32156: 5^2 | 199+1
    rw [show (2:ℕ) ^ 32156 = (2 ^ 200) ^ 160 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 160 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g643121 : 643121 ∈ P := S2 643121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 643121 (by norm_num))
    have g35729 : 35729 ∈ P := S1 35729 (by norm_num) (by norm_num) (hnz (by norm_num)) 643121 g643121 (by norm_num)
    have g397 : 397 ∈ P := S1 397 (by norm_num) (by norm_num) (hnz (by norm_num)) 35729 g35729 (by norm_num)
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 397 g397 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 32356) h  -- d = 32356: 7 | 83+1, 13+1
    rw [show (2:ℕ) ^ 32356 = (2 ^ 200) ^ 161 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 161 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g388273 : 388273 ∈ P := S2 388273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 388273 (by norm_num))
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 388273 g388273 (by norm_num)
    have g2339 : 2339 ∈ P := S1 2339 (by norm_num) (by norm_num) (hnz (by norm_num)) 388273 g388273 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2339 g2339 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 13 g13 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 32932) h  -- d = 32932: 19 | 3001+1, 37+1
    rw [show (2:ℕ) ^ 32932 = (2 ^ 200) ^ 164 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 164 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2502833 : 2502833 ∈ P := S2 2502833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2502833 (by norm_num))
    have g3001 : 3001 ∈ P := S1 3001 (by norm_num) (by norm_num) (hnz (by norm_num)) 2502833 g2502833 (by norm_num)
    have g526913 : 526913 ∈ P := S2 526913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 526913 (by norm_num))
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 526913 g526913 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 3001 g3001 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 32948) h  -- d = 32948: 17 | 2^32948+1, 373+1
    rw [show (2:ℕ) ^ 32948 = (2 ^ 200) ^ 164 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 164 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g790753 : 790753 ∈ P := S2 790753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 790753 (by norm_num))
    have g395377 : 395377 ∈ P := S1 395377 (by norm_num) (by norm_num) (hnz (by norm_num)) 790753 g790753 (by norm_num)
    have g197689 : 197689 ∈ P := S1 197689 (by norm_num) (by norm_num) (hnz (by norm_num)) 395377 g395377 (by norm_num)
    have g373 : 373 ∈ P := S1 373 (by norm_num) (by norm_num) (hnz (by norm_num)) 197689 g197689 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 373 g373 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 33268) h  -- d = 33268: 43^2 | 3697+1
    rw [show (2:ℕ) ^ 33268 = (2 ^ 200) ^ 166 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 166 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g133073 : 133073 ∈ P := S2 133073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 133073 (by norm_num))
    have g7393 : 7393 ∈ P := S1 7393 (by norm_num) (by norm_num) (hnz (by norm_num)) 133073 g133073 (by norm_num)
    have g3697 : 3697 ∈ P := S1 3697 (by norm_num) (by norm_num) (hnz (by norm_num)) 7393 g7393 (by norm_num)
    exact S6 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 3697 g3697 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 33316) h  -- d = 33316: 5 | 29+1, 19+1
    rw [show (2:ℕ) ^ 33316 = (2 ^ 200) ^ 166 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 166 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g399793 : 399793 ∈ P := S2 399793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 399793 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 399793 g399793 (by norm_num)
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 399793 g399793 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 33412) h  -- d = 33412: 5^2 | 133649+1
    rw [show (2:ℕ) ^ 33412 = (2 ^ 200) ^ 167 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 167 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g133649 : 133649 ∈ P := S2 133649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 133649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 133649 g133649 (by norm_num)

theorem y86_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({33532, 33548, 33772, 33844, 34084, 34156, 34172, 34508, 34564, 34588, 34652, 34724, 34772, 34852, 34924, 34948, 35012, 35348, 35356, 35468, 35548, 35692, 35876, 35884, 35996} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 33532) h  -- d = 33532: 17 | 2^33532+1, 134129+1
    rw [show (2:ℕ) ^ 33532 = (2 ^ 200) ^ 167 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 167 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g134129 : 134129 ∈ P := S2 134129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 134129 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 134129 g134129 (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 33844) h  -- d = 33844: 23 | 9476321+1, 137+1
    rw [show (2:ℕ) ^ 33844 = (2 ^ 200) ^ 169 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 169 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9476321 : 9476321 ∈ P := S2 9476321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9476321 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 9476321 g9476321 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34084) h  -- d = 34084: 23 | 137+1, 367+1
    rw [show (2:ℕ) ^ 34084 = (2 ^ 200) ^ 170 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 170 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g136337 : 136337 ∈ P := S2 136337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 136337 (by norm_num))
    have g733 : 733 ∈ P := S1 733 (by norm_num) (by norm_num) (hnz (by norm_num)) 136337 g136337 (by norm_num)
    have g367 : 367 ∈ P := S1 367 (by norm_num) (by norm_num) (hnz (by norm_num)) 733 g733 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 367 g367 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34156) h  -- d = 34156: 5 | 29+1, 19+1
    rw [show (2:ℕ) ^ 34156 = (2 ^ 200) ^ 170 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 170 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1366241 : 1366241 ∈ P := S2 1366241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1366241 (by norm_num))
    have g227707 : 227707 ∈ P := S1 227707 (by norm_num) (by norm_num) (hnz (by norm_num)) 1366241 g1366241 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 227707 g227707 (by norm_num)
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 227707 g227707 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 151 g151 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34172) h  -- d = 34172: 5^2 | 449+1
    rw [show (2:ℕ) ^ 34172 = (2 ^ 200) ^ 170 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 170 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20366513 : 20366513 ∈ P := S2 20366513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20366513 (by norm_num))
    have g161639 : 161639 ∈ P := S1 161639 (by norm_num) (by norm_num) (hnz (by norm_num)) 20366513 g20366513 (by norm_num)
    have g449 : 449 ∈ P := S1 449 (by norm_num) (by norm_num) (hnz (by norm_num)) 161639 g161639 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 449 g449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34508) h  -- d = 34508: 5 | 21947089+1, 19+1
    rw [show (2:ℕ) ^ 34508 = (2 ^ 200) ^ 172 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 172 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21947089 : 21947089 ∈ P := S2 21947089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21947089 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 21947089 g21947089 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 21947089 g21947089 19 g19 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34652) h  -- d = 34652: 5 | 1524689+1, 59+1
    rw [show (2:ℕ) ^ 34652 = (2 ^ 200) ^ 173 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 173 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1524689 : 1524689 ∈ P := S2 1524689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1524689 (by norm_num))
    have g5647 : 5647 ∈ P := S1 5647 (by norm_num) (by norm_num) (hnz (by norm_num)) 1524689 g1524689 (by norm_num)
    have g353 : 353 ∈ P := S1 353 (by norm_num) (by norm_num) (hnz (by norm_num)) 5647 g5647 (by norm_num)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 353 g353 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1524689 g1524689 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34724) h  -- d = 34724: 23 | 277793+1, 137+1
    rw [show (2:ℕ) ^ 34724 = (2 ^ 200) ^ 173 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 173 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g277793 : 277793 ∈ P := S2 277793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 277793 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 277793 g277793 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34772) h  -- d = 34772: 7^2 | 2086321+1
    rw [show (2:ℕ) ^ 34772 = (2 ^ 200) ^ 173 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 173 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2086321 : 2086321 ∈ P := S2 2086321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2086321 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2086321 g2086321 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34852) h  -- d = 34852: 5^2 | 836449+1
    rw [show (2:ℕ) ^ 34852 = (2 ^ 200) ^ 174 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 174 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1672897 : 1672897 ∈ P := S2 1672897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1672897 (by norm_num))
    have g836449 : 836449 ∈ P := S1 836449 (by norm_num) (by norm_num) (hnz (by norm_num)) 1672897 g1672897 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 836449 g836449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34924) h  -- d = 34924: 5 | 59+1, 829+1
    rw [show (2:ℕ) ^ 34924 = (2 ^ 200) ^ 174 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 174 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5168753 : 5168753 ∈ P := S2 5168753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5168753 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 5168753 g5168753 (by norm_num)
    have g3073313 : 3073313 ∈ P := S2 3073313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3073313 (by norm_num))
    have g4973 : 4973 ∈ P := S1 4973 (by norm_num) (by norm_num) (hnz (by norm_num)) 3073313 g3073313 (by norm_num)
    have g829 : 829 ∈ P := S1 829 (by norm_num) (by norm_num) (hnz (by norm_num)) 4973 g4973 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 829 g829 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 34948) h  -- d = 34948: 17 | 2^34948+1, 373+1
    rw [show (2:ℕ) ^ 34948 = (2 ^ 200) ^ 174 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 174 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2516257 : 2516257 ∈ P := S2 2516257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2516257 (by norm_num))
    have g373 : 373 ∈ P := S1 373 (by norm_num) (by norm_num) (hnz (by norm_num)) 2516257 g2516257 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 373 g373 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35012) h  -- d = 35012: 5 | 840289+1, 7639+1
    rw [show (2:ℕ) ^ 35012 = (2 ^ 200) ^ 175 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 175 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g840289 : 840289 ∈ P := S2 840289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 840289 (by norm_num))
    have g7639 : 7639 ∈ P := S1 7639 (by norm_num) (by norm_num) (hnz (by norm_num)) 840289 g840289 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 840289 g840289 7639 g7639 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35348) h  -- d = 35348: 17 | 2^35348+1, 706961+1
    rw [show (2:ℕ) ^ 35348 = (2 ^ 200) ^ 176 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 176 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g706961 : 706961 ∈ P := S2 706961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 706961 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 706961 g706961 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35356) h  -- d = 35356: 23 | 137+1, 22447+1
    rw [show (2:ℕ) ^ 35356 = (2 ^ 200) ^ 176 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 176 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g38608753 : 38608753 ∈ P := S2 38608753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38608753 (by norm_num))
    have g448939 : 448939 ∈ P := S1 448939 (by norm_num) (by norm_num) (hnz (by norm_num)) 38608753 g38608753 (by norm_num)
    have g22447 : 22447 ∈ P := S1 22447 (by norm_num) (by norm_num) (hnz (by norm_num)) 448939 g448939 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 22447 g22447 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35468) h  -- d = 35468: 17 | 2^35468+1, 509+1
    rw [show (2:ℕ) ^ 35468 = (2 ^ 200) ^ 177 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 177 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1560593 : 1560593 ∈ P := S2 1560593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1560593 (by norm_num))
    have g509 : 509 ∈ P := S1 509 (by norm_num) (by norm_num) (hnz (by norm_num)) 1560593 g1560593 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 509 g509 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35548) h  -- d = 35548: 5 | 2459+1, 19+1
    rw [show (2:ℕ) ^ 35548 = (2 ^ 200) ^ 177 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 177 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26021137 : 26021137 ∈ P := S2 26021137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26021137 (by norm_num))
    have g2459 : 2459 ∈ P := S1 2459 (by norm_num) (by norm_num) (hnz (by norm_num)) 26021137 g26021137 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 26021137 g26021137 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2459 g2459 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35692) h  -- d = 35692: 7^2 | 97+1
    rw [show (2:ℕ) ^ 35692 = (2 ^ 200) ^ 178 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 178 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7423937 : 7423937 ∈ P := S2 7423937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7423937 (by norm_num))
    have g193 : 193 ∈ P := S1 193 (by norm_num) (by norm_num) (hnz (by norm_num)) 7423937 g7423937 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 193 g193 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35876) h  -- d = 35876: 23 | 137+1, 2207+1
    rw [show (2:ℕ) ^ 35876 = (2 ^ 200) ^ 179 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 179 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g12915361 : 12915361 ∈ P := S2 12915361 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12915361 (by norm_num))
    have g6457681 : 6457681 ∈ P := S1 6457681 (by norm_num) (by norm_num) (hnz (by norm_num)) 12915361 g12915361 (by norm_num)
    have g2207 : 2207 ∈ P := S1 2207 (by norm_num) (by norm_num) (hnz (by norm_num)) 6457681 g6457681 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 2207 g2207 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35884) h  -- d = 35884: 17 | 2^35884+1, 509+1
    rw [show (2:ℕ) ^ 35884 = (2 ^ 200) ^ 179 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 179 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g143537 : 143537 ∈ P := S2 143537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 143537 (by norm_num))
    have g509 : 509 ∈ P := S1 509 (by norm_num) (by norm_num) (hnz (by norm_num)) 143537 g143537 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 509 g509 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 35996) h  -- d = 35996: 7 | 13+1, 3877+1
    rw [show (2:ℕ) ^ 35996 = (2 ^ 200) ^ 179 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 179 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12094657 : 12094657 ∈ P := S2 12094657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12094657 (by norm_num))
    have g6047329 : 6047329 ∈ P := S1 6047329 (by norm_num) (by norm_num) (hnz (by norm_num)) 12094657 g12094657 (by norm_num)
    have g604733 : 604733 ∈ P := S1 604733 (by norm_num) (by norm_num) (hnz (by norm_num)) 6047329 g6047329 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 604733 g604733 (by norm_num)
    have g7753 : 7753 ∈ P := S1 7753 (by norm_num) (by norm_num) (hnz (by norm_num)) 604733 g604733 (by norm_num)
    have g3877 : 3877 ∈ P := S1 3877 (by norm_num) (by norm_num) (hnz (by norm_num)) 7753 g7753 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 3877 g3877 (by norm_num) (by norm_num)) (by norm_num)

theorem y86_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({36196, 36268, 36412, 36604, 36628, 36812, 36884, 36956, 37108, 37172, 37244, 37564, 37652, 37732, 37964, 37988, 38044, 38156, 38188, 38348, 38452, 38516, 38524, 38572, 38788} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 36196) h  -- d = 36196: 17 | 2^36196+1, 883+1
    rw [show (2:ℕ) ^ 36196 = (2 ^ 200) ^ 180 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 180 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g434353 : 434353 ∈ P := S2 434353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 434353 (by norm_num))
    have g5297 : 5297 ∈ P := S1 5297 (by norm_num) (by norm_num) (hnz (by norm_num)) 434353 g434353 (by norm_num)
    have g883 : 883 ∈ P := S1 883 (by norm_num) (by norm_num) (hnz (by norm_num)) 5297 g5297 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 883 g883 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 36268) h  -- d = 36268: 5^2 | 599+1
    rw [show (2:ℕ) ^ 36268 = (2 ^ 200) ^ 181 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 181 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3046513 : 3046513 ∈ P := S2 3046513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3046513 (by norm_num))
    have g599 : 599 ∈ P := S1 599 (by norm_num) (by norm_num) (hnz (by norm_num)) 3046513 g3046513 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 599 g599 (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 36628) h  -- d = 36628: 5 | 24419+1, 19+1
    rw [show (2:ℕ) ^ 36628 = (2 ^ 200) ^ 183 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 183 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g146513 : 146513 ∈ P := S2 146513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 146513 (by norm_num))
    have g24419 : 24419 ∈ P := S1 24419 (by norm_num) (by norm_num) (hnz (by norm_num)) 146513 g146513 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 24419 g24419 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 24419 g24419 19 g19 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 36956) h  -- d = 36956: 7 | 1182593+1, 13+1
    rw [show (2:ℕ) ^ 36956 = (2 ^ 200) ^ 184 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 184 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1182593 : 1182593 ∈ P := S2 1182593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1182593 (by norm_num))
    have g27790913 : 27790913 ∈ P := S2 27790913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27790913 (by norm_num))
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 27790913 g27790913 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1182593 g1182593 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37108) h  -- d = 37108: 5 | 10241809+1, 59+1
    rw [show (2:ℕ) ^ 37108 = (2 ^ 200) ^ 185 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 185 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10241809 : 10241809 ∈ P := S2 10241809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10241809 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 10241809 g10241809 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 10241809 g10241809 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37172) h  -- d = 37172: 5 | 89+1, 179+1
    rw [show (2:ℕ) ^ 37172 = (2 ^ 200) ^ 185 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 185 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1784257 : 1784257 ∈ P := S2 1784257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1784257 (by norm_num))
    have g127447 : 127447 ∈ P := S1 127447 (by norm_num) (by norm_num) (hnz (by norm_num)) 1784257 g1784257 (by norm_num)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 127447 g127447 (by norm_num)
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 127447 g127447 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 179 g179 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37244) h  -- d = 37244: 7 | 19664833+1, 13+1
    rw [show (2:ℕ) ^ 37244 = (2 ^ 200) ^ 186 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 186 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19664833 : 19664833 ∈ P := S2 19664833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19664833 (by norm_num))
    have g1191809 : 1191809 ∈ P := S2 1191809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1191809 (by norm_num))
    have g39727 : 39727 ∈ P := S1 39727 (by norm_num) (by norm_num) (hnz (by norm_num)) 1191809 g1191809 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 39727 g39727 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 19664833 g19664833 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37564) h  -- d = 37564: 17 | 2^37564+1, 271+1
    rw [show (2:ℕ) ^ 37564 = (2 ^ 200) ^ 187 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 187 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8564593 : 8564593 ∈ P := S2 8564593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8564593 (by norm_num))
    have g3793 : 3793 ∈ P := S1 3793 (by norm_num) (by norm_num) (hnz (by norm_num)) 8564593 g8564593 (by norm_num)
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 3793 g3793 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 271 g271 (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 37988) h  -- d = 37988: 7 | 18690097+1, 41719+1
    rw [show (2:ℕ) ^ 37988 = (2 ^ 200) ^ 189 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 189 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18690097 : 18690097 ∈ P := S2 18690097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18690097 (by norm_num))
    have g1335007 : 1335007 ∈ P := S1 1335007 (by norm_num) (by norm_num) (hnz (by norm_num)) 18690097 g18690097 (by norm_num)
    have g41719 : 41719 ∈ P := S1 41719 (by norm_num) (by norm_num) (hnz (by norm_num)) 1335007 g1335007 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 18690097 g18690097 41719 g41719 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 38044) h  -- d = 38044: 7 | 42152753+1, 643+1
    rw [show (2:ℕ) ^ 38044 = (2 ^ 200) ^ 190 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 190 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g42152753 : 42152753 ∈ P := S2 42152753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42152753 (by norm_num))
    have g456529 : 456529 ∈ P := S2 456529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 456529 (by norm_num))
    have g643 : 643 ∈ P := S1 643 (by norm_num) (by norm_num) (hnz (by norm_num)) 456529 g456529 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 42152753 g42152753 643 g643 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 38156) h  -- d = 38156: 5 | 3769+1, 29+1
    rw [show (2:ℕ) ^ 38156 = (2 ^ 200) ^ 190 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 190 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1220993 : 1220993 ∈ P := S2 1220993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1220993 (by norm_num))
    have g7537 : 7537 ∈ P := S1 7537 (by norm_num) (by norm_num) (hnz (by norm_num)) 1220993 g1220993 (by norm_num)
    have g3769 : 3769 ∈ P := S1 3769 (by norm_num) (by norm_num) (hnz (by norm_num)) 7537 g7537 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 3769 g3769 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3769 g3769 29 g29 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 38452) h  -- d = 38452: 5 | 102539+1, 1709+1
    rw [show (2:ℕ) ^ 38452 = (2 ^ 200) ^ 192 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 192 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g615233 : 615233 ∈ P := S2 615233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 615233 (by norm_num))
    have g102539 : 102539 ∈ P := S1 102539 (by norm_num) (by norm_num) (hnz (by norm_num)) 615233 g615233 (by norm_num)
    have g1709 : 1709 ∈ P := S1 1709 (by norm_num) (by norm_num) (hnz (by norm_num)) 102539 g102539 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 102539 g102539 1709 g1709 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 38516) h  -- d = 38516: 13^2 | 337+1
    rw [show (2:ℕ) ^ 38516 = (2 ^ 200) ^ 192 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 192 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15098273 : 15098273 ∈ P := S2 15098273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15098273 (by norm_num))
    have g337 : 337 ∈ P := S1 337 (by norm_num) (by norm_num) (hnz (by norm_num)) 15098273 g15098273 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 337 g337 (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 38788) h  -- d = 38788: 19 | 155153+1, 227+1
    rw [show (2:ℕ) ^ 38788 = (2 ^ 200) ^ 193 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 193 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g155153 : 155153 ∈ P := S2 155153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 155153 (by norm_num))
    have g1361 : 1361 ∈ P := S1 1361 (by norm_num) (by norm_num) (hnz (by norm_num)) 155153 g155153 (by norm_num)
    have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 1361 g1361 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 155153 g155153 227 g227 (by norm_num) (by norm_num)) (by norm_num)

theorem y86_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({38884, 39068, 39148, 39316, 39356, 39404, 39436, 39548, 39692, 39716, 39892, 40036, 40444, 40532, 40564, 40676, 40972, 41564, 41708, 41732, 41852, 41908, 42356, 42388, 42452} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 38884) h  -- d = 38884: 13^2 | 933217+1
    rw [show (2:ℕ) ^ 38884 = (2 ^ 200) ^ 194 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 194 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g933217 : 933217 ∈ P := S2 933217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 933217 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 933217 g933217 (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39316) h  -- d = 39316: 5^2 | 4799+1
    rw [show (2:ℕ) ^ 39316 = (2 ^ 200) ^ 196 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 196 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35069873 : 35069873 ∈ P := S2 35069873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35069873 (by norm_num))
    have g28793 : 28793 ∈ P := S1 28793 (by norm_num) (by norm_num) (hnz (by norm_num)) 35069873 g35069873 (by norm_num)
    have g4799 : 4799 ∈ P := S1 4799 (by norm_num) (by norm_num) (hnz (by norm_num)) 28793 g28793 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4799 g4799 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39356) h  -- d = 39356: 17 | 2^39356+1, 1259393+1
    rw [show (2:ℕ) ^ 39356 = (2 ^ 200) ^ 196 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 196 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1259393 : 1259393 ∈ P := S2 1259393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1259393 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 1259393 g1259393 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39404) h  -- d = 39404: 5 | 29+1, 19+1
    rw [show (2:ℕ) ^ 39404 = (2 ^ 200) ^ 197 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 197 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8826497 : 8826497 ∈ P := S2 8826497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8826497 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 8826497 g8826497 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 8826497 g8826497 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 39436) h  -- d = 39436: 7^2 | 4409+1
    rw [show (2:ℕ) ^ 39436 = (2 ^ 200) ^ 197 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 197 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1419697 : 1419697 ∈ P := S2 1419697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1419697 (by norm_num))
    have g4409 : 4409 ∈ P := S1 4409 (by norm_num) (by norm_num) (hnz (by norm_num)) 1419697 g1419697 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4409 g4409 (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 40444) h  -- d = 40444: 5 | 1009+1, 19+1
    rw [show (2:ℕ) ^ 40444 = (2 ^ 200) ^ 202 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 202 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g970657 : 970657 ∈ P := S2 970657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 970657 (by norm_num))
    have g1009 : 1009 ∈ P := S1 1009 (by norm_num) (by norm_num) (hnz (by norm_num)) 970657 g970657 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 970657 g970657 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1009 g1009 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 40532) h  -- d = 40532: 5 | 1783409+1, 59+1
    rw [show (2:ℕ) ^ 40532 = (2 ^ 200) ^ 202 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 202 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1783409 : 1783409 ∈ P := S2 1783409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1783409 (by norm_num))
    have g59447 : 59447 ∈ P := S1 59447 (by norm_num) (by norm_num) (hnz (by norm_num)) 1783409 g1783409 (by norm_num)
    have g2477 : 2477 ∈ P := S1 2477 (by norm_num) (by norm_num) (hnz (by norm_num)) 59447 g59447 (by norm_num)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 2477 g2477 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1783409 g1783409 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 40564) h  -- d = 40564: 5 | 486769+1, 19+1
    rw [show (2:ℕ) ^ 40564 = (2 ^ 200) ^ 202 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 202 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g486769 : 486769 ∈ P := S2 486769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 486769 (by norm_num))
    have g48677 : 48677 ∈ P := S1 48677 (by norm_num) (by norm_num) (hnz (by norm_num)) 486769 g486769 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 48677 g48677 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 486769 g486769 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 40676) h  -- d = 40676: 17 | 2^40676+1, 10250353+1
    rw [show (2:ℕ) ^ 40676 = (2 ^ 200) ^ 203 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 203 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10250353 : 10250353 ∈ P := S2 10250353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10250353 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 10250353 g10250353 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 40972) h  -- d = 40972: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 40972 = (2 ^ 200) ^ 204 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 204 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4424977 : 4424977 ∈ P := S2 4424977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4424977 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 4424977 g4424977 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    have g59797 : 59797 ∈ P := S1 59797 (by norm_num) (by norm_num) (hnz (by norm_num)) 4424977 g4424977 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 59797 g59797 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 41564) h  -- d = 41564: 17 | 2^41564+1, 101+1
    rw [show (2:ℕ) ^ 41564 = (2 ^ 200) ^ 207 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 207 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3325121 : 3325121 ∈ P := S2 3325121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3325121 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 3325121 g3325121 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 101 g101 (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42388) h  -- d = 42388: 23 | 367+1, 137+1
    rw [show (2:ℕ) ^ 42388 = (2 ^ 200) ^ 211 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 211 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g169553 : 169553 ∈ P := S2 169553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 169553 (by norm_num))
    have g367 : 367 ∈ P := S1 367 (by norm_num) (by norm_num) (hnz (by norm_num)) 169553 g169553 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 367 g367 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42452) h  -- d = 42452: 7 | 13+1, 181+1
    rw [show (2:ℕ) ^ 42452 = (2 ^ 200) ^ 212 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 212 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2037697 : 2037697 ∈ P := S2 2037697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2037697 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2037697 g2037697 (by norm_num)
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 2037697 g2037697 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 181 g181 (by norm_num) (by norm_num)) (by norm_num)

theorem y86_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({42604, 42628, 42932, 42956, 43084, 43196, 43324, 43412, 43444, 43492, 43564, 43636, 43828, 43916, 43948, 44108, 44692, 44708, 44956, 45148, 45412, 45572, 45596, 45748, 45772} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43412) h  -- d = 43412: 23 | 137+1, 827+1
    rw [show (2:ℕ) ^ 43412 = (2 ^ 200) ^ 217 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 217 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g347297 : 347297 ∈ P := S2 347297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 347297 (by norm_num))
    have g8269 : 8269 ∈ P := S1 8269 (by norm_num) (by norm_num) (hnz (by norm_num)) 347297 g347297 (by norm_num)
    have g827 : 827 ∈ P := S1 827 (by norm_num) (by norm_num) (hnz (by norm_num)) 8269 g8269 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 827 g827 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43444) h  -- d = 43444: 5 | 521329+1, 1409+1
    rw [show (2:ℕ) ^ 43444 = (2 ^ 200) ^ 217 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 217 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g521329 : 521329 ∈ P := S2 521329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 521329 (by norm_num))
    have g1409 : 1409 ∈ P := S1 1409 (by norm_num) (by norm_num) (hnz (by norm_num)) 521329 g521329 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 521329 g521329 1409 g1409 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43492) h  -- d = 43492: 5 | 173969+1, 139+1
    rw [show (2:ℕ) ^ 43492 = (2 ^ 200) ^ 217 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 217 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g173969 : 173969 ∈ P := S2 173969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 173969 (by norm_num))
    have g11953 : 11953 ∈ P := S2 11953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11953 (by norm_num))
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 11953 g11953 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 173969 g173969 139 g139 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43916) h  -- d = 43916: 13^2 | 2027+1
    rw [show (2:ℕ) ^ 43916 = (2 ^ 200) ^ 219 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 219 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g526993 : 526993 ∈ P := S2 526993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 526993 (by norm_num))
    have g20269 : 20269 ∈ P := S1 20269 (by norm_num) (by norm_num) (hnz (by norm_num)) 526993 g526993 (by norm_num)
    have g2027 : 2027 ∈ P := S1 2027 (by norm_num) (by norm_num) (hnz (by norm_num)) 20269 g20269 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2027 g2027 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43948) h  -- d = 43948: 17^2 | 577+1
    rw [show (2:ℕ) ^ 43948 = (2 ^ 200) ^ 219 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 219 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g527377 : 527377 ∈ P := S2 527377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 527377 (by norm_num))
    have g577 : 577 ∈ P := S1 577 (by norm_num) (by norm_num) (hnz (by norm_num)) 527377 g527377 (by norm_num)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 577 g577 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 44108) h  -- d = 44108: 17 | 2^44108+1, 1940753+1
    rw [show (2:ℕ) ^ 44108 = (2 ^ 200) ^ 220 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 220 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1940753 : 1940753 ∈ P := S2 1940753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1940753 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 1940753 g1940753 (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 44956) h  -- d = 44956: 5 | 59+1, 1019+1
    rw [show (2:ℕ) ^ 44956 = (2 ^ 200) ^ 224 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 224 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4315777 : 4315777 ∈ P := S2 4315777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4315777 (by norm_num))
    have g353 : 353 ∈ P := S1 353 (by norm_num) (by norm_num) (hnz (by norm_num)) 4315777 g4315777 (by norm_num)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 353 g353 (by norm_num)
    have g6113 : 6113 ∈ P := S1 6113 (by norm_num) (by norm_num) (hnz (by norm_num)) 4315777 g4315777 (by norm_num)
    have g1019 : 1019 ∈ P := S1 1019 (by norm_num) (by norm_num) (hnz (by norm_num)) 6113 g6113 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 1019 g1019 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45148) h  -- d = 45148: 11^2 | 722369+1
    rw [show (2:ℕ) ^ 45148 = (2 ^ 200) ^ 225 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 225 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g722369 : 722369 ∈ P := S2 722369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 722369 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 722369 g722369 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45412) h  -- d = 45412: 547 | 3^7+1, 31606753+1
    rw [show (2:ℕ) ^ 45412 = (2 ^ 200) ^ 227 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 227 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g31606753 : 31606753 ∈ P := S2 31606753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31606753 (by norm_num))
    exact S8 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 31606753 g31606753 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45572) h  -- d = 45572: 7 | 83+1, 181+1
    rw [show (2:ℕ) ^ 45572 = (2 ^ 200) ^ 227 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 227 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g40832513 : 40832513 ∈ P := S2 40832513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40832513 (by norm_num))
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 40832513 g40832513 (by norm_num)
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 40832513 g40832513 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 181 g181 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45596) h  -- d = 45596: 11 | 28999057+1, 2441+1
    rw [show (2:ℕ) ^ 45596 = (2 ^ 200) ^ 227 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 227 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28999057 : 28999057 ∈ P := S2 28999057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28999057 (by norm_num))
    have g1318139 : 1318139 ∈ P := S1 1318139 (by norm_num) (by norm_num) (hnz (by norm_num)) 28999057 g28999057 (by norm_num)
    have g2441 : 2441 ∈ P := S1 2441 (by norm_num) (by norm_num) (hnz (by norm_num)) 1318139 g1318139 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 28999057 g28999057 2441 g2441 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45748) h  -- d = 45748: 5 | 29+1, 7559+1
    rw [show (2:ℕ) ^ 45748 = (2 ^ 200) ^ 228 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 228 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21044081 : 21044081 ∈ P := S2 21044081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21044081 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 21044081 g21044081 (by norm_num)
    have g120943 : 120943 ∈ P := S1 120943 (by norm_num) (by norm_num) (hnz (by norm_num)) 21044081 g21044081 (by norm_num)
    have g7559 : 7559 ∈ P := S1 7559 (by norm_num) (by norm_num) (hnz (by norm_num)) 120943 g120943 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 7559 g7559 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45772) h  -- d = 45772: 17 | 2^45772+1, 183089+1
    rw [show (2:ℕ) ^ 45772 = (2 ^ 200) ^ 228 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 228 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g183089 : 183089 ∈ P := S2 183089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 183089 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 183089 g183089 (by norm_num)

theorem y86_c7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({45868, 45932, 45956, 45964, 46012, 46196, 46468, 46796, 46868, 46876, 47116, 47228, 47332, 47452, 47468, 47636, 47692, 47708, 47764, 47836, 48028, 48044, 48452, 48476, 48628} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45868) h  -- d = 45868: 5^2 | 1699+1
    rw [show (2:ℕ) ^ 45868 = (2 ^ 200) ^ 229 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 229 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g183473 : 183473 ∈ P := S2 183473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 183473 (by norm_num))
    have g10193 : 10193 ∈ P := S1 10193 (by norm_num) (by norm_num) (hnz (by norm_num)) 183473 g183473 (by norm_num)
    have g1699 : 1699 ∈ P := S1 1699 (by norm_num) (by norm_num) (hnz (by norm_num)) 10193 g10193 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1699 g1699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45932) h  -- d = 45932: 7 | 367457+1, 13+1
    rw [show (2:ℕ) ^ 45932 = (2 ^ 200) ^ 229 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 229 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g367457 : 367457 ∈ P := S2 367457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 367457 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 367457 g367457 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 367457 g367457 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45956) h  -- d = 45956: 7 | 41+1, 13+1
    rw [show (2:ℕ) ^ 45956 = (2 ^ 200) ^ 229 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 229 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14338273 : 14338273 ∈ P := S2 14338273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14338273 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 14338273 g14338273 (by norm_num)
    have g9203 : 9203 ∈ P := S1 9203 (by norm_num) (by norm_num) (hnz (by norm_num)) 14338273 g14338273 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 9203 g9203 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45964) h  -- d = 45964: 5 | 551569+1, 19+1
    rw [show (2:ℕ) ^ 45964 = (2 ^ 200) ^ 229 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 229 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g551569 : 551569 ∈ P := S2 551569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 551569 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 551569 g551569 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 551569 g551569 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 46012) h  -- d = 46012: 5 | 1104289+1, 10039+1
    rw [show (2:ℕ) ^ 46012 = (2 ^ 200) ^ 230 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 230 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1104289 : 1104289 ∈ P := S2 1104289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1104289 (by norm_num))
    have g10039 : 10039 ∈ P := S1 10039 (by norm_num) (by norm_num) (hnz (by norm_num)) 1104289 g1104289 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1104289 g1104289 10039 g10039 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 46196) h  -- d = 46196: 17^2 | 577+1
    rw [show (2:ℕ) ^ 46196 = (2 ^ 200) ^ 230 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 230 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1478273 : 1478273 ∈ P := S2 1478273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1478273 (by norm_num))
    have g577 : 577 ∈ P := S1 577 (by norm_num) (by norm_num) (hnz (by norm_num)) 1478273 g1478273 (by norm_num)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 577 g577 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 46468) h  -- d = 46468: 5^2 | 1672849+1
    rw [show (2:ℕ) ^ 46468 = (2 ^ 200) ^ 232 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 232 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1672849 : 1672849 ∈ P := S2 1672849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1672849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1672849 g1672849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 46796) h  -- d = 46796: 5^2 | 199+1
    rw [show (2:ℕ) ^ 46796 = (2 ^ 200) ^ 233 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 233 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g34254673 : 34254673 ∈ P := S2 34254673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34254673 (by norm_num))
    have g462901 : 462901 ∈ P := S1 462901 (by norm_num) (by norm_num) (hnz (by norm_num)) 34254673 g34254673 (by norm_num)
    have g397 : 397 ∈ P := S1 397 (by norm_num) (by norm_num) (hnz (by norm_num)) 462901 g462901 (by norm_num)
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 397 g397 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 46868) h  -- d = 46868: 23 | 8998657+1, 137+1
    rw [show (2:ℕ) ^ 46868 = (2 ^ 200) ^ 234 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 234 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8998657 : 8998657 ∈ P := S2 8998657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8998657 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 8998657 g8998657 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 46876) h  -- d = 46876: 17 | 2^46876+1, 101+1
    rw [show (2:ℕ) ^ 46876 = (2 ^ 200) ^ 234 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 234 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g41813393 : 41813393 ∈ P := S2 41813393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41813393 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 41813393 g41813393 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 101 g101 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 47116) h  -- d = 47116: 5 | 2261569+1, 19+1
    rw [show (2:ℕ) ^ 47116 = (2 ^ 200) ^ 235 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 235 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4523137 : 4523137 ∈ P := S2 4523137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4523137 (by norm_num))
    have g2261569 : 2261569 ∈ P := S1 2261569 (by norm_num) (by norm_num) (hnz (by norm_num)) 4523137 g4523137 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2261569 g2261569 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2261569 g2261569 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 47228) h  -- d = 47228: 17 | 2^47228+1, 7178657+1
    rw [show (2:ℕ) ^ 47228 = (2 ^ 200) ^ 236 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 236 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7178657 : 7178657 ∈ P := S2 7178657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7178657 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 7178657 g7178657 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 47332) h  -- d = 47332: 5 | 29+1, 31159+1
    rw [show (2:ℕ) ^ 47332 = (2 ^ 200) ^ 236 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 236 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19879441 : 19879441 ∈ P := S2 19879441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19879441 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 19879441 g19879441 (by norm_num)
    have g31159 : 31159 ∈ P := S1 31159 (by norm_num) (by norm_num) (hnz (by norm_num)) 19879441 g19879441 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 31159 g31159 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 47452) h  -- d = 47452: 17 | 2^47452+1, 4175777+1
    rw [show (2:ℕ) ^ 47452 = (2 ^ 200) ^ 237 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 237 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4175777 : 4175777 ∈ P := S2 4175777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4175777 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 4175777 g4175777 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 47468) h  -- d = 47468: 23 | 569617+1, 137+1
    rw [show (2:ℕ) ^ 47468 = (2 ^ 200) ^ 237 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 237 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g569617 : 569617 ∈ P := S2 569617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 569617 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 569617 g569617 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 47636) h  -- d = 47636: 7^2 | 571633+1
    rw [show (2:ℕ) ^ 47636 = (2 ^ 200) ^ 238 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 238 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g571633 : 571633 ∈ P := S2 571633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 571633 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 571633 g571633 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 47692) h  -- d = 47692: 5 | 190769+1, 6359+1
    rw [show (2:ℕ) ^ 47692 = (2 ^ 200) ^ 238 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 238 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g190769 : 190769 ∈ P := S2 190769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 190769 (by norm_num))
    have g6359 : 6359 ∈ P := S1 6359 (by norm_num) (by norm_num) (hnz (by norm_num)) 190769 g190769 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 190769 g190769 6359 g6359 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 47708) h  -- d = 47708: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 47708 = (2 ^ 200) ^ 238 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 238 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4389137 : 4389137 ∈ P := S2 4389137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4389137 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 4389137 g4389137 (by norm_num)
    have g18757 : 18757 ∈ P := S1 18757 (by norm_num) (by norm_num) (hnz (by norm_num)) 4389137 g4389137 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 18757 g18757 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 47764) h  -- d = 47764: 5^2 | 4549+1
    rw [show (2:ℕ) ^ 47764 = (2 ^ 200) ^ 238 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 238 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g191057 : 191057 ∈ P := S2 191057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 191057 (by norm_num))
    have g4549 : 4549 ∈ P := S1 4549 (by norm_num) (by norm_num) (hnz (by norm_num)) 191057 g191057 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4549 g4549 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 47836) h  -- d = 47836: 23 | 574033+1, 137+1
    rw [show (2:ℕ) ^ 47836 = (2 ^ 200) ^ 239 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 239 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g574033 : 574033 ∈ P := S2 574033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 574033 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 574033 g574033 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 48028) h  -- d = 48028: 137 | 547+1, 821+1
    rw [show (2:ℕ) ^ 48028 = (2 ^ 200) ^ 240 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 240 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g192113 : 192113 ∈ P := S2 192113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 192113 (by norm_num))
    have g821 : 821 ∈ P := S1 821 (by norm_num) (by norm_num) (hnz (by norm_num)) 192113 g192113 (by norm_num)
    exact absurd (S3 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 821 g821 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 48044) h  -- d = 48044: 17 | 2^48044+1, 4035697+1
    rw [show (2:ℕ) ^ 48044 = (2 ^ 200) ^ 240 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 240 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4035697 : 4035697 ∈ P := S2 4035697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4035697 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 4035697 g4035697 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 48452) h  -- d = 48452: 17 | 2^48452+1, 271+1
    rw [show (2:ℕ) ^ 48452 = (2 ^ 200) ^ 242 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 242 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24419809 : 24419809 ∈ P := S2 24419809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24419809 (by norm_num))
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 24419809 g24419809 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 271 g271 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 48476) h  -- d = 48476: 5 | 139+1, 19+1
    rw [show (2:ℕ) ^ 48476 = (2 ^ 200) ^ 242 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 242 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1745137 : 1745137 ∈ P := S2 1745137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1745137 (by norm_num))
    have g11953 : 11953 ∈ P := S1 11953 (by norm_num) (by norm_num) (hnz (by norm_num)) 1745137 g1745137 (by norm_num)
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 11953 g11953 (by norm_num)
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 1745137 g1745137 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 139 g139 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 48628) h  -- d = 48628: 5^2 | 778049+1
    rw [show (2:ℕ) ^ 48628 = (2 ^ 200) ^ 243 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 243 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g778049 : 778049 ∈ P := S2 778049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 778049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 778049 g778049 (by norm_num)

theorem y86_c8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({48812, 48908, 49052, 49204, 49484, 49492, 49652, 49748, 50044, 50108, 50188, 50212, 50444, 50452, 50612, 50636, 50684, 50756, 50812, 50956, 50972, 51236, 51316, 51364, 51412} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 48812) h  -- d = 48812: 5 | 19+1, 1709+1
    rw [show (2:ℕ) ^ 48812 = (2 ^ 200) ^ 244 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 244 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17962817 : 17962817 ∈ P := S2 17962817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17962817 (by norm_num))
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 17962817 g17962817 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    have g41011 : 41011 ∈ P := S1 41011 (by norm_num) (by norm_num) (hnz (by norm_num)) 17962817 g17962817 (by norm_num)
    have g10253 : 10253 ∈ P := S1 10253 (by norm_num) (by norm_num) (hnz (by norm_num)) 41011 g41011 (by norm_num)
    have g1709 : 1709 ∈ P := S1 1709 (by norm_num) (by norm_num) (hnz (by norm_num)) 10253 g10253 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 1709 g1709 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 48908) h  -- d = 48908: 7^2 | 587+1
    rw [show (2:ℕ) ^ 48908 = (2 ^ 200) ^ 244 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 244 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14672401 : 14672401 ∈ P := S2 14672401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14672401 (by norm_num))
    have g14081 : 14081 ∈ P := S1 14081 (by norm_num) (by norm_num) (hnz (by norm_num)) 14672401 g14672401 (by norm_num)
    have g2347 : 2347 ∈ P := S1 2347 (by norm_num) (by norm_num) (hnz (by norm_num)) 14081 g14081 (by norm_num)
    have g587 : 587 ∈ P := S1 587 (by norm_num) (by norm_num) (hnz (by norm_num)) 2347 g2347 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 587 g587 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 49052) h  -- d = 49052: 7 | 2943121+1, 13+1
    rw [show (2:ℕ) ^ 49052 = (2 ^ 200) ^ 245 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 245 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2943121 : 2943121 ∈ P := S2 2943121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2943121 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2943121 g2943121 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2943121 g2943121 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 49204) h  -- d = 49204: 5 | 29+1, 569+1
    rw [show (2:ℕ) ^ 49204 = (2 ^ 200) ^ 246 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 246 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1180897 : 1180897 ∈ P := S2 1180897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1180897 (by norm_num))
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 1180897 g1180897 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    have g3413 : 3413 ∈ P := S1 3413 (by norm_num) (by norm_num) (hnz (by norm_num)) 1180897 g1180897 (by norm_num)
    have g569 : 569 ∈ P := S1 569 (by norm_num) (by norm_num) (hnz (by norm_num)) 3413 g3413 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 569 g569 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 49484) h  -- d = 49484: 47 | 6673+1, 7331+1
    rw [show (2:ℕ) ^ 49484 = (2 ^ 200) ^ 247 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 247 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6673 : 6673 ∈ P := S2 6673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6673 (by norm_num))
    have g395873 : 395873 ∈ P := S2 395873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 395873 (by norm_num))
    have g7331 : 7331 ∈ P := S1 7331 (by norm_num) (by norm_num) (hnz (by norm_num)) 395873 g395873 (by norm_num)
    exact absurd (S3 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 6673 g6673 7331 g7331 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 49492) h  -- d = 49492: 5^2 | 6599+1
    rw [show (2:ℕ) ^ 49492 = (2 ^ 200) ^ 247 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 247 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g197969 : 197969 ∈ P := S2 197969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 197969 (by norm_num))
    have g6599 : 6599 ∈ P := S1 6599 (by norm_num) (by norm_num) (hnz (by norm_num)) 197969 g197969 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6599 g6599 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 49652) h  -- d = 49652: 7 | 8937361+1, 13+1
    rw [show (2:ℕ) ^ 49652 = (2 ^ 200) ^ 248 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 248 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17874721 : 17874721 ∈ P := S2 17874721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17874721 (by norm_num))
    have g8937361 : 8937361 ∈ P := S1 8937361 (by norm_num) (by norm_num) (hnz (by norm_num)) 17874721 g17874721 (by norm_num)
    have g8142929 : 8142929 ∈ P := S2 8142929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8142929 (by norm_num))
    have g1117 : 1117 ∈ P := S1 1117 (by norm_num) (by norm_num) (hnz (by norm_num)) 8142929 g8142929 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1117 g1117 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 8937361 g8937361 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 49748) h  -- d = 49748: 5^2 | 199+1
    rw [show (2:ℕ) ^ 49748 = (2 ^ 200) ^ 248 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 248 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9949601 : 9949601 ∈ P := S2 9949601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9949601 (by norm_num))
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 9949601 g9949601 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50044) h  -- d = 50044: 13^2 | 337+1
    rw [show (2:ℕ) ^ 50044 = (2 ^ 200) ^ 250 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 250 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g200177 : 200177 ∈ P := S2 200177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 200177 (by norm_num))
    have g337 : 337 ∈ P := S1 337 (by norm_num) (by norm_num) (hnz (by norm_num)) 200177 g200177 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 337 g337 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50108) h  -- d = 50108: 11 | 10622897+1, 43+1
    rw [show (2:ℕ) ^ 50108 = (2 ^ 200) ^ 250 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 250 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10622897 : 10622897 ∈ P := S2 10622897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10622897 (by norm_num))
    have g4127 : 4127 ∈ P := S1 4127 (by norm_num) (by norm_num) (hnz (by norm_num)) 10622897 g10622897 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 4127 g4127 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 10622897 g10622897 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50188) h  -- d = 50188: 19 | 11643617+1, 14591+1
    rw [show (2:ℕ) ^ 50188 = (2 ^ 200) ^ 250 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 250 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11643617 : 11643617 ∈ P := S2 11643617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11643617 (by norm_num))
    have g14591 : 14591 ∈ P := S1 14591 (by norm_num) (by norm_num) (hnz (by norm_num)) 11643617 g11643617 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 11643617 g11643617 14591 g14591 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50212) h  -- d = 50212: 17 | 2^50212+1, 2008481+1
    rw [show (2:ℕ) ^ 50212 = (2 ^ 200) ^ 251 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 251 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2008481 : 2008481 ∈ P := S2 2008481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2008481 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 2008481 g2008481 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50444) h  -- d = 50444: 7^2 | 6658609+1
    rw [show (2:ℕ) ^ 50444 = (2 ^ 200) ^ 252 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 252 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6658609 : 6658609 ∈ P := S2 6658609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6658609 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 6658609 g6658609 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50452) h  -- d = 50452: 31^2 | 201809+1
    rw [show (2:ℕ) ^ 50452 = (2 ^ 200) ^ 252 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 252 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g201809 : 201809 ∈ P := S2 201809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 201809 (by norm_num))
    exact S6 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 201809 g201809 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50612) h  -- d = 50612: 7^2 | 1012241+1
    rw [show (2:ℕ) ^ 50612 = (2 ^ 200) ^ 253 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 253 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1012241 : 1012241 ∈ P := S2 1012241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1012241 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1012241 g1012241 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50636) h  -- d = 50636: 7 | 405089+1, 643+1
    rw [show (2:ℕ) ^ 50636 = (2 ^ 200) ^ 253 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 253 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g405089 : 405089 ∈ P := S2 405089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 405089 (by norm_num))
    have g643 : 643 ∈ P := S1 643 (by norm_num) (by norm_num) (hnz (by norm_num)) 405089 g405089 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 405089 g405089 643 g643 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50684) h  -- d = 50684: 5 | 67579+1, 109+1
    rw [show (2:ℕ) ^ 50684 = (2 ^ 200) ^ 253 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 253 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g405473 : 405473 ∈ P := S2 405473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 405473 (by norm_num))
    have g67579 : 67579 ∈ P := S1 67579 (by norm_num) (by norm_num) (hnz (by norm_num)) 405473 g405473 (by norm_num)
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 67579 g67579 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 67579 g67579 109 g109 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50756) h  -- d = 50756: 5 | 19+1, 919+1
    rw [show (2:ℕ) ^ 50756 = (2 ^ 200) ^ 253 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 253 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39386657 : 39386657 ∈ P := S2 39386657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39386657 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 39386657 g39386657 (by norm_num)
    have g7351 : 7351 ∈ P := S1 7351 (by norm_num) (by norm_num) (hnz (by norm_num)) 39386657 g39386657 (by norm_num)
    have g919 : 919 ∈ P := S1 919 (by norm_num) (by norm_num) (hnz (by norm_num)) 7351 g7351 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 919 g919 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50812) h  -- d = 50812: 5^2 | 203249+1
    rw [show (2:ℕ) ^ 50812 = (2 ^ 200) ^ 254 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 254 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g203249 : 203249 ∈ P := S2 203249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 203249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 203249 g203249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50956) h  -- d = 50956: 23 | 137+1, 1103+1
    rw [show (2:ℕ) ^ 50956 = (2 ^ 200) ^ 254 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 254 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g24458881 : 24458881 ∈ P := S2 24458881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24458881 (by norm_num))
    have g1747063 : 1747063 ∈ P := S1 1747063 (by norm_num) (by norm_num) (hnz (by norm_num)) 24458881 g24458881 (by norm_num)
    have g19853 : 19853 ∈ P := S1 19853 (by norm_num) (by norm_num) (hnz (by norm_num)) 1747063 g1747063 (by norm_num)
    have g1103 : 1103 ∈ P := S1 1103 (by norm_num) (by norm_num) (hnz (by norm_num)) 19853 g19853 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 1103 g1103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50972) h  -- d = 50972: 5^2 | 4281649+1
    rw [show (2:ℕ) ^ 50972 = (2 ^ 200) ^ 254 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 254 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4281649 : 4281649 ∈ P := S2 4281649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4281649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4281649 g4281649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51236) h  -- d = 51236: 5 | 642779+1, 19+1
    rw [show (2:ℕ) ^ 51236 = (2 ^ 200) ^ 256 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 256 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14141137 : 14141137 ∈ P := S2 14141137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14141137 (by norm_num))
    have g642779 : 642779 ∈ P := S1 642779 (by norm_num) (by norm_num) (hnz (by norm_num)) 14141137 g14141137 (by norm_num)
    have g3571 : 3571 ∈ P := S1 3571 (by norm_num) (by norm_num) (hnz (by norm_num)) 642779 g642779 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 3571 g3571 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 642779 g642779 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51316) h  -- d = 51316: 11 | 10057937+1, 152393+1
    rw [show (2:ℕ) ^ 51316 = (2 ^ 200) ^ 256 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 256 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10057937 : 10057937 ∈ P := S2 10057937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10057937 (by norm_num))
    have g152393 : 152393 ∈ P := S1 152393 (by norm_num) (by norm_num) (hnz (by norm_num)) 10057937 g10057937 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 10057937 g10057937 152393 g152393 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51364) h  -- d = 51364: 5^2 | 11916449+1
    rw [show (2:ℕ) ^ 51364 = (2 ^ 200) ^ 256 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 256 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11916449 : 11916449 ∈ P := S2 11916449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11916449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11916449 g11916449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51412) h  -- d = 51412: 5^2 | 199+1
    rw [show (2:ℕ) ^ 51412 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 1 * 2 ^ 12 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 1 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5552497 : 5552497 ∈ P := S2 5552497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5552497 (by norm_num))
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 5552497 g5552497 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)

theorem y86_c9 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({51596, 51868, 51892, 52028, 52036, 52132, 52484, 52508, 52604, 52732, 52748} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51596) h  -- d = 51596: 547 | 3^7+1, 1093+1
    rw [show (2:ℕ) ^ 51596 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 1 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 1 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3508529 : 3508529 ∈ P := S2 3508529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3508529 (by norm_num))
    have g1093 : 1093 ∈ P := S1 1093 (by norm_num) (by norm_num) (hnz (by norm_num)) 3508529 g3508529 (by norm_num)
    exact S8 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 1093 g1093 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51868) h  -- d = 51868: 5 | 6535369+1, 29+1
    rw [show (2:ℕ) ^ 51868 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 3 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 3 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13070737 : 13070737 ∈ P := S2 13070737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13070737 (by norm_num))
    have g6535369 : 6535369 ∈ P := S1 6535369 (by norm_num) (by norm_num) (hnz (by norm_num)) 13070737 g13070737 (by norm_num)
    have g653537 : 653537 ∈ P := S1 653537 (by norm_num) (by norm_num) (hnz (by norm_num)) 6535369 g6535369 (by norm_num)
    have g108923 : 108923 ∈ P := S1 108923 (by norm_num) (by norm_num) (hnz (by norm_num)) 653537 g653537 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 108923 g108923 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6535369 g6535369 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51892) h  -- d = 51892: 17 | 2^51892+1, 207569+1
    rw [show (2:ℕ) ^ 51892 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 3 * 2 ^ 92 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 3 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g207569 : 207569 ∈ P := S2 207569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 207569 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 207569 g207569 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52028) h  -- d = 52028: 5 | 79+1, 1129+1
    rw [show (2:ℕ) ^ 52028 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 28 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1248673 : 1248673 ∈ P := S2 1248673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1248673 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 1248673 g1248673 (by norm_num)
    have g1129 : 1129 ∈ P := S1 1129 (by norm_num) (by norm_num) (hnz (by norm_num)) 1248673 g1248673 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 1129 g1129 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52036) h  -- d = 52036: 17 | 2^52036+1, 192133+1
    rw [show (2:ℕ) ^ 52036 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9990913 : 9990913 ∈ P := S2 9990913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9990913 (by norm_num))
    have g4995457 : 4995457 ∈ P := S1 4995457 (by norm_num) (by norm_num) (hnz (by norm_num)) 9990913 g9990913 (by norm_num)
    have g192133 : 192133 ∈ P := S1 192133 (by norm_num) (by norm_num) (hnz (by norm_num)) 4995457 g4995457 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 192133 g192133 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52132) h  -- d = 52132: 7 | 208529+1, 83+1
    rw [show (2:ℕ) ^ 52132 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g208529 : 208529 ∈ P := S2 208529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 208529 (by norm_num))
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 208529 g208529 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 208529 g208529 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52484) h  -- d = 52484: 7 | 419873+1, 13+1
    rw [show (2:ℕ) ^ 52484 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g419873 : 419873 ∈ P := S2 419873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 419873 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 419873 g419873 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 419873 g419873 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52508) h  -- d = 52508: 5^2 | 2940449+1
    rw [show (2:ℕ) ^ 52508 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2940449 : 2940449 ∈ P := S2 2940449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2940449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2940449 g2940449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52604) h  -- d = 52604: 5^2 | 631249+1
    rw [show (2:ℕ) ^ 52604 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 7 * 2 ^ 4 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 7 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g631249 : 631249 ∈ P := S2 631249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 631249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 631249 g631249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52732) h  -- d = 52732: 5^2 | 3374849+1
    rw [show (2:ℕ) ^ 52732 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 7 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 7 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3374849 : 3374849 ∈ P := S2 3374849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3374849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3374849 g3374849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52748) h  -- d = 52748: 5 | 419+1, 19+1
    rw [show (2:ℕ) ^ 52748 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 7 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 7 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8650673 : 8650673 ∈ P := S2 8650673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8650673 (by norm_num))
    have g419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 8650673 g8650673 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 8650673 g8650673 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 419 g419 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem y86_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ (({5444, 5692, 10436, 24404, 24452, 24524, 24532, 24788, 24844, 24868, 24988, 25292, 25372, 25492, 25556, 25796, 25804, 25892, 25964, 26084, 26212, 26308, 26396, 26804, 27172} : Finset ℕ) ∪
      ({27452, 27476, 27484, 27532, 27556, 27596, 27844, 27868, 27964, 27988, 28108, 28412, 28436, 28508, 28636, 28828, 28948, 29188, 29396, 29404, 29572, 29732, 29836, 30164, 30244} : Finset ℕ) ∪
      ({30332, 30484, 30556, 30748, 30764, 30796, 30892, 30908, 31012, 31028, 31036, 31172, 31292, 31412, 31628, 31796, 32156, 32356, 32684, 32836, 32932, 32948, 33268, 33316, 33412} : Finset ℕ) ∪
      ({33532, 33548, 33772, 33844, 34084, 34156, 34172, 34508, 34564, 34588, 34652, 34724, 34772, 34852, 34924, 34948, 35012, 35348, 35356, 35468, 35548, 35692, 35876, 35884, 35996} : Finset ℕ) ∪
      ({36196, 36268, 36412, 36604, 36628, 36812, 36884, 36956, 37108, 37172, 37244, 37564, 37652, 37732, 37964, 37988, 38044, 38156, 38188, 38348, 38452, 38516, 38524, 38572, 38788} : Finset ℕ) ∪
      ({38884, 39068, 39148, 39316, 39356, 39404, 39436, 39548, 39692, 39716, 39892, 40036, 40444, 40532, 40564, 40676, 40972, 41564, 41708, 41732, 41852, 41908, 42356, 42388, 42452} : Finset ℕ) ∪
      ({42604, 42628, 42932, 42956, 43084, 43196, 43324, 43412, 43444, 43492, 43564, 43636, 43828, 43916, 43948, 44108, 44692, 44708, 44956, 45148, 45412, 45572, 45596, 45748, 45772} : Finset ℕ) ∪
      ({45868, 45932, 45956, 45964, 46012, 46196, 46468, 46796, 46868, 46876, 47116, 47228, 47332, 47452, 47468, 47636, 47692, 47708, 47764, 47836, 48028, 48044, 48452, 48476, 48628} : Finset ℕ) ∪
      ({48812, 48908, 49052, 49204, 49484, 49492, 49652, 49748, 50044, 50108, 50188, 50212, 50444, 50452, 50612, 50636, 50684, 50756, 50812, 50956, 50972, 51236, 51316, 51364, 51412} : Finset ℕ) ∪
      ({51596, 51868, 51892, 52028, 52036, 52132, 52484, 52508, 52604, 52732, 52748} : Finset ℕ)),
      m % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact y86_c0 hP h3P E d h
  · exact y86_c1 hP h3P E d h
  · exact y86_c2 hP h3P E d h
  · exact y86_c3 hP h3P E d h
  · exact y86_c4 hP h3P E d h
  · exact y86_c5 hP h3P E d h
  · exact y86_c6 hP h3P E d h
  · exact y86_c7 hP h3P E d h
  · exact y86_c8 hP h3P E d h
  · exact y86_c9 hP h3P E d h

-- Section 2. The step.
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he b2 b3 hf b5 _ => ?_⟩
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
  have t1 := y86_sieve hP h3P E
  rw [ha] at t1
  have hsub : ∀ k ∈ ({1361, 1423, 2609, 6101, 6113, 6131, 6133, 6197, 6211, 6217, 6247, 6323, 6343, 6373, 6389, 6449, 6451, 6473, 6491, 6521, 6553, 6577, 6599, 6701, 6793, 6863, 6869, 6871, 6883, 6889, 6899, 6961, 6967, 6991, 6997, 7027, 7103, 7109, 7127, 7159} ∪
      {7207, 7237, 7297, 7349, 7351, 7393, 7433, 7459, 7541, 7561, 7583, 7621, 7639, 7687, 7691, 7699, 7723, 7727, 7753, 7757, 7759, 7793, 7823, 7853, 7907, 7949, 8039, 8089, 8171, 8209, 8233, 8237, 8317, 8329, 8353, 8383, 8387, 8443, 8461, 8521} ∪
      {8539, 8543, 8627, 8641, 8647, 8663, 8681, 8693, 8713, 8731, 8737, 8753, 8837, 8839, 8867, 8887, 8923, 8969, 8971, 8999, 9049, 9067, 9103, 9151, 9157, 9203, 9221, 9239, 9277, 9293, 9311, 9391, 9413, 9433, 9491, 9497, 9511, 9539, 9547, 9587} ∪
      {9613, 9629, 9631, 9643, 9697, 9721, 9767, 9787, 9829, 9839, 9851, 9859, 9887, 9923, 9929, 9973, 10009, 10111, 10133, 10141, 10169, 10243, 10391, 10427, 10433, 10463, 10477, 10589, 10597, 10613, 10651, 10657, 10733, 10739, 10771, 10799, 10831, 10853, 10861, 10873} ∪
      {10891, 10909, 10957, 10979, 10987, 11027, 11173, 11177, 11239, 11287, 11353, 11393, 11399, 11437, 11443, 11467, 11483, 11489, 11491, 11503, 11549, 11617, 11699, 11717, 11719, 11779, 11807, 11833, 11863, 11867, 11909, 11923, 11927, 11941, 11959, 12007, 12011, 12113, 12119, 12157} ∪
      {12203, 12227, 12263, 12301, 12371, 12373, 12413, 12437, 12511, 12527, 12547, 12553, 12611, 12613, 12653, 12659, 12671, 12689, 12703, 12739, 12743, 12809, 12829, 12841, 12853, 12899, 12967, 12973, 13007, 13009, 13033, 13121, 13127, 13151, 13183, 13187} : Finset ℕ),
      4 * k ∈ (({5444, 5692, 10436, 24404, 24452, 24524, 24532, 24788, 24844, 24868, 24988, 25292, 25372, 25492, 25556, 25796, 25804, 25892, 25964, 26084, 26212, 26308, 26396, 26804, 27172} : Finset ℕ) ∪
      ({27452, 27476, 27484, 27532, 27556, 27596, 27844, 27868, 27964, 27988, 28108, 28412, 28436, 28508, 28636, 28828, 28948, 29188, 29396, 29404, 29572, 29732, 29836, 30164, 30244} : Finset ℕ) ∪
      ({30332, 30484, 30556, 30748, 30764, 30796, 30892, 30908, 31012, 31028, 31036, 31172, 31292, 31412, 31628, 31796, 32156, 32356, 32684, 32836, 32932, 32948, 33268, 33316, 33412} : Finset ℕ) ∪
      ({33532, 33548, 33772, 33844, 34084, 34156, 34172, 34508, 34564, 34588, 34652, 34724, 34772, 34852, 34924, 34948, 35012, 35348, 35356, 35468, 35548, 35692, 35876, 35884, 35996} : Finset ℕ) ∪
      ({36196, 36268, 36412, 36604, 36628, 36812, 36884, 36956, 37108, 37172, 37244, 37564, 37652, 37732, 37964, 37988, 38044, 38156, 38188, 38348, 38452, 38516, 38524, 38572, 38788} : Finset ℕ) ∪
      ({38884, 39068, 39148, 39316, 39356, 39404, 39436, 39548, 39692, 39716, 39892, 40036, 40444, 40532, 40564, 40676, 40972, 41564, 41708, 41732, 41852, 41908, 42356, 42388, 42452} : Finset ℕ) ∪
      ({42604, 42628, 42932, 42956, 43084, 43196, 43324, 43412, 43444, 43492, 43564, 43636, 43828, 43916, 43948, 44108, 44692, 44708, 44956, 45148, 45412, 45572, 45596, 45748, 45772} : Finset ℕ) ∪
      ({45868, 45932, 45956, 45964, 46012, 46196, 46468, 46796, 46868, 46876, 47116, 47228, 47332, 47452, 47468, 47636, 47692, 47708, 47764, 47836, 48028, 48044, 48452, 48476, 48628} : Finset ℕ) ∪
      ({48812, 48908, 49052, 49204, 49484, 49492, 49652, 49748, 50044, 50108, 50188, 50212, 50444, 50452, 50612, 50636, 50684, 50756, 50812, 50956, 50972, 51236, 51316, 51364, 51412} : Finset ℕ) ∪
      ({51596, 51868, 51892, 52028, 52036, 52132, 52484, 52508, 52604, 52732, 52748} : Finset ℕ)) := by decide +kernel
  have hK : ∀ k ∈ ({1361, 1423, 2609, 6101, 6113, 6131, 6133, 6197, 6211, 6217, 6247, 6323, 6343, 6373, 6389, 6449, 6451, 6473, 6491, 6521, 6553, 6577, 6599, 6701, 6793, 6863, 6869, 6871, 6883, 6889, 6899, 6961, 6967, 6991, 6997, 7027, 7103, 7109, 7127, 7159} ∪
      {7207, 7237, 7297, 7349, 7351, 7393, 7433, 7459, 7541, 7561, 7583, 7621, 7639, 7687, 7691, 7699, 7723, 7727, 7753, 7757, 7759, 7793, 7823, 7853, 7907, 7949, 8039, 8089, 8171, 8209, 8233, 8237, 8317, 8329, 8353, 8383, 8387, 8443, 8461, 8521} ∪
      {8539, 8543, 8627, 8641, 8647, 8663, 8681, 8693, 8713, 8731, 8737, 8753, 8837, 8839, 8867, 8887, 8923, 8969, 8971, 8999, 9049, 9067, 9103, 9151, 9157, 9203, 9221, 9239, 9277, 9293, 9311, 9391, 9413, 9433, 9491, 9497, 9511, 9539, 9547, 9587} ∪
      {9613, 9629, 9631, 9643, 9697, 9721, 9767, 9787, 9829, 9839, 9851, 9859, 9887, 9923, 9929, 9973, 10009, 10111, 10133, 10141, 10169, 10243, 10391, 10427, 10433, 10463, 10477, 10589, 10597, 10613, 10651, 10657, 10733, 10739, 10771, 10799, 10831, 10853, 10861, 10873} ∪
      {10891, 10909, 10957, 10979, 10987, 11027, 11173, 11177, 11239, 11287, 11353, 11393, 11399, 11437, 11443, 11467, 11483, 11489, 11491, 11503, 11549, 11617, 11699, 11717, 11719, 11779, 11807, 11833, 11863, 11867, 11909, 11923, 11927, 11941, 11959, 12007, 12011, 12113, 12119, 12157} ∪
      {12203, 12227, 12263, 12301, 12371, 12373, 12413, 12437, 12511, 12527, 12547, 12553, 12611, 12613, 12653, 12659, 12671, 12689, 12703, 12739, 12743, 12809, 12829, 12841, 12853, 12899, 12967, 12973, 13007, 13009, 13033, 13121, 13127, 13151, 13183, 13187} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k := fun k hk => by
    have := t1 _ (hsub k hk)
    rwa [show 2 * (4 * k) = 8 * k by ring] at this
  by_cases hc : padicValNat 2 n % 664 = 332
  · exact (h1 n h hiff he b2 b3 hf hc hK b5).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 hf hc hK b5).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
