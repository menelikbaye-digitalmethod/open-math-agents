import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R3.H1.R1
-- Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R3
-- (5 is the only repeated odd prime, 5^4 exactly divides n, a = padicValNat 2 n = 2 mod 4, a >= 128, no prime 7..420 divides a, 15, 25, 27 and 3 do not divide a)
-- after extending the prime sieve to 3593: every prime q with 7 <= q <= 3593 that is not in the list S of H1
-- is shown not to divide a = padicValNat 2 n.  Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: P = the simple odd primes of n, balance equation
--   (2^a + 1)(1 + 5^4) prod_P (p + 1) = 2^(a+1) 5^4 prod_P p;
-- 1 + 5^4 = 2 * 313 forces the simple primes 313, 157, 79.  For a = 2 mod 4 and q odd, q | a makes a an odd
-- multiple of 2q, so 2^(2q) + 1 divides 2^a + 1 (mod_of_dvd_two_mod_four, tpd: shared lemmas of the parents).
--
-- PROVED BELOW, no hypothesis needed:
--   y54_c<j>: no prime q of the following 308 divides a: the
--     308 primes from 421 to 3593 (every prime in 421..3593 not in S).
--   The chains start at the primes below 4.3 * 10^7 of 2^D + 1 (found by trial division, re-checked by divisibility
--   in Lean) and at the forced primes; odd primes other than 5 of p + 1 for a simple p are simple again; each chain
--   ends in a prime with two sources (131), a prime dividing both 2^D+1 and some p+1 (1), a square dividing some p+1 (175), 313 (from 1+5^4) dividing some p+1 (1).
--   All primes used are below 4.3 * 10^7 (norm_num checks them).  The comment on each case names the contradiction.
--   y54_c<j>: for q in a block of [421, 3593], a prime q outside S is in that block's killed list (checked by
--     decide +kernel together with trial division by 2..59, which rules out composite q).
--   main: the parent's prime conditions give every prime up to 420 outside S (the parent's lists, checked by
--     decide +kernel), the blocks give the rest up to 3593; then the case split.
--
-- S = the 114 primes up to 3593 with no chain closing with these small primes: 0 left open by the parent
--   (up to 420) and 114 new ones in 421..3593.
-- H1 (OPEN): as the parent (its prime lists in the shorter form: no prime 7..3593 outside S divides a), and some prime
--   7..3593 (necessarily one of S) divides a.
-- H2 (OPEN): as the parent, and no prime 7..3593 divides a: every odd prime factor of a exceeds 3593.
-- Each keeps all parent conditions. No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup mod_of_dvd_two_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (tpd)

-- H1: the parent family with the extended sieve, and a prime of S divides a.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 →
    128 ≤ padicValNat 2 n →
    ¬ 15 ∣ padicValNat 2 n →
    ¬ 25 ∣ padicValNat 2 n →
    ¬ 27 ∣ padicValNat 2 n →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 3593 → q ∉ ([443, 463, 521, 547, 557, 593, 607, 641, 643, 653, 661, 683, 701, 743, 757, 769, 797, 821, 829, 857, 863, 887, 907, 953, 977, 983, 1021, 1061, 1153, 1193, 1213, 1277, 1279, 1291, 1321, 1373, 1423, 1433, 1447, 1459, 1499, 1523, 1531, 1553, 1559, 1613, 1637, 1669, 1723, 1741, 1759, 1787, 1801, 1871, 1877, 1901, 1907, 1913, 1973, 1979, 1997, 1999, 2003, 2053, 2087, 2113, 2129, 2161, 2179, 2203, 2267, 2287, 2357, 2381, 2411, 2473, 2477, 2521, 2543, 2557, 2579, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2963, 2971, 3011, 3019, 3041, 3083, 3181, 3217, 3251, 3257, 3271, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q, q.Prime ∧ 7 ≤ q ∧ q ≤ 3593 ∧ q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

-- H2: the parent family, and every odd prime factor of a exceeds 3593.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 →
    128 ≤ padicValNat 2 n →
    ¬ 15 ∣ padicValNat 2 n →
    ¬ 25 ∣ padicValNat 2 n →
    ¬ 27 ∣ padicValNat 2 n →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 3593 → ¬ q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.


set_option maxHeartbeats 40000000 in
theorem y54_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 421 ≤ q) (h2 : q < 571)
    (hS : q ∉ ([443, 463, 521, 547, 557] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 421 150).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) || [443, 463, 521, 547, 557].elem k || [421, 431, 433, 439, 449, 457, 461, 467, 479, 487, 491, 499, 503, 509, 523, 541, 563, 569].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 842) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^842 + 1: 3^2 | 31142213+1.
      rw [show (2:ℕ) ^ 842 = (2 ^ 200) ^ 4 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g31142213 : 31142213 ∈ P := S2 31142213 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31142213 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 31142213 g31142213 (by norm_num)
    · have hd := tpd (d := 862) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^862 + 1: 157 | 313+1 and 157 | 91373+1.
      rw [show (2:ℕ) ^ 862 = (2 ^ 200) ^ 4 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
      have g91373 : 91373 ∈ P := S2 91373 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 91373 (by norm_num))
      exact absurd (S3 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 91373 g91373 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 866) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^866 + 1: 17^2 | 1733+1.
      rw [show (2:ℕ) ^ 866 = (2 ^ 200) ^ 4 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1733 : 1733 ∈ P := S2 1733 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1733 (by norm_num))
      exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1733 g1733 (by norm_num)
    · have hd := tpd (d := 878) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^878 + 1: 37 | 695377+1 and 37 | 9397+1.
      rw [show (2:ℕ) ^ 878 = (2 ^ 200) ^ 4 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g695377 : 695377 ∈ P := S2 695377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 695377 (by norm_num))
      have g9397 : 9397 ∈ P := S1 9397 (by norm_num) (by norm_num) (hnz (by norm_num)) 695377 g695377 (by norm_num)
      exact absurd (S3 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 695377 g695377 9397 g9397 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 898) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^898 + 1: 3 | 3593+1 and 3 | 165233+1.
      rw [show (2:ℕ) ^ 898 = (2 ^ 200) ^ 4 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g3593 : 3593 ∈ P := S2 3593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3593 (by norm_num))
      have g165233 : 165233 ∈ P := S2 165233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 165233 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3593 g3593 165233 g165233 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 914) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^914 + 1: 3 | 11+1 and 3 | 83+1.
      rw [show (2:ℕ) ^ 914 = (2 ^ 200) ^ 4 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g71293 : 71293 ∈ P := S2 71293 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 71293 (by norm_num))
      have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 71293 g71293 (by norm_num)
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
      have g829 : 829 ∈ P := S1 829 (by norm_num) (by norm_num) (hnz (by norm_num)) 71293 g71293 (by norm_num)
      have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 829 g829 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 83 g83 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 922) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^922 + 1: 3 | 14753+1 and 3 | 7278269+1.
      rw [show (2:ℕ) ^ 922 = (2 ^ 200) ^ 4 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g14753 : 14753 ∈ P := S2 14753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14753 (by norm_num))
      have g7278269 : 7278269 ∈ P := S2 7278269 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7278269 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 14753 g14753 7278269 g7278269 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 934) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^934 + 1: 7 | 252181+1 and 7 | 13+1.
      rw [show (2:ℕ) ^ 934 = (2 ^ 200) ^ 4 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g252181 : 252181 ∈ P := S2 252181 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 252181 (by norm_num))
      have g1372981 : 1372981 ∈ P := S2 1372981 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1372981 (by norm_num))
      have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1372981 g1372981 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 252181 g252181 13 g13 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 958) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^958 + 1: 3 | 257+1 and 3 | 12413+1.
      rw [show (2:ℕ) ^ 958 = (2 ^ 200) ^ 4 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g6380281 : 6380281 ∈ P := S2 6380281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6380281 (by norm_num))
      have g257 : 257 ∈ P := S1 257 (by norm_num) (by norm_num) (hnz (by norm_num)) 6380281 g6380281 (by norm_num)
      have g12413 : 12413 ∈ P := S1 12413 (by norm_num) (by norm_num) (hnz (by norm_num)) 6380281 g6380281 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 12413 g12413 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 974) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^974 + 1: 3^2 | 7793+1.
      rw [show (2:ℕ) ^ 974 = (2 ^ 200) ^ 4 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g7793 : 7793 ∈ P := S2 7793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7793 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7793 g7793 (by norm_num)
    · have hd := tpd (d := 982) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^982 + 1: 3 | 3929+1 and 3 | 34631213+1.
      rw [show (2:ℕ) ^ 982 = (2 ^ 200) ^ 4 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g3929 : 3929 ∈ P := S2 3929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3929 (by norm_num))
      have g34631213 : 34631213 ∈ P := S2 34631213 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34631213 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3929 g3929 34631213 g34631213 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 998) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^998 + 1: 3^2 | 1997+1.
      rw [show (2:ℕ) ^ 998 = (2 ^ 200) ^ 4 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1997 : 1997 ∈ P := S2 1997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1997 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1997 g1997 (by norm_num)
    · have hd := tpd (d := 1006) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1006 + 1: 3^2 | 10061+1.
      rw [show (2:ℕ) ^ 1006 = (2 ^ 200) ^ 5 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g10061 : 10061 ∈ P := S2 10061 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10061 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 10061 g10061 (by norm_num)
    · have hd := tpd (d := 1018) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1018 + 1: 7 | 4073+1 and 7 | 103837+1.
      rw [show (2:ℕ) ^ 1018 = (2 ^ 200) ^ 5 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g4073 : 4073 ∈ P := S2 4073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4073 (by norm_num))
      have g103837 : 103837 ∈ P := S2 103837 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 103837 (by norm_num))
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4073 g4073 103837 g103837 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 1046) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1046 + 1: 3^2 | 8369+1.
      rw [show (2:ℕ) ^ 1046 = (2 ^ 200) ^ 5 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g8369 : 8369 ∈ P := S2 8369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8369 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 8369 g8369 (by norm_num)
    · have hd := tpd (d := 1082) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1082 + 1: 157 | 313+1 and 157 | 42703+1.
      rw [show (2:ℕ) ^ 1082 = (2 ^ 200) ^ 5 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
      have g1281089 : 1281089 ∈ P := S2 1281089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1281089 (by norm_num))
      have g42703 : 42703 ∈ P := S1 42703 (by norm_num) (by norm_num) (hnz (by norm_num)) 1281089 g1281089 (by norm_num)
      exact absurd (S3 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 42703 g42703 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 1126) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1126 + 1: 3^2 | 89+1.
      rw [show (2:ℕ) ^ 1126 = (2 ^ 200) ^ 5 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g51797 : 51797 ∈ P := S2 51797 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 51797 (by norm_num))
      have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 51797 g51797 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 (by norm_num)
    · have hd := tpd (d := 1138) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1138 + 1: 7 | 170701+1 and 7 | 37690561+1.
      rw [show (2:ℕ) ^ 1138 = (2 ^ 200) ^ 5 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g170701 : 170701 ∈ P := S2 170701 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 170701 (by norm_num))
      have g37690561 : 37690561 ∈ P := S2 37690561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37690561 (by norm_num))
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 170701 g170701 37690561 g37690561 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 571 ≤ q) (h2 : q < 721)
    (hS : q ∉ ([593, 607, 641, 643, 653, 661, 683, 701] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 571 150).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) || [593, 607, 641, 643, 653, 661, 683, 701].elem k || [571, 577, 587, 599, 601, 613, 617, 619, 631, 647, 659, 673, 677, 691, 709, 719].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 1142) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1142 + 1: 3 | 47+1 and 3 | 25367+1.
      rw [show (2:ℕ) ^ 1142 = (2 ^ 200) ^ 5 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2384497 : 2384497 ∈ P := S2 2384497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2384497 (by norm_num))
      have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 2384497 g2384497 (by norm_num)
      have g25367 : 25367 ∈ P := S1 25367 (by norm_num) (by norm_num) (hnz (by norm_num)) 2384497 g2384497 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 47 g47 25367 g25367 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 1154) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1154 + 1: 3 | 2309+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 1154 = (2 ^ 200) ^ 5 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2309 : 2309 ∈ P := S2 2309 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2309 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2309 g2309 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2309 g2309 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 1174) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1174 + 1: 3^2 | 1601+1.
      rw [show (2:ℕ) ^ 1174 = (2 ^ 200) ^ 5 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g35221 : 35221 ∈ P := S2 35221 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35221 (by norm_num))
      have g1601 : 1601 ∈ P := S1 1601 (by norm_num) (by norm_num) (hnz (by norm_num)) 35221 g35221 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1601 g1601 (by norm_num)
    · have hd := tpd (d := 1198) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1198 + 1: 17 | 4793+1 and 17 | 86257+1.
      rw [show (2:ℕ) ^ 1198 = (2 ^ 200) ^ 5 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g4793 : 4793 ∈ P := S2 4793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4793 (by norm_num))
      have g86257 : 86257 ∈ P := S2 86257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 86257 (by norm_num))
      exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 4793 g4793 86257 g86257 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 1202) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1202 + 1: 3 | 11+1 and 3 | 41+1.
      rw [show (2:ℕ) ^ 1202 = (2 ^ 200) ^ 6 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g7213 : 7213 ∈ P := S2 7213 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7213 (by norm_num))
      have g3607 : 3607 ∈ P := S1 3607 (by norm_num) (by norm_num) (hnz (by norm_num)) 7213 g7213 (by norm_num)
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3607 g3607 (by norm_num)
      have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 3607 g3607 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 41 g41 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 1226) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1226 + 1: 3 | 17458241+1 and 3 | 23+1.
      rw [show (2:ℕ) ^ 1226 = (2 ^ 200) ^ 6 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g17458241 : 17458241 ∈ P := S2 17458241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17458241 (by norm_num))
      have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 17458241 g17458241 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17458241 g17458241 23 g23 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 1234) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1234 + 1: 3^2 | 86381+1.
      rw [show (2:ℕ) ^ 1234 = (2 ^ 200) ^ 6 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g86381 : 86381 ∈ P := S2 86381 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 86381 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 86381 g86381 (by norm_num)
    · have hd := tpd (d := 1238) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1238 + 1: 3^2 | 284741+1.
      rw [show (2:ℕ) ^ 1238 = (2 ^ 200) ^ 6 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g284741 : 284741 ∈ P := S2 284741 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 284741 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 284741 g284741 (by norm_num)
    · have hd := tpd (d := 1262) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1262 + 1: 3^2 | 328121+1.
      rw [show (2:ℕ) ^ 1262 = (2 ^ 200) ^ 6 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g328121 : 328121 ∈ P := S2 328121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 328121 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 328121 g328121 (by norm_num)
    · have hd := tpd (d := 1294) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1294 + 1: 3^2 | 9679121+1.
      rw [show (2:ℕ) ^ 1294 = (2 ^ 200) ^ 6 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g9679121 : 9679121 ∈ P := S2 9679121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9679121 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9679121 g9679121 (by norm_num)
    · have hd := tpd (d := 1318) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1318 + 1: 3^2 | 5273+1.
      rw [show (2:ℕ) ^ 1318 = (2 ^ 200) ^ 6 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g5273 : 5273 ∈ P := S2 5273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5273 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5273 g5273 (by norm_num)
    · have hd := tpd (d := 1346) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1346 + 1: 3 | 2693+1 and 3 | 26921+1.
      rw [show (2:ℕ) ^ 1346 = (2 ^ 200) ^ 6 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2693 : 2693 ∈ P := S2 2693 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2693 (by norm_num))
      have g26921 : 26921 ∈ P := S2 26921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26921 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2693 g2693 26921 g26921 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 1354) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1354 + 1: 3^2 | 5417+1.
      rw [show (2:ℕ) ^ 1354 = (2 ^ 200) ^ 6 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g5417 : 5417 ∈ P := S2 5417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5417 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5417 g5417 (by norm_num)
    · have hd := tpd (d := 1382) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1382 + 1: 7^2 | 97+1.
      rw [show (2:ℕ) ^ 1382 = (2 ^ 200) ^ 6 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g11057 : 11057 ∈ P := S2 11057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11057 (by norm_num))
      have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 11057 g11057 (by norm_num)
      exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
    · have hd := tpd (d := 1418) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1418 + 1: 3 | 2837+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 1418 = (2 ^ 200) ^ 7 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2837 : 2837 ∈ P := S2 2837 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2837 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2837 g2837 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2837 g2837 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 1438) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1438 + 1: 3^2 | 863+1.
      rw [show (2:ℕ) ^ 1438 = (2 ^ 200) ^ 7 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g8629 : 8629 ∈ P := S2 8629 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8629 (by norm_num))
      have g863 : 863 ∈ P := S1 863 (by norm_num) (by norm_num) (hnz (by norm_num)) 8629 g8629 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 863 g863 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 721 ≤ q) (h2 : q < 871)
    (hS : q ∉ ([743, 757, 769, 797, 821, 829, 857, 863] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 721 150).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) || [743, 757, 769, 797, 821, 829, 857, 863].elem k || [727, 733, 739, 751, 761, 773, 787, 809, 811, 823, 827, 839, 853, 859].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 1454) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1454 + 1: 7^2 | 97+1.
      rw [show (2:ℕ) ^ 1454 = (2 ^ 200) ^ 7 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2909 : 2909 ∈ P := S2 2909 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2909 (by norm_num))
      have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 2909 g2909 (by norm_num)
      exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
    · have hd := tpd (d := 1466) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1466 + 1: 3 | 627449+1 and 3 | 47+1.
      rw [show (2:ℕ) ^ 1466 = (2 ^ 200) ^ 7 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g627449 : 627449 ∈ P := S2 627449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 627449 (by norm_num))
      have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 627449 g627449 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 627449 g627449 47 g47 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 1478) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1478 + 1: 3 | 2957+1 and 3 | 6139613+1.
      rw [show (2:ℕ) ^ 1478 = (2 ^ 200) ^ 7 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2957 : 2957 ∈ P := S2 2957 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2957 (by norm_num))
      have g6139613 : 6139613 ∈ P := S2 6139613 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6139613 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2957 g2957 6139613 g6139613 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 1502) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1502 + 1: 7^2 | 4507+1.
      rw [show (2:ℕ) ^ 1502 = (2 ^ 200) ^ 7 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g9013 : 9013 ∈ P := S2 9013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9013 (by norm_num))
      have g4507 : 4507 ∈ P := S1 4507 (by norm_num) (by norm_num) (hnz (by norm_num)) 9013 g9013 (by norm_num)
      exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4507 g4507 (by norm_num)
    · have hd := tpd (d := 1522) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1522 + 1: 3 | 1567661+1 and 3 | 8219+1.
      rw [show (2:ℕ) ^ 1522 = (2 ^ 200) ^ 7 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1567661 : 1567661 ∈ P := S2 1567661 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1567661 (by norm_num))
      have g82189 : 82189 ∈ P := S2 82189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 82189 (by norm_num))
      have g8219 : 8219 ∈ P := S1 8219 (by norm_num) (by norm_num) (hnz (by norm_num)) 82189 g82189 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1567661 g1567661 8219 g8219 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 1546) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1546 + 1: 3^2 | 961613+1.
      rw [show (2:ℕ) ^ 1546 = (2 ^ 200) ^ 7 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g961613 : 961613 ∈ P := S2 961613 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 961613 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 961613 g961613 (by norm_num)
    · have hd := tpd (d := 1574) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1574 + 1: 7 | 47221+1 and 7 | 3373+1.
      rw [show (2:ℕ) ^ 1574 = (2 ^ 200) ^ 7 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g47221 : 47221 ∈ P := S2 47221 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47221 (by norm_num))
      have g3373 : 3373 ∈ P := S1 3373 (by norm_num) (by norm_num) (hnz (by norm_num)) 47221 g47221 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 47221 g47221 3373 g3373 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 1618) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1618 + 1: 3 | 6473+1 and 3 | 25889+1.
      rw [show (2:ℕ) ^ 1618 = (2 ^ 200) ^ 8 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g6473 : 6473 ∈ P := S2 6473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6473 (by norm_num))
      have g25889 : 25889 ∈ P := S2 25889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25889 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6473 g6473 25889 g25889 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 1622) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1622 + 1: 3 | 5336381+1 and 3 | 2687+1.
      rw [show (2:ℕ) ^ 1622 = (2 ^ 200) ^ 8 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g5336381 : 5336381 ∈ P := S2 5336381 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5336381 (by norm_num))
      have g2687 : 2687 ∈ P := S1 2687 (by norm_num) (by norm_num) (hnz (by norm_num)) 5336381 g5336381 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5336381 g5336381 2687 g2687 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 1646) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1646 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 1646 = (2 ^ 200) ^ 8 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g19753 : 19753 ∈ P := S2 19753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19753 (by norm_num))
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 19753 g19753 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 1654) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1654 + 1: 7^2 | 148861+1.
      rw [show (2:ℕ) ^ 1654 = (2 ^ 200) ^ 8 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g148861 : 148861 ∈ P := S2 148861 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 148861 (by norm_num))
      exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 148861 g148861 (by norm_num)
    · have hd := tpd (d := 1678) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1678 + 1: 3^2 | 5564249+1.
      rw [show (2:ℕ) ^ 1678 = (2 ^ 200) ^ 8 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g5564249 : 5564249 ∈ P := S2 5564249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5564249 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5564249 g5564249 (by norm_num)
    · have hd := tpd (d := 1706) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1706 + 1: 3 | 3413+1 and 3 | 569+1.
      rw [show (2:ℕ) ^ 1706 = (2 ^ 200) ^ 8 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g3413 : 3413 ∈ P := S2 3413 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3413 (by norm_num))
      have g569 : 569 ∈ P := S1 569 (by norm_num) (by norm_num) (hnz (by norm_num)) 3413 g3413 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3413 g3413 569 g569 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 1718) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1718 + 1: 3^2 | 53+1.
      rw [show (2:ℕ) ^ 1718 = (2 ^ 200) ^ 8 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g41233 : 41233 ∈ P := S2 41233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41233 (by norm_num))
      have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 41233 g41233 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 871 ≤ q) (h2 : q < 1021)
    (hS : q ∉ ([887, 907, 953, 977, 983] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 871 150).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) || [887, 907, 953, 977, 983].elem k || [877, 881, 883, 911, 919, 929, 937, 941, 947, 967, 971, 991, 997, 1009, 1013, 1019].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 1754) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1754 + 1: 3^2 | 17891+1.
      rw [show (2:ℕ) ^ 1754 = (2 ^ 200) ^ 8 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g178909 : 178909 ∈ P := S2 178909 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 178909 (by norm_num))
      have g17891 : 17891 ∈ P := S1 17891 (by norm_num) (by norm_num) (hnz (by norm_num)) 178909 g178909 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17891 g17891 (by norm_num)
    · have hd := tpd (d := 1762) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1762 + 1: 41^2 | 292493+1.
      rw [show (2:ℕ) ^ 1762 = (2 ^ 200) ^ 8 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g292493 : 292493 ∈ P := S2 292493 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 292493 (by norm_num))
      exact S6 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 292493 g292493 (by norm_num)
    · have hd := tpd (d := 1766) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1766 + 1: 19 | 3533+1 and 19 | 379+1.
      rw [show (2:ℕ) ^ 1766 = (2 ^ 200) ^ 8 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g3533 : 3533 ∈ P := S2 3533 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3533 (by norm_num))
      have g10597 : 10597 ∈ P := S2 10597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10597 (by norm_num))
      have g757 : 757 ∈ P := S1 757 (by norm_num) (by norm_num) (hnz (by norm_num)) 10597 g10597 (by norm_num)
      have g379 : 379 ∈ P := S1 379 (by norm_num) (by norm_num) (hnz (by norm_num)) 757 g757 (by norm_num)
      exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 3533 g3533 379 g379 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 1822) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1822 + 1: 3 | 29153+1 and 3 | 113+1.
      rw [show (2:ℕ) ^ 1822 = (2 ^ 200) ^ 9 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g29153 : 29153 ∈ P := S2 29153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29153 (by norm_num))
      have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 29153 g29153 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 29153 g29153 113 g113 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 1838) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1838 + 1: 3 | 3677+1 and 3 | 169097+1.
      rw [show (2:ℕ) ^ 1838 = (2 ^ 200) ^ 9 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g3677 : 3677 ∈ P := S2 3677 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3677 (by norm_num))
      have g169097 : 169097 ∈ P := S2 169097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 169097 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3677 g3677 169097 g169097 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 1858) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1858 + 1: 3^2 | 7433+1.
      rw [show (2:ℕ) ^ 1858 = (2 ^ 200) ^ 9 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g7433 : 7433 ∈ P := S2 7433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7433 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7433 g7433 (by norm_num)
    · have hd := tpd (d := 1874) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1874 + 1: 13^2 | 802073+1.
      rw [show (2:ℕ) ^ 1874 = (2 ^ 200) ^ 9 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g802073 : 802073 ∈ P := S2 802073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 802073 (by norm_num))
      exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 802073 g802073 (by norm_num)
    · have hd := tpd (d := 1882) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1882 + 1: 3^2 | 3383837+1.
      rw [show (2:ℕ) ^ 1882 = (2 ^ 200) ^ 9 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g3383837 : 3383837 ∈ P := S2 3383837 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3383837 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3383837 g3383837 (by norm_num)
    · have hd := tpd (d := 1894) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1894 + 1: 3 | 189401+1 and 3 | 23+1.
      rw [show (2:ℕ) ^ 1894 = (2 ^ 200) ^ 9 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g189401 : 189401 ∈ P := S2 189401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 189401 (by norm_num))
      have g6522937 : 6522937 ∈ P := S2 6522937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6522937 (by norm_num))
      have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 6522937 g6522937 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 189401 g189401 23 g23 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 1934) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1934 + 1: 3 | 328781+1 and 3 | 1481+1.
      rw [show (2:ℕ) ^ 1934 = (2 ^ 200) ^ 9 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g328781 : 328781 ∈ P := S2 328781 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 328781 (by norm_num))
      have g1481 : 1481 ∈ P := S1 1481 (by norm_num) (by norm_num) (hnz (by norm_num)) 328781 g328781 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 328781 g328781 1481 g1481 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 1942) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1942 + 1: 3^2 | 19421+1.
      rw [show (2:ℕ) ^ 1942 = (2 ^ 200) ^ 9 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g19421 : 19421 ∈ P := S2 19421 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19421 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 19421 g19421 (by norm_num)
    · have hd := tpd (d := 1982) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1982 + 1: 3^2 | 71+1.
      rw [show (2:ℕ) ^ 1982 = (2 ^ 200) ^ 9 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g47569 : 47569 ∈ P := S2 47569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47569 (by norm_num))
      have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 47569 g47569 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)
    · have hd := tpd (d := 1994) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^1994 + 1: 7^2 | 1316041+1.
      rw [show (2:ℕ) ^ 1994 = (2 ^ 200) ^ 9 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1316041 : 1316041 ∈ P := S2 1316041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1316041 (by norm_num))
      exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1316041 g1316041 (by norm_num)
    · have hd := tpd (d := 2018) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2018 + 1: 3 | 173+1 and 3 | 29+1.
      rw [show (2:ℕ) ^ 2018 = (2 ^ 200) ^ 10 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g12109 : 12109 ∈ P := S2 12109 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12109 (by norm_num))
      have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 12109 g12109 (by norm_num)
      have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 29 g29 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 2026) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2026 + 1: 7^2 | 33449261+1.
      rw [show (2:ℕ) ^ 2026 = (2 ^ 200) ^ 10 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g33449261 : 33449261 ∈ P := S2 33449261 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33449261 (by norm_num))
      exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 33449261 g33449261 (by norm_num)
    · have hd := tpd (d := 2038) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2038 + 1: 11^2 | 207877+1.
      rw [show (2:ℕ) ^ 2038 = (2 ^ 200) ^ 10 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g207877 : 207877 ∈ P := S2 207877 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 207877 (by norm_num))
      exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 207877 g207877 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 1021 ≤ q) (h2 : q < 1171)
    (hS : q ∉ ([1021, 1061, 1153] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 1021 150).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) || [1021, 1061, 1153].elem k || [1031, 1033, 1039, 1049, 1051, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1163].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 2062) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2062 + 1: 3^2 | 32993+1.
      rw [show (2:ℕ) ^ 2062 = (2 ^ 200) ^ 10 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g32993 : 32993 ∈ P := S2 32993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32993 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 32993 g32993 (by norm_num)
    · have hd := tpd (d := 2066) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2066 + 1: 3 | 4133+1 and 3 | 78509+1.
      rw [show (2:ℕ) ^ 2066 = (2 ^ 200) ^ 10 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g4133 : 4133 ∈ P := S2 4133 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4133 (by norm_num))
      have g78509 : 78509 ∈ P := S2 78509 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 78509 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4133 g4133 78509 g78509 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 2078) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2078 + 1: 3^2 | 4157+1.
      rw [show (2:ℕ) ^ 2078 = (2 ^ 200) ^ 10 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g4157 : 4157 ∈ P := S2 4157 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4157 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4157 g4157 (by norm_num)
    · have hd := tpd (d := 2098) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2098 + 1: 3^2 | 4640777+1.
      rw [show (2:ℕ) ^ 2098 = (2 ^ 200) ^ 10 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g4640777 : 4640777 ∈ P := S2 4640777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4640777 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4640777 g4640777 (by norm_num)
    · have hd := tpd (d := 2102) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2102 + 1: 3 | 92489+1 and 3 | 3083+1.
      rw [show (2:ℕ) ^ 2102 = (2 ^ 200) ^ 10 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g92489 : 92489 ∈ P := S2 92489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 92489 (by norm_num))
      have g3083 : 3083 ∈ P := S1 3083 (by norm_num) (by norm_num) (hnz (by norm_num)) 92489 g92489 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 92489 g92489 3083 g3083 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 2126) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2126 + 1: 3 | 4253+1 and 3 | 119057+1.
      rw [show (2:ℕ) ^ 2126 = (2 ^ 200) ^ 10 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g4253 : 4253 ∈ P := S2 4253 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4253 (by norm_num))
      have g119057 : 119057 ∈ P := S2 119057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 119057 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4253 g4253 119057 g119057 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 2138) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2138 + 1: 3^2 | 107+1.
      rw [show (2:ℕ) ^ 2138 = (2 ^ 200) ^ 10 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g25657 : 25657 ∈ P := S2 25657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25657 (by norm_num))
      have g12829 : 12829 ∈ P := S1 12829 (by norm_num) (by norm_num) (hnz (by norm_num)) 25657 g25657 (by norm_num)
      have g1283 : 1283 ∈ P := S1 1283 (by norm_num) (by norm_num) (hnz (by norm_num)) 12829 g12829 (by norm_num)
      have g107 : 107 ∈ P := S1 107 (by norm_num) (by norm_num) (hnz (by norm_num)) 1283 g1283 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 107 g107 (by norm_num)
    · have hd := tpd (d := 2174) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2174 + 1: 3 | 4349+1 and 3 | 29+1.
      rw [show (2:ℕ) ^ 2174 = (2 ^ 200) ^ 10 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g4349 : 4349 ∈ P := S2 4349 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4349 (by norm_num))
      have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 4349 g4349 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4349 g4349 29 g29 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 2182) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2182 + 1: 3^2 | 1637+1.
      rw [show (2:ℕ) ^ 2182 = (2 ^ 200) ^ 10 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g13093 : 13093 ∈ P := S2 13093 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13093 (by norm_num))
      have g6547 : 6547 ∈ P := S1 6547 (by norm_num) (by norm_num) (hnz (by norm_num)) 13093 g13093 (by norm_num)
      have g1637 : 1637 ∈ P := S1 1637 (by norm_num) (by norm_num) (hnz (by norm_num)) 6547 g6547 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1637 g1637 (by norm_num)
    · have hd := tpd (d := 2186) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2186 + 1: 3^2 | 4373+1.
      rw [show (2:ℕ) ^ 2186 = (2 ^ 200) ^ 10 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g4373 : 4373 ∈ P := S2 4373 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4373 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4373 g4373 (by norm_num)
    · have hd := tpd (d := 2194) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2194 + 1: 3 | 114089+1 and 3 | 3803+1.
      rw [show (2:ℕ) ^ 2194 = (2 ^ 200) ^ 10 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g114089 : 114089 ∈ P := S2 114089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 114089 (by norm_num))
      have g3803 : 3803 ∈ P := S1 3803 (by norm_num) (by norm_num) (hnz (by norm_num)) 114089 g114089 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 114089 g114089 3803 g3803 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 2206) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2206 + 1: 17^2 | 132361+1.
      rw [show (2:ℕ) ^ 2206 = (2 ^ 200) ^ 11 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g132361 : 132361 ∈ P := S2 132361 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 132361 (by norm_num))
      exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 132361 g132361 (by norm_num)
    · have hd := tpd (d := 2218) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2218 + 1: 11^2 | 13309+1.
      rw [show (2:ℕ) ^ 2218 = (2 ^ 200) ^ 11 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g13309 : 13309 ∈ P := S2 13309 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13309 (by norm_num))
      exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 13309 g13309 (by norm_num)
    · have hd := tpd (d := 2234) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2234 + 1: 3 | 23+1 and 3 | 47+1.
      rw [show (2:ℕ) ^ 2234 = (2 ^ 200) ^ 11 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g67021 : 67021 ∈ P := S2 67021 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 67021 (by norm_num))
      have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 67021 g67021 (by norm_num)
      have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 67021 g67021 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23 g23 47 g47 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 2246) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2246 + 1: 3^2 | 597437+1.
      rw [show (2:ℕ) ^ 2246 = (2 ^ 200) ^ 11 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g597437 : 597437 ∈ P := S2 597437 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 597437 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 597437 g597437 (by norm_num)
    · have hd := tpd (d := 2258) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2258 + 1: 3^2 | 4517+1.
      rw [show (2:ℕ) ^ 2258 = (2 ^ 200) ^ 11 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g4517 : 4517 ∈ P := S2 4517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4517 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4517 g4517 (by norm_num)
    · have hd := tpd (d := 2302) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2302 + 1: 3 | 36833+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 2302 = (2 ^ 200) ^ 11 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g36833 : 36833 ∈ P := S2 36833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36833 (by norm_num))
      have g877 : 877 ∈ P := S1 877 (by norm_num) (by norm_num) (hnz (by norm_num)) 36833 g36833 (by norm_num)
      have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 877 g877 (by norm_num)
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 439 g439 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 36833 g36833 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 2326) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2326 + 1: 3 | 37217+1 and 3 | 37453253+1.
      rw [show (2:ℕ) ^ 2326 = (2 ^ 200) ^ 11 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g37217 : 37217 ∈ P := S2 37217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37217 (by norm_num))
      have g37453253 : 37453253 ∈ P := S2 37453253 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37453253 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 37217 g37217 37453253 g37453253 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 1171 ≤ q) (h2 : q < 1321)
    (hS : q ∉ ([1193, 1213, 1277, 1279, 1291] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 1171 150).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) || [1193, 1213, 1277, 1279, 1291].elem k || [1171, 1181, 1187, 1201, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1283, 1289, 1297, 1301, 1303, 1307, 1319].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 2342) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2342 + 1: 19^2 | 13152673+1.
      rw [show (2:ℕ) ^ 2342 = (2 ^ 200) ^ 11 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g13152673 : 13152673 ∈ P := S2 13152673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13152673 (by norm_num))
      exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 13152673 g13152673 (by norm_num)
    · have hd := tpd (d := 2362) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2362 + 1: 3^2 | 1369961+1.
      rw [show (2:ℕ) ^ 2362 = (2 ^ 200) ^ 11 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1369961 : 1369961 ∈ P := S2 1369961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1369961 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1369961 g1369961 (by norm_num)
    · have hd := tpd (d := 2374) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2374 + 1: 3^2 | 151937+1.
      rw [show (2:ℕ) ^ 2374 = (2 ^ 200) ^ 11 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g151937 : 151937 ∈ P := S2 151937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 151937 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 151937 g151937 (by norm_num)
    · have hd := tpd (d := 2402) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2402 + 1: 3 | 2786321+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 2402 = (2 ^ 200) ^ 12 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2786321 : 2786321 ∈ P := S2 2786321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2786321 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2786321 g2786321 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2786321 g2786321 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 2434) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2434 + 1: 19^2 | 321289+1.
      rw [show (2:ℕ) ^ 2434 = (2 ^ 200) ^ 12 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g321289 : 321289 ∈ P := S2 321289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 321289 (by norm_num))
      exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 321289 g321289 (by norm_num)
    · have hd := tpd (d := 2446) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2446 + 1: 3^2 | 68489+1.
      rw [show (2:ℕ) ^ 2446 = (2 ^ 200) ^ 12 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g68489 : 68489 ∈ P := S2 68489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 68489 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 68489 g68489 (by norm_num)
    · have hd := tpd (d := 2458) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2458 + 1: 3 | 9833+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 2458 = (2 ^ 200) ^ 12 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g9833 : 9833 ∈ P := S2 9833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9833 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 9833 g9833 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9833 g9833 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 2462) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2462 + 1: 3^2 | 34469+1.
      rw [show (2:ℕ) ^ 2462 = (2 ^ 200) ^ 12 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g34469 : 34469 ∈ P := S2 34469 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34469 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 34469 g34469 (by norm_num)
    · have hd := tpd (d := 2474) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2474 + 1: 7 | 3265681+1 and 7 | 12277+1.
      rw [show (2:ℕ) ^ 2474 = (2 ^ 200) ^ 12 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g3265681 : 3265681 ∈ P := S2 3265681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3265681 (by norm_num))
      have g12277 : 12277 ∈ P := S1 12277 (by norm_num) (by norm_num) (hnz (by norm_num)) 3265681 g3265681 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3265681 g3265681 12277 g12277 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 2498) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2498 + 1: 3^2 | 529577+1.
      rw [show (2:ℕ) ^ 2498 = (2 ^ 200) ^ 12 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g529577 : 529577 ∈ P := S2 529577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 529577 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 529577 g529577 (by norm_num)
    · have hd := tpd (d := 2518) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2518 + 1: 3 | 28277141+1 and 3 | 1559+1.
      rw [show (2:ℕ) ^ 2518 = (2 ^ 200) ^ 12 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g28277141 : 28277141 ∈ P := S2 28277141 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28277141 (by norm_num))
      have g1559 : 1559 ∈ P := S1 1559 (by norm_num) (by norm_num) (hnz (by norm_num)) 28277141 g28277141 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 28277141 g28277141 1559 g1559 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 2566) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2566 + 1: 3 | 23+1 and 3 | 773147+1.
      rw [show (2:ℕ) ^ 2566 = (2 ^ 200) ^ 12 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g35564761 : 35564761 ∈ P := S2 35564761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35564761 (by norm_num))
      have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 35564761 g35564761 (by norm_num)
      have g773147 : 773147 ∈ P := S1 773147 (by norm_num) (by norm_num) (hnz (by norm_num)) 35564761 g35564761 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23 g23 773147 g773147 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 2578) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2578 + 1: 3^2 | 10313+1.
      rw [show (2:ℕ) ^ 2578 = (2 ^ 200) ^ 12 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g10313 : 10313 ∈ P := S2 10313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10313 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 10313 g10313 (by norm_num)
    · have hd := tpd (d := 2594) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2594 + 1: 3 | 5189+1 and 3 | 83009+1.
      rw [show (2:ℕ) ^ 2594 = (2 ^ 200) ^ 12 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g5189 : 5189 ∈ P := S2 5189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5189 (by norm_num))
      have g83009 : 83009 ∈ P := S2 83009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 83009 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5189 g5189 83009 g83009 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 2602) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2602 + 1: 3 | 947129+1 and 3 | 131+1.
      rw [show (2:ℕ) ^ 2602 = (2 ^ 200) ^ 13 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g947129 : 947129 ∈ P := S2 947129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 947129 (by norm_num))
      have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 947129 g947129 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 947129 g947129 131 g131 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 2606) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2606 + 1: 3 | 67757+1 and 3 | 23+1.
      rw [show (2:ℕ) ^ 2606 = (2 ^ 200) ^ 13 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g67757 : 67757 ∈ P := S2 67757 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 67757 (by norm_num))
      have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 67757 g67757 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 67757 g67757 23 g23 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 2614) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2614 + 1: 3^2 | 10979+1.
      rw [show (2:ℕ) ^ 2614 = (2 ^ 200) ^ 13 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g109789 : 109789 ∈ P := S2 109789 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 109789 (by norm_num))
      have g10979 : 10979 ∈ P := S1 10979 (by norm_num) (by norm_num) (hnz (by norm_num)) 109789 g109789 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 10979 g10979 (by norm_num)
    · have hd := tpd (d := 2638) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2638 + 1: 3^2 | 1439+1.
      rw [show (2:ℕ) ^ 2638 = (2 ^ 200) ^ 13 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g31657 : 31657 ∈ P := S2 31657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31657 (by norm_num))
      have g1439 : 1439 ∈ P := S1 1439 (by norm_num) (by norm_num) (hnz (by norm_num)) 31657 g31657 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1439 g1439 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 1321 ≤ q) (h2 : q < 1471)
    (hS : q ∉ ([1321, 1373, 1423, 1433, 1447, 1459] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 1321 150).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) || [1321, 1373, 1423, 1433, 1447, 1459].elem k || [1327, 1361, 1367, 1381, 1399, 1409, 1427, 1429, 1439, 1451, 1453].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 2654) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2654 + 1: 3^2 | 5309+1.
      rw [show (2:ℕ) ^ 2654 = (2 ^ 200) ^ 13 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g5309 : 5309 ∈ P := S2 5309 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5309 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5309 g5309 (by norm_num)
    · have hd := tpd (d := 2722) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2722 + 1: 3^2 | 157877+1.
      rw [show (2:ℕ) ^ 2722 = (2 ^ 200) ^ 13 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g157877 : 157877 ∈ P := S2 157877 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 157877 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 157877 g157877 (by norm_num)
    · have hd := tpd (d := 2734) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2734 + 1: 3 | 35427173+1 and 3 | 10253+1.
      rw [show (2:ℕ) ^ 2734 = (2 ^ 200) ^ 13 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g35427173 : 35427173 ∈ P := S2 35427173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35427173 (by norm_num))
      have g82021 : 82021 ∈ P := S2 82021 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 82021 (by norm_num))
      have g41011 : 41011 ∈ P := S1 41011 (by norm_num) (by norm_num) (hnz (by norm_num)) 82021 g82021 (by norm_num)
      have g10253 : 10253 ∈ P := S1 10253 (by norm_num) (by norm_num) (hnz (by norm_num)) 41011 g41011 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 35427173 g35427173 10253 g10253 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 2762) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2762 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 2762 = (2 ^ 200) ^ 13 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g17036017 : 17036017 ∈ P := S2 17036017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17036017 (by norm_num))
      have g8518009 : 8518009 ∈ P := S1 8518009 (by norm_num) (by norm_num) (hnz (by norm_num)) 17036017 g17036017 (by norm_num)
      have g851801 : 851801 ∈ P := S1 851801 (by norm_num) (by norm_num) (hnz (by norm_num)) 8518009 g8518009 (by norm_num)
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 851801 g851801 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 2798) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2798 + 1: 3^2 | 1163969+1.
      rw [show (2:ℕ) ^ 2798 = (2 ^ 200) ^ 13 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1163969 : 1163969 ∈ P := S2 1163969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1163969 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1163969 g1163969 (by norm_num)
    · have hd := tpd (d := 2818) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2818 + 1: 3 | 11273+1 and 3 | 129629+1.
      rw [show (2:ℕ) ^ 2818 = (2 ^ 200) ^ 14 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g11273 : 11273 ∈ P := S2 11273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11273 (by norm_num))
      have g129629 : 129629 ∈ P := S2 129629 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 129629 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11273 g11273 129629 g129629 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 2854) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2854 + 1: 3^2 | 713501+1.
      rw [show (2:ℕ) ^ 2854 = (2 ^ 200) ^ 14 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g713501 : 713501 ∈ P := S2 713501 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 713501 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 713501 g713501 (by norm_num)
    · have hd := tpd (d := 2858) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2858 + 1: 3^2 | 953+1.
      rw [show (2:ℕ) ^ 2858 = (2 ^ 200) ^ 14 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g5717 : 5717 ∈ P := S2 5717 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5717 (by norm_num))
      have g953 : 953 ∈ P := S1 953 (by norm_num) (by norm_num) (hnz (by norm_num)) 5717 g5717 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 953 g953 (by norm_num)
    · have hd := tpd (d := 2878) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2878 + 1: 3 | 564089+1 and 3 | 18803+1.
      rw [show (2:ℕ) ^ 2878 = (2 ^ 200) ^ 14 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g564089 : 564089 ∈ P := S2 564089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 564089 (by norm_num))
      have g18803 : 18803 ∈ P := S1 18803 (by norm_num) (by norm_num) (hnz (by norm_num)) 564089 g564089 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 564089 g564089 18803 g18803 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 2902) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2902 + 1: 3 | 133493+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 2902 = (2 ^ 200) ^ 14 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g133493 : 133493 ∈ P := S2 133493 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 133493 (by norm_num))
      have g6163849 : 6163849 ∈ P := S2 6163849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6163849 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 6163849 g6163849 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 133493 g133493 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 2906) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2906 + 1: 3^2 | 5813+1.
      rw [show (2:ℕ) ^ 2906 = (2 ^ 200) ^ 14 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g5813 : 5813 ∈ P := S2 5813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5813 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5813 g5813 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 1471 ≤ q) (h2 : q < 1621)
    (hS : q ∉ ([1499, 1523, 1531, 1553, 1559, 1613] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 1471 150).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) || [1499, 1523, 1531, 1553, 1559, 1613].elem k || [1471, 1481, 1483, 1487, 1489, 1493, 1511, 1543, 1549, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1619].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 2942) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2942 + 1: 3^2 | 3923+1.
      rw [show (2:ℕ) ^ 2942 = (2 ^ 200) ^ 14 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g23537 : 23537 ∈ P := S2 23537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23537 (by norm_num))
      have g3923 : 3923 ∈ P := S1 3923 (by norm_num) (by norm_num) (hnz (by norm_num)) 23537 g23537 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3923 g3923 (by norm_num)
    · have hd := tpd (d := 2962) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2962 + 1: 3 | 3424073+1 and 3 | 41+1.
      rw [show (2:ℕ) ^ 2962 = (2 ^ 200) ^ 14 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g3424073 : 3424073 ∈ P := S2 3424073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3424073 (by norm_num))
      have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 3424073 g3424073 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3424073 g3424073 41 g41 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 2966) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2966 + 1: 11^2 | 13035571+1.
      rw [show (2:ℕ) ^ 2966 = (2 ^ 200) ^ 14 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g26071141 : 26071141 ∈ P := S2 26071141 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26071141 (by norm_num))
      have g13035571 : 13035571 ∈ P := S1 13035571 (by norm_num) (by norm_num) (hnz (by norm_num)) 26071141 g26071141 (by norm_num)
      exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 13035571 g13035571 (by norm_num)
    · have hd := tpd (d := 2974) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2974 + 1: 3^2 | 11897+1.
      rw [show (2:ℕ) ^ 2974 = (2 ^ 200) ^ 14 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g11897 : 11897 ∈ P := S2 11897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11897 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11897 g11897 (by norm_num)
    · have hd := tpd (d := 2978) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2978 + 1: 3^2 | 59561+1.
      rw [show (2:ℕ) ^ 2978 = (2 ^ 200) ^ 14 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g59561 : 59561 ∈ P := S2 59561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 59561 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 59561 g59561 (by norm_num)
    · have hd := tpd (d := 2986) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^2986 + 1: 3 | 47777+1 and 3 | 173189+1.
      rw [show (2:ℕ) ^ 2986 = (2 ^ 200) ^ 14 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g47777 : 47777 ∈ P := S2 47777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47777 (by norm_num))
      have g173189 : 173189 ∈ P := S2 173189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 173189 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 47777 g47777 173189 g173189 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 3022) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3022 + 1: 3^2 | 2267+1.
      rw [show (2:ℕ) ^ 3022 = (2 ^ 200) ^ 15 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g18133 : 18133 ∈ P := S2 18133 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18133 (by norm_num))
      have g9067 : 9067 ∈ P := S1 9067 (by norm_num) (by norm_num) (hnz (by norm_num)) 18133 g18133 (by norm_num)
      have g2267 : 2267 ∈ P := S1 2267 (by norm_num) (by norm_num) (hnz (by norm_num)) 9067 g9067 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2267 g2267 (by norm_num)
    · have hd := tpd (d := 3086) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3086 + 1: 3^2 | 6173+1.
      rw [show (2:ℕ) ^ 3086 = (2 ^ 200) ^ 15 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g6173 : 6173 ∈ P := S2 6173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6173 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6173 g6173 (by norm_num)
    · have hd := tpd (d := 3098) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3098 + 1: 3 | 6197+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 3098 = (2 ^ 200) ^ 15 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g6197 : 6197 ∈ P := S2 6197 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6197 (by norm_num))
      have g1033 : 1033 ∈ P := S1 1033 (by norm_num) (by norm_num) (hnz (by norm_num)) 6197 g6197 (by norm_num)
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1033 g1033 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6197 g6197 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 3134) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3134 + 1: 11 | 6269+1 and 11 | 75217+1.
      rw [show (2:ℕ) ^ 3134 = (2 ^ 200) ^ 15 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g6269 : 6269 ∈ P := S2 6269 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6269 (by norm_num))
      have g75217 : 75217 ∈ P := S2 75217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 75217 (by norm_num))
      exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 6269 g6269 75217 g75217 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 3142) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3142 + 1: 3 | 691241+1 and 3 | 23+1.
      rw [show (2:ℕ) ^ 3142 = (2 ^ 200) ^ 15 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g691241 : 691241 ∈ P := S2 691241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 691241 (by norm_num))
      have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 691241 g691241 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 691241 g691241 23 g23 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 3158) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3158 + 1: 3^2 | 6317+1.
      rw [show (2:ℕ) ^ 3158 = (2 ^ 200) ^ 15 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g6317 : 6317 ∈ P := S2 6317 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6317 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6317 g6317 (by norm_num)
    · have hd := tpd (d := 3166) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3166 + 1: 3 | 5654477+1 and 3 | 29+1.
      rw [show (2:ℕ) ^ 3166 = (2 ^ 200) ^ 15 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g5654477 : 5654477 ∈ P := S2 5654477 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5654477 (by norm_num))
      have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 5654477 g5654477 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5654477 g5654477 29 g29 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 3194) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3194 + 1: 3^2 | 6389+1.
      rw [show (2:ℕ) ^ 3194 = (2 ^ 200) ^ 15 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g6389 : 6389 ∈ P := S2 6389 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6389 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6389 g6389 (by norm_num)
    · have hd := tpd (d := 3202) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3202 + 1: 3 | 12809+1 and 3 | 512321+1.
      rw [show (2:ℕ) ^ 3202 = (2 ^ 200) ^ 16 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g12809 : 12809 ∈ P := S2 12809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12809 (by norm_num))
      have g512321 : 512321 ∈ P := S2 512321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 512321 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12809 g12809 512321 g512321 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 3214) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3214 + 1: 3 | 668513+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 3214 = (2 ^ 200) ^ 16 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g668513 : 668513 ∈ P := S2 668513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 668513 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 668513 g668513 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 668513 g668513 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 3218) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3218 + 1: 3 | 5702297+1 and 3 | 1931+1.
      rw [show (2:ℕ) ^ 3218 = (2 ^ 200) ^ 16 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g5702297 : 5702297 ∈ P := S2 5702297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5702297 (by norm_num))
      have g19309 : 19309 ∈ P := S2 19309 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19309 (by norm_num))
      have g1931 : 1931 ∈ P := S1 1931 (by norm_num) (by norm_num) (hnz (by norm_num)) 19309 g19309 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5702297 g5702297 1931 g1931 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 3238) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3238 + 1: 3 | 12953+1 and 3 | 3043721+1.
      rw [show (2:ℕ) ^ 3238 = (2 ^ 200) ^ 16 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g12953 : 12953 ∈ P := S2 12953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12953 (by norm_num))
      have g3043721 : 3043721 ∈ P := S2 3043721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3043721 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12953 g12953 3043721 g3043721 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 1621 ≤ q) (h2 : q < 1771)
    (hS : q ∉ ([1637, 1669, 1723, 1741, 1759] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 1621 150).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) || [1637, 1669, 1723, 1741, 1759].elem k || [1621, 1627, 1657, 1663, 1667, 1693, 1697, 1699, 1709, 1721, 1733, 1747, 1753].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 3242) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3242 + 1: 3 | 26675177+1 and 3 | 137+1.
      rw [show (2:ℕ) ^ 3242 = (2 ^ 200) ^ 16 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g26675177 : 26675177 ∈ P := S2 26675177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26675177 (by norm_num))
      have g72883 : 72883 ∈ P := S1 72883 (by norm_num) (by norm_num) (hnz (by norm_num)) 26675177 g26675177 (by norm_num)
      have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 72883 g72883 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 26675177 g26675177 137 g137 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 3254) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3254 + 1: 3^2 | 45557+1.
      rw [show (2:ℕ) ^ 3254 = (2 ^ 200) ^ 16 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g45557 : 45557 ∈ P := S2 45557 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 45557 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 45557 g45557 (by norm_num)
    · have hd := tpd (d := 3314) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3314 + 1: 3^2 | 26513+1.
      rw [show (2:ℕ) ^ 3314 = (2 ^ 200) ^ 16 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g26513 : 26513 ∈ P := S2 26513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26513 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 26513 g26513 (by norm_num)
    · have hd := tpd (d := 3326) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3326 + 1: 3 | 6653+1 and 3 | 266081+1.
      rw [show (2:ℕ) ^ 3326 = (2 ^ 200) ^ 16 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g6653 : 6653 ∈ P := S2 6653 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6653 (by norm_num))
      have g266081 : 266081 ∈ P := S2 266081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 266081 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6653 g6653 266081 g266081 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 3334) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3334 + 1: 3^2 | 38180969+1.
      rw [show (2:ℕ) ^ 3334 = (2 ^ 200) ^ 16 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g38180969 : 38180969 ∈ P := S2 38180969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38180969 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 38180969 g38180969 (by norm_num)
    · have hd := tpd (d := 3386) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3386 + 1: 3^2 | 71+1.
      rw [show (2:ℕ) ^ 3386 = (2 ^ 200) ^ 16 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g10381477 : 10381477 ∈ P := S2 10381477 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10381477 (by norm_num))
      have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 10381477 g10381477 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)
    · have hd := tpd (d := 3394) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3394 + 1: 3 | 13577+1 and 3 | 1622333+1.
      rw [show (2:ℕ) ^ 3394 = (2 ^ 200) ^ 16 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g13577 : 13577 ∈ P := S2 13577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13577 (by norm_num))
      have g1622333 : 1622333 ∈ P := S2 1622333 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1622333 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 13577 g13577 1622333 g1622333 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 3398) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3398 + 1: 3 | 67961+1 and 3 | 2039+1.
      rw [show (2:ℕ) ^ 3398 = (2 ^ 200) ^ 16 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g67961 : 67961 ∈ P := S2 67961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 67961 (by norm_num))
      have g20389 : 20389 ∈ P := S2 20389 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20389 (by norm_num))
      have g2039 : 2039 ∈ P := S1 2039 (by norm_num) (by norm_num) (hnz (by norm_num)) 20389 g20389 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 67961 g67961 2039 g2039 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 3418) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3418 + 1: 41^2 | 205081+1.
      rw [show (2:ℕ) ^ 3418 = (2 ^ 200) ^ 17 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g205081 : 205081 ∈ P := S2 205081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 205081 (by norm_num))
      exact S6 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 205081 g205081 (by norm_num)
    · have hd := tpd (d := 3442) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3442 + 1: 3^2 | 251+1.
      rw [show (2:ℕ) ^ 3442 = (2 ^ 200) ^ 17 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g96377 : 96377 ∈ P := S2 96377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 96377 (by norm_num))
      have g16063 : 16063 ∈ P := S1 16063 (by norm_num) (by norm_num) (hnz (by norm_num)) 96377 g96377 (by norm_num)
      have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 16063 g16063 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 251 g251 (by norm_num)
    · have hd := tpd (d := 3466) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3466 + 1: 3^2 | 71+1.
      rw [show (2:ℕ) ^ 3466 = (2 ^ 200) ^ 17 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1060597 : 1060597 ∈ P := S2 1060597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1060597 (by norm_num))
      have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 1060597 g1060597 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)
    · have hd := tpd (d := 3494) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3494 + 1: 3^2 | 27953+1.
      rw [show (2:ℕ) ^ 3494 = (2 ^ 200) ^ 17 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g27953 : 27953 ∈ P := S2 27953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27953 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 27953 g27953 (by norm_num)
    · have hd := tpd (d := 3506) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3506 + 1: 11^2 | 15840109+1.
      rw [show (2:ℕ) ^ 3506 = (2 ^ 200) ^ 17 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g15840109 : 15840109 ∈ P := S2 15840109 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15840109 (by norm_num))
      exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 15840109 g15840109 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c9 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 1771 ≤ q) (h2 : q < 1921)
    (hS : q ∉ ([1787, 1801, 1871, 1877, 1901, 1907, 1913] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 1771 150).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) || [1787, 1801, 1871, 1877, 1901, 1907, 1913].elem k || [1777, 1783, 1789, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1879, 1889].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 3554) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3554 + 1: 3^2 | 7109+1.
      rw [show (2:ℕ) ^ 3554 = (2 ^ 200) ^ 17 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g7109 : 7109 ∈ P := S2 7109 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7109 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7109 g7109 (by norm_num)
    · have hd := tpd (d := 3566) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3566 + 1: 3^2 | 1889981+1.
      rw [show (2:ℕ) ^ 3566 = (2 ^ 200) ^ 17 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1889981 : 1889981 ∈ P := S2 1889981 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1889981 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1889981 g1889981 (by norm_num)
    · have hd := tpd (d := 3578) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3578 + 1: 79 | 157+1 and 79 | 1867717+1.
      rw [show (2:ℕ) ^ 3578 = (2 ^ 200) ^ 17 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
      have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
      have g1867717 : 1867717 ∈ P := S2 1867717 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1867717 (by norm_num))
      exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 1867717 g1867717 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 3622) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3622 + 1: 3^2 | 14489+1.
      rw [show (2:ℕ) ^ 3622 = (2 ^ 200) ^ 18 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g14489 : 14489 ∈ P := S2 14489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14489 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 14489 g14489 (by norm_num)
    · have hd := tpd (d := 3646) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3646 + 1: 3^2 | 58337+1.
      rw [show (2:ℕ) ^ 3646 = (2 ^ 200) ^ 18 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g58337 : 58337 ∈ P := S2 58337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 58337 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 58337 g58337 (by norm_num)
    · have hd := tpd (d := 3662) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3662 + 1: 3^2 | 2267+1.
      rw [show (2:ℕ) ^ 3662 = (2 ^ 200) ^ 18 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g95213 : 95213 ∈ P := S2 95213 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 95213 (by norm_num))
      have g2267 : 2267 ∈ P := S1 2267 (by norm_num) (by norm_num) (hnz (by norm_num)) 95213 g95213 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2267 g2267 (by norm_num)
    · have hd := tpd (d := 3694) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3694 + 1: 11^2 | 125597+1.
      rw [show (2:ℕ) ^ 3694 = (2 ^ 200) ^ 18 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g125597 : 125597 ∈ P := S2 125597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 125597 (by norm_num))
      exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 125597 g125597 (by norm_num)
    · have hd := tpd (d := 3722) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3722 + 1: 7^2 | 2009881+1.
      rw [show (2:ℕ) ^ 3722 = (2 ^ 200) ^ 18 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2009881 : 2009881 ∈ P := S2 2009881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2009881 (by norm_num))
      exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2009881 g2009881 (by norm_num)
    · have hd := tpd (d := 3734) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3734 + 1: 3^2 | 4481+1.
      rw [show (2:ℕ) ^ 3734 = (2 ^ 200) ^ 18 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g44809 : 44809 ∈ P := S2 44809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44809 (by norm_num))
      have g4481 : 4481 ∈ P := S1 4481 (by norm_num) (by norm_num) (hnz (by norm_num)) 44809 g44809 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4481 g4481 (by norm_num)
    · have hd := tpd (d := 3746) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3746 + 1: 13^2 | 44953+1.
      rw [show (2:ℕ) ^ 3746 = (2 ^ 200) ^ 18 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g44953 : 44953 ∈ P := S2 44953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44953 (by norm_num))
      exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 44953 g44953 (by norm_num)
    · have hd := tpd (d := 3758) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3758 + 1: 3^2 | 179+1.
      rw [show (2:ℕ) ^ 3758 = (2 ^ 200) ^ 18 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g7517 : 7517 ∈ P := S2 7517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7517 (by norm_num))
      have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 7517 g7517 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 179 g179 (by norm_num)
    · have hd := tpd (d := 3778) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3778 + 1: 3^2 | 30979601+1.
      rw [show (2:ℕ) ^ 3778 = (2 ^ 200) ^ 18 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g30979601 : 30979601 ∈ P := S2 30979601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30979601 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 30979601 g30979601 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c10 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 1921 ≤ q) (h2 : q < 2071)
    (hS : q ∉ ([1973, 1979, 1997, 1999, 2003, 2053] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 1921 150).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) || [1973, 1979, 1997, 1999, 2003, 2053].elem k || [1931, 1933, 1949, 1951, 1987, 1993, 2011, 2017, 2027, 2029, 2039, 2063, 2069].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 3862) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3862 + 1: 3^2 | 1871+1.
      rw [show (2:ℕ) ^ 3862 = (2 ^ 200) ^ 19 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g8550469 : 8550469 ∈ P := S2 8550469 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8550469 (by norm_num))
      have g1871 : 1871 ∈ P := S1 1871 (by norm_num) (by norm_num) (hnz (by norm_num)) 8550469 g8550469 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1871 g1871 (by norm_num)
    · have hd := tpd (d := 3866) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3866 + 1: 3 | 1721+1 and 3 | 41+1.
      rw [show (2:ℕ) ^ 3866 = (2 ^ 200) ^ 19 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g533509 : 533509 ∈ P := S2 533509 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 533509 (by norm_num))
      have g1721 : 1721 ∈ P := S1 1721 (by norm_num) (by norm_num) (hnz (by norm_num)) 533509 g533509 (by norm_num)
      have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 1721 g1721 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1721 g1721 41 g41 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 3898) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3898 + 1: 3 | 5769041+1 and 3 | 26818241+1.
      rw [show (2:ℕ) ^ 3898 = (2 ^ 200) ^ 19 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g5769041 : 5769041 ∈ P := S2 5769041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5769041 (by norm_num))
      have g26818241 : 26818241 ∈ P := S2 26818241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26818241 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5769041 g5769041 26818241 g26818241 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 3902) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3902 + 1: 3^2 | 54629+1.
      rw [show (2:ℕ) ^ 3902 = (2 ^ 200) ^ 19 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g54629 : 54629 ∈ P := S2 54629 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 54629 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 54629 g54629 (by norm_num)
    · have hd := tpd (d := 3974) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3974 + 1: 3^2 | 53+1.
      rw [show (2:ℕ) ^ 3974 = (2 ^ 200) ^ 19 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g7949 : 7949 ∈ P := S2 7949 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7949 (by norm_num))
      have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 7949 g7949 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)
    · have hd := tpd (d := 3986) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^3986 + 1: 3^2 | 1299437+1.
      rw [show (2:ℕ) ^ 3986 = (2 ^ 200) ^ 19 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1299437 : 1299437 ∈ P := S2 1299437 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1299437 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1299437 g1299437 (by norm_num)
    · have hd := tpd (d := 4022) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4022 + 1: 3^2 | 1097+1.
      rw [show (2:ℕ) ^ 4022 = (2 ^ 200) ^ 20 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g24133 : 24133 ∈ P := S2 24133 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24133 (by norm_num))
      have g1097 : 1097 ∈ P := S1 1097 (by norm_num) (by norm_num) (hnz (by norm_num)) 24133 g24133 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1097 g1097 (by norm_num)
    · have hd := tpd (d := 4034) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4034 + 1: 3^2 | 269+1.
      rw [show (2:ℕ) ^ 4034 = (2 ^ 200) ^ 20 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g8069 : 8069 ∈ P := S2 8069 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8069 (by norm_num))
      have g269 : 269 ∈ P := S1 269 (by norm_num) (by norm_num) (hnz (by norm_num)) 8069 g8069 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 269 g269 (by norm_num)
    · have hd := tpd (d := 4054) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4054 + 1: 3^2 | 16217+1.
      rw [show (2:ℕ) ^ 4054 = (2 ^ 200) ^ 20 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g16217 : 16217 ∈ P := S2 16217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16217 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 16217 g16217 (by norm_num)
    · have hd := tpd (d := 4058) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4058 + 1: 3^2 | 8117+1.
      rw [show (2:ℕ) ^ 4058 = (2 ^ 200) ^ 20 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g8117 : 8117 ∈ P := S2 8117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8117 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 8117 g8117 (by norm_num)
    · have hd := tpd (d := 4078) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4078 + 1: 3^2 | 2447+1.
      rw [show (2:ℕ) ^ 4078 = (2 ^ 200) ^ 20 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g24469 : 24469 ∈ P := S2 24469 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24469 (by norm_num))
      have g2447 : 2447 ∈ P := S1 2447 (by norm_num) (by norm_num) (hnz (by norm_num)) 24469 g24469 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2447 g2447 (by norm_num)
    · have hd := tpd (d := 4126) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4126 + 1: 3 | 11+1 and 3 | 7877+1.
      rw [show (2:ℕ) ^ 4126 = (2 ^ 200) ^ 20 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g173293 : 173293 ∈ P := S2 173293 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 173293 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 173293 g173293 (by norm_num)
      have g7877 : 7877 ∈ P := S1 7877 (by norm_num) (by norm_num) (hnz (by norm_num)) 173293 g173293 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 7877 g7877 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4138) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4138 + 1: 3^2 | 41381+1.
      rw [show (2:ℕ) ^ 4138 = (2 ^ 200) ^ 20 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g41381 : 41381 ∈ P := S2 41381 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41381 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41381 g41381 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c11 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 2071 ≤ q) (h2 : q < 2221)
    (hS : q ∉ ([2087, 2113, 2129, 2161, 2179, 2203] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 2071 150).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) || [2087, 2113, 2129, 2161, 2179, 2203].elem k || [2081, 2083, 2089, 2099, 2111, 2131, 2137, 2141, 2143, 2153, 2207, 2213].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 4162) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4162 + 1: 3 | 41621+1 and 3 | 665921+1.
      rw [show (2:ℕ) ^ 4162 = (2 ^ 200) ^ 20 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g41621 : 41621 ∈ P := S2 41621 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41621 (by norm_num))
      have g665921 : 665921 ∈ P := S2 665921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 665921 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41621 g41621 665921 g665921 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4166) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4166 + 1: 3 | 5082521+1 and 3 | 101+1.
      rw [show (2:ℕ) ^ 4166 = (2 ^ 200) ^ 20 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g5082521 : 5082521 ∈ P := S2 5082521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5082521 (by norm_num))
      have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 5082521 g5082521 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5082521 g5082521 101 g101 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4178) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4178 + 1: 3 | 83561+1 and 3 | 23+1.
      rw [show (2:ℕ) ^ 4178 = (2 ^ 200) ^ 20 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g83561 : 83561 ∈ P := S2 83561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 83561 (by norm_num))
      have g733 : 733 ∈ P := S1 733 (by norm_num) (by norm_num) (hnz (by norm_num)) 83561 g83561 (by norm_num)
      have g367 : 367 ∈ P := S1 367 (by norm_num) (by norm_num) (hnz (by norm_num)) 733 g733 (by norm_num)
      have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 367 g367 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 83561 g83561 23 g23 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4198) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4198 + 1: 3^2 | 92357+1.
      rw [show (2:ℕ) ^ 4198 = (2 ^ 200) ^ 20 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g92357 : 92357 ∈ P := S2 92357 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 92357 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 92357 g92357 (by norm_num)
    · have hd := tpd (d := 4222) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4222 + 1: 3 | 16889+1 and 3 | 563+1.
      rw [show (2:ℕ) ^ 4222 = (2 ^ 200) ^ 21 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g16889 : 16889 ∈ P := S2 16889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16889 (by norm_num))
      have g563 : 563 ∈ P := S1 563 (by norm_num) (by norm_num) (hnz (by norm_num)) 16889 g16889 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 16889 g16889 563 g563 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4262) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4262 + 1: 3^2 | 33584561+1.
      rw [show (2:ℕ) ^ 4262 = (2 ^ 200) ^ 21 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g33584561 : 33584561 ∈ P := S2 33584561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33584561 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 33584561 g33584561 (by norm_num)
    · have hd := tpd (d := 4274) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4274 + 1: 3^2 | 1162529+1.
      rw [show (2:ℕ) ^ 4274 = (2 ^ 200) ^ 21 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1162529 : 1162529 ∈ P := S2 1162529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1162529 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1162529 g1162529 (by norm_num)
    · have hd := tpd (d := 4282) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4282 + 1: 3 | 2001407+1 and 3 | 41+1.
      rw [show (2:ℕ) ^ 4282 = (2 ^ 200) ^ 21 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g20014069 : 20014069 ∈ P := S2 20014069 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20014069 (by norm_num))
      have g2001407 : 2001407 ∈ P := S1 2001407 (by norm_num) (by norm_num) (hnz (by norm_num)) 20014069 g20014069 (by norm_num)
      have g1303 : 1303 ∈ P := S1 1303 (by norm_num) (by norm_num) (hnz (by norm_num)) 2001407 g2001407 (by norm_num)
      have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 1303 g1303 (by norm_num)
      have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2001407 g2001407 41 g41 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4286) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4286 + 1: 3 | 8573+1 and 3 | 17186861+1.
      rw [show (2:ℕ) ^ 4286 = (2 ^ 200) ^ 21 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g8573 : 8573 ∈ P := S2 8573 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8573 (by norm_num))
      have g17186861 : 17186861 ∈ P := S2 17186861 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17186861 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 8573 g8573 17186861 g17186861 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4306) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4306 + 1: 7 | 51673+1 and 7 | 13+1.
      rw [show (2:ℕ) ^ 4306 = (2 ^ 200) ^ 21 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g51673 : 51673 ∈ P := S2 51673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 51673 (by norm_num))
      have g3691 : 3691 ∈ P := S1 3691 (by norm_num) (by norm_num) (hnz (by norm_num)) 51673 g51673 (by norm_num)
      have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3691 g3691 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 51673 g51673 13 g13 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4414) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4414 + 1: 3^2 | 17657+1.
      rw [show (2:ℕ) ^ 4414 = (2 ^ 200) ^ 22 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g17657 : 17657 ∈ P := S2 17657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17657 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17657 g17657 (by norm_num)
    · have hd := tpd (d := 4426) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4426 + 1: 7 | 398341+1 and 7 | 1513693+1.
      rw [show (2:ℕ) ^ 4426 = (2 ^ 200) ^ 22 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g398341 : 398341 ∈ P := S2 398341 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 398341 (by norm_num))
      have g1513693 : 1513693 ∈ P := S2 1513693 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1513693 (by norm_num))
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 398341 g398341 1513693 g1513693 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c12 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 2221 ≤ q) (h2 : q < 2371)
    (hS : q ∉ ([2267, 2287, 2357] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 2221 150).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) || [2267, 2287, 2357].elem k || [2221, 2237, 2239, 2243, 2251, 2269, 2273, 2281, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 4442) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4442 + 1: 3^2 | 7658009+1.
      rw [show (2:ℕ) ^ 4442 = (2 ^ 200) ^ 22 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g7658009 : 7658009 ∈ P := S2 7658009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7658009 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7658009 g7658009 (by norm_num)
    · have hd := tpd (d := 4474) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4474 + 1: 3^2 | 393713+1.
      rw [show (2:ℕ) ^ 4474 = (2 ^ 200) ^ 22 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g393713 : 393713 ∈ P := S2 393713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 393713 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 393713 g393713 (by norm_num)
    · have hd := tpd (d := 4478) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4478 + 1: 3^2 | 626921+1.
      rw [show (2:ℕ) ^ 4478 = (2 ^ 200) ^ 22 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g626921 : 626921 ∈ P := S2 626921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 626921 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 626921 g626921 (by norm_num)
    · have hd := tpd (d := 4486) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4486 + 1: 3^2 | 1709+1.
      rw [show (2:ℕ) ^ 4486 = (2 ^ 200) ^ 22 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g71777 : 71777 ∈ P := S2 71777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 71777 (by norm_num))
      have g1709 : 1709 ∈ P := S1 1709 (by norm_num) (by norm_num) (hnz (by norm_num)) 71777 g71777 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1709 g1709 (by norm_num)
    · have hd := tpd (d := 4502) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4502 + 1: 3^2 | 71+1.
      rw [show (2:ℕ) ^ 4502 = (2 ^ 200) ^ 22 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g837373 : 837373 ∈ P := S2 837373 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 837373 (by norm_num))
      have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 837373 g837373 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)
    · have hd := tpd (d := 4538) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4538 + 1: 3 | 63533+1 and 3 | 10589+1.
      rw [show (2:ℕ) ^ 4538 = (2 ^ 200) ^ 22 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g63533 : 63533 ∈ P := S2 63533 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 63533 (by norm_num))
      have g10589 : 10589 ∈ P := S1 10589 (by norm_num) (by norm_num) (hnz (by norm_num)) 63533 g63533 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 63533 g63533 10589 g10589 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4546) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4546 + 1: 3^2 | 593+1.
      rw [show (2:ℕ) ^ 4546 = (2 ^ 200) ^ 22 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g27277 : 27277 ∈ P := S2 27277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27277 (by norm_num))
      have g593 : 593 ∈ P := S1 593 (by norm_num) (by norm_num) (hnz (by norm_num)) 27277 g27277 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 593 g593 (by norm_num)
    · have hd := tpd (d := 4562) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4562 + 1: 7 | 164233+1 and 7 | 11731+1.
      rw [show (2:ℕ) ^ 4562 = (2 ^ 200) ^ 22 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g164233 : 164233 ∈ P := S2 164233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 164233 (by norm_num))
      have g11731 : 11731 ∈ P := S1 11731 (by norm_num) (by norm_num) (hnz (by norm_num)) 164233 g164233 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 164233 g164233 11731 g11731 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4586) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4586 + 1: 3 | 9173+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 4586 = (2 ^ 200) ^ 22 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g9173 : 9173 ∈ P := S2 9173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9173 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 9173 g9173 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9173 g9173 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4594) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4594 + 1: 3^2 | 71+1.
      rw [show (2:ℕ) ^ 4594 = (2 ^ 200) ^ 22 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g275641 : 275641 ∈ P := S2 275641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 275641 (by norm_num))
      have g283 : 283 ∈ P := S1 283 (by norm_num) (by norm_num) (hnz (by norm_num)) 275641 g275641 (by norm_num)
      have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 283 g283 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)
    · have hd := tpd (d := 4618) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4618 + 1: 3^2 | 32326001+1.
      rw [show (2:ℕ) ^ 4618 = (2 ^ 200) ^ 23 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g32326001 : 32326001 ∈ P := S2 32326001 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32326001 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 32326001 g32326001 (by norm_num)
    · have hd := tpd (d := 4622) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4622 + 1: 3^2 | 64709+1.
      rw [show (2:ℕ) ^ 4622 = (2 ^ 200) ^ 23 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g64709 : 64709 ∈ P := S2 64709 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 64709 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 64709 g64709 (by norm_num)
    · have hd := tpd (d := 4666) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4666 + 1: 3^2 | 251+1.
      rw [show (2:ℕ) ^ 4666 = (2 ^ 200) ^ 23 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g363949 : 363949 ∈ P := S2 363949 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 363949 (by norm_num))
      have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 363949 g363949 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 251 g251 (by norm_num)
    · have hd := tpd (d := 4678) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4678 + 1: 7 | 28069+1 and 7 | 355529+1.
      rw [show (2:ℕ) ^ 4678 = (2 ^ 200) ^ 23 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g28069 : 28069 ∈ P := S2 28069 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28069 (by norm_num))
      have g355529 : 355529 ∈ P := S2 355529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 355529 (by norm_num))
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 28069 g28069 355529 g355529 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4682) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4682 + 1: 3 | 1161137+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 4682 = (2 ^ 200) ^ 23 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1161137 : 1161137 ∈ P := S2 1161137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1161137 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1161137 g1161137 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1161137 g1161137 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4694) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4694 + 1: 79 | 157+1 and 79 | 628997+1.
      rw [show (2:ℕ) ^ 4694 = (2 ^ 200) ^ 23 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
      have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
      have g628997 : 628997 ∈ P := S2 628997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 628997 (by norm_num))
      exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 628997 g628997 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4702) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4702 + 1: 3 | 19936481+1 and 3 | 25391+1.
      rw [show (2:ℕ) ^ 4702 = (2 ^ 200) ^ 23 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g19936481 : 19936481 ∈ P := S2 19936481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19936481 (by norm_num))
      have g253909 : 253909 ∈ P := S2 253909 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 253909 (by norm_num))
      have g25391 : 25391 ∈ P := S1 25391 (by norm_num) (by norm_num) (hnz (by norm_num)) 253909 g253909 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 19936481 g19936481 25391 g25391 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c13 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 2371 ≤ q) (h2 : q < 2521)
    (hS : q ∉ ([2381, 2411, 2473, 2477] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 2371 150).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) || [2381, 2411, 2473, 2477].elem k || [2371, 2377, 2383, 2389, 2393, 2399, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2503].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 4742) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4742 + 1: 3^2 | 3509081+1.
      rw [show (2:ℕ) ^ 4742 = (2 ^ 200) ^ 23 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g3509081 : 3509081 ∈ P := S2 3509081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3509081 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3509081 g3509081 (by norm_num)
    · have hd := tpd (d := 4754) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4754 + 1: 3 | 237701+1 and 3 | 173+1.
      rw [show (2:ℕ) ^ 4754 = (2 ^ 200) ^ 23 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g237701 : 237701 ∈ P := S2 237701 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 237701 (by norm_num))
      have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 237701 g237701 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 237701 g237701 173 g173 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4766) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4766 + 1: 3 | 9533+1 and 3 | 13135097+1.
      rw [show (2:ℕ) ^ 4766 = (2 ^ 200) ^ 23 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g9533 : 9533 ∈ P := S2 9533 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9533 (by norm_num))
      have g13135097 : 13135097 ∈ P := S2 13135097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13135097 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9533 g9533 13135097 g13135097 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4778) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4778 + 1: 3 | 47+1 and 3 | 1264259+1.
      rw [show (2:ℕ) ^ 4778 = (2 ^ 200) ^ 23 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g28669 : 28669 ∈ P := S2 28669 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28669 (by norm_num))
      have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 28669 g28669 (by norm_num)
      have g25285177 : 25285177 ∈ P := S2 25285177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25285177 (by norm_num))
      have g12642589 : 12642589 ∈ P := S1 12642589 (by norm_num) (by norm_num) (hnz (by norm_num)) 25285177 g25285177 (by norm_num)
      have g1264259 : 1264259 ∈ P := S1 1264259 (by norm_num) (by norm_num) (hnz (by norm_num)) 12642589 g12642589 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 47 g47 1264259 g1264259 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4786) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4786 + 1: 3^2 | 20464937+1.
      rw [show (2:ℕ) ^ 4786 = (2 ^ 200) ^ 23 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g20464937 : 20464937 ∈ P := S2 20464937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20464937 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 20464937 g20464937 (by norm_num)
    · have hd := tpd (d := 4798) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4798 + 1: 3^2 | 2879+1.
      rw [show (2:ℕ) ^ 4798 = (2 ^ 200) ^ 23 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g28789 : 28789 ∈ P := S2 28789 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28789 (by norm_num))
      have g2879 : 2879 ∈ P := S1 2879 (by norm_num) (by norm_num) (hnz (by norm_num)) 28789 g28789 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2879 g2879 (by norm_num)
    · have hd := tpd (d := 4834) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4834 + 1: 313 | 1+5^4 and 313 | 87013+1.
      rw [show (2:ℕ) ^ 4834 = (2 ^ 200) ^ 24 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g87013 : 87013 ∈ P := S2 87013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 87013 (by norm_num))
      exact S8 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 87013 g87013 (by norm_num)
    · have hd := tpd (d := 4846) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4846 + 1: 7 | 4591+1 and 7 | 41+1.
      rw [show (2:ℕ) ^ 4846 = (2 ^ 200) ^ 24 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g174457 : 174457 ∈ P := S2 174457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 174457 (by norm_num))
      have g4591 : 4591 ∈ P := S1 4591 (by norm_num) (by norm_num) (hnz (by norm_num)) 174457 g174457 (by norm_num)
      have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 4591 g4591 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4591 g4591 41 g41 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4874) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4874 + 1: 7^2 | 643369+1.
      rw [show (2:ℕ) ^ 4874 = (2 ^ 200) ^ 24 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g643369 : 643369 ∈ P := S2 643369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 643369 (by norm_num))
      exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 643369 g643369 (by norm_num)
    · have hd := tpd (d := 4882) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4882 + 1: 3 | 11+1 and 3 | 911+1.
      rw [show (2:ℕ) ^ 4882 = (2 ^ 200) ^ 24 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g380797 : 380797 ∈ P := S2 380797 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 380797 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 380797 g380797 (by norm_num)
      have g911 : 911 ∈ P := S1 911 (by norm_num) (by norm_num) (hnz (by norm_num)) 380797 g380797 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 911 g911 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4894) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4894 + 1: 3 | 254489+1 and 3 | 13556381+1.
      rw [show (2:ℕ) ^ 4894 = (2 ^ 200) ^ 24 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g254489 : 254489 ∈ P := S2 254489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 254489 (by norm_num))
      have g13556381 : 13556381 ∈ P := S2 13556381 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13556381 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 254489 g254489 13556381 g13556381 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4918) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4918 + 1: 147541 | 2^4918+1 and 147541 | 295081+1.
      rw [show (2:ℕ) ^ 4918 = (2 ^ 200) ^ 24 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g295081 : 295081 ∈ P := S2 295081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 295081 (by norm_num))
      exact S4 147541 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 147541 (by norm_num)) 295081 g295081 (by norm_num)
    · have hd := tpd (d := 4934) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4934 + 1: 11^2 | 88813+1.
      rw [show (2:ℕ) ^ 4934 = (2 ^ 200) ^ 24 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g88813 : 88813 ∈ P := S2 88813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 88813 (by norm_num))
      exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 88813 g88813 (by norm_num)
    · have hd := tpd (d := 5006) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5006 + 1: 3 | 32448893+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 5006 = (2 ^ 200) ^ 25 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g32448893 : 32448893 ∈ P := S2 32448893 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32448893 (by norm_num))
      have g4835797 : 4835797 ∈ P := S2 4835797 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4835797 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 4835797 g4835797 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 32448893 g32448893 11 g11 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c14 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 2521 ≤ q) (h2 : q < 2671)
    (hS : q ∉ ([2521, 2543, 2557, 2579, 2591, 2621, 2657, 2659] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 2521 150).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) || [2521, 2543, 2557, 2579, 2591, 2621, 2657, 2659].elem k || [2531, 2539, 2549, 2551, 2593, 2609, 2617, 2633, 2647, 2663].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 5062) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5062 + 1: 3^2 | 20249+1.
      rw [show (2:ℕ) ^ 5062 = (2 ^ 200) ^ 25 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g20249 : 20249 ∈ P := S2 20249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20249 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 20249 g20249 (by norm_num)
    · have hd := tpd (d := 5078) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5078 + 1: 3 | 101561+1 and 3 | 284369+1.
      rw [show (2:ℕ) ^ 5078 = (2 ^ 200) ^ 25 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g101561 : 101561 ∈ P := S2 101561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 101561 (by norm_num))
      have g284369 : 284369 ∈ P := S2 284369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 284369 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 101561 g101561 284369 g284369 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5098) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5098 + 1: 3^2 | 20393+1.
      rw [show (2:ℕ) ^ 5098 = (2 ^ 200) ^ 25 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g20393 : 20393 ∈ P := S2 20393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20393 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 20393 g20393 (by norm_num)
    · have hd := tpd (d := 5102) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5102 + 1: 3 | 530609+1 and 3 | 23+1.
      rw [show (2:ℕ) ^ 5102 = (2 ^ 200) ^ 25 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g530609 : 530609 ∈ P := S2 530609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 530609 (by norm_num))
      have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 530609 g530609 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 530609 g530609 23 g23 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5186) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5186 + 1: 3^2 | 89+1.
      rw [show (2:ℕ) ^ 5186 = (2 ^ 200) ^ 25 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g19115597 : 19115597 ∈ P := S2 19115597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19115597 (by norm_num))
      have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 19115597 g19115597 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 (by norm_num)
    · have hd := tpd (d := 5218) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5218 + 1: 3^2 | 52181+1.
      rw [show (2:ℕ) ^ 5218 = (2 ^ 200) ^ 26 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g52181 : 52181 ∈ P := S2 52181 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 52181 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 52181 g52181 (by norm_num)
    · have hd := tpd (d := 5234) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5234 + 1: 3^2 | 73277+1.
      rw [show (2:ℕ) ^ 5234 = (2 ^ 200) ^ 26 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g73277 : 73277 ∈ P := S2 73277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 73277 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 73277 g73277 (by norm_num)
    · have hd := tpd (d := 5266) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5266 + 1: 3 | 32059409+1 and 3 | 47+1.
      rw [show (2:ℕ) ^ 5266 = (2 ^ 200) ^ 26 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g32059409 : 32059409 ∈ P := S2 32059409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32059409 (by norm_num))
      have g4202269 : 4202269 ∈ P := S2 4202269 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4202269 (by norm_num))
      have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 4202269 g4202269 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 32059409 g32059409 47 g47 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5294) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5294 + 1: 3 | 10589+1 and 3 | 353+1.
      rw [show (2:ℕ) ^ 5294 = (2 ^ 200) ^ 26 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g10589 : 10589 ∈ P := S2 10589 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10589 (by norm_num))
      have g353 : 353 ∈ P := S1 353 (by norm_num) (by norm_num) (hnz (by norm_num)) 10589 g10589 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 10589 g10589 353 g353 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5326) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5326 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 5326 = (2 ^ 200) ^ 26 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g95869 : 95869 ∈ P := S2 95869 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 95869 (by norm_num))
      have g9587 : 9587 ∈ P := S1 9587 (by norm_num) (by norm_num) (hnz (by norm_num)) 95869 g95869 (by norm_num)
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 9587 g9587 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c15 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 2671 ≤ q) (h2 : q < 2821)
    (hS : q ∉ ([2693, 2699, 2719, 2749, 2789, 2797] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 2671 150).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) || [2693, 2699, 2719, 2749, 2789, 2797].elem k || [2671, 2677, 2683, 2687, 2689, 2707, 2711, 2713, 2729, 2731, 2741, 2753, 2767, 2777, 2791, 2801, 2803, 2819].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 5342) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5342 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 5342 = (2 ^ 200) ^ 26 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g42737 : 42737 ∈ P := S2 42737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42737 (by norm_num))
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 42737 g42737 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 5354) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5354 + 1: 3^2 | 10709+1.
      rw [show (2:ℕ) ^ 5354 = (2 ^ 200) ^ 26 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g10709 : 10709 ∈ P := S2 10709 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10709 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 10709 g10709 (by norm_num)
    · have hd := tpd (d := 5366) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5366 + 1: 3^2 | 30468149+1.
      rw [show (2:ℕ) ^ 5366 = (2 ^ 200) ^ 26 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g30468149 : 30468149 ∈ P := S2 30468149 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30468149 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 30468149 g30468149 (by norm_num)
    · have hd := tpd (d := 5374) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5374 + 1: 3^2 | 9468989+1.
      rw [show (2:ℕ) ^ 5374 = (2 ^ 200) ^ 26 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g9468989 : 9468989 ∈ P := S2 9468989 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9468989 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9468989 g9468989 (by norm_num)
    · have hd := tpd (d := 5378) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5378 + 1: 157 | 313+1 and 157 | 548557+1.
      rw [show (2:ℕ) ^ 5378 = (2 ^ 200) ^ 26 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
      have g548557 : 548557 ∈ P := S2 548557 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 548557 (by norm_num))
      exact absurd (S3 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 548557 g548557 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5414) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5414 + 1: 3 | 11+1 and 3 | 131+1.
      rw [show (2:ℕ) ^ 5414 = (2 ^ 200) ^ 27 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g584713 : 584713 ∈ P := S2 584713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 584713 (by norm_num))
      have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 584713 g584713 (by norm_num)
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
      have g523 : 523 ∈ P := S1 523 (by norm_num) (by norm_num) (hnz (by norm_num)) 584713 g584713 (by norm_num)
      have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 523 g523 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 131 g131 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5422) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5422 + 1: 3 | 86753+1 and 3 | 379541+1.
      rw [show (2:ℕ) ^ 5422 = (2 ^ 200) ^ 27 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g86753 : 86753 ∈ P := S2 86753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 86753 (by norm_num))
      have g379541 : 379541 ∈ P := S2 379541 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 379541 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 86753 g86753 379541 g379541 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5426) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5426 + 1: 3^2 | 10853+1.
      rw [show (2:ℕ) ^ 5426 = (2 ^ 200) ^ 27 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g10853 : 10853 ∈ P := S2 10853 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10853 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 10853 g10853 (by norm_num)
    · have hd := tpd (d := 5458) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5458 + 1: 3 | 54581+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 5458 = (2 ^ 200) ^ 27 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g54581 : 54581 ∈ P := S2 54581 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 54581 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 54581 g54581 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 54581 g54581 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5462) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5462 + 1: 3^2 | 305873+1.
      rw [show (2:ℕ) ^ 5462 = (2 ^ 200) ^ 27 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g305873 : 305873 ∈ P := S2 305873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 305873 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 305873 g305873 (by norm_num)
    · have hd := tpd (d := 5482) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5482 + 1: 43 | 21929+1 and 43 | 4736449+1.
      rw [show (2:ℕ) ^ 5482 = (2 ^ 200) ^ 27 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g21929 : 21929 ∈ P := S2 21929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21929 (by norm_num))
      have g4736449 : 4736449 ∈ P := S2 4736449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4736449 (by norm_num))
      exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 21929 g21929 4736449 g4736449 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5506) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5506 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 5506 = (2 ^ 200) ^ 27 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g99109 : 99109 ∈ P := S2 99109 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 99109 (by norm_num))
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 99109 g99109 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 5534) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5534 + 1: 3^2 | 11069+1.
      rw [show (2:ℕ) ^ 5534 = (2 ^ 200) ^ 27 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g11069 : 11069 ∈ P := S2 11069 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11069 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11069 g11069 (by norm_num)
    · have hd := tpd (d := 5554) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5554 + 1: 3^2 | 2288249+1.
      rw [show (2:ℕ) ^ 5554 = (2 ^ 200) ^ 27 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2288249 : 2288249 ∈ P := S2 2288249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2288249 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2288249 g2288249 (by norm_num)
    · have hd := tpd (d := 5582) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5582 + 1: 3 | 212117+1 and 3 | 14647169+1.
      rw [show (2:ℕ) ^ 5582 = (2 ^ 200) ^ 27 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g212117 : 212117 ∈ P := S2 212117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 212117 (by norm_num))
      have g14647169 : 14647169 ∈ P := S2 14647169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14647169 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 212117 g212117 14647169 g14647169 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5602) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5602 + 1: 3^2 | 22409+1.
      rw [show (2:ℕ) ^ 5602 = (2 ^ 200) ^ 28 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g22409 : 22409 ∈ P := S2 22409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22409 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 22409 g22409 (by norm_num)
    · have hd := tpd (d := 5606) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5606 + 1: 3^2 | 11213+1.
      rw [show (2:ℕ) ^ 5606 = (2 ^ 200) ^ 28 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g11213 : 11213 ∈ P := S2 11213 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11213 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11213 g11213 (by norm_num)
    · have hd := tpd (d := 5638) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5638 + 1: 3 | 293177+1 and 3 | 131+1.
      rw [show (2:ℕ) ^ 5638 = (2 ^ 200) ^ 28 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g293177 : 293177 ∈ P := S2 293177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 293177 (by norm_num))
      have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 293177 g293177 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 293177 g293177 131 g131 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c16 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 2821 ≤ q) (h2 : q < 2971)
    (hS : q ∉ ([2837, 2843, 2897, 2963] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 2821 150).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) || [2837, 2843, 2897, 2963].elem k || [2833, 2851, 2857, 2861, 2879, 2887, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2969].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 5666) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5666 + 1: 3^2 | 1511+1.
      rw [show (2:ℕ) ^ 5666 = (2 ^ 200) ^ 28 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g45329 : 45329 ∈ P := S2 45329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 45329 (by norm_num))
      have g1511 : 1511 ∈ P := S1 1511 (by norm_num) (by norm_num) (hnz (by norm_num)) 45329 g45329 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1511 g1511 (by norm_num)
    · have hd := tpd (d := 5702) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5702 + 1: 3 | 250889+1 and 3 | 8363+1.
      rw [show (2:ℕ) ^ 5702 = (2 ^ 200) ^ 28 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g250889 : 250889 ∈ P := S2 250889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 250889 (by norm_num))
      have g8363 : 8363 ∈ P := S1 8363 (by norm_num) (by norm_num) (hnz (by norm_num)) 250889 g250889 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 250889 g250889 8363 g8363 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5714) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5714 + 1: 11^2 | 1279937+1.
      rw [show (2:ℕ) ^ 5714 = (2 ^ 200) ^ 28 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1279937 : 1279937 ∈ P := S2 1279937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1279937 (by norm_num))
      exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1279937 g1279937 (by norm_num)
    · have hd := tpd (d := 5722) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5722 + 1: 3^2 | 160217+1.
      rw [show (2:ℕ) ^ 5722 = (2 ^ 200) ^ 28 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g160217 : 160217 ∈ P := S2 160217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 160217 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 160217 g160217 (by norm_num)
    · have hd := tpd (d := 5758) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5758 + 1: 3^2 | 35814761+1.
      rw [show (2:ℕ) ^ 5758 = (2 ^ 200) ^ 28 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g35814761 : 35814761 ∈ P := S2 35814761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35814761 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 35814761 g35814761 (by norm_num)
    · have hd := tpd (d := 5774) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5774 + 1: 3^2 | 3406661+1.
      rw [show (2:ℕ) ^ 5774 = (2 ^ 200) ^ 28 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g3406661 : 3406661 ∈ P := S2 3406661 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3406661 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3406661 g3406661 (by norm_num)
    · have hd := tpd (d := 5806) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5806 + 1: 3 | 58061+1 and 3 | 9677+1.
      rw [show (2:ℕ) ^ 5806 = (2 ^ 200) ^ 29 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g58061 : 58061 ∈ P := S2 58061 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 58061 (by norm_num))
      have g9677 : 9677 ∈ P := S1 9677 (by norm_num) (by norm_num) (hnz (by norm_num)) 58061 g58061 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 58061 g58061 9677 g9677 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5818) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5818 + 1: 3^2 | 71+1.
      rw [show (2:ℕ) ^ 5818 = (2 ^ 200) ^ 29 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g209449 : 209449 ∈ P := S2 209449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 209449 (by norm_num))
      have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 209449 g209449 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)
    · have hd := tpd (d := 5834) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5834 + 1: 3^2 | 7001+1.
      rw [show (2:ℕ) ^ 5834 = (2 ^ 200) ^ 29 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g70009 : 70009 ∈ P := S2 70009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 70009 (by norm_num))
      have g7001 : 7001 ∈ P := S1 7001 (by norm_num) (by norm_num) (hnz (by norm_num)) 70009 g70009 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7001 g7001 (by norm_num)
    · have hd := tpd (d := 5854) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5854 + 1: 3 | 617+1 and 3 | 137+1.
      rw [show (2:ℕ) ^ 5854 = (2 ^ 200) ^ 29 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g6743809 : 6743809 ∈ P := S2 6743809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6743809 (by norm_num))
      have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 6743809 g6743809 (by norm_num)
      have g1093 : 1093 ∈ P := S1 1093 (by norm_num) (by norm_num) (hnz (by norm_num)) 6743809 g6743809 (by norm_num)
      have g547 : 547 ∈ P := S1 547 (by norm_num) (by norm_num) (hnz (by norm_num)) 1093 g1093 (by norm_num)
      have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 137 g137 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5878) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5878 + 1: 3^2 | 199853+1.
      rw [show (2:ℕ) ^ 5878 = (2 ^ 200) ^ 29 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g199853 : 199853 ∈ P := S2 199853 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 199853 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 199853 g199853 (by norm_num)
    · have hd := tpd (d := 5906) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5906 + 1: 3 | 11813+1 and 3 | 16170629+1.
      rw [show (2:ℕ) ^ 5906 = (2 ^ 200) ^ 29 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g11813 : 11813 ∈ P := S2 11813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11813 (by norm_num))
      have g16170629 : 16170629 ∈ P := S2 16170629 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16170629 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11813 g11813 16170629 g16170629 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5914) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5914 + 1: 3^2 | 4991417+1.
      rw [show (2:ℕ) ^ 5914 = (2 ^ 200) ^ 29 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g4991417 : 4991417 ∈ P := S2 4991417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4991417 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4991417 g4991417 (by norm_num)
    · have hd := tpd (d := 5938) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5938 + 1: 3 | 23753+1 and 3 | 95009+1.
      rw [show (2:ℕ) ^ 5938 = (2 ^ 200) ^ 29 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g23753 : 23753 ∈ P := S2 23753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23753 (by norm_num))
      have g95009 : 95009 ∈ P := S2 95009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 95009 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23753 g23753 95009 g95009 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c17 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 2971 ≤ q) (h2 : q < 3121)
    (hS : q ∉ ([2971, 3011, 3019, 3041, 3083] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 2971 150).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) || [2971, 3011, 3019, 3041, 3083].elem k || [2999, 3001, 3023, 3037, 3049, 3061, 3067, 3079, 3089, 3109, 3119].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 5998) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5998 + 1: 19 | 12955681+1 and 19 | 1551083+1.
      rw [show (2:ℕ) ^ 5998 = (2 ^ 200) ^ 29 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g12955681 : 12955681 ∈ P := S2 12955681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12955681 (by norm_num))
      have g15510829 : 15510829 ∈ P := S2 15510829 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15510829 (by norm_num))
      have g1551083 : 1551083 ∈ P := S1 1551083 (by norm_num) (by norm_num) (hnz (by norm_num)) 15510829 g15510829 (by norm_num)
      exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 12955681 g12955681 1551083 g1551083 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6002) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6002 + 1: 3^2 | 120041+1.
      rw [show (2:ℕ) ^ 6002 = (2 ^ 200) ^ 30 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g120041 : 120041 ∈ P := S2 120041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 120041 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 120041 g120041 (by norm_num)
    · have hd := tpd (d := 6046) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6046 + 1: 3 | 29021+1 and 3 | 173+1.
      rw [show (2:ℕ) ^ 6046 = (2 ^ 200) ^ 30 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g290209 : 290209 ∈ P := S2 290209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 290209 (by norm_num))
      have g29021 : 29021 ∈ P := S1 29021 (by norm_num) (by norm_num) (hnz (by norm_num)) 290209 g290209 (by norm_num)
      have g691 : 691 ∈ P := S1 691 (by norm_num) (by norm_num) (hnz (by norm_num)) 29021 g29021 (by norm_num)
      have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 691 g691 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 29021 g29021 173 g173 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6074) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6074 + 1: 3^2 | 12149+1.
      rw [show (2:ℕ) ^ 6074 = (2 ^ 200) ^ 30 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g12149 : 12149 ∈ P := S2 12149 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12149 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12149 g12149 (by norm_num)
    · have hd := tpd (d := 6098) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6098 + 1: 3^2 | 107+1.
      rw [show (2:ℕ) ^ 6098 = (2 ^ 200) ^ 30 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g12197 : 12197 ∈ P := S2 12197 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12197 (by norm_num))
      have g107 : 107 ∈ P := S1 107 (by norm_num) (by norm_num) (hnz (by norm_num)) 12197 g12197 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 107 g107 (by norm_num)
    · have hd := tpd (d := 6122) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6122 + 1: 3^2 | 89+1.
      rw [show (2:ℕ) ^ 6122 = (2 ^ 200) ^ 30 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g17264041 : 17264041 ∈ P := S2 17264041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17264041 (by norm_num))
      have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 17264041 g17264041 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 (by norm_num)
    · have hd := tpd (d := 6134) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6134 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 6134 = (2 ^ 200) ^ 30 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g73609 : 73609 ∈ P := S2 73609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 73609 (by norm_num))
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 73609 g73609 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 6158) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6158 + 1: 19^2 | 12279053+1.
      rw [show (2:ℕ) ^ 6158 = (2 ^ 200) ^ 30 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g12279053 : 12279053 ∈ P := S2 12279053 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12279053 (by norm_num))
      exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 12279053 g12279053 (by norm_num)
    · have hd := tpd (d := 6178) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6178 + 1: 3 | 23+1 and 3 | 29+1.
      rw [show (2:ℕ) ^ 6178 = (2 ^ 200) ^ 30 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g17273689 : 17273689 ∈ P := S2 17273689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17273689 (by norm_num))
      have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 17273689 g17273689 (by norm_num)
      have g10729 : 10729 ∈ P := S1 10729 (by norm_num) (by norm_num) (hnz (by norm_num)) 17273689 g17273689 (by norm_num)
      have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 10729 g10729 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23 g23 29 g29 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6218) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6218 + 1: 3^2 | 12437+1.
      rw [show (2:ℕ) ^ 6218 = (2 ^ 200) ^ 31 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g12437 : 12437 ∈ P := S2 12437 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12437 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12437 g12437 (by norm_num)
    · have hd := tpd (d := 6238) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6238 + 1: 7 | 74857+1 and 7 | 5347+1.
      rw [show (2:ℕ) ^ 6238 = (2 ^ 200) ^ 31 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g74857 : 74857 ∈ P := S2 74857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 74857 (by norm_num))
      have g5347 : 5347 ∈ P := S1 5347 (by norm_num) (by norm_num) (hnz (by norm_num)) 74857 g74857 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 74857 g74857 5347 g5347 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c18 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 3121 ≤ q) (h2 : q < 3271)
    (hS : q ∉ ([3181, 3217, 3251, 3257] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 3121 150).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) || [3181, 3217, 3251, 3257].elem k || [3121, 3137, 3163, 3167, 3169, 3187, 3191, 3203, 3209, 3221, 3229, 3253, 3259].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 6242) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6242 + 1: 3 | 162293+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 6242 = (2 ^ 200) ^ 31 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g162293 : 162293 ∈ P := S2 162293 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 162293 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 162293 g162293 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 162293 g162293 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6274) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6274 + 1: 3 | 25097+1 and 3 | 47+1.
      rw [show (2:ℕ) ^ 6274 = (2 ^ 200) ^ 31 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g25097 : 25097 ∈ P := S2 25097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25097 (by norm_num))
      have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 25097 g25097 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 25097 g25097 47 g47 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6326) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6326 + 1: 3^2 | 12653+1.
      rw [show (2:ℕ) ^ 6326 = (2 ^ 200) ^ 31 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g12653 : 12653 ∈ P := S2 12653 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12653 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12653 g12653 (by norm_num)
    · have hd := tpd (d := 6334) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6334 + 1: 3^2 | 633401+1.
      rw [show (2:ℕ) ^ 6334 = (2 ^ 200) ^ 31 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g633401 : 633401 ∈ P := S2 633401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 633401 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 633401 g633401 (by norm_num)
    · have hd := tpd (d := 6338) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6338 + 1: 3 | 126761+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 6338 = (2 ^ 200) ^ 31 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g126761 : 126761 ∈ P := S2 126761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 126761 (by norm_num))
      have g571 : 571 ∈ P := S1 571 (by norm_num) (by norm_num) (hnz (by norm_num)) 126761 g126761 (by norm_num)
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 571 g571 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 126761 g126761 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6374) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6374 + 1: 3^2 | 50993+1.
      rw [show (2:ℕ) ^ 6374 = (2 ^ 200) ^ 31 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g50993 : 50993 ∈ P := S2 50993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 50993 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 50993 g50993 (by norm_num)
    · have hd := tpd (d := 6382) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6382 + 1: 19 | 976447+1 and 19 | 37+1.
      rw [show (2:ℕ) ^ 6382 = (2 ^ 200) ^ 31 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1952893 : 1952893 ∈ P := S2 1952893 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1952893 (by norm_num))
      have g976447 : 976447 ∈ P := S1 976447 (by norm_num) (by norm_num) (hnz (by norm_num)) 1952893 g1952893 (by norm_num)
      have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 976447 g976447 (by norm_num)
      have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
      exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 976447 g976447 37 g37 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6406) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6406 + 1: 3 | 9557753+1 and 3 | 149+1.
      rw [show (2:ℕ) ^ 6406 = (2 ^ 200) ^ 32 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g9557753 : 9557753 ∈ P := S2 9557753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9557753 (by norm_num))
      have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 9557753 g9557753 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9557753 g9557753 149 g149 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6418) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6418 + 1: 7^2 | 97+1.
      rw [show (2:ℕ) ^ 6418 = (2 ^ 200) ^ 32 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g77017 : 77017 ∈ P := S2 77017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 77017 (by norm_num))
      have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 77017 g77017 (by norm_num)
      exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
    · have hd := tpd (d := 6442) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6442 + 1: 3 | 1185329+1 and 3 | 59+1.
      rw [show (2:ℕ) ^ 6442 = (2 ^ 200) ^ 32 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1185329 : 1185329 ∈ P := S2 1185329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1185329 (by norm_num))
      have g3246769 : 3246769 ∈ P := S2 3246769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3246769 (by norm_num))
      have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 3246769 g3246769 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1185329 g1185329 59 g59 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6458) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6458 + 1: 3 | 12917+1 and 3 | 2153+1.
      rw [show (2:ℕ) ^ 6458 = (2 ^ 200) ^ 32 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g12917 : 12917 ∈ P := S2 12917 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12917 (by norm_num))
      have g2153 : 2153 ∈ P := S1 2153 (by norm_num) (by norm_num) (hnz (by norm_num)) 12917 g12917 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12917 g12917 2153 g2153 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6506) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6506 + 1: 3 | 1145057+1 and 3 | 47711+1.
      rw [show (2:ℕ) ^ 6506 = (2 ^ 200) ^ 32 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1145057 : 1145057 ∈ P := S2 1145057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1145057 (by norm_num))
      have g190843 : 190843 ∈ P := S1 190843 (by norm_num) (by norm_num) (hnz (by norm_num)) 1145057 g1145057 (by norm_num)
      have g47711 : 47711 ∈ P := S1 47711 (by norm_num) (by norm_num) (hnz (by norm_num)) 190843 g190843 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1145057 g1145057 47711 g47711 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6518) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6518 + 1: 3 | 13037+1 and 3 | 2555057+1.
      rw [show (2:ℕ) ^ 6518 = (2 ^ 200) ^ 32 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g13037 : 13037 ∈ P := S2 13037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13037 (by norm_num))
      have g2555057 : 2555057 ∈ P := S2 2555057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2555057 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 13037 g13037 2555057 g2555057 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c19 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 3271 ≤ q) (h2 : q < 3421)
    (hS : q ∉ ([3271, 3323, 3361, 3373, 3389] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 3271 150).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) || [3271, 3323, 3361, 3373, 3389].elem k || [3299, 3301, 3307, 3313, 3319, 3329, 3331, 3343, 3347, 3359, 3371, 3391, 3407, 3413].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 6598) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6598 + 1: 3^2 | 53+1.
      rw [show (2:ℕ) ^ 6598 = (2 ^ 200) ^ 32 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g26393 : 26393 ∈ P := S2 26393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26393 (by norm_num))
      have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 26393 g26393 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)
    · have hd := tpd (d := 6602) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6602 + 1: 3 | 1914581+1 and 3 | 319097+1.
      rw [show (2:ℕ) ^ 6602 = (2 ^ 200) ^ 33 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1914581 : 1914581 ∈ P := S2 1914581 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1914581 (by norm_num))
      have g319097 : 319097 ∈ P := S1 319097 (by norm_num) (by norm_num) (hnz (by norm_num)) 1914581 g1914581 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1914581 g1914581 319097 g319097 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6614) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6614 + 1: 3^2 | 13229+1.
      rw [show (2:ℕ) ^ 6614 = (2 ^ 200) ^ 33 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g13229 : 13229 ∈ P := S2 13229 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13229 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 13229 g13229 (by norm_num)
    · have hd := tpd (d := 6626) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6626 + 1: 7^2 | 7672909+1.
      rw [show (2:ℕ) ^ 6626 = (2 ^ 200) ^ 33 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g7672909 : 7672909 ∈ P := S2 7672909 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7672909 (by norm_num))
      exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 7672909 g7672909 (by norm_num)
    · have hd := tpd (d := 6638) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6638 + 1: 7 | 39829+1 and 7 | 132761+1.
      rw [show (2:ℕ) ^ 6638 = (2 ^ 200) ^ 33 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g39829 : 39829 ∈ P := S2 39829 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39829 (by norm_num))
      have g132761 : 132761 ∈ P := S2 132761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 132761 (by norm_num))
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 39829 g39829 132761 g132761 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6658) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6658 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 6658 = (2 ^ 200) ^ 33 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g25846357 : 25846357 ∈ P := S2 25846357 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25846357 (by norm_num))
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 25846357 g25846357 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 6662) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6662 + 1: 3^2 | 1252457+1.
      rw [show (2:ℕ) ^ 6662 = (2 ^ 200) ^ 33 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1252457 : 1252457 ∈ P := S2 1252457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1252457 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1252457 g1252457 (by norm_num)
    · have hd := tpd (d := 6686) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6686 + 1: 3^2 | 521+1.
      rw [show (2:ℕ) ^ 6686 = (2 ^ 200) ^ 33 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g80233 : 80233 ∈ P := S2 80233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 80233 (by norm_num))
      have g521 : 521 ∈ P := S1 521 (by norm_num) (by norm_num) (hnz (by norm_num)) 80233 g80233 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 521 g521 (by norm_num)
    · have hd := tpd (d := 6694) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6694 + 1: 3 | 59+1 and 3 | 389+1.
      rw [show (2:ℕ) ^ 6694 = (2 ^ 200) ^ 33 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g321313 : 321313 ∈ P := S2 321313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 321313 (by norm_num))
      have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 321313 g321313 (by norm_num)
      have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 321313 g321313 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 389 g389 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6718) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6718 + 1: 3^2 | 16230689+1.
      rw [show (2:ℕ) ^ 6718 = (2 ^ 200) ^ 33 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g16230689 : 16230689 ∈ P := S2 16230689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16230689 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 16230689 g16230689 (by norm_num)
    · have hd := tpd (d := 6742) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6742 + 1: 3^2 | 2534993+1.
      rw [show (2:ℕ) ^ 6742 = (2 ^ 200) ^ 33 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2534993 : 2534993 ∈ P := S2 2534993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2534993 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2534993 g2534993 (by norm_num)
    · have hd := tpd (d := 6782) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6782 + 1: 7 | 1057993+1 and 7 | 75571+1.
      rw [show (2:ℕ) ^ 6782 = (2 ^ 200) ^ 33 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1057993 : 1057993 ∈ P := S2 1057993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1057993 (by norm_num))
      have g75571 : 75571 ∈ P := S1 75571 (by norm_num) (by norm_num) (hnz (by norm_num)) 1057993 g1057993 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1057993 g1057993 75571 g75571 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6814) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6814 + 1: 3^2 | 2071457+1.
      rw [show (2:ℕ) ^ 6814 = (2 ^ 200) ^ 34 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2071457 : 2071457 ∈ P := S2 2071457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2071457 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2071457 g2071457 (by norm_num)
    · have hd := tpd (d := 6826) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6826 + 1: 79 | 157+1 and 79 | 2662141+1.
      rw [show (2:ℕ) ^ 6826 = (2 ^ 200) ^ 34 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
      have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
      have g2662141 : 2662141 ∈ P := S2 2662141 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2662141 (by norm_num))
      exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 2662141 g2662141 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c20 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 3421 ≤ q) (h2 : q < 3594)
    (hS : q ∉ ([3433, 3511, 3533, 3557, 3571] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 3421 173).all (fun k => (List.range' 2 59).any (fun f => k % f == 0) || [3433, 3511, 3533, 3557, 3571].elem k || [3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3539, 3541, 3547, 3559, 3581, 3583, 3593].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 6898) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6898 + 1: 3^2 | 4139+1.
      rw [show (2:ℕ) ^ 6898 = (2 ^ 200) ^ 34 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g41389 : 41389 ∈ P := S2 41389 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41389 (by norm_num))
      have g4139 : 4139 ∈ P := S1 4139 (by norm_num) (by norm_num) (hnz (by norm_num)) 41389 g41389 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4139 g4139 (by norm_num)
    · have hd := tpd (d := 6914) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6914 + 1: 3 | 13829+1 and 3 | 461+1.
      rw [show (2:ℕ) ^ 6914 = (2 ^ 200) ^ 34 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g13829 : 13829 ∈ P := S2 13829 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13829 (by norm_num))
      have g461 : 461 ∈ P := S1 461 (by norm_num) (by norm_num) (hnz (by norm_num)) 13829 g13829 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 13829 g13829 461 g461 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6922) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6922 + 1: 3 | 27689+1 and 3 | 1772033+1.
      rw [show (2:ℕ) ^ 6922 = (2 ^ 200) ^ 34 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g27689 : 27689 ∈ P := S2 27689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27689 (by norm_num))
      have g1772033 : 1772033 ∈ P := S2 1772033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1772033 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 27689 g27689 1772033 g1772033 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6926) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6926 + 1: 3 | 180077+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 6926 = (2 ^ 200) ^ 34 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g180077 : 180077 ∈ P := S2 180077 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 180077 (by norm_num))
      have g30013 : 30013 ∈ P := S1 30013 (by norm_num) (by norm_num) (hnz (by norm_num)) 180077 g180077 (by norm_num)
      have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 30013 g30013 (by norm_num)
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 180077 g180077 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6934) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6934 + 1: 3^2 | 27737+1.
      rw [show (2:ℕ) ^ 6934 = (2 ^ 200) ^ 34 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g27737 : 27737 ∈ P := S2 27737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27737 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 27737 g27737 (by norm_num)
    · have hd := tpd (d := 6938) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6938 + 1: 3^2 | 13877+1.
      rw [show (2:ℕ) ^ 6938 = (2 ^ 200) ^ 34 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g13877 : 13877 ∈ P := S2 13877 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13877 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 13877 g13877 (by norm_num)
    · have hd := tpd (d := 6982) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6982 + 1: 3^2 | 69821+1.
      rw [show (2:ℕ) ^ 6982 = (2 ^ 200) ^ 34 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g69821 : 69821 ∈ P := S2 69821 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 69821 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 69821 g69821 (by norm_num)
    · have hd := tpd (d := 6998) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6998 + 1: 3 | 13997+1 and 3 | 38097113+1.
      rw [show (2:ℕ) ^ 6998 = (2 ^ 200) ^ 34 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g13997 : 13997 ∈ P := S2 13997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13997 (by norm_num))
      have g38097113 : 38097113 ∈ P := S2 38097113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38097113 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 13997 g13997 38097113 g38097113 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 7034) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7034 + 1: 3^2 | 1997657+1.
      rw [show (2:ℕ) ^ 7034 = (2 ^ 200) ^ 35 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1997657 : 1997657 ∈ P := S2 1997657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1997657 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1997657 g1997657 (by norm_num)
    · have hd := tpd (d := 7054) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7054 + 1: 3^2 | 10736189+1.
      rw [show (2:ℕ) ^ 7054 = (2 ^ 200) ^ 35 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g10736189 : 10736189 ∈ P := S2 10736189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10736189 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 10736189 g10736189 (by norm_num)
    · have hd := tpd (d := 7058) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7058 + 1: 3^2 | 183509+1.
      rw [show (2:ℕ) ^ 7058 = (2 ^ 200) ^ 35 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g183509 : 183509 ∈ P := S2 183509 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 183509 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 183509 g183509 (by norm_num)
    · have hd := tpd (d := 7078) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7078 + 1: 3 | 2491457+1 and 3 | 3425753+1.
      rw [show (2:ℕ) ^ 7078 = (2 ^ 200) ^ 35 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2491457 : 2491457 ∈ P := S2 2491457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2491457 (by norm_num))
      have g3425753 : 3425753 ∈ P := S2 3425753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3425753 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2491457 g2491457 3425753 g3425753 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 7082) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7082 + 1: 3^2 | 269117+1.
      rw [show (2:ℕ) ^ 7082 = (2 ^ 200) ^ 35 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g269117 : 269117 ∈ P := S2 269117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 269117 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 269117 g269117 (by norm_num)
    · have hd := tpd (d := 7094) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7094 + 1: 3^2 | 18955169+1.
      rw [show (2:ℕ) ^ 7094 = (2 ^ 200) ^ 35 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g18955169 : 18955169 ∈ P := S2 18955169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18955169 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 18955169 g18955169 (by norm_num)
    · have hd := tpd (d := 7118) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7118 + 1: 3^2 | 31917113+1.
      rw [show (2:ℕ) ^ 7118 = (2 ^ 200) ^ 35 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g31917113 : 31917113 ∈ P := S2 31917113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31917113 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 31917113 g31917113 (by norm_num)
    · have hd := tpd (d := 7162) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7162 + 1: 3 | 28649+1 and 3 | 114593+1.
      rw [show (2:ℕ) ^ 7162 = (2 ^ 200) ^ 35 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g28649 : 28649 ∈ P := S2 28649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28649 (by norm_num))
      have g114593 : 114593 ∈ P := S2 114593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 114593 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 28649 g28649 114593 g114593 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 7166) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7166 + 1: 3^2 | 57329+1.
      rw [show (2:ℕ) ^ 7166 = (2 ^ 200) ^ 35 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g57329 : 57329 ∈ P := S2 57329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 57329 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 57329 g57329 (by norm_num)
    · have hd := tpd (d := 7186) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7186 + 1: 3^2 | 1063529+1.
      rw [show (2:ℕ) ^ 7186 = (2 ^ 200) ^ 35 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1063529 : 1063529 ∈ P := S2 1063529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1063529 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1063529 g1063529 (by norm_num)

-- Section 2. The step.

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨A1 + A2, fun n h hS he h4 hlo hsv h15 h25 h27 h3 => ?_⟩
  obtain ⟨hP, _, E⟩ := setup h hS
  rw [he] at E
  have hK : ∀ q, q.Prime → 7 ≤ q → q ≤ 3593 → q ∉ ([443, 463, 521, 547, 557, 593, 607, 641, 643, 653, 661, 683, 701, 743, 757, 769, 797, 821, 829, 857, 863, 887, 907, 953, 977, 983, 1021, 1061, 1153, 1193, 1213, 1277, 1279, 1291, 1321, 1373, 1423, 1433, 1447, 1459, 1499, 1523, 1531, 1553, 1559, 1613, 1637, 1669, 1723, 1741, 1759, 1787, 1801, 1871, 1877, 1901, 1907, 1913, 1973, 1979, 1997, 1999, 2003, 2053, 2087, 2113, 2129, 2161, 2179, 2203, 2267, 2287, 2357, 2381, 2411, 2473, 2477, 2521, 2543, 2557, 2579, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2963, 2971, 3011, 3019, 3041, 3083, 3181, 3217, 3251, 3257, 3271, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571] : List ℕ) → ¬ q ∣ padicValNat 2 n := by
    intro q hq h7 hX hs
    by_cases h420 : q ≤ 420
    · exact hsv q hq h7 h420
    by_cases hq2 : q ≤ 420
    · have hb := List.all_eq_true.mp (show (List.range' 421 0).all (fun k => (List.range' 2 20).any (fun f => k % f == 0)) = true by decide +kernel)
        q (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
      rcases hb with ⟨f, hf, hfz⟩
      · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
        have := List.mem_range'_1.mp hf
        rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
    rcases (show (421 ≤ q ∧ q < 571) ∨ (571 ≤ q ∧ q < 721) ∨ (721 ≤ q ∧ q < 871) ∨ (871 ≤ q ∧ q < 1021) ∨ (1021 ≤ q ∧ q < 1171) ∨ (1171 ≤ q ∧ q < 1321) ∨ (1321 ≤ q ∧ q < 1471) ∨ (1471 ≤ q ∧ q < 1621) ∨ (1621 ≤ q ∧ q < 1771) ∨ (1771 ≤ q ∧ q < 1921) ∨ (1921 ≤ q ∧ q < 2071) ∨ (2071 ≤ q ∧ q < 2221) ∨ (2221 ≤ q ∧ q < 2371) ∨ (2371 ≤ q ∧ q < 2521) ∨ (2521 ≤ q ∧ q < 2671) ∨ (2671 ≤ q ∧ q < 2821) ∨ (2821 ≤ q ∧ q < 2971) ∨ (2971 ≤ q ∧ q < 3121) ∨ (3121 ≤ q ∧ q < 3271) ∨ (3271 ≤ q ∧ q < 3421) ∨ (3421 ≤ q ∧ q < 3594) by omega) with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact y54_c0 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c1 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c2 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c3 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c4 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl <;> simp))
    · exact y54_c5 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c6 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c7 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c8 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c9 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c10 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c11 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c12 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl <;> simp))
    · exact y54_c13 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c14 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c15 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c16 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c17 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c18 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c19 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c20 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp))
  by_cases hx : ∃ q, q.Prime ∧ 7 ≤ q ∧ q ≤ 3593 ∧ q ∣ padicValNat 2 n
  · have := h1 n h hS he h4 hlo h15 h25 h27 h3 hK hx
    omega
  · have := h2 n h hS he h4 hlo h15 h25 h27 h3 (fun q hq h7 hX hd => hx ⟨q, hq, h7, hX, hd⟩)
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1
