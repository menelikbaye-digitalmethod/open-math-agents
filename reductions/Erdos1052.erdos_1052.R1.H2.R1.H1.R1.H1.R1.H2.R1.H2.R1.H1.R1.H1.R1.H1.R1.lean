import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1
-- Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1 (3 is the only repeated odd prime of n, its exponent is 13,
-- a = padicValNat 2 n >= 262 is odd, the parent's sieve conditions, and some prime q in [401, 3613] of the
-- 215-prime survivor list S divides a) by killing 128 of the 215 primes of S.
--
-- Notation as in the parent files: P = the simple odd primes of n, balance equation
--   (2^a + 1)(1 + 3^13) prod_P (p + 1) = 2^(a+1) 3^13 prod_P p.
-- As a is odd, a prime q dividing a makes a an odd multiple of q, so 2^q + 1 divides 2^a + 1
-- (odd_mul_of_dvd_odd, two_pow_add_one_dvd_of_odd_mul: shared lemmas of the parents).
--
-- PROVED BELOW, no hypothesis needed:
--   gbk_<q>: for each of 128 primes q of S, q does not divide a.  The chain starts at a prime r of 2^q + 1
--     taken from the known factorizations of 2^q + 1 (factordb), re-checked by divisibility in Lean (kernel
--     arithmetic), or at the forced prime 398581 of 1 + 3^13 = 4 * 398581; odd primes other than 3 of p + 1 for a
--     simple p are simple again; each chain ends in a square dividing some p + 1 or 2^a + 1 (44),
--     or a prime with two sources (84).  Primes below 10^8 are checked by norm_num, larger ones by a
--     Lucas (Pratt) certificate (gb_lucas_cert, from Mathlib lucas_primality; powers evaluated by reduce_mod_char).
--   gbc_<i>, gb_killS: the case split over the killed primes.
--
-- R = the 87 primes of S left open: 401, 409, 457, 487, 503, 593, 613, 619, 701, 739, 827, 857, 1031, 1061, 1063, 1123, 1217, 1259, 1291, 1433, 1459, 1583, 1597, 1607, 1693, 1697, 1709, 1741, 1753, 1777, 1787, 1801, 1873, 1913, 1931, 1993, 2003, 2011, 2111, 2113, 2137, 2161, 2213, 2267, 2281, 2297, 2309, 2351, 2459, 2467, 2539, 2617, 2657, 2731, 2789, 2791, 2801, 2803, 2843, 2857, 2861, 2887, 2897, 2909, 2917, 2963, 3011, 3023, 3041, 3079, 3119, 3181, 3229, 3299, 3301, 3313, 3359, 3391, 3433, 3461, 3467, 3469, 3517, 3529, 3539, 3571, 3613.
-- H1 (OPEN): the parent conditions with the survivor list shrunk to R, and some prime q in [401, 2267] (necessarily
--   in R) divides a.
-- H2 (OPEN): the same, no prime in [401, 2267] divides a, and some prime in [2268, 3613] (necessarily in R)
--   divides a.
-- Both keep all parent conditions. No known unitary perfect number satisfies them.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 main

-- H1: the parent family with the shorter list R, and a prime of R up to 2267 divides a.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (3 ∣ padicValNat 2 n ∨ 5 ∣ padicValNat 2 n ∨ 7 ∣ padicValNat 2 n) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d, 2 ≤ d → d ≤ 400 → d % 2 = 1 → d ∉ ({3, 5, 7, 269, 353, 383} : Finset ℕ) → ¬ d ∣ padicValNat 2 n) →
    (∀ q, q.Prime → 401 ≤ q → q ≤ 3613 → q ∉ ([401, 409, 457, 487, 503, 593, 613, 619, 701, 739, 827, 857, 1031, 1061, 1063, 1123, 1217, 1259, 1291, 1433, 1459, 1583, 1597, 1607, 1693, 1697, 1709, 1741, 1753, 1777, 1787, 1801, 1873, 1913, 1931, 1993, 2003, 2011, 2111, 2113, 2137, 2161, 2213, 2267, 2281, 2297, 2309, 2351, 2459, 2467, 2539, 2617, 2657, 2731, 2789, 2791, 2801, 2803, 2843, 2857, 2861, 2887, 2897, 2909, 2917, 2963, 3011, 3023, 3041, 3079, 3119, 3181, 3229, 3299, 3301, 3313, 3359, 3391, 3433, 3461, 3467, 3469, 3517, 3529, 3539, 3571, 3613] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q, q.Prime ∧ 401 ≤ q ∧ q ≤ 2267 ∧ q ∣ padicValNat 2 n) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 8) →
    padicValNat 2 n ≤ A

-- H2: the parent family with the shorter list R, and only primes of R above 2267 may divide a.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (3 ∣ padicValNat 2 n ∨ 5 ∣ padicValNat 2 n ∨ 7 ∣ padicValNat 2 n) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d, 2 ≤ d → d ≤ 400 → d % 2 = 1 → d ∉ ({3, 5, 7, 269, 353, 383} : Finset ℕ) → ¬ d ∣ padicValNat 2 n) →
    (∀ q, q.Prime → 401 ≤ q → q ≤ 3613 → q ∉ ([401, 409, 457, 487, 503, 593, 613, 619, 701, 739, 827, 857, 1031, 1061, 1063, 1123, 1217, 1259, 1291, 1433, 1459, 1583, 1597, 1607, 1693, 1697, 1709, 1741, 1753, 1777, 1787, 1801, 1873, 1913, 1931, 1993, 2003, 2011, 2111, 2113, 2137, 2161, 2213, 2267, 2281, 2297, 2309, 2351, 2459, 2467, 2539, 2617, 2657, 2731, 2789, 2791, 2801, 2803, 2843, 2857, 2861, 2887, 2897, 2909, 2917, 2963, 3011, 3023, 3041, 3079, 3119, 3181, 3229, 3299, 3301, 3313, 3359, 3391, 3433, 3461, 3467, 3469, 3517, 3529, 3539, 3571, 3613] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∀ q, q.Prime → 401 ≤ q → q ≤ 2267 → ¬ q ∣ padicValNat 2 n) →
    (∃ q, q.Prime ∧ 2267 < q ∧ q ≤ 3613 ∧ q ∣ padicValNat 2 n) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 8) →
    padicValNat 2 n ≤ A

theorem gd {a b : ℕ} (h : b % a = 0) : a ∣ b := Nat.dvd_of_mod_eq_zero h

theorem gb_lucas_cert (p a : ℕ) (fs : List (ℕ × ℕ))
    (hprod : p - 1 = (fs.map fun x => x.1 ^ x.2).prod)
    (hprime : ∀ x ∈ fs, x.1.Prime)
    (hpow : (a : ZMod p) ^ (p - 1) = 1)
    (hne : ∀ x ∈ fs, (a : ZMod p) ^ ((p - 1) / x.1) ≠ 1) : p.Prime := by
  refine lucas_primality p (a : ZMod p) hpow ?_
  intro q hq hd
  rw [hprod] at hd
  obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  have hqx : q = x.1 := (Nat.prime_dvd_prime_iff_eq hq (hprime x hx)).mp (hq.dvd_of_dvd_pow hqy)
  subst hqx
  exact hne x hx


set_option maxRecDepth 100000 in
theorem gbp_37452571239931 : Nat.Prime 37452571239931 :=
  gb_lucas_cert 37452571239931 3 [(2, 1), (3, 1), (5, 1), (7, 2), (11, 1), (211, 1), (431, 1), (25469, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_6870297251 : Nat.Prime 6870297251 :=
  gb_lucas_cert 6870297251 2 [(2, 1), (5, 3), (53, 1), (67, 1), (71, 1), (109, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_42994320196759 : Nat.Prime 42994320196759 :=
  gb_lucas_cert 42994320196759 6 [(2, 1), (3, 1), (7, 1), (149, 1), (6870297251, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_6870297251 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_76834966209858049526107 : Nat.Prime 76834966209858049526107 :=
  gb_lucas_cert 76834966209858049526107 3 [(2, 1), (3, 1), (463, 1), (643303, 1), (42994320196759, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_42994320196759 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_40732698563 : Nat.Prime 40732698563 :=
  gb_lucas_cert 40732698563 2 [(2, 1), (23, 1), (661, 1), (1339627, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_15395951896033322050978817 : Nat.Prime 15395951896033322050978817 :=
  gb_lucas_cert 15395951896033322050978817 3 [(2, 10), (11, 1), (389, 1), (491, 1), (175687, 1), (40732698563, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_40732698563 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_443418473521 : Nat.Prime 443418473521 :=
  gb_lucas_cert 443418473521 29 [(2, 4), (3, 2), (5, 1), (11, 1), (41, 1), (521, 1), (2621, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_300012499 : Nat.Prime 300012499 :=
  gb_lucas_cert 300012499 3 [(2, 1), (3, 4), (17, 1), (41, 1), (2657, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1533926272849 : Nat.Prime 1533926272849 :=
  gb_lucas_cert 1533926272849 7 [(2, 4), (3, 1), (547, 1), (58421933, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1412480933 : Nat.Prime 1412480933 :=
  gb_lucas_cert 1412480933 2 [(2, 2), (593, 1), (595481, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_522114085011580241 : Nat.Prime 522114085011580241 :=
  gb_lucas_cert 522114085011580241 7 [(2, 4), (5, 1), (29, 1), (283, 1), (563, 1), (1412480933, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_1412480933 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_73205584889 : Nat.Prime 73205584889 :=
  gb_lucas_cert 73205584889 3 [(2, 3), (571, 1), (16025741, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2655094158137 : Nat.Prime 2655094158137 :=
  gb_lucas_cert 2655094158137 3 [(2, 3), (7, 2), (25121, 1), (269623, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_21240753265097 : Nat.Prime 21240753265097 :=
  gb_lucas_cert 21240753265097 3 [(2, 3), (2655094158137, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> first | exact gbp_2655094158137 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_9293424294571360217 : Nat.Prime 9293424294571360217 :=
  gb_lucas_cert 9293424294571360217 3 [(2, 3), (7, 1), (13, 1), (601, 1), (21240753265097, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_21240753265097 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1081756861144651 : Nat.Prime 1081756861144651 :=
  gb_lucas_cert 1081756861144651 14 [(2, 1), (3, 2), (5, 2), (53, 1), (643, 1), (5507, 1), (12809, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4668478921 : Nat.Prime 4668478921 :=
  gb_lucas_cert 4668478921 47 [(2, 3), (3, 2), (5, 1), (7, 2), (383, 1), (691, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5045586197318561 : Nat.Prime 5045586197318561 :=
  gb_lucas_cert 5045586197318561 3 [(2, 5), (5, 1), (709, 1), (907, 1), (5683, 1), (8629, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_396485324677401403 : Nat.Prime 396485324677401403 :=
  gb_lucas_cert 396485324677401403 5 [(2, 1), (3, 1), (83, 1), (733, 1), (2141, 1), (7043, 1), (72031, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_20659087567 : Nat.Prime 20659087567 :=
  gb_lucas_cert 20659087567 3 [(2, 1), (3, 2), (13, 1), (37, 1), (2386127, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_417817067 : Nat.Prime 417817067 :=
  gb_lucas_cert 417817067 5 [(2, 1), (757, 1), (275969, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1485778288798957523 : Nat.Prime 1485778288798957523 :=
  gb_lucas_cert 1485778288798957523 5 [(2, 1), (761, 1), (55051, 1), (92831, 1), (191021, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_7102927740195899 : Nat.Prime 7102927740195899 :=
  gb_lucas_cert 7102927740195899 6 [(2, 1), (13, 1), (41, 1), (811, 1), (20431, 1), (402133, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_131147801 : Nat.Prime 131147801 :=
  gb_lucas_cert 131147801 3 [(2, 3), (5, 2), (7, 1), (113, 1), (829, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_3475782313453 : Nat.Prime 3475782313453 :=
  gb_lucas_cert 3475782313453 2 [(2, 2), (3, 3), (63737, 1), (504937, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_290909945452340651251 : Nat.Prime 290909945452340651251 :=
  gb_lucas_cert 290909945452340651251 3 [(2, 1), (3, 1), (5, 4), (11, 1), (2029, 1), (3475782313453, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_3475782313453 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1377062372371126895706481139 : Nat.Prime 1377062372371126895706481139 :=
  gb_lucas_cert 1377062372371126895706481139 6 [(2, 1), (7, 1), (13, 1), (31, 1), (839, 1), (290909945452340651251, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_290909945452340651251 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_535070645969 : Nat.Prime 535070645969 :=
  gb_lucas_cert 535070645969 3 [(2, 4), (101, 1), (593, 1), (647, 1), (863, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_8156908781432775187914049 : Nat.Prime 8156908781432775187914049 :=
  gb_lucas_cert 8156908781432775187914049 23 [(2, 6), (3, 1), (7, 1), (907, 1), (1279, 1), (1553, 1), (53149, 1), (63384337, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_425796183929 : Nat.Prime 425796183929 :=
  gb_lucas_cert 425796183929 3 [(2, 3), (29, 1), (953, 1), (1229, 1), (1567, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_880060241 : Nat.Prime 880060241 :=
  gb_lucas_cert 880060241 3 [(2, 4), (5, 1), (19, 2), (31, 1), (983, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_444087381511 : Nat.Prime 444087381511 :=
  gb_lucas_cert 444087381511 7 [(2, 1), (3, 2), (5, 1), (13807, 1), (357377, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_36223496281867089379 : Nat.Prime 36223496281867089379 :=
  gb_lucas_cert 36223496281867089379 2 [(2, 1), (3, 1), (263, 1), (51691, 1), (444087381511, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_444087381511 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_31309721343425737972332358633 : Nat.Prime 31309721343425737972332358633 :=
  gb_lucas_cert 31309721343425737972332358633 19 [(2, 3), (3, 4), (7, 1), (11, 1), (17, 1), (1019, 1), (36223496281867089379, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_36223496281867089379 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_24651922299337 : Nat.Prime 24651922299337 :=
  gb_lucas_cert 24651922299337 15 [(2, 3), (3, 2), (29, 1), (1033, 1), (11429309, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_26015176530521 : Nat.Prime 26015176530521 :=
  gb_lucas_cert 26015176530521 3 [(2, 3), (5, 1), (31, 2), (73, 1), (1051, 1), (8821, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_7681945177 : Nat.Prime 7681945177 :=
  gb_lucas_cert 7681945177 15 [(2, 3), (3, 3), (17, 1), (19, 1), (103, 1), (1069, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_121398914459 : Nat.Prime 121398914459 :=
  gb_lucas_cert 121398914459 6 [(2, 1), (107, 1), (1087, 1), (521881, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_79758014977129241 : Nat.Prime 79758014977129241 :=
  gb_lucas_cert 79758014977129241 15 [(2, 3), (5, 1), (101, 1), (9887, 1), (21247, 1), (93979, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4176767728322304092689 : Nat.Prime 4176767728322304092689 :=
  gb_lucas_cert 4176767728322304092689 7 [(2, 4), (3, 1), (1091, 1), (79758014977129241, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_79758014977129241 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_101399777 : Nat.Prime 101399777 :=
  gb_lucas_cert 101399777 3 [(2, 5), (29, 1), (109267, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4498094107721 : Nat.Prime 4498094107721 :=
  gb_lucas_cert 4498094107721 3 [(2, 3), (5, 1), (1109, 1), (101399777, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_101399777 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_70533063399945787 : Nat.Prime 70533063399945787 :=
  gb_lucas_cert 70533063399945787 3 [(2, 1), (3, 1), (397, 1), (1117, 1), (8353, 1), (3173623, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5297035427 : Nat.Prime 5297035427 :=
  gb_lucas_cert 5297035427 5 [(2, 1), (29, 1), (41, 1), (1129, 1), (1973, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1121613946001 : Nat.Prime 1121613946001 :=
  gb_lucas_cert 1121613946001 3 [(2, 4), (5, 3), (479, 1), (1170787, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_626523937064728884681163 : Nat.Prime 626523937064728884681163 :=
  gb_lucas_cert 626523937064728884681163 3 [(2, 1), (3, 1), (13, 1), (443, 1), (1187, 1), (13619, 1), (1121613946001, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_1121613946001 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_3777892251034479160417 : Nat.Prime 3777892251034479160417 :=
  gb_lucas_cert 3777892251034479160417 5 [(2, 5), (3, 1), (41, 1), (193, 1), (1213, 1), (1014889, 1), (4039781, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5680156935617 : Nat.Prime 5680156935617 :=
  gb_lucas_cert 5680156935617 3 [(2, 6), (79, 1), (1231, 1), (912631, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_155752053019 : Nat.Prime 155752053019 :=
  gb_lucas_cert 155752053019 3 [(2, 1), (3, 1), (577, 1), (1297, 1), (34687, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_7000865569 : Nat.Prime 7000865569 :=
  gb_lucas_cert 7000865569 7 [(2, 5), (3, 2), (61, 1), (223, 1), (1787, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_18216252210539 : Nat.Prime 18216252210539 :=
  gb_lucas_cert 18216252210539 6 [(2, 1), (1301, 1), (7000865569, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_7000865569 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_303604203509 : Nat.Prime 303604203509 :=
  gb_lucas_cert 303604203509 2 [(2, 2), (18289, 1), (4150093, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_53204563686868873577 : Nat.Prime 53204563686868873577 :=
  gb_lucas_cert 53204563686868873577 3 [(2, 3), (11, 1), (47, 1), (1303, 1), (2445139, 1), (4037573, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_102725010187 : Nat.Prime 102725010187 :=
  gb_lucas_cert 102725010187 3 [(2, 1), (3, 1), (17, 1), (31, 1), (1321, 1), (24593, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_99911168729 : Nat.Prime 99911168729 :=
  gb_lucas_cert 99911168729 3 [(2, 3), (7, 1), (211, 1), (8455583, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_542204060920476295985452379 : Nat.Prime 542204060920476295985452379 :=
  gb_lucas_cert 542204060920476295985452379 6 [(2, 1), (1373, 1), (20219, 1), (97743643, 1), (99911168729, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_99911168729 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_19953254651513 : Nat.Prime 19953254651513 :=
  gb_lucas_cert 19953254651513 5 [(2, 3), (7, 1), (13, 1), (19, 1), (163, 1), (337, 1), (26261, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_113738319658736238418567892099 : Nat.Prime 113738319658736238418567892099 :=
  gb_lucas_cert 113738319658736238418567892099 6 [(2, 1), (31, 1), (1381, 1), (2707, 1), (24593449, 1), (19953254651513, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_19953254651513 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_16986794977 : Nat.Prime 16986794977 :=
  gb_lucas_cert 16986794977 5 [(2, 5), (3, 2), (181, 1), (229, 1), (1423, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1963384481 : Nat.Prime 1963384481 :=
  gb_lucas_cert 1963384481 3 [(2, 5), (5, 1), (733, 1), (16741, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1548733385688649 : Nat.Prime 1548733385688649 :=
  gb_lucas_cert 1548733385688649 17 [(2, 3), (3, 1), (23, 1), (1429, 1), (1963384481, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_1963384481 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_233843479 : Nat.Prime 233843479 :=
  gb_lucas_cert 233843479 6 [(2, 1), (3, 1), (11, 1), (31, 1), (37, 1), (3089, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_65010825596791 : Nat.Prime 65010825596791 :=
  gb_lucas_cert 65010825596791 7 [(2, 1), (3, 2), (5, 1), (3089, 1), (233843479, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_233843479 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1238047460871066723939449 : Nat.Prime 1238047460871066723939449 :=
  gb_lucas_cert 1238047460871066723939449 3 [(2, 3), (277, 1), (1447, 1), (5939, 1), (65010825596791, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_65010825596791 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_118241447 : Nat.Prime 118241447 :=
  gb_lucas_cert 118241447 5 [(2, 1), (19, 1), (211, 1), (14747, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_87238974742151728369 : Nat.Prime 87238974742151728369 :=
  gb_lucas_cert 87238974742151728369 7 [(2, 4), (3, 1), (73, 1), (1471, 1), (143141, 1), (118241447, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_118241447 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2766409845253 : Nat.Prime 2766409845253 :=
  gb_lucas_cert 2766409845253 5 [(2, 2), (3, 1), (23, 1), (2971, 1), (3373687, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_98860422229961209 : Nat.Prime 98860422229961209 :=
  gb_lucas_cert 98860422229961209 19 [(2, 3), (3, 1), (1489, 1), (2766409845253, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_2766409845253 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_12344417513 : Nat.Prime 12344417513 :=
  gb_lucas_cert 12344417513 5 [(2, 3), (7, 2), (1489, 1), (21149, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1592062201 : Nat.Prime 1592062201 :=
  gb_lucas_cert 1592062201 13 [(2, 3), (3, 2), (5, 2), (571, 1), (1549, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_19846184569 : Nat.Prime 19846184569 :=
  gb_lucas_cert 19846184569 11 [(2, 3), (3, 1), (7, 1), (29, 1), (43, 1), (61, 1), (1553, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4934253470059 : Nat.Prime 4934253470059 :=
  gb_lucas_cert 4934253470059 7 [(2, 1), (3, 2), (11, 2), (1619, 1), (1399319, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1409134715929 : Nat.Prime 1409134715929 :=
  gb_lucas_cert 1409134715929 7 [(2, 3), (3, 7), (1619, 1), (49747, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_49666564149465937 : Nat.Prime 49666564149465937 :=
  gb_lucas_cert 49666564149465937 5 [(2, 4), (3, 1), (17, 1), (61, 1), (83, 1), (1637, 1), (7343741, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_10645257313 : Nat.Prime 10645257313 :=
  gb_lucas_cert 10645257313 7 [(2, 5), (3, 2), (1657, 1), (22307, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5322628657 : Nat.Prime 5322628657 :=
  gb_lucas_cert 5322628657 5 [(2, 4), (3, 2), (1657, 1), (22307, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2581722618387947 : Nat.Prime 2581722618387947 :=
  gb_lucas_cert 2581722618387947 5 [(2, 1), (11, 1), (37, 1), (1277, 1), (1663, 1), (1493489, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_12209847761303531 : Nat.Prime 12209847761303531 :=
  gb_lucas_cert 12209847761303531 6 [(2, 1), (5, 1), (13, 2), (151, 1), (1723, 1), (27769069, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1016572313 : Nat.Prime 1016572313 :=
  gb_lucas_cert 1016572313 3 [(2, 3), (7, 1), (1747, 1), (10391, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_26617305107 : Nat.Prime 26617305107 :=
  gb_lucas_cert 26617305107 5 [(2, 1), (7, 1), (1783, 1), (1066313, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_369684793 : Nat.Prime 369684793 :=
  gb_lucas_cert 369684793 15 [(2, 3), (3, 2), (5134511, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2218108759 : Nat.Prime 2218108759 :=
  gb_lucas_cert 2218108759 6 [(2, 1), (3, 1), (369684793, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_369684793 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_84262124054057 : Nat.Prime 84262124054057 :=
  gb_lucas_cert 84262124054057 3 [(2, 3), (13, 2), (19, 1), (41, 1), (80005207, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_44752800766129247787974857 : Nat.Prime 44752800766129247787974857 :=
  gb_lucas_cert 44752800766129247787974857 5 [(2, 3), (3, 2), (853, 1), (1831, 1), (4723, 1), (84262124054057, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_84262124054057 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_793755076759499 : Nat.Prime 793755076759499 :=
  gb_lucas_cert 793755076759499 10 [(2, 1), (7, 1), (19, 1), (1847, 1), (2341, 1), (690139, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4125314404643 : Nat.Prime 4125314404643 :=
  gb_lucas_cert 4125314404643 2 [(2, 1), (23, 1), (43, 1), (21713, 1), (96053, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_46063260642243739 : Nat.Prime 46063260642243739 :=
  gb_lucas_cert 46063260642243739 3 [(2, 1), (3, 1), (1861, 1), (4125314404643, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_4125314404643 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_78779287436921 : Nat.Prime 78779287436921 :=
  gb_lucas_cert 78779287436921 3 [(2, 3), (5, 1), (7, 1), (101, 1), (137, 1), (1867, 1), (10891, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_453020089 : Nat.Prime 453020089 :=
  gb_lucas_cert 453020089 26 [(2, 3), (3, 1), (3491, 1), (5407, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_239827826219 : Nat.Prime 239827826219 :=
  gb_lucas_cert 239827826219 6 [(2, 1), (29, 1), (1327, 1), (1669, 1), (1867, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_329790326521 : Nat.Prime 329790326521 :=
  gb_lucas_cert 329790326521 7 [(2, 3), (3, 1), (5, 1), (1877, 1), (1464173, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_164895163261 : Nat.Prime 164895163261 :=
  gb_lucas_cert 164895163261 6 [(2, 2), (3, 1), (5, 1), (1877, 1), (1464173, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1522229335747 : Nat.Prime 1522229335747 :=
  gb_lucas_cert 1522229335747 3 [(2, 1), (3, 1), (7, 1), (1699, 1), (1879, 1), (11353, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1171910075673564673 : Nat.Prime 1171910075673564673 :=
  gb_lucas_cert 1171910075673564673 5 [(2, 9), (3, 1), (1901, 1), (6343, 1), (63274139, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_977101033 : Nat.Prime 977101033 :=
  gb_lucas_cert 977101033 5 [(2, 3), (3, 1), (37, 1), (577, 1), (1907, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_40248121401154887811 : Nat.Prime 40248121401154887811 :=
  gb_lucas_cert 40248121401154887811 3 [(2, 1), (3, 1), (5, 1), (19, 1), (1951, 1), (2567557, 1), (14095919, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1390288661 : Nat.Prime 1390288661 :=
  gb_lucas_cert 1390288661 2 [(2, 2), (5, 1), (69514433, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_232930081 : Nat.Prime 232930081 :=
  gb_lucas_cert 232930081 7 [(2, 5), (3, 6), (5, 1), (1997, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_8332469771 : Nat.Prime 8332469771 :=
  gb_lucas_cert 8332469771 2 [(2, 1), (5, 1), (41, 1), (839, 1), (24223, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_149239540543549140033403 : Nat.Prime 149239540543549140033403 :=
  gb_lucas_cert 149239540543549140033403 3 [(2, 1), (3, 1), (1999, 1), (6151, 1), (242773, 1), (8332469771, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_8332469771 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_9541130609089 : Nat.Prime 9541130609089 :=
  gb_lucas_cert 9541130609089 19 [(2, 6), (3, 3), (13, 1), (67, 1), (2039, 1), (3109, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_7512701267 : Nat.Prime 7512701267 :=
  gb_lucas_cert 7512701267 2 [(2, 1), (7, 2), (113, 1), (678409, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_13466353763 : Nat.Prime 13466353763 :=
  gb_lucas_cert 13466353763 5 [(2, 1), (2053, 1), (3279677, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_530304394013 : Nat.Prime 530304394013 :=
  gb_lucas_cert 530304394013 2 [(2, 2), (59, 1), (71, 1), (5569, 1), (5683, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_122530012063067729 : Nat.Prime 122530012063067729 :=
  gb_lucas_cert 122530012063067729 3 [(2, 4), (7, 1), (2063, 1), (530304394013, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_530304394013 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_104616593 : Nat.Prime 104616593 :=
  gb_lucas_cert 104616593 3 [(2, 4), (43, 1), (73, 1), (2083, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_461407800629579 : Nat.Prime 461407800629579 :=
  gb_lucas_cert 461407800629579 2 [(2, 1), (11, 1), (71, 1), (31019, 1), (9523051, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2143284658318092077409348811 : Nat.Prime 2143284658318092077409348811 :=
  gb_lucas_cert 2143284658318092077409348811 3 [(2, 1), (3, 2), (5, 1), (2087, 1), (24730333, 1), (461407800629579, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_461407800629579 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_18717206486633 : Nat.Prime 18717206486633 :=
  gb_lucas_cert 18717206486633 3 [(2, 3), (2131, 1), (15277, 1), (71867, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_115734859 : Nat.Prime 115734859 :=
  gb_lucas_cert 115734859 11 [(2, 1), (3, 1), (2143, 1), (9001, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_243535603793 : Nat.Prime 243535603793 :=
  gb_lucas_cert 243535603793 3 [(2, 4), (13, 1), (2179, 1), (537331, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5798466757 : Nat.Prime 5798466757 :=
  gb_lucas_cert 5798466757 2 [(2, 2), (3, 3), (1123, 1), (47809, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2986866089847401 : Nat.Prime 2986866089847401 :=
  gb_lucas_cert 2986866089847401 3 [(2, 3), (5, 2), (1277, 1), (1571, 1), (2207, 1), (3373, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_140623057 : Nat.Prime 140623057 :=
  gb_lucas_cert 140623057 15 [(2, 4), (3, 2), (7, 1), (61, 1), (2287, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_6283851770177 : Nat.Prime 6283851770177 :=
  gb_lucas_cert 6283851770177 3 [(2, 6), (83, 1), (157, 1), (661, 1), (11399, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2294473067658889427 : Nat.Prime 2294473067658889427 :=
  gb_lucas_cert 2294473067658889427 5 [(2, 1), (79, 1), (2311, 1), (6283851770177, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_6283851770177 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_257214817 : Nat.Prime 257214817 :=
  gb_lucas_cert 257214817 5 [(2, 5), (3, 2), (893107, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_46853377733 : Nat.Prime 46853377733 :=
  gb_lucas_cert 46853377733 2 [(2, 2), (7, 1), (131, 1), (12773549, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1425935697926123 : Nat.Prime 1425935697926123 :=
  gb_lucas_cert 1425935697926123 2 [(2, 1), (15217, 1), (46853377733, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_46853377733 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_60538279723351490656499 : Nat.Prime 60538279723351490656499 :=
  gb_lucas_cert 60538279723351490656499 6 [(2, 1), (7, 1), (1279, 1), (2371, 1), (1425935697926123, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_1425935697926123 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1222886099 : Nat.Prime 1222886099 :=
  gb_lucas_cert 1222886099 6 [(2, 1), (7, 1), (2389, 1), (36563, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_74878248587 : Nat.Prime 74878248587 :=
  gb_lucas_cert 74878248587 5 [(2, 1), (17, 1), (41, 1), (2411, 1), (22279, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_326117333 : Nat.Prime 326117333 :=
  gb_lucas_cert 326117333 2 [(2, 2), (43, 1), (1896031, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_11043040569992611 : Nat.Prime 11043040569992611 :=
  gb_lucas_cert 11043040569992611 19 [(2, 1), (3, 1), (5, 1), (467, 1), (2417, 1), (326117333, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_326117333 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_12615962353 : Nat.Prime 12615962353 :=
  gb_lucas_cert 12615962353 5 [(2, 4), (3, 1), (7, 1), (1753, 1), (21419, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_18035401300978211 : Nat.Prime 18035401300978211 :=
  gb_lucas_cert 18035401300978211 6 [(2, 1), (5, 1), (59, 1), (2423, 1), (12615962353, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_12615962353 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_166994456490539 : Nat.Prime 166994456490539 :=
  gb_lucas_cert 166994456490539 2 [(2, 1), (97, 1), (307, 1), (1039, 1), (2698649, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_772709291 : Nat.Prime 772709291 :=
  gb_lucas_cert 772709291 2 [(2, 1), (5, 1), (19, 1), (4066891, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_90388442024017 : Nat.Prime 90388442024017 :=
  gb_lucas_cert 90388442024017 13 [(2, 4), (3, 1), (2437, 1), (772709291, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_772709291 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_277470601 : Nat.Prime 277470601 :=
  gb_lucas_cert 277470601 31 [(2, 3), (3, 1), (5, 2), (11, 1), (17, 1), (2473, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_138735301 : Nat.Prime 138735301 :=
  gb_lucas_cert 138735301 6 [(2, 2), (3, 1), (5, 2), (11, 1), (17, 1), (2473, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_160680216811 : Nat.Prime 160680216811 :=
  gb_lucas_cert 160680216811 3 [(2, 1), (3, 1), (5, 1), (16223, 1), (330149, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2430448959483187 : Nat.Prime 2430448959483187 :=
  gb_lucas_cert 2430448959483187 3 [(2, 1), (3, 1), (2521, 1), (160680216811, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_160680216811 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5573809993 : Nat.Prime 5573809993 :=
  gb_lucas_cert 5573809993 5 [(2, 3), (3, 1), (17, 1), (2521, 1), (5419, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_491560697 : Nat.Prime 491560697 :=
  gb_lucas_cert 491560697 3 [(2, 3), (11, 1), (2207, 1), (2531, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_357089617 : Nat.Prime 357089617 :=
  gb_lucas_cert 357089617 5 [(2, 4), (3, 2), (13, 1), (190753, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2200518343112291 : Nat.Prime 2200518343112291 :=
  gb_lucas_cert 2200518343112291 6 [(2, 1), (5, 1), (241, 1), (2557, 1), (357089617, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_357089617 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_155612167241 : Nat.Prime 155612167241 :=
  gb_lucas_cert 155612167241 3 [(2, 3), (5, 1), (59, 1), (107, 1), (241, 1), (2557, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_20946695947 : Nat.Prime 20946695947 :=
  gb_lucas_cert 20946695947 3 [(2, 1), (3, 1), (11, 1), (347, 1), (353, 1), (2591, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_43604081609419 : Nat.Prime 43604081609419 :=
  gb_lucas_cert 43604081609419 7 [(2, 1), (3, 4), (11, 1), (2423, 1), (2621, 1), (3853, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_215884937 : Nat.Prime 215884937 :=
  gb_lucas_cert 215884937 3 [(2, 3), (37, 1), (277, 1), (2633, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_56912491481 : Nat.Prime 56912491481 :=
  gb_lucas_cert 56912491481 7 [(2, 3), (5, 1), (13, 1), (2659, 1), (41161, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_135065727810019 : Nat.Prime 135065727810019 :=
  gb_lucas_cert 135065727810019 3 [(2, 1), (3, 3), (17, 1), (2663, 1), (55249877, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_10477724303 : Nat.Prime 10477724303 :=
  gb_lucas_cert 10477724303 5 [(2, 1), (29, 1), (3137, 1), (57587, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_55972003226627 : Nat.Prime 55972003226627 :=
  gb_lucas_cert 55972003226627 5 [(2, 1), (2671, 1), (10477724303, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_10477724303 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_98771333443337 : Nat.Prime 98771333443337 :=
  gb_lucas_cert 98771333443337 3 [(2, 3), (569, 1), (2677, 1), (8105509, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_16461888907223 : Nat.Prime 16461888907223 :=
  gb_lucas_cert 16461888907223 5 [(2, 1), (11, 1), (23, 1), (41, 1), (269, 1), (2949803, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_730365133 : Nat.Prime 730365133 :=
  gb_lucas_cert 730365133 2 [(2, 2), (3, 1), (7, 1), (8694823, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_435024462708259 : Nat.Prime 435024462708259 :=
  gb_lucas_cert 435024462708259 3 [(2, 1), (3, 1), (37, 1), (2683, 1), (730365133, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_730365133 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_250398288859 : Nat.Prime 250398288859 :=
  gb_lucas_cert 250398288859 10 [(2, 1), (3, 1), (41, 1), (73, 1), (2683, 1), (5197, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_94100896747655018219 : Nat.Prime 94100896747655018219 :=
  gb_lucas_cert 94100896747655018219 2 [(2, 1), (61, 1), (4673, 1), (15361, 1), (22727, 1), (472799, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_24273514517851107259627489 : Nat.Prime 24273514517851107259627489 :=
  gb_lucas_cert 24273514517851107259627489 11 [(2, 5), (3, 1), (2687, 1), (94100896747655018219, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_94100896747655018219 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_24613155461651 : Nat.Prime 24613155461651 :=
  gb_lucas_cert 24613155461651 7 [(2, 1), (5, 2), (7, 1), (2713, 1), (25920863, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_180721913 : Nat.Prime 180721913 :=
  gb_lucas_cert 180721913 3 [(2, 3), (7, 1), (37, 1), (87221, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_356573483576567539 : Nat.Prime 356573483576567539 :=
  gb_lucas_cert 356573483576567539 3 [(2, 1), (3, 1), (41, 1), (2729, 1), (2939, 1), (180721913, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_180721913 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_6487732891332257 : Nat.Prime 6487732891332257 :=
  gb_lucas_cert 6487732891332257 3 [(2, 5), (163, 1), (173, 1), (457, 1), (503, 1), (31277, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_3566955543654474898601 : Nat.Prime 3566955543654474898601 :=
  gb_lucas_cert 3566955543654474898601 7 [(2, 3), (5, 2), (2749, 1), (6487732891332257, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_6487732891332257 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_20558026297 : Nat.Prime 20558026297 :=
  gb_lucas_cert 20558026297 5 [(2, 3), (3, 2), (19, 1), (373, 1), (40289, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_159394272162739049 : Nat.Prime 159394272162739049 :=
  gb_lucas_cert 159394272162739049 3 [(2, 3), (349, 1), (2777, 1), (20558026297, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_20558026297 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_8725424009 : Nat.Prime 8725424009 :=
  gb_lucas_cert 8725424009 3 [(2, 3), (7, 1), (89, 1), (1750687, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_19182338609193979 : Nat.Prime 19182338609193979 :=
  gb_lucas_cert 19182338609193979 3 [(2, 1), (3, 1), (131, 1), (2797, 1), (8725424009, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_8725424009 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_11455360153 : Nat.Prime 11455360153 :=
  gb_lucas_cert 11455360153 5 [(2, 3), (3, 1), (2833, 1), (168481, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_818240011 : Nat.Prime 818240011 :=
  gb_lucas_cert 818240011 3 [(2, 1), (3, 1), (5, 1), (7, 1), (3896381, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_130384153 : Nat.Prime 130384153 :=
  gb_lucas_cert 130384153 5 [(2, 3), (3, 2), (17, 1), (37, 1), (2879, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2632632811 : Nat.Prime 2632632811 :=
  gb_lucas_cert 2632632811 7 [(2, 1), (3, 1), (5, 1), (2971, 1), (29537, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_658158203 : Nat.Prime 658158203 :=
  gb_lucas_cert 658158203 2 [(2, 1), (13, 1), (23, 1), (47, 1), (23417, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4786259980684433 : Nat.Prime 4786259980684433 :=
  gb_lucas_cert 4786259980684433 3 [(2, 4), (29, 1), (37, 1), (43, 1), (167, 1), (38823229, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_9572519961368867 : Nat.Prime 9572519961368867 :=
  gb_lucas_cert 9572519961368867 2 [(2, 1), (4786259980684433, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> first | exact gbp_4786259980684433 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_10630249234531161631644616499 : Nat.Prime 10630249234531161631644616499 :=
  gb_lucas_cert 10630249234531161631644616499 6 [(2, 1), (13, 1), (2999, 1), (14241881, 1), (9572519961368867, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_9572519961368867 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_44999834993257 : Nat.Prime 44999834993257 :=
  gb_lucas_cert 44999834993257 5 [(2, 3), (3, 1), (11, 1), (13, 1), (1237, 1), (3019, 1), (3511, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_308234855107 : Nat.Prime 308234855107 :=
  gb_lucas_cert 308234855107 2 [(2, 1), (3, 2), (115301, 1), (148517, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_42246252507441315337 : Nat.Prime 42246252507441315337 :=
  gb_lucas_cert 42246252507441315337 5 [(2, 3), (3, 1), (1873, 1), (3049, 1), (308234855107, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_308234855107 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_25201499013751889 : Nat.Prime 25201499013751889 :=
  gb_lucas_cert 25201499013751889 3 [(2, 4), (331, 1), (1789, 1), (3083, 1), (862769, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_456194177 : Nat.Prime 456194177 :=
  gb_lucas_cert 456194177 3 [(2, 7), (3564017, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_127647692666371 : Nat.Prime 127647692666371 :=
  gb_lucas_cert 127647692666371 13 [(2, 1), (3, 2), (5, 1), (3109, 1), (456194177, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_456194177 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_191089360279 : Nat.Prime 191089360279 :=
  gb_lucas_cert 191089360279 3 [(2, 1), (3, 3), (4139, 1), (854963, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1800986897 : Nat.Prime 1800986897 :=
  gb_lucas_cert 1800986897 3 [(2, 4), (19, 1), (1873, 1), (3163, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_300164483 : Nat.Prime 300164483 :=
  gb_lucas_cert 300164483 2 [(2, 1), (5179, 1), (28979, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_140961011 : Nat.Prime 140961011 :=
  gb_lucas_cert 140961011 6 [(2, 1), (5, 1), (3187, 1), (4423, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_303636899 : Nat.Prime 303636899 :=
  gb_lucas_cert 303636899 6 [(2, 1), (17, 1), (41, 1), (67, 1), (3251, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5967000268841 : Nat.Prime 5967000268841 :=
  gb_lucas_cert 5967000268841 3 [(2, 3), (5, 1), (13, 1), (29, 1), (31, 1), (3257, 1), (3919, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_40998867809 : Nat.Prime 40998867809 :=
  gb_lucas_cert 40998867809 3 [(2, 5), (23291, 1), (55009, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_6413534889097489 : Nat.Prime 6413534889097489 :=
  gb_lucas_cert 6413534889097489 7 [(2, 4), (3, 1), (3259, 1), (40998867809, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_40998867809 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_3959143289 : Nat.Prime 3959143289 :=
  gb_lucas_cert 3959143289 3 [(2, 3), (3929, 1), (125959, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_16343351415278579 : Nat.Prime 16343351415278579 :=
  gb_lucas_cert 16343351415278579 6 [(2, 1), (631, 1), (3271, 1), (3959143289, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_3959143289 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_162423607 : Nat.Prime 162423607 :=
  gb_lucas_cert 162423607 5 [(2, 1), (3, 1), (29, 1), (251, 1), (3719, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_71361048224221793 : Nat.Prime 71361048224221793 :=
  gb_lucas_cert 71361048224221793 3 [(2, 5), (607, 1), (22619, 1), (162423607, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_162423607 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1421083914337152785803 : Nat.Prime 1421083914337152785803 :=
  gb_lucas_cert 1421083914337152785803 3 [(2, 1), (3, 1), (3319, 1), (71361048224221793, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_71361048224221793 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_834307696081 : Nat.Prime 834307696081 :=
  gb_lucas_cert 834307696081 19 [(2, 4), (3, 3), (5, 1), (43, 1), (2687, 1), (3343, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_25639297067 : Nat.Prime 25639297067 :=
  gb_lucas_cert 25639297067 5 [(2, 1), (53, 1), (3463, 1), (69847, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_6349672641329 : Nat.Prime 6349672641329 :=
  gb_lucas_cert 6349672641329 3 [(2, 4), (19, 1), (23, 1), (53, 1), (59, 1), (83, 1), (3499, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_503269084739 : Nat.Prime 503269084739 :=
  gb_lucas_cert 503269084739 7 [(2, 1), (7, 1), (3499, 1), (10273733, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_45364660219 : Nat.Prime 45364660219 :=
  gb_lucas_cert 45364660219 2 [(2, 1), (3, 2), (139, 1), (18131359, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_10560076335099259 : Nat.Prime 10560076335099259 :=
  gb_lucas_cert 10560076335099259 10 [(2, 1), (3, 1), (11, 1), (3527, 1), (45364660219, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_45364660219 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_10115300083529 : Nat.Prime 10115300083529 :=
  gb_lucas_cert 10115300083529 3 [(2, 3), (37, 1), (3527, 1), (9689059, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_569572831523 : Nat.Prime 569572831523 :=
  gb_lucas_cert 569572831523 5 [(2, 1), (3541, 1), (80425421, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_47464402627 : Nat.Prime 47464402627 :=
  gb_lucas_cert 47464402627 3 [(2, 1), (3, 3), (19, 1), (46261601, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5272503459827 : Nat.Prime 5272503459827 :=
  gb_lucas_cert 5272503459827 5 [(2, 1), (23, 1), (3557, 1), (32223683, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_468954881 : Nat.Prime 468954881 :=
  gb_lucas_cert 468954881 3 [(2, 8), (5, 1), (103, 1), (3557, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_913672095314742083 : Nat.Prime 913672095314742083 :=
  gb_lucas_cert 913672095314742083 5 [(2, 1), (11, 1), (3559, 1), (1058731, 1), (11021839, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_157400574230808205685033 : Nat.Prime 157400574230808205685033 :=
  gb_lucas_cert 157400574230808205685033 3 [(2, 3), (347, 1), (443, 1), (1039, 1), (3607, 1), (165931, 1), (205823, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_215862943 : Nat.Prime 215862943 :=
  gb_lucas_cert 215862943 3 [(2, 1), (3, 1), (35977157, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_467640337 : Nat.Prime 467640337 :=
  gb_lucas_cert 467640337 5 [(2, 4), (3, 1), (37, 1), (73, 1), (3607, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_431 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (431) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (431) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g37452571239931 : 37452571239931 ∈ P := S2 37452571239931 gbp_37452571239931 (by norm_num) (hnz (by norm_num)) (R 37452571239931 (gd (by decide +kernel)))
  have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 37452571239931 g37452571239931 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_463 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (463) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (463) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g76834966209858049526107 : 76834966209858049526107 ∈ P := S2 76834966209858049526107 gbp_76834966209858049526107 (by norm_num) (hnz (by norm_num)) (R 76834966209858049526107 (gd (by decide +kernel)))
  have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 76834966209858049526107 g76834966209858049526107 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_491 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (491) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (491) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g15395951896033322050978817 : 15395951896033322050978817 ∈ P := S2 15395951896033322050978817 gbp_15395951896033322050978817 (by norm_num) (hnz (by norm_num)) (R 15395951896033322050978817 (gd (by decide +kernel)))
  have g6337 : 6337 ∈ P := S1 6337 (by norm_num) (by norm_num) (hnz (by norm_num)) 15395951896033322050978817 g15395951896033322050978817 (gd (by decide +kernel))
  have g3169 : 3169 ∈ P := S1 3169 (by norm_num) (by norm_num) (hnz (by norm_num)) 6337 g6337 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 3169 g3169 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_521 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (521) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (521) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g443418473521 : 443418473521 ∈ P := S2 443418473521 gbp_443418473521 (by norm_num) (hnz (by norm_num)) (R 443418473521 (gd (by decide +kernel)))
  have g300012499 : 300012499 ∈ P := S1 300012499 gbp_300012499 (by norm_num) (hnz (by norm_num)) 443418473521 g443418473521 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 300012499 g300012499 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_547 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (547) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (547) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1533926272849 : 1533926272849 ∈ P := S2 1533926272849 gbp_1533926272849 (by norm_num) (hnz (by norm_num)) (R 1533926272849 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1533926272849 g1533926272849 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_563 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (563) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (563) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g522114085011580241 : 522114085011580241 ∈ P := S2 522114085011580241 gbp_522114085011580241 (by norm_num) (hnz (by norm_num)) (R 522114085011580241 (gd (by decide +kernel)))
  have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 522114085011580241 g522114085011580241 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_571 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (571) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (571) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g73205584889 : 73205584889 ∈ P := S2 73205584889 gbp_73205584889 (by norm_num) (hnz (by norm_num)) (R 73205584889 (gd (by decide +kernel)))
  have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 73205584889 g73205584889 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_601 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (601) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (601) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g9293424294571360217 : 9293424294571360217 ∈ P := S2 9293424294571360217 gbp_9293424294571360217 (by norm_num) (hnz (by norm_num)) (R 9293424294571360217 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 9293424294571360217 g9293424294571360217 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_643 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (643) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (643) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1081756861144651 : 1081756861144651 ∈ P := S2 1081756861144651 gbp_1081756861144651 (by norm_num) (hnz (by norm_num)) (R 1081756861144651 (gd (by decide +kernel)))
  have g87523 : 87523 ∈ P := S1 87523 (by norm_num) (by norm_num) (hnz (by norm_num)) 1081756861144651 g1081756861144651 (gd (by decide +kernel))
  have g21881 : 21881 ∈ P := S1 21881 (by norm_num) (by norm_num) (hnz (by norm_num)) 87523 g87523 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1081756861144651 g1081756861144651 21881 g21881 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_691 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (691) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (691) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4668478921 : 4668478921 ∈ P := S2 4668478921 gbp_4668478921 (by norm_num) (hnz (by norm_num)) (R 4668478921 (gd (by decide +kernel)))
  exact S6 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 4668478921 g4668478921 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_709 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (709) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (709) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5045586197318561 : 5045586197318561 ∈ P := S2 5045586197318561 gbp_5045586197318561 (by norm_num) (hnz (by norm_num)) (R 5045586197318561 (gd (by decide +kernel)))
  have g1637 : 1637 ∈ P := S1 1637 (by norm_num) (by norm_num) (hnz (by norm_num)) 5045586197318561 g5045586197318561 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 5045586197318561 g5045586197318561 1637 g1637 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_733 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (733) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (733) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g396485324677401403 : 396485324677401403 ∈ P := S2 396485324677401403 gbp_396485324677401403 (by norm_num) (hnz (by norm_num)) (R 396485324677401403 (gd (by decide +kernel)))
  have g20659087567 : 20659087567 ∈ P := S1 20659087567 gbp_20659087567 (by norm_num) (hnz (by norm_num)) 396485324677401403 g396485324677401403 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 20659087567 g20659087567 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_757 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (757) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (757) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g417817067 : 417817067 ∈ P := S2 417817067 gbp_417817067 (by norm_num) (hnz (by norm_num)) (R 417817067 (gd (by decide +kernel)))
  exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 417817067 g417817067 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_761 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (761) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (761) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1485778288798957523 : 1485778288798957523 ∈ P := S2 1485778288798957523 gbp_1485778288798957523 (by norm_num) (hnz (by norm_num)) (R 1485778288798957523 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1485778288798957523 g1485778288798957523 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_811 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (811) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (811) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7102927740195899 : 7102927740195899 ∈ P := S2 7102927740195899 gbp_7102927740195899 (by norm_num) (hnz (by norm_num)) (R 7102927740195899 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7102927740195899 g7102927740195899 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_829 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (829) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (829) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g131147801 : 131147801 ∈ P := S2 131147801 gbp_131147801 (by norm_num) (hnz (by norm_num)) (R 131147801 (gd (by decide +kernel)))
  have g1009 : 1009 ∈ P := S1 1009 (by norm_num) (by norm_num) (hnz (by norm_num)) 131147801 g131147801 (gd (by decide +kernel))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 131147801 g131147801 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 1009 g1009 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_839 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (839) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (839) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g1377062372371126895706481139 : 1377062372371126895706481139 ∈ P := S2 1377062372371126895706481139 gbp_1377062372371126895706481139 (by norm_num) (hnz (by norm_num)) (R 1377062372371126895706481139 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1377062372371126895706481139 g1377062372371126895706481139 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_863 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (863) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (863) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g535070645969 : 535070645969 ∈ P := S2 535070645969 gbp_535070645969 (by norm_num) (hnz (by norm_num)) (R 535070645969 (gd (by decide +kernel)))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 535070645969 g535070645969 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 535070645969 g535070645969 29 g29 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_907 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (907) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (907) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8156908781432775187914049 : 8156908781432775187914049 ∈ P := S2 8156908781432775187914049 gbp_8156908781432775187914049 (by norm_num) (hnz (by norm_num)) (R 8156908781432775187914049 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8156908781432775187914049 g8156908781432775187914049 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_953 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (953) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (953) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g425796183929 : 425796183929 ∈ P := S2 425796183929 gbp_425796183929 (by norm_num) (hnz (by norm_num)) (R 425796183929 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 425796183929 g425796183929 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_983 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (983) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (983) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g880060241 : 880060241 ∈ P := S2 880060241 gbp_880060241 (by norm_num) (hnz (by norm_num)) (R 880060241 (gd (by decide +kernel)))
  have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 880060241 g880060241 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1019 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1019) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1019) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g31309721343425737972332358633 : 31309721343425737972332358633 ∈ P := S2 31309721343425737972332358633 gbp_31309721343425737972332358633 (by norm_num) (hnz (by norm_num)) (R 31309721343425737972332358633 (gd (by decide +kernel)))
  have g2311 : 2311 ∈ P := S1 2311 (by norm_num) (by norm_num) (hnz (by norm_num)) 31309721343425737972332358633 g31309721343425737972332358633 (gd (by decide +kernel))
  exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2311 g2311 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1033 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1033) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1033) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g24651922299337 : 24651922299337 ∈ P := S2 24651922299337 gbp_24651922299337 (by norm_num) (hnz (by norm_num)) (R 24651922299337 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 24651922299337 g24651922299337 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1051 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1051) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1051) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g26015176530521 : 26015176530521 ∈ P := S2 26015176530521 gbp_26015176530521 (by norm_num) (hnz (by norm_num)) (R 26015176530521 (gd (by decide +kernel)))
  have g2131 : 2131 ∈ P := S1 2131 (by norm_num) (by norm_num) (hnz (by norm_num)) 26015176530521 g26015176530521 (gd (by decide +kernel))
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 2131 g2131 (gd (by decide +kernel))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2131 g2131 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1069 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1069) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1069) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7681945177 : 7681945177 ∈ P := S2 7681945177 gbp_7681945177 (by norm_num) (hnz (by norm_num)) (R 7681945177 (gd (by decide +kernel)))
  have g7573 : 7573 ∈ P := S1 7573 (by norm_num) (by norm_num) (hnz (by norm_num)) 7681945177 g7681945177 (gd (by decide +kernel))
  have g541 : 541 ∈ P := S1 541 (by norm_num) (by norm_num) (hnz (by norm_num)) 7573 g7573 (gd (by decide +kernel))
  have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 541 g541 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 271 g271 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1087 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1087) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1087) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g121398914459 : 121398914459 ∈ P := S2 121398914459 gbp_121398914459 (by norm_num) (hnz (by norm_num)) (R 121398914459 (gd (by decide +kernel)))
  have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 121398914459 g121398914459 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 227 g227 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1091 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1091) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1091) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4176767728322304092689 : 4176767728322304092689 ∈ P := S2 4176767728322304092689 gbp_4176767728322304092689 (by norm_num) (hnz (by norm_num)) (R 4176767728322304092689 (gd (by decide +kernel)))
  have g2617 : 2617 ∈ P := S1 2617 (by norm_num) (by norm_num) (hnz (by norm_num)) 4176767728322304092689 g4176767728322304092689 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 2617 g2617 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1109 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1109) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1109) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4498094107721 : 4498094107721 ∈ P := S2 4498094107721 gbp_4498094107721 (by norm_num) (hnz (by norm_num)) (R 4498094107721 (gd (by decide +kernel)))
  have g599 : 599 ∈ P := S1 599 (by norm_num) (by norm_num) (hnz (by norm_num)) 4498094107721 g4498094107721 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 599 g599 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1117 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1117) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1117) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g70533063399945787 : 70533063399945787 ∈ P := S2 70533063399945787 gbp_70533063399945787 (by norm_num) (hnz (by norm_num)) (R 70533063399945787 (gd (by decide +kernel)))
  have g10173539 : 10173539 ∈ P := S1 10173539 (by norm_num) (by norm_num) (hnz (by norm_num)) 70533063399945787 g70533063399945787 (gd (by decide +kernel))
  have g1619 : 1619 ∈ P := S1 1619 (by norm_num) (by norm_num) (hnz (by norm_num)) 70533063399945787 g70533063399945787 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1619 g1619 10173539 g10173539 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1129 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1129) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1129) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g5297035427 : 5297035427 ∈ P := S2 5297035427 gbp_5297035427 (by norm_num) (hnz (by norm_num)) (R 5297035427 (gd (by decide +kernel)))
  have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 5297035427 g5297035427 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1163 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1163) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1163) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g59301371 : 59301371 ∈ P := S2 59301371 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 59301371 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 59301371 g59301371 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1187 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1187) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1187) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g626523937064728884681163 : 626523937064728884681163 ∈ P := S2 626523937064728884681163 gbp_626523937064728884681163 (by norm_num) (hnz (by norm_num)) (R 626523937064728884681163 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 626523937064728884681163 g626523937064728884681163 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1213 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1213) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1213) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3777892251034479160417 : 3777892251034479160417 ∈ P := S2 3777892251034479160417 gbp_3777892251034479160417 (by norm_num) (hnz (by norm_num)) (R 3777892251034479160417 (gd (by decide +kernel)))
  have g52709 : 52709 ∈ P := S1 52709 (by norm_num) (by norm_num) (hnz (by norm_num)) 3777892251034479160417 g3777892251034479160417 (gd (by decide +kernel))
  have g719 : 719 ∈ P := S1 719 (by norm_num) (by norm_num) (hnz (by norm_num)) 3777892251034479160417 g3777892251034479160417 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 719 g719 52709 g52709 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1231 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1231) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1231) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5680156935617 : 5680156935617 ∈ P := S2 5680156935617 gbp_5680156935617 (by norm_num) (hnz (by norm_num)) (R 5680156935617 (gd (by decide +kernel)))
  have g20360299 : 20360299 ∈ P := S1 20360299 (by norm_num) (by norm_num) (hnz (by norm_num)) 5680156935617 g5680156935617 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 20360299 g20360299 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1297 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1297) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1297) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g155752053019 : 155752053019 ∈ P := S2 155752053019 gbp_155752053019 (by norm_num) (hnz (by norm_num)) (R 155752053019 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 155752053019 g155752053019 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1301 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1301) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1301) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g18216252210539 : 18216252210539 ∈ P := S2 18216252210539 gbp_18216252210539 (by norm_num) (hnz (by norm_num)) (R 18216252210539 (gd (by decide +kernel)))
  have g303604203509 : 303604203509 ∈ P := S1 303604203509 gbp_303604203509 (by norm_num) (hnz (by norm_num)) 18216252210539 g18216252210539 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 18216252210539 g18216252210539 303604203509 g303604203509 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1303 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1303) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1303) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g53204563686868873577 : 53204563686868873577 ∈ P := S2 53204563686868873577 gbp_53204563686868873577 (by norm_num) (hnz (by norm_num)) (R 53204563686868873577 (gd (by decide +kernel)))
  have g3793 : 3793 ∈ P := S1 3793 (by norm_num) (by norm_num) (hnz (by norm_num)) 53204563686868873577 g53204563686868873577 (gd (by decide +kernel))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 53204563686868873577 g53204563686868873577 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 3793 g3793 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1321 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1321) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1321) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g102725010187 : 102725010187 ∈ P := S2 102725010187 gbp_102725010187 (by norm_num) (hnz (by norm_num)) (R 102725010187 (gd (by decide +kernel)))
  exact absurd (S3 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 102725010187 g102725010187 617 g617 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1373 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1373) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1373) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g542204060920476295985452379 : 542204060920476295985452379 ∈ P := S2 542204060920476295985452379 gbp_542204060920476295985452379 (by norm_num) (hnz (by norm_num)) (R 542204060920476295985452379 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 542204060920476295985452379 g542204060920476295985452379 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1381 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1381) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1381) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g113738319658736238418567892099 : 113738319658736238418567892099 ∈ P := S2 113738319658736238418567892099 gbp_113738319658736238418567892099 (by norm_num) (hnz (by norm_num)) (R 113738319658736238418567892099 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 113738319658736238418567892099 g113738319658736238418567892099 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1423 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1423) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1423) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g16986794977 : 16986794977 ∈ P := S2 16986794977 gbp_16986794977 (by norm_num) (hnz (by norm_num)) (R 16986794977 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 16986794977 g16986794977 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1429 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1429) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1429) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1548733385688649 : 1548733385688649 ∈ P := S2 1548733385688649 gbp_1548733385688649 (by norm_num) (hnz (by norm_num)) (R 1548733385688649 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1548733385688649 g1548733385688649 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1447 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1447) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1447) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1238047460871066723939449 : 1238047460871066723939449 ∈ P := S2 1238047460871066723939449 gbp_1238047460871066723939449 (by norm_num) (hnz (by norm_num)) (R 1238047460871066723939449 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1238047460871066723939449 g1238047460871066723939449 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1453 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1453) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1453) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g52447489 : 52447489 ∈ P := S2 52447489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 52447489 (gd (by decide +kernel)))
  have g1567 : 1567 ∈ P := S1 1567 (by norm_num) (by norm_num) (hnz (by norm_num)) 52447489 g52447489 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1567 g1567 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1471 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1471) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1471) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g87238974742151728369 : 87238974742151728369 ∈ P := S2 87238974742151728369 gbp_87238974742151728369 (by norm_num) (hnz (by norm_num)) (R 87238974742151728369 (gd (by decide +kernel)))
  have g1013 : 1013 ∈ P := S1 1013 (by norm_num) (by norm_num) (hnz (by norm_num)) 87238974742151728369 g87238974742151728369 (gd (by decide +kernel))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1013 g1013 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1489 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1489) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1489) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g98860422229961209 : 98860422229961209 ∈ P := S2 98860422229961209 gbp_98860422229961209 (by norm_num) (hnz (by norm_num)) (R 98860422229961209 (gd (by decide +kernel)))
  have g12344417513 : 12344417513 ∈ P := S2 12344417513 gbp_12344417513 (by norm_num) (hnz (by norm_num)) (R 12344417513 (gd (by decide +kernel)))
  exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 12344417513 g12344417513 98860422229961209 g98860422229961209 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1543 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1543) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1543) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g45512329 : 45512329 ∈ P := S2 45512329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 45512329 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 45512329 g45512329 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1549 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1549) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1549) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1592062201 : 1592062201 ∈ P := S2 1592062201 gbp_1592062201 (by norm_num) (hnz (by norm_num)) (R 1592062201 (gd (by decide +kernel)))
  have g7439543 : 7439543 ∈ P := S1 7439543 (by norm_num) (by norm_num) (hnz (by norm_num)) 1592062201 g1592062201 (gd (by decide +kernel))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 7439543 g7439543 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1553 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1553) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1553) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19846184569 : 19846184569 ∈ P := S2 19846184569 gbp_19846184569 (by norm_num) (hnz (by norm_num)) (R 19846184569 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 19846184569 g19846184569 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1619 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1619) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1619) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4934253470059 : 4934253470059 ∈ P := S2 4934253470059 gbp_4934253470059 (by norm_num) (hnz (by norm_num)) (R 4934253470059 (gd (by decide +kernel)))
  have g1409134715929 : 1409134715929 ∈ P := S2 1409134715929 gbp_1409134715929 (by norm_num) (hnz (by norm_num)) (R 1409134715929 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1409134715929 g1409134715929 4934253470059 g4934253470059 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1637 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1637) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1637) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g49666564149465937 : 49666564149465937 ∈ P := S2 49666564149465937 gbp_49666564149465937 (by norm_num) (hnz (by norm_num)) (R 49666564149465937 (gd (by decide +kernel)))
  have g4705669 : 4705669 ∈ P := S1 4705669 (by norm_num) (by norm_num) (hnz (by norm_num)) 49666564149465937 g49666564149465937 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4705669 g4705669 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1657 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1657) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1657) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10645257313 : 10645257313 ∈ P := S2 10645257313 gbp_10645257313 (by norm_num) (hnz (by norm_num)) (R 10645257313 (gd (by decide +kernel)))
  have g5322628657 : 5322628657 ∈ P := S1 5322628657 gbp_5322628657 (by norm_num) (hnz (by norm_num)) 10645257313 g10645257313 (gd (by decide +kernel))
  have g409 : 409 ∈ P := S1 409 (by norm_num) (by norm_num) (hnz (by norm_num)) 5322628657 g5322628657 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 409 g409 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1663 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1663) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1663) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g2581722618387947 : 2581722618387947 ∈ P := S2 2581722618387947 gbp_2581722618387947 (by norm_num) (hnz (by norm_num)) (R 2581722618387947 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2581722618387947 g2581722618387947 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1723 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1723) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1723) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g12209847761303531 : 12209847761303531 ∈ P := S2 12209847761303531 gbp_12209847761303531 (by norm_num) (hnz (by norm_num)) (R 12209847761303531 (gd (by decide +kernel)))
  have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 12209847761303531 g12209847761303531 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1747 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1747) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1747) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g1016572313 : 1016572313 ∈ P := S2 1016572313 gbp_1016572313 (by norm_num) (hnz (by norm_num)) (R 1016572313 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1016572313 g1016572313 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1783 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1783) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1783) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g26617305107 : 26617305107 ∈ P := S2 26617305107 gbp_26617305107 (by norm_num) (hnz (by norm_num)) (R 26617305107 (gd (by decide +kernel)))
  have g2218108759 : 2218108759 ∈ P := S1 2218108759 gbp_2218108759 (by norm_num) (hnz (by norm_num)) 26617305107 g26617305107 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2218108759 g2218108759 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1811 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1811) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1811) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g55137707 : 55137707 ∈ P := S2 55137707 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55137707 (gd (by decide +kernel)))
  have g1861 : 1861 ∈ P := S1 1861 (by norm_num) (by norm_num) (hnz (by norm_num)) 55137707 g55137707 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1861 g1861 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1831 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1831) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1831) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g44752800766129247787974857 : 44752800766129247787974857 ∈ P := S2 44752800766129247787974857 gbp_44752800766129247787974857 (by norm_num) (hnz (by norm_num)) (R 44752800766129247787974857 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 44752800766129247787974857 g44752800766129247787974857 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1847 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1847) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1847) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g793755076759499 : 793755076759499 ∈ P := S2 793755076759499 gbp_793755076759499 (by norm_num) (hnz (by norm_num)) (R 793755076759499 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 793755076759499 g793755076759499 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1861 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1861) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1861) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g46063260642243739 : 46063260642243739 ∈ P := S2 46063260642243739 gbp_46063260642243739 (by norm_num) (hnz (by norm_num)) (R 46063260642243739 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 46063260642243739 g46063260642243739 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1867 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1867) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1867) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g78779287436921 : 78779287436921 ∈ P := S2 78779287436921 gbp_78779287436921 (by norm_num) (hnz (by norm_num)) (R 78779287436921 (gd (by decide +kernel)))
  have g453020089 : 453020089 ∈ P := S1 453020089 gbp_453020089 (by norm_num) (hnz (by norm_num)) 78779287436921 g78779287436921 (gd (by decide +kernel))
  have g239827826219 : 239827826219 ∈ P := S2 239827826219 gbp_239827826219 (by norm_num) (hnz (by norm_num)) (R 239827826219 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 239827826219 g239827826219 453020089 g453020089 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1877 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1877) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1877) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g329790326521 : 329790326521 ∈ P := S2 329790326521 gbp_329790326521 (by norm_num) (hnz (by norm_num)) (R 329790326521 (gd (by decide +kernel)))
  have g164895163261 : 164895163261 ∈ P := S1 164895163261 gbp_164895163261 (by norm_num) (hnz (by norm_num)) 329790326521 g329790326521 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 164895163261 g164895163261 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1879 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1879) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1879) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1522229335747 : 1522229335747 ∈ P := S2 1522229335747 gbp_1522229335747 (by norm_num) (hnz (by norm_num)) (R 1522229335747 (gd (by decide +kernel)))
  have g121421 : 121421 ∈ P := S1 121421 (by norm_num) (by norm_num) (hnz (by norm_num)) 1522229335747 g1522229335747 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 121421 g121421 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1901 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1901) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1901) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g1171910075673564673 : 1171910075673564673 ∈ P := S2 1171910075673564673 gbp_1171910075673564673 (by norm_num) (hnz (by norm_num)) (R 1171910075673564673 (gd (by decide +kernel)))
  have g12079939 : 12079939 ∈ P := S1 12079939 (by norm_num) (by norm_num) (hnz (by norm_num)) 1171910075673564673 g1171910075673564673 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12079939 g12079939 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1907 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1907) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1907) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g977101033 : 977101033 ∈ P := S2 977101033 gbp_977101033 (by norm_num) (hnz (by norm_num)) (R 977101033 (gd (by decide +kernel)))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 977101033 g977101033 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 977101033 g977101033 13 g13 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1951 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1951) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1951) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g40248121401154887811 : 40248121401154887811 ∈ P := S2 40248121401154887811 gbp_40248121401154887811 (by norm_num) (hnz (by norm_num)) (R 40248121401154887811 (gd (by decide +kernel)))
  have g1390288661 : 1390288661 ∈ P := S1 1390288661 gbp_1390288661 (by norm_num) (hnz (by norm_num)) 40248121401154887811 g40248121401154887811 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1390288661 g1390288661 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1997 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1997) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1997) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g232930081 : 232930081 ∈ P := S2 232930081 gbp_232930081 (by norm_num) (hnz (by norm_num)) (R 232930081 (gd (by decide +kernel)))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 232930081 g232930081 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1999 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1999) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1999) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g149239540543549140033403 : 149239540543549140033403 ∈ P := S2 149239540543549140033403 gbp_149239540543549140033403 (by norm_num) (hnz (by norm_num)) (R 149239540543549140033403 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 149239540543549140033403 g149239540543549140033403 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2039 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2039) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2039) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g9541130609089 : 9541130609089 ∈ P := S2 9541130609089 gbp_9541130609089 (by norm_num) (hnz (by norm_num)) (R 9541130609089 (gd (by decide +kernel)))
  have g7512701267 : 7512701267 ∈ P := S1 7512701267 gbp_7512701267 (by norm_num) (hnz (by norm_num)) 9541130609089 g9541130609089 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 7512701267 g7512701267 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2053 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2053) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2053) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13466353763 : 13466353763 ∈ P := S2 13466353763 gbp_13466353763 (by norm_num) (hnz (by norm_num)) (R 13466353763 (gd (by decide +kernel)))
  have g2884823 : 2884823 ∈ P := S1 2884823 (by norm_num) (by norm_num) (hnz (by norm_num)) 13466353763 g13466353763 (gd (by decide +kernel))
  exact absurd (S3 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 13466353763 g13466353763 2884823 g2884823 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2063 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2063) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2063) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g122530012063067729 : 122530012063067729 ∈ P := S2 122530012063067729 gbp_122530012063067729 (by norm_num) (hnz (by norm_num)) (R 122530012063067729 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 122530012063067729 g122530012063067729 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2083 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2083) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2083) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g104616593 : 104616593 ∈ P := S2 104616593 gbp_104616593 (by norm_num) (hnz (by norm_num)) (R 104616593 (gd (by decide +kernel)))
  have g109661 : 109661 ∈ P := S1 109661 (by norm_num) (by norm_num) (hnz (by norm_num)) 104616593 g104616593 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 109661 g109661 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2087 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2087) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2087) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (gd (by decide +kernel))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (gd (by decide +kernel))
  have g2143284658318092077409348811 : 2143284658318092077409348811 ∈ P := S2 2143284658318092077409348811 gbp_2143284658318092077409348811 (by norm_num) (hnz (by norm_num)) (R 2143284658318092077409348811 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2143284658318092077409348811 g2143284658318092077409348811 13 g13 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2089 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2089) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2089) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g76106449 : 76106449 ∈ P := S2 76106449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 76106449 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 76106449 g76106449 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2131 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2131) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2131) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g18717206486633 : 18717206486633 ∈ P := S2 18717206486633 gbp_18717206486633 (by norm_num) (hnz (by norm_num)) (R 18717206486633 (gd (by decide +kernel)))
  have g881 : 881 ∈ P := S1 881 (by norm_num) (by norm_num) (hnz (by norm_num)) 18717206486633 g18717206486633 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 881 g881 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2143 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2143) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2143) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g115734859 : 115734859 ∈ P := S2 115734859 gbp_115734859 (by norm_num) (hnz (by norm_num)) (R 115734859 (gd (by decide +kernel)))
  have g42239 : 42239 ∈ P := S1 42239 (by norm_num) (by norm_num) (hnz (by norm_num)) 115734859 g115734859 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 115734859 g115734859 42239 g42239 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2179 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2179) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2179) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g243535603793 : 243535603793 ∈ P := S2 243535603793 gbp_243535603793 (by norm_num) (hnz (by norm_num)) (R 243535603793 (gd (by decide +kernel)))
  have g5798466757 : 5798466757 ∈ P := S1 5798466757 gbp_5798466757 (by norm_num) (hnz (by norm_num)) 243535603793 g243535603793 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 243535603793 g243535603793 5798466757 g5798466757 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2207 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2207) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2207) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2986866089847401 : 2986866089847401 ∈ P := S2 2986866089847401 gbp_2986866089847401 (by norm_num) (hnz (by norm_num)) (R 2986866089847401 (gd (by decide +kernel)))
  have g44969833 : 44969833 ∈ P := S2 44969833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44969833 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 44969833 g44969833 2986866089847401 g2986866089847401 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2287 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2287) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2287) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g140623057 : 140623057 ∈ P := S2 140623057 gbp_140623057 (by norm_num) (hnz (by norm_num)) (R 140623057 (gd (by decide +kernel)))
  have g3057023 : 3057023 ∈ P := S1 3057023 (by norm_num) (by norm_num) (hnz (by norm_num)) 140623057 g140623057 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 3057023 g3057023 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2311 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2311) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2311) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2294473067658889427 : 2294473067658889427 ∈ P := S2 2294473067658889427 gbp_2294473067658889427 (by norm_num) (hnz (by norm_num)) (R 2294473067658889427 (gd (by decide +kernel)))
  have g257214817 : 257214817 ∈ P := S1 257214817 gbp_257214817 (by norm_num) (hnz (by norm_num)) 2294473067658889427 g2294473067658889427 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 257214817 g257214817 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2371 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2371) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2371) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g60538279723351490656499 : 60538279723351490656499 ∈ P := S2 60538279723351490656499 gbp_60538279723351490656499 (by norm_num) (hnz (by norm_num)) (R 60538279723351490656499 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 60538279723351490656499 g60538279723351490656499 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2389 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2389) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2389) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1222886099 : 1222886099 ∈ P := S2 1222886099 gbp_1222886099 (by norm_num) (hnz (by norm_num)) (R 1222886099 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1222886099 g1222886099 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2411 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2411) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2411) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g74878248587 : 74878248587 ∈ P := S2 74878248587 gbp_74878248587 (by norm_num) (hnz (by norm_num)) (R 74878248587 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 74878248587 g74878248587 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2417 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2417) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2417) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g11043040569992611 : 11043040569992611 ∈ P := S2 11043040569992611 gbp_11043040569992611 (by norm_num) (hnz (by norm_num)) (R 11043040569992611 (gd (by decide +kernel)))
  have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 11043040569992611 g11043040569992611 (gd (by decide +kernel))
  exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 11043040569992611 g11043040569992611 61 g61 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2423 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2423) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2423) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g18035401300978211 : 18035401300978211 ∈ P := S2 18035401300978211 gbp_18035401300978211 (by norm_num) (hnz (by norm_num)) (R 18035401300978211 (gd (by decide +kernel)))
  have g166994456490539 : 166994456490539 ∈ P := S1 166994456490539 gbp_166994456490539 (by norm_num) (hnz (by norm_num)) 18035401300978211 g18035401300978211 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 166994456490539 g166994456490539 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2437 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2437) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2437) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g90388442024017 : 90388442024017 ∈ P := S2 90388442024017 gbp_90388442024017 (by norm_num) (hnz (by norm_num)) (R 90388442024017 (gd (by decide +kernel)))
  have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 90388442024017 g90388442024017 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2473 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2473) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2473) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g277470601 : 277470601 ∈ P := S2 277470601 gbp_277470601 (by norm_num) (hnz (by norm_num)) (R 277470601 (gd (by decide +kernel)))
  have g138735301 : 138735301 ∈ P := S1 138735301 gbp_138735301 (by norm_num) (hnz (by norm_num)) 277470601 g277470601 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 138735301 g138735301 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2521 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2521) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2521) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2430448959483187 : 2430448959483187 ∈ P := S2 2430448959483187 gbp_2430448959483187 (by norm_num) (hnz (by norm_num)) (R 2430448959483187 (gd (by decide +kernel)))
  have g5573809993 : 5573809993 ∈ P := S2 5573809993 gbp_5573809993 (by norm_num) (hnz (by norm_num)) (R 5573809993 (gd (by decide +kernel)))
  exact absurd (S3 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 5573809993 g5573809993 2430448959483187 g2430448959483187 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2531 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2531) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2531) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g491560697 : 491560697 ∈ P := S2 491560697 gbp_491560697 (by norm_num) (hnz (by norm_num)) (R 491560697 (gd (by decide +kernel)))
  have g36107 : 36107 ∈ P := S1 36107 (by norm_num) (by norm_num) (hnz (by norm_num)) 491560697 g491560697 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 36107 g36107 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2557 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2557) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2557) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2200518343112291 : 2200518343112291 ∈ P := S2 2200518343112291 gbp_2200518343112291 (by norm_num) (hnz (by norm_num)) (R 2200518343112291 (gd (by decide +kernel)))
  have g155612167241 : 155612167241 ∈ P := S2 155612167241 gbp_155612167241 (by norm_num) (hnz (by norm_num)) (R 155612167241 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 155612167241 g155612167241 2200518343112291 g2200518343112291 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2591 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2591) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2591) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g20946695947 : 20946695947 ∈ P := S2 20946695947 gbp_20946695947 (by norm_num) (hnz (by norm_num)) (R 20946695947 (gd (by decide +kernel)))
  have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 20946695947 g20946695947 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2621 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2621) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2621) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g43604081609419 : 43604081609419 ∈ P := S2 43604081609419 gbp_43604081609419 (by norm_num) (hnz (by norm_num)) (R 43604081609419 (gd (by decide +kernel)))
  have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 43604081609419 g43604081609419 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 43604081609419 g43604081609419 389 g389 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2633 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2633) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2633) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g215884937 : 215884937 ∈ P := S2 215884937 gbp_215884937 (by norm_num) (hnz (by norm_num)) (R 215884937 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 215884937 g215884937 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2659 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2659) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2659) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g56912491481 : 56912491481 ∈ P := S2 56912491481 gbp_56912491481 (by norm_num) (hnz (by norm_num)) (R 56912491481 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 56912491481 g56912491481 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2663 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2663) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2663) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g135065727810019 : 135065727810019 ∈ P := S2 135065727810019 gbp_135065727810019 (by norm_num) (hnz (by norm_num)) (R 135065727810019 (gd (by decide +kernel)))
  have g4861 : 4861 ∈ P := S1 4861 (by norm_num) (by norm_num) (hnz (by norm_num)) 135065727810019 g135065727810019 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 4861 g4861 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2671 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2671) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2671) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g55972003226627 : 55972003226627 ∈ P := S2 55972003226627 gbp_55972003226627 (by norm_num) (hnz (by norm_num)) (R 55972003226627 (gd (by decide +kernel)))
  have g569 : 569 ∈ P := S1 569 (by norm_num) (by norm_num) (hnz (by norm_num)) 55972003226627 g55972003226627 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 569 g569 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2677 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2677) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2677) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g98771333443337 : 98771333443337 ∈ P := S2 98771333443337 gbp_98771333443337 (by norm_num) (hnz (by norm_num)) (R 98771333443337 (gd (by decide +kernel)))
  have g16461888907223 : 16461888907223 ∈ P := S1 16461888907223 gbp_16461888907223 (by norm_num) (hnz (by norm_num)) 98771333443337 g98771333443337 (gd (by decide +kernel))
  have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 16461888907223 g16461888907223 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 109 g109 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2683 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2683) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2683) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g435024462708259 : 435024462708259 ∈ P := S2 435024462708259 gbp_435024462708259 (by norm_num) (hnz (by norm_num)) (R 435024462708259 (gd (by decide +kernel)))
  have g250398288859 : 250398288859 ∈ P := S2 250398288859 gbp_250398288859 (by norm_num) (hnz (by norm_num)) (R 250398288859 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 250398288859 g250398288859 435024462708259 g435024462708259 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2687 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2687) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2687) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g24273514517851107259627489 : 24273514517851107259627489 ∈ P := S2 24273514517851107259627489 gbp_24273514517851107259627489 (by norm_num) (hnz (by norm_num)) (R 24273514517851107259627489 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 24273514517851107259627489 g24273514517851107259627489 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2713 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2713) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2713) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g24613155461651 : 24613155461651 ∈ P := S2 24613155461651 gbp_24613155461651 (by norm_num) (hnz (by norm_num)) (R 24613155461651 (gd (by decide +kernel)))
  have g1865839 : 1865839 ∈ P := S1 1865839 (by norm_num) (by norm_num) (hnz (by norm_num)) 24613155461651 g24613155461651 (gd (by decide +kernel))
  have g1099289 : 1099289 ∈ P := S1 1099289 (by norm_num) (by norm_num) (hnz (by norm_num)) 24613155461651 g24613155461651 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1099289 g1099289 1865839 g1865839 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2729 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2729) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2729) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g356573483576567539 : 356573483576567539 ∈ P := S2 356573483576567539 gbp_356573483576567539 (by norm_num) (hnz (by norm_num)) (R 356573483576567539 (gd (by decide +kernel)))
  exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 356573483576567539 g356573483576567539 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2749 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2749) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2749) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g3566955543654474898601 : 3566955543654474898601 ∈ P := S2 3566955543654474898601 gbp_3566955543654474898601 (by norm_num) (hnz (by norm_num)) (R 3566955543654474898601 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 3566955543654474898601 g3566955543654474898601 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2777 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2777) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2777) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g159394272162739049 : 159394272162739049 ∈ P := S2 159394272162739049 gbp_159394272162739049 (by norm_num) (hnz (by norm_num)) (R 159394272162739049 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 159394272162739049 g159394272162739049 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2797 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2797) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2797) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g19182338609193979 : 19182338609193979 ∈ P := S2 19182338609193979 gbp_19182338609193979 (by norm_num) (hnz (by norm_num)) (R 19182338609193979 (gd (by decide +kernel)))
  have g3527 : 3527 ∈ P := S1 3527 (by norm_num) (by norm_num) (hnz (by norm_num)) 19182338609193979 g19182338609193979 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3527 g3527 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2833 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2833) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2833) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g11455360153 : 11455360153 ∈ P := S2 11455360153 gbp_11455360153 (by norm_num) (hnz (by norm_num)) (R 11455360153 (gd (by decide +kernel)))
  have g818240011 : 818240011 ∈ P := S1 818240011 gbp_818240011 (by norm_num) (hnz (by norm_num)) 11455360153 g11455360153 (gd (by decide +kernel))
  have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 818240011 g818240011 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 89 g89 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2879 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2879) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2879) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g130384153 : 130384153 ∈ P := S2 130384153 gbp_130384153 (by norm_num) (hnz (by norm_num)) (R 130384153 (gd (by decide +kernel)))
  have g17749 : 17749 ∈ P := S1 17749 (by norm_num) (by norm_num) (hnz (by norm_num)) 130384153 g130384153 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 17749 g17749 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2971 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2971) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2971) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2632632811 : 2632632811 ∈ P := S2 2632632811 gbp_2632632811 (by norm_num) (hnz (by norm_num)) (R 2632632811 (gd (by decide +kernel)))
  have g658158203 : 658158203 ∈ P := S1 658158203 gbp_658158203 (by norm_num) (hnz (by norm_num)) 2632632811 g2632632811 (gd (by decide +kernel))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 658158203 g658158203 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2999 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2999) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2999) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10630249234531161631644616499 : 10630249234531161631644616499 ∈ P := S2 10630249234531161631644616499 gbp_10630249234531161631644616499 (by norm_num) (hnz (by norm_num)) (R 10630249234531161631644616499 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 10630249234531161631644616499 g10630249234531161631644616499 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3001 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3001) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3001) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g46935641 : 46935641 ∈ P := S2 46935641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 46935641 (gd (by decide +kernel)))
  have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 46935641 g46935641 (gd (by decide +kernel))
  have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3019 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3019) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3019) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g44999834993257 : 44999834993257 ∈ P := S2 44999834993257 gbp_44999834993257 (by norm_num) (hnz (by norm_num)) (R 44999834993257 (gd (by decide +kernel)))
  have g277 : 277 ∈ P := S1 277 (by norm_num) (by norm_num) (hnz (by norm_num)) 44999834993257 g44999834993257 (gd (by decide +kernel))
  have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 277 g277 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 139 g139 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3049 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3049) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3049) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g42246252507441315337 : 42246252507441315337 ∈ P := S2 42246252507441315337 gbp_42246252507441315337 (by norm_num) (hnz (by norm_num)) (R 42246252507441315337 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 42246252507441315337 g42246252507441315337 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3083 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3083) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3083) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g25201499013751889 : 25201499013751889 ∈ P := S2 25201499013751889 gbp_25201499013751889 (by norm_num) (hnz (by norm_num)) (R 25201499013751889 (gd (by decide +kernel)))
  exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 25201499013751889 g25201499013751889 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3109 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3109) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3109) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g127647692666371 : 127647692666371 ∈ P := S2 127647692666371 gbp_127647692666371 (by norm_num) (hnz (by norm_num)) (R 127647692666371 (gd (by decide +kernel)))
  have g191089360279 : 191089360279 ∈ P := S1 191089360279 gbp_191089360279 (by norm_num) (hnz (by norm_num)) 127647692666371 g127647692666371 (gd (by decide +kernel))
  have g167 : 167 ∈ P := S1 167 (by norm_num) (by norm_num) (hnz (by norm_num)) 127647692666371 g127647692666371 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 167 g167 191089360279 g191089360279 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3163 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3163) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3163) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1800986897 : 1800986897 ∈ P := S2 1800986897 gbp_1800986897 (by norm_num) (hnz (by norm_num)) (R 1800986897 (gd (by decide +kernel)))
  have g300164483 : 300164483 ∈ P := S1 300164483 gbp_300164483 (by norm_num) (hnz (by norm_num)) 1800986897 g1800986897 (gd (by decide +kernel))
  have g14029 : 14029 ∈ P := S1 14029 (by norm_num) (by norm_num) (hnz (by norm_num)) 300164483 g300164483 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 14029 g14029 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3187 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3187) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3187) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g140961011 : 140961011 ∈ P := S2 140961011 gbp_140961011 (by norm_num) (hnz (by norm_num)) (R 140961011 (gd (by decide +kernel)))
  have g84509 : 84509 ∈ P := S1 84509 (by norm_num) (by norm_num) (hnz (by norm_num)) 140961011 g140961011 (gd (by decide +kernel))
  have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 140961011 g140961011 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 139 g139 84509 g84509 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3251 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3251) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3251) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g303636899 : 303636899 ∈ P := S2 303636899 gbp_303636899 (by norm_num) (hnz (by norm_num)) (R 303636899 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 303636899 g303636899 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3257 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3257) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3257) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g5967000268841 : 5967000268841 ∈ P := S2 5967000268841 gbp_5967000268841 (by norm_num) (hnz (by norm_num)) (R 5967000268841 (gd (by decide +kernel)))
  have g20809 : 20809 ∈ P := S1 20809 (by norm_num) (by norm_num) (hnz (by norm_num)) 5967000268841 g5967000268841 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 20809 g20809 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3259 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3259) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3259) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6413534889097489 : 6413534889097489 ∈ P := S2 6413534889097489 gbp_6413534889097489 (by norm_num) (hnz (by norm_num)) (R 6413534889097489 (gd (by decide +kernel)))
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 6413534889097489 g6413534889097489 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 6413534889097489 g6413534889097489 41 g41 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3271 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3271) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3271) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g16343351415278579 : 16343351415278579 ∈ P := S2 16343351415278579 gbp_16343351415278579 (by norm_num) (hnz (by norm_num)) (R 16343351415278579 (gd (by decide +kernel)))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 16343351415278579 g16343351415278579 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3319 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3319) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3319) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1421083914337152785803 : 1421083914337152785803 ∈ P := S2 1421083914337152785803 gbp_1421083914337152785803 (by norm_num) (hnz (by norm_num)) (R 1421083914337152785803 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1421083914337152785803 g1421083914337152785803 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3343 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3343) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3343) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g834307696081 : 834307696081 ∈ P := S2 834307696081 gbp_834307696081 (by norm_num) (hnz (by norm_num)) (R 834307696081 (gd (by decide +kernel)))
  have g8111 : 8111 ∈ P := S1 8111 (by norm_num) (by norm_num) (hnz (by norm_num)) 834307696081 g834307696081 (gd (by decide +kernel))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 8111 g8111 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3463 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3463) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3463) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g25639297067 : 25639297067 ∈ P := S2 25639297067 gbp_25639297067 (by norm_num) (hnz (by norm_num)) (R 25639297067 (gd (by decide +kernel)))
  have g269 : 269 ∈ P := S1 269 (by norm_num) (by norm_num) (hnz (by norm_num)) 25639297067 g25639297067 (gd (by decide +kernel))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 25639297067 g25639297067 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 269 g269 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3499 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3499) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3499) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6349672641329 : 6349672641329 ∈ P := S2 6349672641329 gbp_6349672641329 (by norm_num) (hnz (by norm_num)) (R 6349672641329 (gd (by decide +kernel)))
  have g503269084739 : 503269084739 ∈ P := S2 503269084739 gbp_503269084739 (by norm_num) (hnz (by norm_num)) (R 503269084739 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 503269084739 g503269084739 6349672641329 g6349672641329 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3527 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3527) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3527) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10560076335099259 : 10560076335099259 ∈ P := S2 10560076335099259 gbp_10560076335099259 (by norm_num) (hnz (by norm_num)) (R 10560076335099259 (gd (by decide +kernel)))
  have g10115300083529 : 10115300083529 ∈ P := S2 10115300083529 gbp_10115300083529 (by norm_num) (hnz (by norm_num)) (R 10115300083529 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 10115300083529 g10115300083529 10560076335099259 g10560076335099259 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3541 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3541) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3541) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g569572831523 : 569572831523 ∈ P := S2 569572831523 gbp_569572831523 (by norm_num) (hnz (by norm_num)) (R 569572831523 (gd (by decide +kernel)))
  have g47464402627 : 47464402627 ∈ P := S1 47464402627 gbp_47464402627 (by norm_num) (hnz (by norm_num)) 569572831523 g569572831523 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 47464402627 g47464402627 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3557 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3557) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3557) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5272503459827 : 5272503459827 ∈ P := S2 5272503459827 gbp_5272503459827 (by norm_num) (hnz (by norm_num)) (R 5272503459827 (gd (by decide +kernel)))
  have g468954881 : 468954881 ∈ P := S2 468954881 gbp_468954881 (by norm_num) (hnz (by norm_num)) (R 468954881 (gd (by decide +kernel)))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 468954881 g468954881 5272503459827 g5272503459827 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3559 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3559) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3559) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g913672095314742083 : 913672095314742083 ∈ P := S2 913672095314742083 gbp_913672095314742083 (by norm_num) (hnz (by norm_num)) (R 913672095314742083 (gd (by decide +kernel)))
  have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 913672095314742083 g913672095314742083 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3607 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3607) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3607) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g157400574230808205685033 : 157400574230808205685033 ∈ P := S2 157400574230808205685033 gbp_157400574230808205685033 (by norm_num) (hnz (by norm_num)) (R 157400574230808205685033 (gd (by decide +kernel)))
  have g215862943 : 215862943 ∈ P := S1 215862943 gbp_215862943 (by norm_num) (hnz (by norm_num)) 157400574230808205685033 g157400574230808205685033 (gd (by decide +kernel))
  have g467640337 : 467640337 ∈ P := S2 467640337 gbp_467640337 (by norm_num) (hnz (by norm_num)) (R 467640337 (gd (by decide +kernel)))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 467640337 g467640337 215862943 g215862943 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

theorem gbc_0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hodd : m % 2 = 1) (q : ℕ) (hs : q ∈ ([431, 463, 491, 521, 547, 563, 571, 601, 643, 691, 709, 733] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_431 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_463 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_491 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_521 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_547 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_563 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_571 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_601 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_643 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_691 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_709 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_733 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))

theorem gbc_1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hodd : m % 2 = 1) (q : ℕ) (hs : q ∈ ([757, 761, 811, 829, 839, 863, 907, 953, 983, 1019, 1033, 1051] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_757 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_761 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_811 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_829 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_839 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_863 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_907 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_953 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_983 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1019 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1033 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1051 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))

theorem gbc_2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hodd : m % 2 = 1) (q : ℕ) (hs : q ∈ ([1069, 1087, 1091, 1109, 1117, 1129, 1163, 1187, 1213, 1231, 1297, 1301] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_1069 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1087 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1091 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1109 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1117 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1129 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1163 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1187 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1213 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1231 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1297 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1301 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))

theorem gbc_3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hodd : m % 2 = 1) (q : ℕ) (hs : q ∈ ([1303, 1321, 1373, 1381, 1423, 1429, 1447, 1453, 1471, 1489, 1543, 1549] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_1303 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1321 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1373 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1381 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1423 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1429 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1447 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1453 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1471 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1489 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1543 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1549 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))

theorem gbc_4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hodd : m % 2 = 1) (q : ℕ) (hs : q ∈ ([1553, 1619, 1637, 1657, 1663, 1723, 1747, 1783, 1811, 1831, 1847, 1861] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_1553 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1619 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1637 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1657 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1663 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1723 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1747 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1783 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1811 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1831 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1847 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1861 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))

theorem gbc_5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hodd : m % 2 = 1) (q : ℕ) (hs : q ∈ ([1867, 1877, 1879, 1901, 1907, 1951, 1997, 1999, 2039, 2053, 2063, 2083] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_1867 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1877 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1879 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1901 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1907 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1951 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1997 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1999 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2039 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2053 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2063 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2083 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))

theorem gbc_6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hodd : m % 2 = 1) (q : ℕ) (hs : q ∈ ([2087, 2089, 2131, 2143, 2179, 2207, 2287, 2311, 2371, 2389, 2411, 2417] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_2087 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2089 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2131 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2143 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2179 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2207 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2287 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2311 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2371 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2389 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2411 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2417 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))

theorem gbc_7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hodd : m % 2 = 1) (q : ℕ) (hs : q ∈ ([2423, 2437, 2473, 2521, 2531, 2557, 2591, 2621, 2633, 2659, 2663, 2671] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_2423 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2437 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2473 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2521 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2531 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2557 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2591 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2621 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2633 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2659 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2663 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2671 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))

theorem gbc_8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hodd : m % 2 = 1) (q : ℕ) (hs : q ∈ ([2677, 2683, 2687, 2713, 2729, 2749, 2777, 2797, 2833, 2879, 2971, 2999] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_2677 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2683 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2687 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2713 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2729 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2749 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2777 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2797 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2833 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2879 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2971 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2999 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))

theorem gbc_9 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hodd : m % 2 = 1) (q : ℕ) (hs : q ∈ ([3001, 3019, 3049, 3083, 3109, 3163, 3187, 3251, 3257, 3259, 3271, 3319] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_3001 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3019 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3049 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3083 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3109 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3163 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3187 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3251 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3257 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3259 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3271 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3319 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))

theorem gbc_10 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hodd : m % 2 = 1) (q : ℕ) (hs : q ∈ ([3343, 3463, 3499, 3527, 3541, 3557, 3559, 3607] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_3343 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3463 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3499 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3527 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3541 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3557 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3559 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3607 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))

theorem gb_killS {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hodd : m % 2 = 1) (q : ℕ) (hs : q ∈ ([431, 463, 491, 521, 547, 563, 571, 601, 643, 691, 709, 733, 757, 761, 811, 829, 839, 863, 907, 953, 983, 1019, 1033, 1051, 1069, 1087, 1091, 1109, 1117, 1129, 1163, 1187, 1213, 1231, 1297, 1301, 1303, 1321, 1373, 1381, 1423, 1429, 1447, 1453, 1471, 1489, 1543, 1549, 1553, 1619, 1637, 1657, 1663, 1723, 1747, 1783, 1811, 1831, 1847, 1861, 1867, 1877, 1879, 1901, 1907, 1951, 1997, 1999, 2039, 2053, 2063, 2083, 2087, 2089, 2131, 2143, 2179, 2207, 2287, 2311, 2371, 2389, 2411, 2417, 2423, 2437, 2473, 2521, 2531, 2557, 2591, 2621, 2633, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2749, 2777, 2797, 2833, 2879, 2971, 2999, 3001, 3019, 3049, 3083, 3109, 3163, 3187, 3251, 3257, 3259, 3271, 3319, 3343, 3463, 3499, 3527, 3541, 3557, 3559, 3607] : List ℕ)) (hqa : q ∣ m) : False := by
  have hs' : q ∈ ([431, 463, 491, 521, 547, 563, 571, 601, 643, 691, 709, 733] : List ℕ) ++ ([757, 761, 811, 829, 839, 863, 907, 953, 983, 1019, 1033, 1051] : List ℕ) ++ ([1069, 1087, 1091, 1109, 1117, 1129, 1163, 1187, 1213, 1231, 1297, 1301] : List ℕ) ++ ([1303, 1321, 1373, 1381, 1423, 1429, 1447, 1453, 1471, 1489, 1543, 1549] : List ℕ) ++ ([1553, 1619, 1637, 1657, 1663, 1723, 1747, 1783, 1811, 1831, 1847, 1861] : List ℕ) ++ ([1867, 1877, 1879, 1901, 1907, 1951, 1997, 1999, 2039, 2053, 2063, 2083] : List ℕ) ++ ([2087, 2089, 2131, 2143, 2179, 2207, 2287, 2311, 2371, 2389, 2411, 2417] : List ℕ) ++ ([2423, 2437, 2473, 2521, 2531, 2557, 2591, 2621, 2633, 2659, 2663, 2671] : List ℕ) ++ ([2677, 2683, 2687, 2713, 2729, 2749, 2777, 2797, 2833, 2879, 2971, 2999] : List ℕ) ++ ([3001, 3019, 3049, 3083, 3109, 3163, 3187, 3251, 3257, 3259, 3271, 3319] : List ℕ) ++ ([3343, 3463, 3499, 3527, 3541, 3557, 3559, 3607] : List ℕ) := hs
  simp only [List.mem_append] at hs'
  rcases hs' with (((((((((c0 | c1) | c2) | c3) | c4) | c5) | c6) | c7) | c8) | c9) | c10
  · exact gbc_0 hP hzP E hodd q c0 hqa
  · exact gbc_1 hP hzP E hodd q c1 hqa
  · exact gbc_2 hP hzP E hodd q c2 hqa
  · exact gbc_3 hP hzP E hodd q c3 hqa
  · exact gbc_4 hP hzP E hodd q c4 hqa
  · exact gbc_5 hP hzP E hodd q c5 hqa
  · exact gbc_6 hP hzP E hodd q c6 hqa
  · exact gbc_7 hP hzP E hodd q c7 hqa
  · exact gbc_8 hP hzP E hodd q c8 hqa
  · exact gbc_9 hP hzP E hodd q c9 hqa
  · exact gbc_10 hP hzP E hodd q c10 hqa

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨A1 + A2, fun n h hiff he hodd hlo h357 hb hdv hl hx hcard => ?_⟩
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
  rw [he, ha] at E
  have hSKR : ∀ q ∈ ([401, 409, 431, 457, 463, 487, 491, 503, 521, 547, 563, 571, 593, 601, 613, 619, 643, 691, 701, 709, 733, 739, 757, 761, 811, 827, 829, 839, 857, 863, 907, 953, 983, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1109, 1117, 1123, 1129, 1163, 1187, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1423, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1543, 1549, 1553, 1583, 1597, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2557, 2591, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613] : List ℕ), q ∈ ([431, 463, 491, 521, 547, 563, 571, 601, 643, 691, 709, 733, 757, 761, 811, 829, 839, 863, 907, 953, 983, 1019, 1033, 1051, 1069, 1087, 1091, 1109, 1117, 1129, 1163, 1187, 1213, 1231, 1297, 1301, 1303, 1321, 1373, 1381, 1423, 1429, 1447, 1453, 1471, 1489, 1543, 1549, 1553, 1619, 1637, 1657, 1663, 1723, 1747, 1783, 1811, 1831, 1847, 1861, 1867, 1877, 1879, 1901, 1907, 1951, 1997, 1999, 2039, 2053, 2063, 2083, 2087, 2089, 2131, 2143, 2179, 2207, 2287, 2311, 2371, 2389, 2411, 2417, 2423, 2437, 2473, 2521, 2531, 2557, 2591, 2621, 2633, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2749, 2777, 2797, 2833, 2879, 2971, 2999, 3001, 3019, 3049, 3083, 3109, 3163, 3187, 3251, 3257, 3259, 3271, 3319, 3343, 3463, 3499, 3527, 3541, 3557, 3559, 3607] : List ℕ) ∨ q ∈ ([401, 409, 457, 487, 503, 593, 613, 619, 701, 739, 827, 857, 1031, 1061, 1063, 1123, 1217, 1259, 1291, 1433, 1459, 1583, 1597, 1607, 1693, 1697, 1709, 1741, 1753, 1777, 1787, 1801, 1873, 1913, 1931, 1993, 2003, 2011, 2111, 2113, 2137, 2161, 2213, 2267, 2281, 2297, 2309, 2351, 2459, 2467, 2539, 2617, 2657, 2731, 2789, 2791, 2801, 2803, 2843, 2857, 2861, 2887, 2897, 2909, 2917, 2963, 3011, 3023, 3041, 3079, 3119, 3181, 3229, 3299, 3301, 3313, 3359, 3391, 3433, 3461, 3467, 3469, 3517, 3529, 3539, 3571, 3613] : List ℕ) := by decide +kernel
  have hK : ∀ q, q.Prime → 401 ≤ q → q ≤ 3613 → q ∉ ([401, 409, 457, 487, 503, 593, 613, 619, 701, 739, 827, 857, 1031, 1061, 1063, 1123, 1217, 1259, 1291, 1433, 1459, 1583, 1597, 1607, 1693, 1697, 1709, 1741, 1753, 1777, 1787, 1801, 1873, 1913, 1931, 1993, 2003, 2011, 2111, 2113, 2137, 2161, 2213, 2267, 2281, 2297, 2309, 2351, 2459, 2467, 2539, 2617, 2657, 2731, 2789, 2791, 2801, 2803, 2843, 2857, 2861, 2887, 2897, 2909, 2917, 2963, 3011, 3023, 3041, 3079, 3119, 3181, 3229, 3299, 3301, 3313, 3359, 3391, 3433, 3461, 3467, 3469, 3517, 3529, 3539, 3571, 3613] : List ℕ) → ¬ q ∣ padicValNat 2 n := by
    intro q hq hlo' hX hR hqa
    by_cases hk : q ∈ ([431, 463, 491, 521, 547, 563, 571, 601, 643, 691, 709, 733, 757, 761, 811, 829, 839, 863, 907, 953, 983, 1019, 1033, 1051, 1069, 1087, 1091, 1109, 1117, 1129, 1163, 1187, 1213, 1231, 1297, 1301, 1303, 1321, 1373, 1381, 1423, 1429, 1447, 1453, 1471, 1489, 1543, 1549, 1553, 1619, 1637, 1657, 1663, 1723, 1747, 1783, 1811, 1831, 1847, 1861, 1867, 1877, 1879, 1901, 1907, 1951, 1997, 1999, 2039, 2053, 2063, 2083, 2087, 2089, 2131, 2143, 2179, 2207, 2287, 2311, 2371, 2389, 2411, 2417, 2423, 2437, 2473, 2521, 2531, 2557, 2591, 2621, 2633, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2749, 2777, 2797, 2833, 2879, 2971, 2999, 3001, 3019, 3049, 3083, 3109, 3163, 3187, 3251, 3257, 3259, 3271, 3319, 3343, 3463, 3499, 3527, 3541, 3557, 3559, 3607] : List ℕ)
    · exact gb_killS hP h3P E hodd q hk hqa
    · exact hl q hq hlo' hX (fun hs => (hSKR q hs).elim hk hR) hqa
  by_cases hy : ∃ q, q.Prime ∧ 401 ≤ q ∧ q ≤ 2267 ∧ q ∣ padicValNat 2 n
  · have := h1 n h hiff he hodd hlo h357 hb hdv hK hy hcard
    omega
  · obtain ⟨q, hq, h7, hX, hd⟩ := hx
    have hgt : 2267 < q := by
      by_contra hc
      exact hy ⟨q, hq, h7, by omega, hd⟩
    have := h2 n h hiff he hodd hlo h357 hb hdv hK
      (fun q hq h7 hX hd => hy ⟨q, hq, h7, hX, hd⟩) ⟨q, hq, hgt, hX, hd⟩ hcard
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
