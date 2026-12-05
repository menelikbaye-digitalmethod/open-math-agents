import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1 (3 is the only repeated odd prime of n, its exponent is 11, a = padicValNat 2 n is odd, the parent's conditions, and every prime factor of a other than 3 exceeds 3793) by extending the prime sieve on a
-- from 3793 to 5200: of the 165 primes q in (3793, 5200], 139 are shown not to divide a.
--
-- Notation as in the parent files: P = the simple odd primes of n, balance equation
--   (2^a + 1)(1 + 3^11) prod_P (p + 1) = 2^(a+1) 3^11 prod_P p.
--
-- PROVED BELOW, no hypothesis needed:
--   kill lemmas, one for each of the 139 primes q: the chain starts at a prime r of 2^q + 1 (q odd, a odd multiple of q),
--     taken from the known factorizations (factordb) and re-checked by divisibility in Lean (kernel arithmetic),
--     or at the forced primes of the kernel; odd primes other than the repeated one of p + 1 for a simple p are
--     simple again; each chain ends in a square dividing some p + 1 or 2^a + 1 (45), a prime with two
--     sources (94), or the 5-adic budget (0).  Primes below 10^8 are checked by norm_num, larger ones by a
--     Lucas (Pratt) certificate (gb_lucas_cert, from Mathlib lucas_primality).
--   gb_v<i>, gb_cov: kernel computations that every prime in (3793, 5200] is killed or in R (trial division by
--     2..73 rules out composite numbers).
--
-- R = the 26 primes in (3793, 5200] left open: 3847, 3911, 3931, 4021, 4057, 4153, 4219, 4231, 4289, 4337, 4339, 4519, 4549, 4597, 4691, 4871, 4909, 4937, 4969, 5003, 5009, 5023, 5077, 5087, 5119, 5179.
-- H1 (OPEN): the parent conditions, every prime factor of a other than 3 up to 5200 lies in R, and one does.
-- H2 (OPEN): the parent conditions with the bound raised: every prime factor of a other than 3 exceeds 5200.
-- Both keep all parent conditions. No known unitary perfect number satisfies them.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

-- H1: a prime of R divides a.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 →
    (padicValNat 2 n % 6 = 3 ∨ padicValNat 2 n % 18 = 9) →
    ¬ 5 ∣ padicValNat 2 n →
    ¬ 7 ∣ padicValNat 2 n →
    ¬ 11 ∣ padicValNat 2 n →
    ¬ 13 ∣ padicValNat 2 n →
    3 * 409 ≤ padicValNat 2 n →
    (9 ∣ padicValNat 2 n → 9 * 409 ≤ padicValNat 2 n) →
    (∀ q, q.Prime → q ∣ padicValNat 2 n → q ≠ 3 → 409 ≤ q) →
    (∀ q, q.Prime → q ∣ padicValNat 2 n → q ≠ 3 → 3793 < q) →
    (∀ q, q.Prime → q ∣ padicValNat 2 n → q ≠ 3 → q ≤ 5200 → q ∈ ([3847, 3911, 3931, 4021, 4057, 4153, 4219, 4231, 4289, 4337, 4339, 4519, 4549, 4597, 4691, 4871, 4909, 4937, 4969, 5003, 5009, 5023, 5077, 5087, 5119, 5179] : List ℕ)) →
    (∃ q, q.Prime ∧ q ∣ padicValNat 2 n ∧ q ≠ 3 ∧ q ≤ 5200) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 7) →
    padicValNat 2 n ≤ A

-- H2: the parent family with the sieve bound raised to 5200.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 →
    (padicValNat 2 n % 6 = 3 ∨ padicValNat 2 n % 18 = 9) →
    ¬ 5 ∣ padicValNat 2 n →
    ¬ 7 ∣ padicValNat 2 n →
    ¬ 11 ∣ padicValNat 2 n →
    ¬ 13 ∣ padicValNat 2 n →
    3 * 409 ≤ padicValNat 2 n →
    (9 ∣ padicValNat 2 n → 9 * 409 ≤ padicValNat 2 n) →
    (∀ q, q.Prime → q ∣ padicValNat 2 n → q ≠ 3 → 409 ≤ q) →
    (∀ q, q.Prime → q ∣ padicValNat 2 n → q ≠ 3 → 5200 < q) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 7) →
    padicValNat 2 n ≤ A

theorem gb_oddmul {m d : ℕ} (hm : m % 2 = 1) (hd1 : d % 2 = 1) (hd : d ∣ m) :
    m % (2 * d) = d := by
  obtain ⟨t, rfl⟩ := hd
  have ht : t % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · rw [Nat.mul_mod, h0] at hm; simp at hm
    · exact h1
  obtain ⟨s, rfl⟩ : ∃ s, t = 2 * s + 1 := ⟨t / 2, by omega⟩
  rw [show d * (2 * s + 1) = 2 * d * s + d from by ring, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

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
theorem gbp_11331505739 : Nat.Prime 11331505739 :=
  gb_lucas_cert 11331505739 2 [(2, 1), (7, 1), (73, 1), (11087579, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_82867550762433259 : Nat.Prime 82867550762433259 :=
  gb_lucas_cert 82867550762433259 3 [(2, 1), (3, 2), (107, 1), (3797, 1), (11331505739, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_11331505739 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2819623067 : Nat.Prime 2819623067 :=
  gb_lucas_cert 2819623067 5 [(2, 1), (13, 1), (19, 1), (1493, 1), (3823, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_9159375131 : Nat.Prime 9159375131 :=
  gb_lucas_cert 9159375131 6 [(2, 1), (5, 1), (197, 1), (1213, 1), (3833, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_183034289 : Nat.Prime 183034289 :=
  gb_lucas_cert 183034289 3 [(2, 4), (11439643, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_62963795417 : Nat.Prime 62963795417 :=
  gb_lucas_cert 62963795417 3 [(2, 3), (43, 1), (183034289, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_183034289 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_377782772503 : Nat.Prime 377782772503 :=
  gb_lucas_cert 377782772503 11 [(2, 1), (3, 1), (62963795417, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_62963795417 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_216934319322622710937 : Nat.Prime 216934319322622710937 :=
  gb_lucas_cert 216934319322622710937 5 [(2, 3), (3, 2), (19, 1), (109, 1), (3851, 1), (377782772503, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_377782772503 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1605000533 : Nat.Prime 1605000533 :=
  gb_lucas_cert 1605000533 2 [(2, 2), (17, 1), (23602949, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_10692502441 : Nat.Prime 10692502441 :=
  gb_lucas_cert 10692502441 7 [(2, 3), (3, 1), (5, 1), (3547, 1), (25121, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_769860175753 : Nat.Prime 769860175753 :=
  gb_lucas_cert 769860175753 5 [(2, 3), (3, 2), (10692502441, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_10692502441 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_187664764003650429629363 : Nat.Prime 187664764003650429629363 :=
  gb_lucas_cert 187664764003650429629363 5 [(2, 1), (1973, 1), (3853, 1), (16033, 1), (769860175753, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_769860175753 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_859817470697 : Nat.Prime 859817470697 :=
  gb_lucas_cert 859817470697 3 [(2, 3), (10903, 1), (9857579, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_173290653358849764593 : Nat.Prime 173290653358849764593 :=
  gb_lucas_cert 173290653358849764593 3 [(2, 4), (41, 1), (79, 1), (3889, 1), (859817470697, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_859817470697 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1753130341099 : Nat.Prime 1753130341099 :=
  gb_lucas_cert 1753130341099 3 [(2, 1), (3, 4), (67, 1), (3907, 1), (41341, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_201061457 : Nat.Prime 201061457 :=
  gb_lucas_cert 201061457 3 [(2, 4), (3187, 1), (3943, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_111607579 : Nat.Prime 111607579 :=
  gb_lucas_cert 111607579 3 [(2, 1), (3, 3), (521, 1), (3967, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_10626791737 : Nat.Prime 10626791737 :=
  gb_lucas_cert 10626791737 5 [(2, 3), (3, 1), (11, 1), (3989, 1), (10091, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_248774179 : Nat.Prime 248774179 :=
  gb_lucas_cert 248774179 3 [(2, 1), (3, 1), (43, 1), (241, 1), (4001, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_12946497867161 : Nat.Prime 12946497867161 :=
  gb_lucas_cert 12946497867161 3 [(2, 3), (5, 1), (11, 1), (13, 1), (59, 1), (1531, 1), (25057, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_53455032844993876913249 : Nat.Prime 53455032844993876913249 :=
  gb_lucas_cert 53455032844993876913249 3 [(2, 5), (4003, 1), (32233, 1), (12946497867161, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_12946497867161 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_17839485885409 : Nat.Prime 17839485885409 :=
  gb_lucas_cert 17839485885409 13 [(2, 5), (3, 1), (11, 2), (131, 1), (2917, 1), (4019, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5028119027 : Nat.Prime 5028119027 :=
  gb_lucas_cert 5028119027 5 [(2, 1), (7, 2), (51307337, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_211069654173443835689 : Nat.Prime 211069654173443835689 :=
  gb_lucas_cert 211069654173443835689 3 [(2, 3), (4051, 1), (1295293, 1), (5028119027, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_5028119027 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_165342517 : Nat.Prime 165342517 :=
  gb_lucas_cert 165342517 2 [(2, 2), (3, 1), (13778543, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1403757969331 : Nat.Prime 1403757969331 :=
  gb_lucas_cert 1403757969331 10 [(2, 1), (3, 1), (5, 1), (283, 1), (165342517, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_165342517 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_172052999269023347 : Nat.Prime 172052999269023347 :=
  gb_lucas_cert 172052999269023347 2 [(2, 1), (61283, 1), (1403757969331, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_1403757969331 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_16892851680229788301849 : Nat.Prime 16892851680229788301849 :=
  gb_lucas_cert 16892851680229788301849 11 [(2, 3), (3, 1), (4091, 1), (172052999269023347, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_172052999269023347 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_37246502627771491 : Nat.Prime 37246502627771491 :=
  gb_lucas_cert 37246502627771491 3 [(2, 1), (3, 3), (5, 1), (73, 1), (479, 1), (4093, 1), (963877, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_456011753 : Nat.Prime 456011753 :=
  gb_lucas_cert 456011753 5 [(2, 3), (7, 1), (503, 1), (16189, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_3732912210059 : Nat.Prime 3732912210059 :=
  gb_lucas_cert 3732912210059 6 [(2, 1), (4093, 1), (456011753, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_456011753 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1265281146289 : Nat.Prime 1265281146289 :=
  gb_lucas_cert 1265281146289 21 [(2, 4), (3, 2), (31, 1), (4111, 1), (68947, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_286454323 : Nat.Prime 286454323 :=
  gb_lucas_cert 286454323 2 [(2, 1), (3, 2), (7, 1), (11, 1), (31, 1), (59, 1), (113, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4192070530160467 : Nat.Prime 4192070530160467 :=
  gb_lucas_cert 4192070530160467 5 [(2, 1), (3, 2), (197, 1), (4127, 1), (286454323, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_286454323 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_15103512553 : Nat.Prime 15103512553 :=
  gb_lucas_cert 15103512553 5 [(2, 3), (3, 1), (199, 1), (1429, 1), (2213, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_6354709500402617 : Nat.Prime 6354709500402617 :=
  gb_lucas_cert 6354709500402617 3 [(2, 3), (71, 2), (4129, 1), (38163143, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1333239673 : Nat.Prime 1333239673 :=
  gb_lucas_cert 1333239673 5 [(2, 3), (3, 1), (4133, 1), (13441, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5410404940973 : Nat.Prime 5410404940973 :=
  gb_lucas_cert 5410404940973 2 [(2, 2), (19, 1), (1129, 1), (63055393, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_461122296518072569213727753 : Nat.Prime 461122296518072569213727753 :=
  gb_lucas_cert 461122296518072569213727753 3 [(2, 3), (4139, 1), (23977, 1), (107351, 1), (5410404940973, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_5410404940973 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_221552393 : Nat.Prime 221552393 :=
  gb_lucas_cert 221552393 3 [(2, 3), (4139, 1), (6691, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_21024065902780586631217 : Nat.Prime 21024065902780586631217 :=
  gb_lucas_cert 21024065902780586631217 5 [(2, 4), (3, 1), (7, 2), (11, 2), (17, 1), (1439, 1), (41231, 1), (73242041, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_196643344405182521908430405251 : Nat.Prime 196643344405182521908430405251 :=
  gb_lucas_cert 196643344405182521908430405251 14 [(2, 1), (3, 2), (5, 3), (4157, 1), (21024065902780586631217, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_21024065902780586631217 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_70251253534806467 : Nat.Prime 70251253534806467 :=
  gb_lucas_cert 70251253534806467 5 [(2, 1), (937, 1), (4159, 1), (39509, 1), (228139, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_265406549 : Nat.Prime 265406549 :=
  gb_lucas_cert 265406549 2 [(2, 2), (11, 1), (149, 1), (40483, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2838112663 : Nat.Prime 2838112663 :=
  gb_lucas_cert 2838112663 6 [(2, 1), (3, 1), (7, 1), (11, 1), (179, 1), (34319, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_813512377176339192519769546537 : Nat.Prime 813512377176339192519769546537 :=
  gb_lucas_cert 813512377176339192519769546537 5 [(2, 3), (3, 3), (4177, 1), (1197029, 1), (265406549, 1), (2838112663, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_265406549 | exact gbp_2838112663 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_667927483 : Nat.Prime 667927483 :=
  gb_lucas_cert 667927483 2 [(2, 1), (3, 1), (19, 1), (1567, 1), (3739, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_620065486298851369561 : Nat.Prime 620065486298851369561 :=
  gb_lucas_cert 620065486298851369561 17 [(2, 3), (3, 2), (5, 1), (7, 1), (4201, 1), (87691, 1), (667927483, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_667927483 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_37527016411 : Nat.Prime 37527016411 :=
  gb_lucas_cert 37527016411 12 [(2, 1), (3, 2), (5, 1), (13, 1), (173, 1), (185401, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_386895730205194667970592249 : Nat.Prime 386895730205194667970592249 :=
  gb_lucas_cert 386895730205194667970592249 17 [(2, 3), (3, 3), (13, 1), (89, 1), (1733, 1), (4211, 1), (5653, 1), (37527016411, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_37527016411 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_110503684913 : Nat.Prime 110503684913 :=
  gb_lucas_cert 110503684913 3 [(2, 4), (443, 1), (3697, 1), (4217, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_219253343 : Nat.Prime 219253343 :=
  gb_lucas_cert 219253343 5 [(2, 1), (7, 2), (11, 1), (23, 1), (37, 1), (239, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2631040117 : Nat.Prime 2631040117 :=
  gb_lucas_cert 2631040117 6 [(2, 2), (3, 1), (219253343, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_219253343 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_133562497009813 : Nat.Prime 133562497009813 :=
  gb_lucas_cert 133562497009813 2 [(2, 2), (3, 1), (13, 1), (316469, 1), (2705383, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_76243795607559716908169 : Nat.Prime 76243795607559716908169 :=
  gb_lucas_cert 76243795607559716908169 3 [(2, 3), (47, 1), (359, 1), (4229, 1), (133562497009813, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_133562497009813 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_27572276243 : Nat.Prime 27572276243 :=
  gb_lucas_cert 27572276243 5 [(2, 1), (7, 1), (4241, 1), (464383, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1150690161247661 : Nat.Prime 1150690161247661 :=
  gb_lucas_cert 1150690161247661 2 [(2, 2), (5, 1), (11, 1), (17, 1), (285301, 1), (1078409, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1104306100903744227061387 : Nat.Prime 1104306100903744227061387 :=
  gb_lucas_cert 1104306100903744227061387 3 [(2, 1), (3, 1), (11, 1), (23, 1), (149, 1), (4243, 1), (1150690161247661, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_1150690161247661 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_822117501913 : Nat.Prime 822117501913 :=
  gb_lucas_cert 822117501913 5 [(2, 3), (3, 1), (7, 1), (5573, 1), (878083, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_6992931471271979 : Nat.Prime 6992931471271979 :=
  gb_lucas_cert 6992931471271979 6 [(2, 1), (4253, 1), (822117501913, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_822117501913 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_335983993 : Nat.Prime 335983993 :=
  gb_lucas_cert 335983993 5 [(2, 3), (3, 1), (19, 1), (173, 1), (4259, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_152112995857 : Nat.Prime 152112995857 :=
  gb_lucas_cert 152112995857 15 [(2, 4), (3, 2), (173, 1), (1433, 1), (4261, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_69220088459 : Nat.Prime 69220088459 :=
  gb_lucas_cert 69220088459 6 [(2, 1), (29, 1), (4271, 1), (279431, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1324684819 : Nat.Prime 1324684819 :=
  gb_lucas_cert 1324684819 3 [(2, 1), (3, 2), (4271, 1), (17231, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1329236849491 : Nat.Prime 1329236849491 :=
  gb_lucas_cert 1329236849491 10 [(2, 1), (3, 1), (5, 1), (11, 1), (4273, 1), (942661, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_682359779 : Nat.Prime 682359779 :=
  gb_lucas_cert 682359779 2 [(2, 1), (1667, 1), (204667, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_37193678228979011 : Nat.Prime 37193678228979011 :=
  gb_lucas_cert 37193678228979011 6 [(2, 1), (5, 1), (811, 1), (3581, 1), (4283, 1), (299017, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2232366719251 : Nat.Prime 2232366719251 :=
  gb_lucas_cert 2232366719251 10 [(2, 1), (3, 1), (5, 3), (823, 1), (3616633, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_517993908801563539 : Nat.Prime 517993908801563539 :=
  gb_lucas_cert 517993908801563539 3 [(2, 1), (3, 3), (4297, 1), (2232366719251, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_2232366719251 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_273431597 : Nat.Prime 273431597 :=
  gb_lucas_cert 273431597 2 [(2, 2), (68357899, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2349871144619 : Nat.Prime 2349871144619 :=
  gb_lucas_cert 2349871144619 6 [(2, 1), (4297, 1), (273431597, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_273431597 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_12449497283 : Nat.Prime 12449497283 :=
  gb_lucas_cert 12449497283 5 [(2, 1), (4327, 1), (1438583, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_7815794893 : Nat.Prime 7815794893 :=
  gb_lucas_cert 7815794893 5 [(2, 2), (3, 1), (2417, 1), (269473, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_7743499102871545721 : Nat.Prime 7743499102871545721 :=
  gb_lucas_cert 7743499102871545721 3 [(2, 3), (5, 1), (7, 1), (811, 1), (4363, 1), (7815794893, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_7815794893 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_45744273342499 : Nat.Prime 45744273342499 :=
  gb_lucas_cert 45744273342499 2 [(2, 1), (3, 1), (59, 1), (157303, 1), (821479, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_39032268125969 : Nat.Prime 39032268125969 :=
  gb_lucas_cert 39032268125969 3 [(2, 4), (13, 1), (1553, 1), (4397, 1), (27481, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_31389444101 : Nat.Prime 31389444101 :=
  gb_lucas_cert 31389444101 2 [(2, 2), (5, 2), (7, 2), (199, 1), (32191, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_52456092836056939 : Nat.Prime 52456092836056939 :=
  gb_lucas_cert 52456092836056939 7 [(2, 1), (3, 3), (7, 1), (4421, 1), (31389444101, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_31389444101 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_23436890779 : Nat.Prime 23436890779 :=
  gb_lucas_cert 23436890779 7 [(2, 1), (3, 1), (7, 1), (17, 1), (163, 1), (277, 1), (727, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_891652724140019407160713 : Nat.Prime 891652724140019407160713 :=
  gb_lucas_cert 891652724140019407160713 11 [(2, 3), (3, 1), (13, 1), (23, 1), (4423, 1), (1198661, 1), (23436890779, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_23436890779 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_3917379560334902750321 : Nat.Prime 3917379560334902750321 :=
  gb_lucas_cert 3917379560334902750321 11 [(2, 4), (5, 1), (23, 1), (4447, 1), (10837, 1), (12041, 1), (3668927, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5402189956049 : Nat.Prime 5402189956049 :=
  gb_lucas_cert 5402189956049 3 [(2, 4), (23, 2), (20563, 1), (31039, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_28723693835489 : Nat.Prime 28723693835489 :=
  gb_lucas_cert 28723693835489 3 [(2, 5), (139, 1), (18593, 1), (347317, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4387888917696970619 : Nat.Prime 4387888917696970619 :=
  gb_lucas_cert 4387888917696970619 6 [(2, 1), (17, 1), (4493, 1), (28723693835489, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_28723693835489 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_982326659 : Nat.Prime 982326659 :=
  gb_lucas_cert 982326659 6 [(2, 1), (43, 1), (2531, 1), (4513, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_3761875043 : Nat.Prime 3761875043 :=
  gb_lucas_cert 3761875043 5 [(2, 1), (4517, 1), (416413, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_22070068961 : Nat.Prime 22070068961 :=
  gb_lucas_cert 22070068961 3 [(2, 5), (5, 1), (4523, 1), (30497, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_169974371813 : Nat.Prime 169974371813 :=
  gb_lucas_cert 169974371813 2 [(2, 2), (7, 1), (31, 1), (47, 1), (4166447, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_339948743627 : Nat.Prime 339948743627 :=
  gb_lucas_cert 339948743627 2 [(2, 1), (169974371813, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> first | exact gbp_169974371813 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_393828579799417739 : Nat.Prime 393828579799417739 :=
  gb_lucas_cert 393828579799417739 6 [(2, 1), (127, 1), (4561, 1), (339948743627, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_339948743627 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_761834731944953 : Nat.Prime 761834731944953 :=
  gb_lucas_cert 761834731944953 3 [(2, 3), (19, 1), (71, 1), (73, 1), (4567, 1), (211741, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4331732443 : Nat.Prime 4331732443 :=
  gb_lucas_cert 4331732443 5 [(2, 1), (3, 1), (19, 1), (4583, 1), (8291, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1041501812293153 : Nat.Prime 1041501812293153 :=
  gb_lucas_cert 1041501812293153 5 [(2, 5), (3, 2), (7, 1), (281, 1), (4591, 1), (400457, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_375466967 : Nat.Prime 375466967 :=
  gb_lucas_cert 375466967 5 [(2, 1), (7, 1), (26819069, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_313139450479 : Nat.Prime 313139450479 :=
  gb_lucas_cert 313139450479 3 [(2, 1), (3, 1), (139, 1), (375466967, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_375466967 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_191926409868329 : Nat.Prime 191926409868329 :=
  gb_lucas_cert 191926409868329 3 [(2, 3), (17, 1), (41, 1), (4603, 1), (7477751, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1718777210686801 : Nat.Prime 1718777210686801 :=
  gb_lucas_cert 1718777210686801 39 [(2, 4), (3, 1), (5, 2), (11, 1), (19, 1), (131, 1), (4621, 1), (11321, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_45410009558027503 : Nat.Prime 45410009558027503 :=
  gb_lucas_cert 45410009558027503 3 [(2, 1), (3, 1), (149099, 1), (204563, 1), (248141, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1684529714564588251289 : Nat.Prime 1684529714564588251289 :=
  gb_lucas_cert 1684529714564588251289 3 [(2, 3), (4637, 1), (45410009558027503, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_45410009558027503 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1506539594207 : Nat.Prime 1506539594207 :=
  gb_lucas_cert 1506539594207 5 [(2, 1), (31, 1), (101, 1), (103, 1), (179, 1), (13049, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_753269797103501 : Nat.Prime 753269797103501 :=
  gb_lucas_cert 753269797103501 3 [(2, 2), (5, 3), (1506539594207, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_1506539594207 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_77144306077 : Nat.Prime 77144306077 :=
  gb_lucas_cert 77144306077 2 [(2, 2), (3, 2), (9059, 1), (236549, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_164625949168319 : Nat.Prime 164625949168319 :=
  gb_lucas_cert 164625949168319 7 [(2, 1), (11, 1), (97, 1), (77144306077, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_77144306077 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_151576833468012495731803 : Nat.Prime 151576833468012495731803 :=
  gb_lucas_cert 151576833468012495731803 3 [(2, 1), (3, 2), (23, 1), (479, 1), (4643, 1), (164625949168319, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_164625949168319 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1945711102042094857507 : Nat.Prime 1945711102042094857507 :=
  gb_lucas_cert 1945711102042094857507 7 [(2, 1), (3, 2), (107, 1), (467, 1), (4649, 1), (8783, 1), (52978879, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1083347371 : Nat.Prime 1083347371 :=
  gb_lucas_cert 1083347371 7 [(2, 1), (3, 2), (5, 1), (7, 2), (167, 1), (1471, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2521804037092976107 : Nat.Prime 2521804037092976107 :=
  gb_lucas_cert 2521804037092976107 5 [(2, 1), (3, 3), (19, 1), (43, 1), (239, 1), (2659, 1), (2803, 1), (32089, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4678826633721672646448008499 : Nat.Prime 4678826633721672646448008499 :=
  gb_lucas_cert 4678826633721672646448008499 6 [(2, 1), (4651, 1), (199457, 1), (2521804037092976107, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_2521804037092976107 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_172845707 : Nat.Prime 172845707 :=
  gb_lucas_cert 172845707 2 [(2, 1), (11, 1), (1607, 1), (4889, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_14519039389 : Nat.Prime 14519039389 :=
  gb_lucas_cert 14519039389 2 [(2, 2), (3, 1), (7, 1), (172845707, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_172845707 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_79156073686648567719857 : Nat.Prime 79156073686648567719857 :=
  gb_lucas_cert 79156073686648567719857 3 [(2, 4), (4673, 1), (72917303, 1), (14519039389, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_14519039389 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1612746083826217 : Nat.Prime 1612746083826217 :=
  gb_lucas_cert 1612746083826217 5 [(2, 3), (3, 4), (2053, 1), (4733, 1), (256133, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_8098567177 : Nat.Prime 8098567177 :=
  gb_lucas_cert 8098567177 11 [(2, 3), (3, 1), (7, 1), (48205757, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_329645483441618940793 : Nat.Prime 329645483441618940793 :=
  gb_lucas_cert 329645483441618940793 5 [(2, 3), (3, 2), (7, 1), (89, 1), (191, 1), (4751, 1), (8098567177, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_8098567177 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_406371011 : Nat.Prime 406371011 :=
  gb_lucas_cert 406371011 6 [(2, 1), (5, 1), (4759, 1), (8539, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_3750978313 : Nat.Prime 3750978313 :=
  gb_lucas_cert 3750978313 5 [(2, 3), (3, 2), (4787, 1), (10883, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_17649763721 : Nat.Prime 17649763721 :=
  gb_lucas_cert 17649763721 3 [(2, 3), (5, 1), (199, 1), (463, 1), (4789, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1335396456216183649 : Nat.Prime 1335396456216183649 :=
  gb_lucas_cert 1335396456216183649 11 [(2, 5), (3, 1), (7, 1), (443, 1), (4793, 1), (17609, 1), (53149, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1629278683579 : Nat.Prime 1629278683579 :=
  gb_lucas_cert 1629278683579 2 [(2, 1), (3, 2), (7, 1), (13, 1), (19, 1), (59, 1), (887311, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_277723585845509183 : Nat.Prime 277723585845509183 :=
  gb_lucas_cert 277723585845509183 5 [(2, 1), (85229, 1), (1629278683579, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_1629278683579 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_12521634938927879119370822473 : Nat.Prime 12521634938927879119370822473 :=
  gb_lucas_cert 12521634938927879119370822473 5 [(2, 3), (3, 1), (17, 1), (4799, 1), (23027, 1), (277723585845509183, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_277723585845509183 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_575215631 : Nat.Prime 575215631 :=
  gb_lucas_cert 575215631 7 [(2, 1), (5, 1), (11, 1), (5229233, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1150431263 : Nat.Prime 1150431263 :=
  gb_lucas_cert 1150431263 5 [(2, 1), (575215631, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> first | exact gbp_575215631 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_6902587579 : Nat.Prime 6902587579 :=
  gb_lucas_cert 6902587579 2 [(2, 1), (3, 1), (1150431263, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_1150431263 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1631916425734403861555201 : Nat.Prime 1631916425734403861555201 :=
  gb_lucas_cert 1631916425734403861555201 3 [(2, 11), (5, 2), (19, 1), (223, 1), (227, 1), (4801, 1), (6902587579, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_6902587579 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_121129408048681 : Nat.Prime 121129408048681 :=
  gb_lucas_cert 121129408048681 11 [(2, 3), (3, 2), (5, 1), (1543, 1), (4813, 1), (45307, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_370055179721 : Nat.Prime 370055179721 :=
  gb_lucas_cert 370055179721 3 [(2, 3), (5, 1), (23, 1), (139, 1), (599, 1), (4831, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1989543977 : Nat.Prime 1989543977 :=
  gb_lucas_cert 1989543977 3 [(2, 3), (7, 1), (23, 1), (197, 1), (7841, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_11651646940174548353 : Nat.Prime 11651646940174548353 :=
  gb_lucas_cert 11651646940174548353 3 [(2, 7), (4861, 1), (3459997, 1), (5412227, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_245411494590643 : Nat.Prime 245411494590643 :=
  gb_lucas_cert 245411494590643 5 [(2, 1), (3, 1), (53, 1), (107, 1), (541, 1), (13331737, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_495706700473 : Nat.Prime 495706700473 :=
  gb_lucas_cert 495706700473 5 [(2, 3), (3, 1), (61, 1), (4889, 1), (69257, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5907328694090363 : Nat.Prime 5907328694090363 :=
  gb_lucas_cert 5907328694090363 2 [(2, 1), (7, 1), (11, 1), (17, 1), (71, 1), (2917, 1), (10894987, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_29855639219932694603 : Nat.Prime 29855639219932694603 :=
  gb_lucas_cert 29855639219932694603 2 [(2, 1), (7, 1), (19, 2), (5907328694090363, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_5907328694090363 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_10024252994048198512205096321 : Nat.Prime 10024252994048198512205096321 :=
  gb_lucas_cert 10024252994048198512205096321 3 [(2, 7), (5, 1), (107, 1), (4903, 1), (29855639219932694603, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_29855639219932694603 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_835359462368243 : Nat.Prime 835359462368243 :=
  gb_lucas_cert 835359462368243 5 [(2, 1), (7, 1), (4931, 1), (70919, 1), (170627, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_151288226081 : Nat.Prime 151288226081 :=
  gb_lucas_cert 151288226081 3 [(2, 5), (5, 1), (23, 1), (4943, 1), (8317, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1106587039 : Nat.Prime 1106587039 :=
  gb_lucas_cert 1106587039 3 [(2, 1), (3, 1), (683, 1), (270031, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_3900843250223369 : Nat.Prime 3900843250223369 :=
  gb_lucas_cert 3900843250223369 3 [(2, 3), (89, 1), (4951, 1), (1106587039, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_1106587039 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_3670234911961 : Nat.Prime 3670234911961 :=
  gb_lucas_cert 3670234911961 11 [(2, 3), (3, 1), (5, 1), (53, 1), (223, 1), (521, 1), (4967, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_733753481 : Nat.Prime 733753481 :=
  gb_lucas_cert 733753481 6 [(2, 3), (5, 1), (149, 1), (123113, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_381617327620463029 : Nat.Prime 381617327620463029 :=
  gb_lucas_cert 381617327620463029 6 [(2, 2), (3, 1), (431, 1), (743, 1), (33029, 1), (3006667, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_368169896229773152784099 : Nat.Prime 368169896229773152784099 :=
  gb_lucas_cert 368169896229773152784099 6 [(2, 1), (97, 1), (4973, 1), (381617327620463029, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_381617327620463029 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_82587069555233 : Nat.Prime 82587069555233 :=
  gb_lucas_cert 82587069555233 3 [(2, 5), (11, 1), (19, 1), (757, 1), (3271, 1), (4987, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_380604061 : Nat.Prime 380604061 :=
  gb_lucas_cert 380604061 2 [(2, 2), (3, 2), (5, 1), (2114467, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2199130264459 : Nat.Prime 2199130264459 :=
  gb_lucas_cert 2199130264459 2 [(2, 1), (3, 3), (107, 1), (380604061, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_380604061 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_65881544462662723 : Nat.Prime 65881544462662723 :=
  gb_lucas_cert 65881544462662723 3 [(2, 1), (3, 1), (4993, 1), (2199130264459, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_2199130264459 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_7512807139 : Nat.Prime 7512807139 :=
  gb_lucas_cert 7512807139 10 [(2, 1), (3, 1), (19, 1), (4999, 1), (13183, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_212317529 : Nat.Prime 212317529 :=
  gb_lucas_cert 212317529 3 [(2, 3), (4999, 1), (5309, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_177583493 : Nat.Prime 177583493 :=
  gb_lucas_cert 177583493 2 [(2, 2), (44395873, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_754729845251 : Nat.Prime 754729845251 :=
  gb_lucas_cert 754729845251 2 [(2, 1), (5, 3), (17, 1), (177583493, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_177583493 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2189109945102978940739 : Nat.Prime 2189109945102978940739 :=
  gb_lucas_cert 2189109945102978940739 6 [(2, 1), (5021, 1), (288839, 1), (754729845251, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_754729845251 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_111881409118819 : Nat.Prime 111881409118819 :=
  gb_lucas_cert 111881409118819 7 [(2, 1), (3, 1), (5039, 1), (12253, 1), (302009, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1182815665063 : Nat.Prime 1182815665063 :=
  gb_lucas_cert 1182815665063 3 [(2, 1), (3, 1), (47, 1), (2137, 1), (1962743, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_220670509473477955369 : Nat.Prime 220670509473477955369 :=
  gb_lucas_cert 220670509473477955369 47 [(2, 3), (3, 5), (19, 1), (5051, 1), (1182815665063, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_1182815665063 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_305845392958487 : Nat.Prime 305845392958487 :=
  gb_lucas_cert 305845392958487 5 [(2, 1), (127, 1), (1847, 1), (23827, 1), (27361, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4247852679979 : Nat.Prime 4247852679979 :=
  gb_lucas_cert 4247852679979 3 [(2, 1), (3, 1), (691, 1), (8443, 1), (121351, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_7764092788452170564675921 : Nat.Prime 7764092788452170564675921 :=
  gb_lucas_cert 7764092788452170564675921 7 [(2, 4), (5, 1), (3491, 1), (5059, 1), (24247, 1), (364171, 1), (622333, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2187445289 : Nat.Prime 2187445289 :=
  gb_lucas_cert 2187445289 3 [(2, 3), (7, 1), (39061523, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_217472507589993611 : Nat.Prime 217472507589993611 :=
  gb_lucas_cert 217472507589993611 6 [(2, 1), (5, 1), (1949, 1), (5101, 1), (2187445289, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_2187445289 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4281779446909 : Nat.Prime 4281779446909 :=
  gb_lucas_cert 4281779446909 6 [(2, 2), (3, 1), (67, 1), (50527, 1), (105401, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4643260184543803077093887219 : Nat.Prime 4643260184543803077093887219 :=
  gb_lucas_cert 4643260184543803077093887219 6 [(2, 1), (613, 1), (3761, 1), (5107, 1), (46051, 1), (4281779446909, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_4281779446909 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2258978236399 : Nat.Prime 2258978236399 :=
  gb_lucas_cert 2258978236399 6 [(2, 1), (3, 2), (13, 1), (241, 1), (40057067, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_39224273746873390625987 : Nat.Prime 39224273746873390625987 :=
  gb_lucas_cert 39224273746873390625987 5 [(2, 1), (41, 1), (5147, 1), (41141, 1), (2258978236399, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_2258978236399 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_51636283387009 : Nat.Prime 51636283387009 :=
  gb_lucas_cert 51636283387009 11 [(2, 7), (3, 1), (19, 1), (5153, 1), (1373441, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_148913160827616795386223669977 : Nat.Prime 148913160827616795386223669977 :=
  gb_lucas_cert 148913160827616795386223669977 3 [(2, 3), (13, 1), (1787, 1), (5167, 1), (1954597, 1), (3404119, 1), (23306377, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1515301121 : Nat.Prime 1515301121 :=
  gb_lucas_cert 1515301121 14 [(2, 8), (5, 1), (17, 1), (83, 1), (839, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_62636487137657 : Nat.Prime 62636487137657 :=
  gb_lucas_cert 62636487137657 3 [(2, 3), (5167, 1), (1515301121, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_1515301121 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_3256564471 : Nat.Prime 3256564471 :=
  gb_lucas_cert 3256564471 12 [(2, 1), (3, 1), (5, 1), (19, 1), (587, 1), (9733, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_33679389759083 : Nat.Prime 33679389759083 :=
  gb_lucas_cert 33679389759083 5 [(2, 1), (5171, 1), (3256564471, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_3256564471 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_311846201473 : Nat.Prime 311846201473 :=
  gb_lucas_cert 311846201473 5 [(2, 7), (3, 1), (13, 1), (103, 1), (606497, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1539883780681 : Nat.Prime 1539883780681 :=
  gb_lucas_cert 1539883780681 37 [(2, 3), (3, 1), (5, 1), (7, 1), (5197, 1), (352741, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3797 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (3797) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3797) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g82867550762433259 : 82867550762433259 ∈ P := S2 82867550762433259 gbp_82867550762433259 (by norm_num) (hnz (by norm_num)) (R 82867550762433259 (gd (by decide +kernel)))
  exact S8 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 82867550762433259 g82867550762433259 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3803 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (3803) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3803) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g16794049 : 16794049 ∈ P := S2 16794049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16794049 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 16794049 g16794049 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3821 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (3821) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3821) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7643 : 7643 ∈ P := S2 7643 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7643 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 7643 g7643 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3823 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (3823) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3823) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2819623067 : 2819623067 ∈ P := S2 2819623067 gbp_2819623067 (by norm_num) (hnz (by norm_num)) (R 2819623067 (gd (by decide +kernel)))
  have g144241 : 144241 ∈ P := S1 144241 (by norm_num) (by norm_num) (hnz (by norm_num)) 2819623067 g2819623067 (gd (by decide +kernel))
  have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 2819623067 g2819623067 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 144241 g144241 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3833 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (3833) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3833) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g9159375131 : 9159375131 ∈ P := S2 9159375131 gbp_9159375131 (by norm_num) (hnz (by norm_num)) (R 9159375131 (gd (by decide +kernel)))
  have g1031 : 1031 ∈ P := S1 1031 (by norm_num) (by norm_num) (hnz (by norm_num)) 9159375131 g9159375131 (gd (by decide +kernel))
  exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 9159375131 g9159375131 1031 g1031 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3851 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (3851) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3851) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g216934319322622710937 : 216934319322622710937 ∈ P := S2 216934319322622710937 gbp_216934319322622710937 (by norm_num) (hnz (by norm_num)) (R 216934319322622710937 (gd (by decide +kernel)))
  have g1605000533 : 1605000533 ∈ P := S1 1605000533 gbp_1605000533 (by norm_num) (hnz (by norm_num)) 216934319322622710937 g216934319322622710937 (gd (by decide +kernel))
  exact absurd (S3 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 216934319322622710937 g216934319322622710937 1605000533 g1605000533 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3853 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (3853) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3853) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g187664764003650429629363 : 187664764003650429629363 ∈ P := S2 187664764003650429629363 gbp_187664764003650429629363 (by norm_num) (hnz (by norm_num)) (R 187664764003650429629363 (gd (by decide +kernel)))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 187664764003650429629363 g187664764003650429629363 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3863 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (3863) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3863) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g25055419 : 25055419 ∈ P := S2 25055419 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25055419 (gd (by decide +kernel)))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 25055419 g25055419 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 25055419 g25055419 29 g29 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3877 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (3877) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3877) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g22308259 : 22308259 ∈ P := S2 22308259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22308259 (gd (by decide +kernel)))
  have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 22308259 g22308259 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 22308259 g22308259 239 g239 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3881 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (3881) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3881) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g69859 : 69859 ∈ P := S2 69859 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 69859 (gd (by decide +kernel)))
  have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 69859 g69859 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3889 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (3889) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3889) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g173290653358849764593 : 173290653358849764593 ∈ P := S2 173290653358849764593 gbp_173290653358849764593 (by norm_num) (hnz (by norm_num)) (R 173290653358849764593 (gd (by decide +kernel)))
  have g21683 : 21683 ∈ P := S1 21683 (by norm_num) (by norm_num) (hnz (by norm_num)) 173290653358849764593 g173290653358849764593 (gd (by decide +kernel))
  have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 21683 g21683 (gd (by decide +kernel))
  have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 173290653358849764593 g173290653358849764593 (gd (by decide +kernel))
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 139 g139 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3907 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (3907) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3907) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1753130341099 : 1753130341099 ∈ P := S2 1753130341099 gbp_1753130341099 (by norm_num) (hnz (by norm_num)) (R 1753130341099 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1753130341099 g1753130341099 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3917 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (3917) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3917) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g31337 : 31337 ∈ P := S2 31337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31337 (gd (by decide +kernel)))
  have g1741 : 1741 ∈ P := S1 1741 (by norm_num) (by norm_num) (hnz (by norm_num)) 31337 g31337 (gd (by decide +kernel))
  exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 1741 g1741 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3919 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (3919) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3919) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g30967939 : 30967939 ∈ P := S2 30967939 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30967939 (gd (by decide +kernel)))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 30967939 g30967939 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 30967939 g30967939 29 g29 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3923 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (3923) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3923) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (gd (by decide +kernel))
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (gd (by decide +kernel))
  have g10953017 : 10953017 ∈ P := S2 10953017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10953017 (gd (by decide +kernel)))
  have g467 : 467 ∈ P := S1 467 (by norm_num) (by norm_num) (hnz (by norm_num)) 10953017 g10953017 (gd (by decide +kernel))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 467 g467 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3929 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (3929) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3929) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g86445859 : 86445859 ∈ P := S2 86445859 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 86445859 (gd (by decide +kernel)))
  have g2640289 : 2640289 ∈ P := S2 2640289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2640289 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2640289 g2640289 86445859 g86445859 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3943 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (3943) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3943) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g201061457 : 201061457 ∈ P := S2 201061457 gbp_201061457 (by norm_num) (hnz (by norm_num)) (R 201061457 (gd (by decide +kernel)))
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 201061457 g201061457 (gd (by decide +kernel))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 201061457 g201061457 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3947 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (3947) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3947) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1641953 : 1641953 ∈ P := S2 1641953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1641953 (gd (by decide +kernel)))
  have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 1641953 g1641953 (gd (by decide +kernel))
  have g55259 : 55259 ∈ P := S2 55259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55259 (gd (by decide +kernel)))
  have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 55259 g55259 (gd (by decide +kernel))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 307 g307 131 g131 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3967 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (3967) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3967) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g111607579 : 111607579 ∈ P := S2 111607579 gbp_111607579 (by norm_num) (hnz (by norm_num)) (R 111607579 (gd (by decide +kernel)))
  have g2837 : 2837 ∈ P := S1 2837 (by norm_num) (by norm_num) (hnz (by norm_num)) 111607579 g111607579 (gd (by decide +kernel))
  have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 2837 g2837 (gd (by decide +kernel))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2837 g2837 43 g43 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3989 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (3989) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3989) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10626791737 : 10626791737 ∈ P := S2 10626791737 gbp_10626791737 (by norm_num) (hnz (by norm_num)) (R 10626791737 (gd (by decide +kernel)))
  exact S6 269 (by norm_num) (by norm_num) (hnz (by norm_num)) 10626791737 g10626791737 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4001 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4001) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4001) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g248774179 : 248774179 ∈ P := S2 248774179 gbp_248774179 (by norm_num) (hnz (by norm_num)) (R 248774179 (gd (by decide +kernel)))
  have g32009 : 32009 ∈ P := S2 32009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32009 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 32009 g32009 248774179 g248774179 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4003 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4003) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4003) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g53455032844993876913249 : 53455032844993876913249 ∈ P := S2 53455032844993876913249 gbp_53455032844993876913249 (by norm_num) (hnz (by norm_num)) (R 53455032844993876913249 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 53455032844993876913249 g53455032844993876913249 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4007 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4007) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4007) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8751289 : 8751289 ∈ P := S2 8751289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8751289 (gd (by decide +kernel)))
  have g875129 : 875129 ∈ P := S1 875129 (by norm_num) (by norm_num) (hnz (by norm_num)) 8751289 g8751289 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8751289 g8751289 875129 g875129 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4013 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4013) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4013) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g224729 : 224729 ∈ P := S2 224729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 224729 (gd (by decide +kernel)))
  have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 224729 g224729 (gd (by decide +kernel))
  have g2094787 : 2094787 ∈ P := S2 2094787 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2094787 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2094787 g2094787 227 g227 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4019 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4019) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4019) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g17839485885409 : 17839485885409 ∈ P := S2 17839485885409 gbp_17839485885409 (by norm_num) (hnz (by norm_num)) (R 17839485885409 (gd (by decide +kernel)))
  have g1286081 : 1286081 ∈ P := S2 1286081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1286081 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1286081 g1286081 17839485885409 g17839485885409 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4027 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4027) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4027) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2673929 : 2673929 ∈ P := S2 2673929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2673929 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2673929 g2673929 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4049 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4049) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4049) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3984217 : 3984217 ∈ P := S2 3984217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3984217 (gd (by decide +kernel)))
  have g72883 : 72883 ∈ P := S2 72883 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 72883 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 72883 g72883 3984217 g3984217 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4051 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4051) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4051) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g211069654173443835689 : 211069654173443835689 ∈ P := S2 211069654173443835689 gbp_211069654173443835689 (by norm_num) (hnz (by norm_num)) (R 211069654173443835689 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 211069654173443835689 g211069654173443835689 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4073 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4073) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4073) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8147 : 8147 ∈ P := S2 8147 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8147 (gd (by decide +kernel)))
  have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 8147 g8147 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4079 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4079) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4079) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g16373107 : 16373107 ∈ P := S2 16373107 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16373107 (gd (by decide +kernel)))
  exact S6 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 16373107 g16373107 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4091 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4091) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4091) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g16892851680229788301849 : 16892851680229788301849 ∈ P := S2 16892851680229788301849 gbp_16892851680229788301849 (by norm_num) (hnz (by norm_num)) (R 16892851680229788301849 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 16892851680229788301849 g16892851680229788301849 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4093 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4093) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4093) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g37246502627771491 : 37246502627771491 ∈ P := S2 37246502627771491 gbp_37246502627771491 (by norm_num) (hnz (by norm_num)) (R 37246502627771491 (gd (by decide +kernel)))
  have g3732912210059 : 3732912210059 ∈ P := S2 3732912210059 gbp_3732912210059 (by norm_num) (hnz (by norm_num)) (R 3732912210059 (gd (by decide +kernel)))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3732912210059 g3732912210059 37246502627771491 g37246502627771491 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4099 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4099) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4099) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (gd (by decide +kernel))
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (gd (by decide +kernel))
  have g2164273 : 2164273 ∈ P := S2 2164273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2164273 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2164273 g2164273 83 g83 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4111 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4111) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4111) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1265281146289 : 1265281146289 ∈ P := S2 1265281146289 gbp_1265281146289 (by norm_num) (hnz (by norm_num)) (R 1265281146289 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1265281146289 g1265281146289 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4127 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4127) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4127) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4192070530160467 : 4192070530160467 ∈ P := S2 4192070530160467 gbp_4192070530160467 (by norm_num) (hnz (by norm_num)) (R 4192070530160467 (gd (by decide +kernel)))
  have g69389 : 69389 ∈ P := S1 69389 (by norm_num) (by norm_num) (hnz (by norm_num)) 4192070530160467 g4192070530160467 (gd (by decide +kernel))
  have g257 : 257 ∈ P := S1 257 (by norm_num) (by norm_num) (hnz (by norm_num)) 69389 g69389 (gd (by decide +kernel))
  have g15103512553 : 15103512553 ∈ P := S1 15103512553 gbp_15103512553 (by norm_num) (hnz (by norm_num)) 4192070530160467 g4192070530160467 (gd (by decide +kernel))
  exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 15103512553 g15103512553 257 g257 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4129 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4129) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4129) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g6354709500402617 : 6354709500402617 ∈ P := S2 6354709500402617 gbp_6354709500402617 (by norm_num) (hnz (by norm_num)) (R 6354709500402617 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 6354709500402617 g6354709500402617 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4133 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4133) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4133) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1333239673 : 1333239673 ∈ P := S2 1333239673 gbp_1333239673 (by norm_num) (hnz (by norm_num)) (R 1333239673 (gd (by decide +kernel)))
  have g51278449 : 51278449 ∈ P := S1 51278449 (by norm_num) (by norm_num) (hnz (by norm_num)) 1333239673 g1333239673 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 51278449 g51278449 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4139 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4139) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4139) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g461122296518072569213727753 : 461122296518072569213727753 ∈ P := S2 461122296518072569213727753 gbp_461122296518072569213727753 (by norm_num) (hnz (by norm_num)) (R 461122296518072569213727753 (gd (by decide +kernel)))
  have g221552393 : 221552393 ∈ P := S2 221552393 gbp_221552393 (by norm_num) (hnz (by norm_num)) (R 221552393 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 221552393 g221552393 461122296518072569213727753 g461122296518072569213727753 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4157 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4157) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4157) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g196643344405182521908430405251 : 196643344405182521908430405251 ∈ P := S2 196643344405182521908430405251 gbp_196643344405182521908430405251 (by norm_num) (hnz (by norm_num)) (R 196643344405182521908430405251 (gd (by decide +kernel)))
  exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 196643344405182521908430405251 g196643344405182521908430405251 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4159 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4159) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4159) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g70251253534806467 : 70251253534806467 ∈ P := S2 70251253534806467 gbp_70251253534806467 (by norm_num) (hnz (by norm_num)) (R 70251253534806467 (gd (by decide +kernel)))
  have g123547 : 123547 ∈ P := S1 123547 (by norm_num) (by norm_num) (hnz (by norm_num)) 70251253534806467 g70251253534806467 (gd (by decide +kernel))
  exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 123547 g123547 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4177 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4177) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4177) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g813512377176339192519769546537 : 813512377176339192519769546537 ∈ P := S2 813512377176339192519769546537 gbp_813512377176339192519769546537 (by norm_num) (hnz (by norm_num)) (R 813512377176339192519769546537 (gd (by decide +kernel)))
  have g27234041 : 27234041 ∈ P := S2 27234041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27234041 (gd (by decide +kernel)))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 27234041 g27234041 813512377176339192519769546537 g813512377176339192519769546537 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4201 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4201) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4201) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g620065486298851369561 : 620065486298851369561 ∈ P := S2 620065486298851369561 gbp_620065486298851369561 (by norm_num) (hnz (by norm_num)) (R 620065486298851369561 (gd (by decide +kernel)))
  exact S8 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 620065486298851369561 g620065486298851369561 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4211 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4211) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4211) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g386895730205194667970592249 : 386895730205194667970592249 ∈ P := S2 386895730205194667970592249 gbp_386895730205194667970592249 (by norm_num) (hnz (by norm_num)) (R 386895730205194667970592249 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 386895730205194667970592249 g386895730205194667970592249 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4217 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4217) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4217) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g110503684913 : 110503684913 ∈ P := S2 110503684913 gbp_110503684913 (by norm_num) (hnz (by norm_num)) (R 110503684913 (gd (by decide +kernel)))
  have g2631040117 : 2631040117 ∈ P := S1 2631040117 gbp_2631040117 (by norm_num) (hnz (by norm_num)) 110503684913 g110503684913 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 110503684913 g110503684913 2631040117 g2631040117 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4229 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4229) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4229) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g76243795607559716908169 : 76243795607559716908169 ∈ P := S2 76243795607559716908169 gbp_76243795607559716908169 (by norm_num) (hnz (by norm_num)) (R 76243795607559716908169 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 76243795607559716908169 g76243795607559716908169 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4241 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4241) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4241) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g27572276243 : 27572276243 ∈ P := S2 27572276243 gbp_27572276243 (by norm_num) (hnz (by norm_num)) (R 27572276243 (gd (by decide +kernel)))
  have g171559 : 171559 ∈ P := S1 171559 (by norm_num) (by norm_num) (hnz (by norm_num)) 27572276243 g27572276243 (gd (by decide +kernel))
  have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 27572276243 g27572276243 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 171559 g171559 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4243 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4243) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4243) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1104306100903744227061387 : 1104306100903744227061387 ∈ P := S2 1104306100903744227061387 gbp_1104306100903744227061387 (by norm_num) (hnz (by norm_num)) (R 1104306100903744227061387 (gd (by decide +kernel)))
  have g859 : 859 ∈ P := S1 859 (by norm_num) (by norm_num) (hnz (by norm_num)) 1104306100903744227061387 g1104306100903744227061387 (gd (by decide +kernel))
  have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 1104306100903744227061387 g1104306100903744227061387 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 859 g859 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4253 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4253) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4253) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6992931471271979 : 6992931471271979 ∈ P := S2 6992931471271979 gbp_6992931471271979 (by norm_num) (hnz (by norm_num)) (R 6992931471271979 (gd (by decide +kernel)))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 6992931471271979 g6992931471271979 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4259 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4259) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4259) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g335983993 : 335983993 ∈ P := S2 335983993 gbp_335983993 (by norm_num) (hnz (by norm_num)) (R 335983993 (gd (by decide +kernel)))
  have g1367 : 1367 ∈ P := S1 1367 (by norm_num) (by norm_num) (hnz (by norm_num)) 335983993 g335983993 (gd (by decide +kernel))
  have g102217 : 102217 ∈ P := S2 102217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 102217 (gd (by decide +kernel)))
  have g51109 : 51109 ∈ P := S1 51109 (by norm_num) (by norm_num) (hnz (by norm_num)) 102217 g102217 (gd (by decide +kernel))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 51109 g51109 1367 g1367 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4261 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4261) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4261) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g152112995857 : 152112995857 ∈ P := S2 152112995857 gbp_152112995857 (by norm_num) (hnz (by norm_num)) (R 152112995857 (gd (by decide +kernel)))
  have g9013 : 9013 ∈ P := S1 9013 (by norm_num) (by norm_num) (hnz (by norm_num)) 152112995857 g152112995857 (gd (by decide +kernel))
  have g4507 : 4507 ∈ P := S1 4507 (by norm_num) (by norm_num) (hnz (by norm_num)) 9013 g9013 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4507 g4507 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4271 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4271) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4271) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g69220088459 : 69220088459 ∈ P := S2 69220088459 gbp_69220088459 (by norm_num) (hnz (by norm_num)) (R 69220088459 (gd (by decide +kernel)))
  have g1324684819 : 1324684819 ∈ P := S2 1324684819 gbp_1324684819 (by norm_num) (hnz (by norm_num)) (R 1324684819 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1324684819 g1324684819 69220088459 g69220088459 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4273 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4273) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4273) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4922497 : 4922497 ∈ P := S2 4922497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4922497 (gd (by decide +kernel)))
  have g7481 : 7481 ∈ P := S1 7481 (by norm_num) (by norm_num) (hnz (by norm_num)) 4922497 g4922497 (gd (by decide +kernel))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 7481 g7481 (gd (by decide +kernel))
  have g1329236849491 : 1329236849491 ∈ P := S2 1329236849491 gbp_1329236849491 (by norm_num) (hnz (by norm_num)) (R 1329236849491 (gd (by decide +kernel)))
  have g682359779 : 682359779 ∈ P := S1 682359779 gbp_682359779 (by norm_num) (hnz (by norm_num)) 1329236849491 g1329236849491 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 682359779 g682359779 29 g29 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4283 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4283) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4283) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g37193678228979011 : 37193678228979011 ∈ P := S2 37193678228979011 gbp_37193678228979011 (by norm_num) (hnz (by norm_num)) (R 37193678228979011 (gd (by decide +kernel)))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 37193678228979011 g37193678228979011 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4297 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4297) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4297) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g517993908801563539 : 517993908801563539 ∈ P := S2 517993908801563539 gbp_517993908801563539 (by norm_num) (hnz (by norm_num)) (R 517993908801563539 (gd (by decide +kernel)))
  have g2349871144619 : 2349871144619 ∈ P := S2 2349871144619 gbp_2349871144619 (by norm_num) (hnz (by norm_num)) (R 2349871144619 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2349871144619 g2349871144619 517993908801563539 g517993908801563539 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4327 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4327) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4327) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g12449497283 : 12449497283 ∈ P := S2 12449497283 gbp_12449497283 (by norm_num) (hnz (by norm_num)) (R 12449497283 (gd (by decide +kernel)))
  have g173081 : 173081 ∈ P := S2 173081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 173081 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 173081 g173081 12449497283 g12449497283 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4349 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4349) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4349) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8699 : 8699 ∈ P := S2 8699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8699 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8699 g8699 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4357 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4357) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4357) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g174281 : 174281 ∈ P := S2 174281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 174281 (gd (by decide +kernel)))
  have g937 : 937 ∈ P := S1 937 (by norm_num) (by norm_num) (hnz (by norm_num)) 174281 g174281 (gd (by decide +kernel))
  exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 937 g937 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4363 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4363) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4363) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7743499102871545721 : 7743499102871545721 ∈ P := S2 7743499102871545721 gbp_7743499102871545721 (by norm_num) (hnz (by norm_num)) (R 7743499102871545721 (gd (by decide +kernel)))
  have g45744273342499 : 45744273342499 ∈ P := S1 45744273342499 gbp_45744273342499 (by norm_num) (hnz (by norm_num)) 7743499102871545721 g7743499102871545721 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 45744273342499 g45744273342499 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4373 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4373) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4373) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g979553 : 979553 ∈ P := S2 979553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 979553 (gd (by decide +kernel)))
  have g163259 : 163259 ∈ P := S1 163259 (by norm_num) (by norm_num) (hnz (by norm_num)) 979553 g979553 (gd (by decide +kernel))
  have g907 : 907 ∈ P := S1 907 (by norm_num) (by norm_num) (hnz (by norm_num)) 163259 g163259 (gd (by decide +kernel))
  have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 907 g907 (gd (by decide +kernel))
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 227 g227 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 163259 g163259 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4391 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4391) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4391) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g81356449 : 81356449 ∈ P := S2 81356449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 81356449 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 81356449 g81356449 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4397 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4397) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4397) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g39032268125969 : 39032268125969 ∈ P := S2 39032268125969 gbp_39032268125969 (by norm_num) (hnz (by norm_num)) (R 39032268125969 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 39032268125969 g39032268125969 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4409 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4409) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4409) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8819 : 8819 ∈ P := S2 8819 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8819 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 8819 g8819 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4421 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4421) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4421) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g52456092836056939 : 52456092836056939 ∈ P := S2 52456092836056939 gbp_52456092836056939 (by norm_num) (hnz (by norm_num)) (R 52456092836056939 (gd (by decide +kernel)))
  have g79579 : 79579 ∈ P := S2 79579 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 79579 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79579 g79579 52456092836056939 g52456092836056939 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4423 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4423) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4423) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g891652724140019407160713 : 891652724140019407160713 ∈ P := S2 891652724140019407160713 gbp_891652724140019407160713 (by norm_num) (hnz (by norm_num)) (R 891652724140019407160713 (gd (by decide +kernel)))
  have g61946923 : 61946923 ∈ P := S1 61946923 (by norm_num) (by norm_num) (hnz (by norm_num)) 891652724140019407160713 g891652724140019407160713 (gd (by decide +kernel))
  have g311 : 311 ∈ P := S1 311 (by norm_num) (by norm_num) (hnz (by norm_num)) 891652724140019407160713 g891652724140019407160713 (gd (by decide +kernel))
  exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 311 g311 61946923 g61946923 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4441 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4441) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4441) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g62564809 : 62564809 ∈ P := S2 62564809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 62564809 (gd (by decide +kernel)))
  have g79939 : 79939 ∈ P := S2 79939 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 79939 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79939 g79939 62564809 g62564809 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4447 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4447) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4447) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3917379560334902750321 : 3917379560334902750321 ∈ P := S2 3917379560334902750321 gbp_3917379560334902750321 (by norm_num) (hnz (by norm_num)) (R 3917379560334902750321 (gd (by decide +kernel)))
  have g5402189956049 : 5402189956049 ∈ P := S1 5402189956049 gbp_5402189956049 (by norm_num) (hnz (by norm_num)) 3917379560334902750321 g3917379560334902750321 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5402189956049 g5402189956049 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4451 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4451) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4451) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4094921 : 4094921 ∈ P := S2 4094921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4094921 (gd (by decide +kernel)))
  have g1117 : 1117 ∈ P := S1 1117 (by norm_num) (by norm_num) (hnz (by norm_num)) 4094921 g4094921 (gd (by decide +kernel))
  exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 4094921 g4094921 1117 g1117 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4457 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4457) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4457) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g47146147 : 47146147 ∈ P := S2 47146147 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47146147 (gd (by decide +kernel)))
  have g18919 : 18919 ∈ P := S1 18919 (by norm_num) (by norm_num) (hnz (by norm_num)) 47146147 g47146147 (gd (by decide +kernel))
  have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 47146147 g47146147 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 18919 g18919 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4463 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4463) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4463) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g856897 : 856897 ∈ P := S2 856897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 856897 (gd (by decide +kernel)))
  have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 856897 g856897 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4481 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4481) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4481) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (gd (by decide +kernel))
  have g8963 : 8963 ∈ P := S2 8963 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8963 (gd (by decide +kernel)))
  exact absurd (S3 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 8963 g8963 331 g331 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4483 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4483) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4483) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2716699 : 2716699 ∈ P := S2 2716699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2716699 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2716699 g2716699 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4493 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4493) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4493) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5400587 : 5400587 ∈ P := S2 5400587 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5400587 (gd (by decide +kernel)))
  have g1069 : 1069 ∈ P := S1 1069 (by norm_num) (by norm_num) (hnz (by norm_num)) 5400587 g5400587 (gd (by decide +kernel))
  have g4387888917696970619 : 4387888917696970619 ∈ P := S2 4387888917696970619 gbp_4387888917696970619 (by norm_num) (hnz (by norm_num)) (R 4387888917696970619 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4387888917696970619 g4387888917696970619 1069 g1069 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4507 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4507) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4507) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g97378243 : 97378243 ∈ P := S2 97378243 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 97378243 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 97378243 g97378243 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4513 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4513) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4513) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g153443 : 153443 ∈ P := S2 153443 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 153443 (gd (by decide +kernel)))
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 153443 g153443 (gd (by decide +kernel))
  have g982326659 : 982326659 ∈ P := S2 982326659 gbp_982326659 (by norm_num) (hnz (by norm_num)) (R 982326659 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 982326659 g982326659 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4517 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4517) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4517) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3761875043 : 3761875043 ∈ P := S2 3761875043 gbp_3761875043 (by norm_num) (hnz (by norm_num)) (R 3761875043 (gd (by decide +kernel)))
  have g641083 : 641083 ∈ P := S1 641083 (by norm_num) (by norm_num) (hnz (by norm_num)) 3761875043 g3761875043 (gd (by decide +kernel))
  have g293 : 293 ∈ P := S1 293 (by norm_num) (by norm_num) (hnz (by norm_num)) 641083 g641083 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 293 g293 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4523 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4523) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4523) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g22070068961 : 22070068961 ∈ P := S2 22070068961 gbp_22070068961 (by norm_num) (hnz (by norm_num)) (R 22070068961 (gd (by decide +kernel)))
  have g2134849 : 2134849 ∈ P := S1 2134849 (by norm_num) (by norm_num) (hnz (by norm_num)) 22070068961 g22070068961 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2134849 g2134849 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4547 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4547) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4547) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g27283 : 27283 ∈ P := S2 27283 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27283 (gd (by decide +kernel)))
  have g359 : 359 ∈ P := S1 359 (by norm_num) (by norm_num) (hnz (by norm_num)) 27283 g27283 (gd (by decide +kernel))
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 27283 g27283 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 359 g359 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4561 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4561) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4561) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g957811 : 957811 ∈ P := S2 957811 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 957811 (gd (by decide +kernel)))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 957811 g957811 (gd (by decide +kernel))
  have g393828579799417739 : 393828579799417739 ∈ P := S2 393828579799417739 gbp_393828579799417739 (by norm_num) (hnz (by norm_num)) (R 393828579799417739 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 393828579799417739 g393828579799417739 29 g29 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4567 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4567) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4567) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g761834731944953 : 761834731944953 ∈ P := S2 761834731944953 gbp_761834731944953 (by norm_num) (hnz (by norm_num)) (R 761834731944953 (gd (by decide +kernel)))
  have g12269 : 12269 ∈ P := S1 12269 (by norm_num) (by norm_num) (hnz (by norm_num)) 761834731944953 g761834731944953 (gd (by decide +kernel))
  have g409 : 409 ∈ P := S1 409 (by norm_num) (by norm_num) (hnz (by norm_num)) 12269 g12269 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12269 g12269 409 g409 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4583 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4583) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4583) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4331732443 : 4331732443 ∈ P := S2 4331732443 gbp_4331732443 (by norm_num) (hnz (by norm_num)) (R 4331732443 (gd (by decide +kernel)))
  have g83302547 : 83302547 ∈ P := S1 83302547 (by norm_num) (by norm_num) (hnz (by norm_num)) 4331732443 g4331732443 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83302547 g83302547 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4591 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4591) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4591) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1041501812293153 : 1041501812293153 ∈ P := S2 1041501812293153 gbp_1041501812293153 (by norm_num) (hnz (by norm_num)) (R 1041501812293153 (gd (by decide +kernel)))
  have g313139450479 : 313139450479 ∈ P := S1 313139450479 gbp_313139450479 (by norm_num) (hnz (by norm_num)) 1041501812293153 g1041501812293153 (gd (by decide +kernel))
  have g35449 : 35449 ∈ P := S1 35449 (by norm_num) (by norm_num) (hnz (by norm_num)) 313139450479 g313139450479 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 35449 g35449 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4603 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4603) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4603) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5109331 : 5109331 ∈ P := S2 5109331 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5109331 (gd (by decide +kernel)))
  have g859 : 859 ∈ P := S1 859 (by norm_num) (by norm_num) (hnz (by norm_num)) 5109331 g5109331 (gd (by decide +kernel))
  have g191926409868329 : 191926409868329 ∈ P := S2 191926409868329 gbp_191926409868329 (by norm_num) (hnz (by norm_num)) (R 191926409868329 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 191926409868329 g191926409868329 859 g859 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4621 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4621) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4621) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g1718777210686801 : 1718777210686801 ∈ P := S2 1718777210686801 gbp_1718777210686801 (by norm_num) (hnz (by norm_num)) (R 1718777210686801 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1718777210686801 g1718777210686801 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4637 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4637) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4637) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1684529714564588251289 : 1684529714564588251289 ∈ P := S2 1684529714564588251289 gbp_1684529714564588251289 (by norm_num) (hnz (by norm_num)) (R 1684529714564588251289 (gd (by decide +kernel)))
  have g753269797103501 : 753269797103501 ∈ P := S1 753269797103501 gbp_753269797103501 (by norm_num) (hnz (by norm_num)) 1684529714564588251289 g1684529714564588251289 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1684529714564588251289 g1684529714564588251289 753269797103501 g753269797103501 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4639 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4639) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4639) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (gd (by decide +kernel))
  have g8044027 : 8044027 ∈ P := S2 8044027 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8044027 (gd (by decide +kernel)))
  exact absurd (S3 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 8044027 g8044027 331 g331 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4643 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4643) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4643) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g65003 : 65003 ∈ P := S2 65003 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 65003 (gd (by decide +kernel)))
  have g5417 : 5417 ∈ P := S1 5417 (by norm_num) (by norm_num) (hnz (by norm_num)) 65003 g65003 (gd (by decide +kernel))
  have g151576833468012495731803 : 151576833468012495731803 ∈ P := S2 151576833468012495731803 gbp_151576833468012495731803 (by norm_num) (hnz (by norm_num)) (R 151576833468012495731803 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 151576833468012495731803 g151576833468012495731803 5417 g5417 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4649 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4649) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4649) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1945711102042094857507 : 1945711102042094857507 ∈ P := S2 1945711102042094857507 gbp_1945711102042094857507 (by norm_num) (hnz (by norm_num)) (R 1945711102042094857507 (gd (by decide +kernel)))
  have g1083347371 : 1083347371 ∈ P := S1 1083347371 gbp_1083347371 (by norm_num) (hnz (by norm_num)) 1945711102042094857507 g1945711102042094857507 (gd (by decide +kernel))
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 1083347371 g1083347371 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4651 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4651) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4651) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4678826633721672646448008499 : 4678826633721672646448008499 ∈ P := S2 4678826633721672646448008499 gbp_4678826633721672646448008499 (by norm_num) (hnz (by norm_num)) (R 4678826633721672646448008499 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4678826633721672646448008499 g4678826633721672646448008499 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4657 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4657) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4657) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g298049 : 298049 ∈ P := S2 298049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 298049 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 298049 g298049 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4663 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4663) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4663) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g74609 : 74609 ∈ P := S2 74609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 74609 (gd (by decide +kernel)))
  have g829 : 829 ∈ P := S1 829 (by norm_num) (by norm_num) (hnz (by norm_num)) 74609 g74609 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 74609 g74609 829 g829 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4673 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4673) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4673) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g869179 : 869179 ∈ P := S2 869179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 869179 (gd (by decide +kernel)))
  have g3343 : 3343 ∈ P := S1 3343 (by norm_num) (by norm_num) (hnz (by norm_num)) 869179 g869179 (gd (by decide +kernel))
  have g79156073686648567719857 : 79156073686648567719857 ∈ P := S2 79156073686648567719857 gbp_79156073686648567719857 (by norm_num) (hnz (by norm_num)) (R 79156073686648567719857 (gd (by decide +kernel)))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 79156073686648567719857 g79156073686648567719857 3343 g3343 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4679 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4679) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4679) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g83099041 : 83099041 ∈ P := S2 83099041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 83099041 (gd (by decide +kernel)))
  have g252667 : 252667 ∈ P := S2 252667 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 252667 (gd (by decide +kernel)))
  exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 252667 g252667 83099041 g83099041 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4703 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4703) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4703) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g28219 : 28219 ∈ P := S2 28219 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28219 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 28219 g28219 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4721 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4721) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4721) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g74525707 : 74525707 ∈ P := S2 74525707 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 74525707 (gd (by decide +kernel)))
  exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 74525707 g74525707 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4723 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4723) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4723) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g340057 : 340057 ∈ P := S2 340057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 340057 (gd (by decide +kernel)))
  have g170029 : 170029 ∈ P := S1 170029 (by norm_num) (by norm_num) (hnz (by norm_num)) 340057 g340057 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 170029 g170029 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4729 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4729) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4729) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g113497 : 113497 ∈ P := S2 113497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 113497 (gd (by decide +kernel)))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 113497 g113497 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4733 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4733) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4733) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g9467 : 9467 ∈ P := S2 9467 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9467 (gd (by decide +kernel)))
  have g263 : 263 ∈ P := S1 263 (by norm_num) (by norm_num) (hnz (by norm_num)) 9467 g9467 (gd (by decide +kernel))
  have g1612746083826217 : 1612746083826217 ∈ P := S2 1612746083826217 gbp_1612746083826217 (by norm_num) (hnz (by norm_num)) (R 1612746083826217 (gd (by decide +kernel)))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1612746083826217 g1612746083826217 263 g263 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4751 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4751) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4751) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g329645483441618940793 : 329645483441618940793 ∈ P := S2 329645483441618940793 gbp_329645483441618940793 (by norm_num) (hnz (by norm_num)) (R 329645483441618940793 (gd (by decide +kernel)))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 329645483441618940793 g329645483441618940793 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4759 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4759) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4759) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g406371011 : 406371011 ∈ P := S2 406371011 gbp_406371011 (by norm_num) (hnz (by norm_num)) (R 406371011 (gd (by decide +kernel)))
  have g1782329 : 1782329 ∈ P := S1 1782329 (by norm_num) (by norm_num) (hnz (by norm_num)) 406371011 g406371011 (gd (by decide +kernel))
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 406371011 g406371011 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 1782329 g1782329 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4783 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4783) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4783) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g105227 : 105227 ∈ P := S2 105227 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 105227 (gd (by decide +kernel)))
  have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 105227 g105227 (gd (by decide +kernel))
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (gd (by decide +kernel))
  have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 105227 g105227 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4787 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4787) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4787) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3750978313 : 3750978313 ∈ P := S2 3750978313 gbp_3750978313 (by norm_num) (hnz (by norm_num)) (R 3750978313 (gd (by decide +kernel)))
  have g665303 : 665303 ∈ P := S1 665303 (by norm_num) (by norm_num) (hnz (by norm_num)) 3750978313 g3750978313 (gd (by decide +kernel))
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 665303 g665303 (gd (by decide +kernel))
  have g2819 : 2819 ∈ P := S1 2819 (by norm_num) (by norm_num) (hnz (by norm_num)) 3750978313 g3750978313 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2819 g2819 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4789 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4789) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4789) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g17649763721 : 17649763721 ∈ P := S2 17649763721 gbp_17649763721 (by norm_num) (hnz (by norm_num)) (R 17649763721 (gd (by decide +kernel)))
  exact S6 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 17649763721 g17649763721 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4793 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4793) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4793) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1335396456216183649 : 1335396456216183649 ∈ P := S2 1335396456216183649 gbp_1335396456216183649 (by norm_num) (hnz (by norm_num)) (R 1335396456216183649 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1335396456216183649 g1335396456216183649 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4799 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4799) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4799) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g12521634938927879119370822473 : 12521634938927879119370822473 ∈ P := S2 12521634938927879119370822473 gbp_12521634938927879119370822473 (by norm_num) (hnz (by norm_num)) (R 12521634938927879119370822473 (gd (by decide +kernel)))
  have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 12521634938927879119370822473 g12521634938927879119370822473 (gd (by decide +kernel))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 12521634938927879119370822473 g12521634938927879119370822473 113 g113 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4801 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4801) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4801) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1631916425734403861555201 : 1631916425734403861555201 ∈ P := S2 1631916425734403861555201 gbp_1631916425734403861555201 (by norm_num) (hnz (by norm_num)) (R 1631916425734403861555201 (gd (by decide +kernel)))
  have g15872107 : 15872107 ∈ P := S2 15872107 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15872107 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 15872107 g15872107 1631916425734403861555201 g1631916425734403861555201 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4813 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4813) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4813) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g121129408048681 : 121129408048681 ∈ P := S2 121129408048681 gbp_121129408048681 (by norm_num) (hnz (by norm_num)) (R 121129408048681 (gd (by decide +kernel)))
  have g1021 : 1021 ∈ P := S1 1021 (by norm_num) (by norm_num) (hnz (by norm_num)) 121129408048681 g121129408048681 (gd (by decide +kernel))
  have g48131 : 48131 ∈ P := S2 48131 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48131 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 48131 g48131 1021 g1021 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4817 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4817) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4817) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g125243 : 125243 ∈ P := S2 125243 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 125243 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 125243 g125243 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4831 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4831) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4831) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g370055179721 : 370055179721 ∈ P := S2 370055179721 gbp_370055179721 (by norm_num) (hnz (by norm_num)) (R 370055179721 (gd (by decide +kernel)))
  have g1989543977 : 1989543977 ∈ P := S1 1989543977 gbp_1989543977 (by norm_num) (hnz (by norm_num)) 370055179721 g370055179721 (gd (by decide +kernel))
  exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 370055179721 g370055179721 1989543977 g1989543977 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4861 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4861) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4861) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (gd (by decide +kernel))
  have g11651646940174548353 : 11651646940174548353 ∈ P := S2 11651646940174548353 gbp_11651646940174548353 (by norm_num) (hnz (by norm_num)) (R 11651646940174548353 (gd (by decide +kernel)))
  have g245411494590643 : 245411494590643 ∈ P := S1 245411494590643 gbp_245411494590643 (by norm_num) (hnz (by norm_num)) 11651646940174548353 g11651646940174548353 (gd (by decide +kernel))
  exact absurd (S3 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 245411494590643 g245411494590643 331 g331 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4877 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4877) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4877) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g17332859 : 17332859 ∈ P := S2 17332859 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17332859 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 17332859 g17332859 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4889 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4889) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4889) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g495706700473 : 495706700473 ∈ P := S2 495706700473 gbp_495706700473 (by norm_num) (hnz (by norm_num)) (R 495706700473 (gd (by decide +kernel)))
  exact S6 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 495706700473 g495706700473 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4903 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4903) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4903) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g10024252994048198512205096321 : 10024252994048198512205096321 ∈ P := S2 10024252994048198512205096321 gbp_10024252994048198512205096321 (by norm_num) (hnz (by norm_num)) (R 10024252994048198512205096321 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 10024252994048198512205096321 g10024252994048198512205096321 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4919 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4919) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4919) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g304979 : 304979 ∈ P := S2 304979 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 304979 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 304979 g304979 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4931 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4931) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4931) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g835359462368243 : 835359462368243 ∈ P := S2 835359462368243 gbp_835359462368243 (by norm_num) (hnz (by norm_num)) (R 835359462368243 (gd (by decide +kernel)))
  have g1181017 : 1181017 ∈ P := S1 1181017 (by norm_num) (by norm_num) (hnz (by norm_num)) 835359462368243 g835359462368243 (gd (by decide +kernel))
  have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 1181017 g1181017 (gd (by decide +kernel))
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 271 g271 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4933 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4933) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4933) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (gd (by decide +kernel))
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (gd (by decide +kernel))
  have g404507 : 404507 ∈ P := S2 404507 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 404507 (gd (by decide +kernel)))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 404507 g404507 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4943 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4943) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4943) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g151288226081 : 151288226081 ∈ P := S2 151288226081 gbp_151288226081 (by norm_num) (hnz (by norm_num)) (R 151288226081 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 151288226081 g151288226081 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4951 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4951) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4951) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3900843250223369 : 3900843250223369 ∈ P := S2 3900843250223369 gbp_3900843250223369 (by norm_num) (hnz (by norm_num)) (R 3900843250223369 (gd (by decide +kernel)))
  have g22418129 : 22418129 ∈ P := S2 22418129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22418129 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 22418129 g22418129 3900843250223369 g3900843250223369 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4957 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4957) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4957) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (gd (by decide +kernel))
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (gd (by decide +kernel))
  have g198281 : 198281 ∈ P := S2 198281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 198281 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 198281 g198281 83 g83 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4967 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4967) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4967) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3670234911961 : 3670234911961 ∈ P := S2 3670234911961 gbp_3670234911961 (by norm_num) (hnz (by norm_num)) (R 3670234911961 (gd (by decide +kernel)))
  have g733753481 : 733753481 ∈ P := S1 733753481 gbp_733753481 (by norm_num) (hnz (by norm_num)) 3670234911961 g3670234911961 (gd (by decide +kernel))
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 3670234911961 g3670234911961 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 733753481 g733753481 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4973 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4973) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4973) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g368169896229773152784099 : 368169896229773152784099 ∈ P := S2 368169896229773152784099 gbp_368169896229773152784099 (by norm_num) (hnz (by norm_num)) (R 368169896229773152784099 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 368169896229773152784099 g368169896229773152784099 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4987 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4987) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4987) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g82587069555233 : 82587069555233 ∈ P := S2 82587069555233 gbp_82587069555233 (by norm_num) (hnz (by norm_num)) (R 82587069555233 (gd (by decide +kernel)))
  have g2277871 : 2277871 ∈ P := S1 2277871 (by norm_num) (by norm_num) (hnz (by norm_num)) 82587069555233 g82587069555233 (gd (by decide +kernel))
  have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 2277871 g2277871 (gd (by decide +kernel))
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2277871 g2277871 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 59 g59 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4993 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4993) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4993) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g65881544462662723 : 65881544462662723 ∈ P := S2 65881544462662723 gbp_65881544462662723 (by norm_num) (hnz (by norm_num)) (R 65881544462662723 (gd (by decide +kernel)))
  have g607 : 607 ∈ P := S1 607 (by norm_num) (by norm_num) (hnz (by norm_num)) 65881544462662723 g65881544462662723 (gd (by decide +kernel))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 65881544462662723 g65881544462662723 607 g607 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4999 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (4999) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4999) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7512807139 : 7512807139 ∈ P := S2 7512807139 gbp_7512807139 (by norm_num) (hnz (by norm_num)) (R 7512807139 (gd (by decide +kernel)))
  have g212317529 : 212317529 ∈ P := S2 212317529 gbp_212317529 (by norm_num) (hnz (by norm_num)) (R 212317529 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 212317529 g212317529 7512807139 g7512807139 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5011 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (5011) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5011) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g230507 : 230507 ∈ P := S2 230507 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 230507 (gd (by decide +kernel)))
  have g337 : 337 ∈ P := S1 337 (by norm_num) (by norm_num) (hnz (by norm_num)) 230507 g230507 (gd (by decide +kernel))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 337 g337 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5021 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (5021) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5021) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2189109945102978940739 : 2189109945102978940739 ∈ P := S2 2189109945102978940739 gbp_2189109945102978940739 (by norm_num) (hnz (by norm_num)) (R 2189109945102978940739 (gd (by decide +kernel)))
  have g659 : 659 ∈ P := S1 659 (by norm_num) (by norm_num) (hnz (by norm_num)) 2189109945102978940739 g2189109945102978940739 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2189109945102978940739 g2189109945102978940739 659 g659 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5039 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (5039) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5039) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g111881409118819 : 111881409118819 ∈ P := S2 111881409118819 gbp_111881409118819 (by norm_num) (hnz (by norm_num)) (R 111881409118819 (gd (by decide +kernel)))
  have g3789329 : 3789329 ∈ P := S2 3789329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3789329 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3789329 g3789329 111881409118819 g111881409118819 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5051 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (5051) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5051) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g220670509473477955369 : 220670509473477955369 ∈ P := S2 220670509473477955369 gbp_220670509473477955369 (by norm_num) (hnz (by norm_num)) (R 220670509473477955369 (gd (by decide +kernel)))
  have g305845392958487 : 305845392958487 ∈ P := S1 305845392958487 gbp_305845392958487 (by norm_num) (hnz (by norm_num)) 220670509473477955369 g220670509473477955369 (gd (by decide +kernel))
  have g4247852679979 : 4247852679979 ∈ P := S1 4247852679979 gbp_4247852679979 (by norm_num) (hnz (by norm_num)) 305845392958487 g305845392958487 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 220670509473477955369 g220670509473477955369 4247852679979 g4247852679979 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5059 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (5059) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5059) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g7764092788452170564675921 : 7764092788452170564675921 ∈ P := S2 7764092788452170564675921 gbp_7764092788452170564675921 (by norm_num) (hnz (by norm_num)) (R 7764092788452170564675921 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 7764092788452170564675921 g7764092788452170564675921 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5081 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (5081) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5081) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10163 : 10163 ∈ P := S2 10163 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10163 (gd (by decide +kernel)))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 10163 g10163 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5099 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (5099) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5099) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g77137673 : 77137673 ∈ P := S2 77137673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 77137673 (gd (by decide +kernel)))
  exact S6 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 77137673 g77137673 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5101 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (5101) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5101) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g217472507589993611 : 217472507589993611 ∈ P := S2 217472507589993611 gbp_217472507589993611 (by norm_num) (hnz (by norm_num)) (R 217472507589993611 (gd (by decide +kernel)))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 217472507589993611 g217472507589993611 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5107 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (5107) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5107) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4643260184543803077093887219 : 4643260184543803077093887219 ∈ P := S2 4643260184543803077093887219 gbp_4643260184543803077093887219 (by norm_num) (hnz (by norm_num)) (R 4643260184543803077093887219 (gd (by decide +kernel)))
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 4643260184543803077093887219 g4643260184543803077093887219 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4643260184543803077093887219 g4643260184543803077093887219 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5113 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (5113) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5113) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10399843 : 10399843 ∈ P := S2 10399843 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10399843 (gd (by decide +kernel)))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 10399843 g10399843 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 10399843 g10399843 13 g13 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5147 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (5147) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5147) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g39224273746873390625987 : 39224273746873390625987 ∈ P := S2 39224273746873390625987 gbp_39224273746873390625987 (by norm_num) (hnz (by norm_num)) (R 39224273746873390625987 (gd (by decide +kernel)))
  have g14951 : 14951 ∈ P := S1 14951 (by norm_num) (by norm_num) (hnz (by norm_num)) 39224273746873390625987 g39224273746873390625987 (gd (by decide +kernel))
  have g55124371 : 55124371 ∈ P := S2 55124371 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55124371 (gd (by decide +kernel)))
  have g2267 : 2267 ∈ P := S1 2267 (by norm_num) (by norm_num) (hnz (by norm_num)) 55124371 g55124371 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2267 g2267 14951 g14951 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5153 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (5153) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5153) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g51636283387009 : 51636283387009 ∈ P := S2 51636283387009 gbp_51636283387009 (by norm_num) (hnz (by norm_num)) (R 51636283387009 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 51636283387009 g51636283387009 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5167 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (5167) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5167) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g148913160827616795386223669977 : 148913160827616795386223669977 ∈ P := S2 148913160827616795386223669977 gbp_148913160827616795386223669977 (by norm_num) (hnz (by norm_num)) (R 148913160827616795386223669977 (gd (by decide +kernel)))
  have g62636487137657 : 62636487137657 ∈ P := S2 62636487137657 gbp_62636487137657 (by norm_num) (hnz (by norm_num)) (R 62636487137657 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 62636487137657 g62636487137657 148913160827616795386223669977 g148913160827616795386223669977 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5171 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (5171) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5171) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (gd (by decide +kernel))
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (gd (by decide +kernel))
  have g33679389759083 : 33679389759083 ∈ P := S2 33679389759083 gbp_33679389759083 (by norm_num) (hnz (by norm_num)) (R 33679389759083 (gd (by decide +kernel)))
  have g311846201473 : 311846201473 ∈ P := S1 311846201473 gbp_311846201473 (by norm_num) (hnz (by norm_num)) 33679389759083 g33679389759083 (gd (by decide +kernel))
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 311846201473 g311846201473 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5189 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (5189) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5189) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g259451 : 259451 ∈ P := S2 259451 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 259451 (gd (by decide +kernel)))
  have g7207 : 7207 ∈ P := S1 7207 (by norm_num) (by norm_num) (hnz (by norm_num)) 259451 g259451 (gd (by decide +kernel))
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 7207 g7207 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5197 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (5197) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5197) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1539883780681 : 1539883780681 ∈ P := S2 1539883780681 gbp_1539883780681 (by norm_num) (hnz (by norm_num)) (R 1539883780681 (gd (by decide +kernel)))
  have g540677 : 540677 ∈ P := S1 540677 (by norm_num) (by norm_num) (hnz (by norm_num)) 1539883780681 g1539883780681 (gd (by decide +kernel))
  have g2213923 : 2213923 ∈ P := S2 2213923 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2213923 (gd (by decide +kernel)))
  have g553481 : 553481 ∈ P := S1 553481 (by norm_num) (by norm_num) (hnz (by norm_num)) 2213923 g2213923 (gd (by decide +kernel))
  exact absurd (S3 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 553481 g553481 540677 g540677 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

theorem gbc_0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([3797, 3803, 3821, 3823, 3833, 3851, 3853, 3863, 3877, 3881, 3889, 3907] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_3797 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3803 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3821 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3823 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3833 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3851 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3853 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3863 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3877 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3881 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3889 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3907 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([3917, 3919, 3923, 3929, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_3917 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3919 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3923 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3929 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3943 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3947 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3967 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3989 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4001 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4003 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4007 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4013 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([4019, 4027, 4049, 4051, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_4019 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4027 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4049 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4051 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4073 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4079 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4091 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4093 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4099 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4111 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4127 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4129 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4229, 4241, 4243, 4253] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_4133 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4139 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4157 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4159 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4177 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4201 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4211 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4217 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4229 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4241 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4243 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4253 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([4259, 4261, 4271, 4273, 4283, 4297, 4327, 4349, 4357, 4363, 4373, 4391] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_4259 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4261 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4271 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4273 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4283 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4297 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4327 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4349 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4357 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4363 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4373 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4391 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_4397 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4409 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4421 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4423 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4441 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4447 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4451 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4457 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4463 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4481 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4483 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4493 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([4507, 4513, 4517, 4523, 4547, 4561, 4567, 4583, 4591, 4603, 4621, 4637] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_4507 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4513 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4517 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4523 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4547 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4561 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4567 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4583 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4591 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4603 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4621 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4637 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4703, 4721, 4723, 4729] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_4639 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4643 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4649 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4651 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4657 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4663 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4673 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4679 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4703 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4721 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4723 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4729 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_4733 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4751 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4759 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4783 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4787 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4789 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4793 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4799 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4801 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4813 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4817 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4831 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_9 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([4861, 4877, 4889, 4903, 4919, 4931, 4933, 4943, 4951, 4957, 4967, 4973] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_4861 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4877 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4889 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4903 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4919 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4931 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4933 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4943 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4951 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4957 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4967 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4973 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_10 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([4987, 4993, 4999, 5011, 5021, 5039, 5051, 5059, 5081, 5099, 5101, 5107] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_4987 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4993 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4999 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5011 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5021 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5039 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5051 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5059 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5081 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5099 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5101 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5107 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_11 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([5113, 5147, 5153, 5167, 5171, 5189, 5197] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_5113 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5147 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5153 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5167 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5171 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5189 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5197 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gb_killS {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([3797, 3803, 3821, 3823, 3833, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3917, 3919, 3923, 3929, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4229, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4297, 4327, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4523, 4547, 4561, 4567, 4583, 4591, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4877, 4889, 4903, 4919, 4931, 4933, 4943, 4951, 4957, 4967, 4973, 4987, 4993, 4999, 5011, 5021, 5039, 5051, 5059, 5081, 5099, 5101, 5107, 5113, 5147, 5153, 5167, 5171, 5189, 5197] : List ℕ)) (hqa : q ∣ m) : False := by
  have hs' : q ∈ ([3797, 3803, 3821, 3823, 3833, 3851, 3853, 3863, 3877, 3881, 3889, 3907] : List ℕ) ++ ([3917, 3919, 3923, 3929, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013] : List ℕ) ++ ([4019, 4027, 4049, 4051, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129] : List ℕ) ++ ([4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4229, 4241, 4243, 4253] : List ℕ) ++ ([4259, 4261, 4271, 4273, 4283, 4297, 4327, 4349, 4357, 4363, 4373, 4391] : List ℕ) ++ ([4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493] : List ℕ) ++ ([4507, 4513, 4517, 4523, 4547, 4561, 4567, 4583, 4591, 4603, 4621, 4637] : List ℕ) ++ ([4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4703, 4721, 4723, 4729] : List ℕ) ++ ([4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831] : List ℕ) ++ ([4861, 4877, 4889, 4903, 4919, 4931, 4933, 4943, 4951, 4957, 4967, 4973] : List ℕ) ++ ([4987, 4993, 4999, 5011, 5021, 5039, 5051, 5059, 5081, 5099, 5101, 5107] : List ℕ) ++ ([5113, 5147, 5153, 5167, 5171, 5189, 5197] : List ℕ) := hs
  simp only [List.mem_append] at hs'
  rcases hs' with ((((((((((c0 | c1) | c2) | c3) | c4) | c5) | c6) | c7) | c8) | c9) | c10) | c11
  · exact gbc_0 hP hzP E hpar q c0 hqa
  · exact gbc_1 hP hzP E hpar q c1 hqa
  · exact gbc_2 hP hzP E hpar q c2 hqa
  · exact gbc_3 hP hzP E hpar q c3 hqa
  · exact gbc_4 hP hzP E hpar q c4 hqa
  · exact gbc_5 hP hzP E hpar q c5 hqa
  · exact gbc_6 hP hzP E hpar q c6 hqa
  · exact gbc_7 hP hzP E hpar q c7 hqa
  · exact gbc_8 hP hzP E hpar q c8 hqa
  · exact gbc_9 hP hzP E hpar q c9 hqa
  · exact gbc_10 hP hzP E hpar q c10 hqa
  · exact gbc_11 hP hzP E hpar q c11 hqa

theorem gb_cov {R K : List ℕ} {lo len F : ℕ}
    (h : (List.range' lo len).all (fun k => (List.range' 2 F).any (fun f => k % f == 0) || R.elem k ||
      K.elem k) = true) :
    ∀ q, q.Prime → F + 2 ≤ q → lo ≤ q → q < lo + len → q ∈ R ∨ q ∈ K := by
  intro q hq hF h1 h2
  have hk := List.all_eq_true.mp h q (List.mem_range'_1.mpr ⟨h1, h2⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hk
  rcases hk with (⟨f, hf, hfz⟩ | h0) | h0
  · have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f (Nat.dvd_of_mod_eq_zero hfz) with rfl | rfl <;> omega
  · exact Or.inl h0
  · exact Or.inr h0

theorem gb_v0 : (List.range' 3794 400).all (fun k => (List.range' 2 72).any (fun f => k % f == 0) ||
    ([3847, 3911, 3931, 4021, 4057, 4153, 4219, 4231, 4289, 4337, 4339, 4519, 4549, 4597, 4691, 4871, 4909, 4937, 4969, 5003, 5009, 5023, 5077, 5087, 5119, 5179] : List ℕ).elem k || ([3797, 3803, 3821, 3823, 3833, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3917, 3919, 3923, 3929, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4229, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4297, 4327, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4523, 4547, 4561, 4567, 4583, 4591, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4877, 4889, 4903, 4919, 4931, 4933, 4943, 4951, 4957, 4967, 4973, 4987, 4993, 4999, 5011, 5021, 5039, 5051, 5059, 5081, 5099, 5101, 5107, 5113, 5147, 5153, 5167, 5171, 5189, 5197] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v1 : (List.range' 4194 400).all (fun k => (List.range' 2 72).any (fun f => k % f == 0) ||
    ([3847, 3911, 3931, 4021, 4057, 4153, 4219, 4231, 4289, 4337, 4339, 4519, 4549, 4597, 4691, 4871, 4909, 4937, 4969, 5003, 5009, 5023, 5077, 5087, 5119, 5179] : List ℕ).elem k || ([3797, 3803, 3821, 3823, 3833, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3917, 3919, 3923, 3929, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4229, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4297, 4327, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4523, 4547, 4561, 4567, 4583, 4591, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4877, 4889, 4903, 4919, 4931, 4933, 4943, 4951, 4957, 4967, 4973, 4987, 4993, 4999, 5011, 5021, 5039, 5051, 5059, 5081, 5099, 5101, 5107, 5113, 5147, 5153, 5167, 5171, 5189, 5197] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v2 : (List.range' 4594 400).all (fun k => (List.range' 2 72).any (fun f => k % f == 0) ||
    ([3847, 3911, 3931, 4021, 4057, 4153, 4219, 4231, 4289, 4337, 4339, 4519, 4549, 4597, 4691, 4871, 4909, 4937, 4969, 5003, 5009, 5023, 5077, 5087, 5119, 5179] : List ℕ).elem k || ([3797, 3803, 3821, 3823, 3833, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3917, 3919, 3923, 3929, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4229, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4297, 4327, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4523, 4547, 4561, 4567, 4583, 4591, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4877, 4889, 4903, 4919, 4931, 4933, 4943, 4951, 4957, 4967, 4973, 4987, 4993, 4999, 5011, 5021, 5039, 5051, 5059, 5081, 5099, 5101, 5107, 5113, 5147, 5153, 5167, 5171, 5189, 5197] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v3 : (List.range' 4994 207).all (fun k => (List.range' 2 72).any (fun f => k % f == 0) ||
    ([3847, 3911, 3931, 4021, 4057, 4153, 4219, 4231, 4289, 4337, 4339, 4519, 4549, 4597, 4691, 4871, 4909, 4937, 4969, 5003, 5009, 5023, 5077, 5087, 5119, 5179] : List ℕ).elem k || ([3797, 3803, 3821, 3823, 3833, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3917, 3919, 3923, 3929, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4229, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4297, 4327, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4523, 4547, 4561, 4567, 4583, 4591, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4877, 4889, 4903, 4919, 4931, 4933, 4943, 4951, 4957, 4967, 4973, 4987, 4993, 4999, 5011, 5021, 5039, 5051, 5059, 5081, 5099, 5101, 5107, 5113, 5147, 5153, 5167, 5171, 5189, 5197] : List ℕ).elem k) = true := by decide +kernel

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨A1 + A2, fun n h hiff he hpar x4 x5 x6 x7 x8 x9 x10 x11 hgt x13 => ?_⟩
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
  have hzP : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  rw [he, ha] at E
  have hcov : ∀ q, q.Prime → 3793 < q → q ≤ 5200 → q ∈ ([3847, 3911, 3931, 4021, 4057, 4153, 4219, 4231, 4289, 4337, 4339, 4519, 4549, 4597, 4691, 4871, 4909, 4937, 4969, 5003, 5009, 5023, 5077, 5087, 5119, 5179] : List ℕ) ∨ q ∈ ([3797, 3803, 3821, 3823, 3833, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3917, 3919, 3923, 3929, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4229, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4297, 4327, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4523, 4547, 4561, 4567, 4583, 4591, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4877, 4889, 4903, 4919, 4931, 4933, 4943, 4951, 4957, 4967, 4973, 4987, 4993, 4999, 5011, 5021, 5039, 5051, 5059, 5081, 5099, 5101, 5107, 5113, 5147, 5153, 5167, 5171, 5189, 5197] : List ℕ) := by
    intro q hq hlo hhi
    by_cases b0 : q < 4194
    · exact gb_cov gb_v0 q hq (by omega) (by omega) b0
    by_cases b1 : q < 4594
    · exact gb_cov gb_v1 q hq (by omega) (by omega) b1
    by_cases b2 : q < 4994
    · exact gb_cov gb_v2 q hq (by omega) (by omega) b2
    exact gb_cov gb_v3 q hq (by omega) (by omega) (by omega)
  have hS' : ∀ q, q.Prime → q ∣ padicValNat 2 n → q ≠ 3 → q ≤ 5200 → q ∈ ([3847, 3911, 3931, 4021, 4057, 4153, 4219, 4231, 4289, 4337, 4339, 4519, 4549, 4597, 4691, 4871, 4909, 4937, 4969, 5003, 5009, 5023, 5077, 5087, 5119, 5179] : List ℕ) := by
    intro q hq hqa e1 hY
    rcases hcov q hq (hgt q hq hqa e1) hY with hr | hk
    · exact hr
    · exact (gb_killS hP hzP E hpar q hk hqa).elim
  by_cases hy : ∃ q, q.Prime ∧ q ∣ padicValNat 2 n ∧ q ≠ 3 ∧ q ≤ 5200
  · have := h1 n h hiff he hpar x4 x5 x6 x7 x8 x9 x10 x11 hgt hS' hy x13
    omega
  · have hgt' : ∀ q, q.Prime → q ∣ padicValNat 2 n → q ≠ 3 → 5200 < q := by
      intro q hq hqa e1
      by_contra hc
      exact hy ⟨q, hq, hqa, e1, by omega⟩
    have := h2 n h hiff he hpar x4 x5 x6 x7 x8 x9 x10 x11 hgt' x13
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
