import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1 (3 is the only repeated odd prime of n, its exponent is 13, a = padicValNat 2 n is odd, the parent's conditions, and no prime 401..3613 divides a) by extending the prime sieve on a
-- from 3613 to 5200: of the 187 primes q in (3613, 5200], 145 are shown not to divide a.
--
-- Notation as in the parent files: P = the simple odd primes of n, balance equation
--   (2^a + 1)(1 + 3^13) prod_P (p + 1) = 2^(a+1) 3^13 prod_P p.
--
-- PROVED BELOW, no hypothesis needed:
--   kill lemmas, one for each of the 145 primes q: the chain starts at a prime r of 2^q + 1 (q odd, a odd multiple of q),
--     taken from the known factorizations (factordb) and re-checked by divisibility in Lean (kernel arithmetic),
--     or at the forced primes of the kernel; odd primes other than the repeated one of p + 1 for a simple p are
--     simple again; each chain ends in a square dividing some p + 1 or 2^a + 1 (44), a prime with two
--     sources (101), or the 5-adic budget (0).  Primes below 10^8 are checked by norm_num, larger ones by a
--     Lucas (Pratt) certificate (gb_lucas_cert, from Mathlib lucas_primality).
--   gb_v<i>, gb_cov: kernel computations that every prime in (3613, 5200] is killed or in R (trial division by
--     2..73 rules out composite numbers).
--
-- R = the 42 primes in (3613, 5200] left open: 3617, 3631, 3643, 3659, 3671, 3673, 3697, 3733, 3739, 3793, 3847, 3851, 3911, 3931, 4021, 4057, 4091, 4153, 4219, 4231, 4289, 4297, 4337, 4339, 4357, 4519, 4549, 4597, 4637, 4691, 4801, 4871, 4909, 4937, 4969, 5003, 5009, 5023, 5077, 5087, 5119, 5179.
-- H1 (OPEN): the parent conditions with the sieve extended to 5200 (no prime 401..5200 outside R divides a), and some prime 401..5200 (necessarily in R) divides a.
-- H2 (OPEN): the parent conditions with the bound raised: no prime 401..5200 divides a.
-- Both keep all parent conditions. No known unitary perfect number satisfies them.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

-- H1: a prime of R divides a.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (3 ∣ padicValNat 2 n ∨ 5 ∣ padicValNat 2 n ∨ 7 ∣ padicValNat 2 n) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d, 2 ≤ d → d ≤ 400 → d % 2 = 1 → d ∉ ({3, 5, 7, 269, 353, 383} : Finset ℕ) → ¬ d ∣ padicValNat 2 n) →
    (∀ q, q.Prime → 401 ≤ q → q ≤ 5200 → q ∉ ([3617, 3631, 3643, 3659, 3671, 3673, 3697, 3733, 3739, 3793, 3847, 3851, 3911, 3931, 4021, 4057, 4091, 4153, 4219, 4231, 4289, 4297, 4337, 4339, 4357, 4519, 4549, 4597, 4637, 4691, 4801, 4871, 4909, 4937, 4969, 5003, 5009, 5023, 5077, 5087, 5119, 5179] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q, q.Prime ∧ 401 ≤ q ∧ q ≤ 5200 ∧ q ∣ padicValNat 2 n) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 8) →
    padicValNat 2 n ≤ A

-- H2: the parent family with the sieve bound raised to 5200.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (3 ∣ padicValNat 2 n ∨ 5 ∣ padicValNat 2 n ∨ 7 ∣ padicValNat 2 n) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d, 2 ≤ d → d ≤ 400 → d % 2 = 1 → d ∉ ({3, 5, 7, 269, 353, 383} : Finset ℕ) → ¬ d ∣ padicValNat 2 n) →
    (∀ q, q.Prime → 401 ≤ q → q ≤ 5200 → ¬ q ∣ padicValNat 2 n) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 8) →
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
theorem gbp_81006573434313583697 : Nat.Prime 81006573434313583697 :=
  gb_lucas_cert 81006573434313583697 3 [(2, 4), (23, 1), (467, 1), (3623, 1), (89809, 1), (1448663, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_496634233 : Nat.Prime 496634233 :=
  gb_lucas_cert 496634233 5 [(2, 3), (3, 1), (227, 1), (91159, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_10565935538455296775479673 : Nat.Prime 10565935538455296775479673 :=
  gb_lucas_cert 10565935538455296775479673 5 [(2, 3), (3, 4), (19, 1), (71, 1), (3623, 1), (6717629, 1), (496634233, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_496634233 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_39043631441 : Nat.Prime 39043631441 :=
  gb_lucas_cert 39043631441 3 [(2, 4), (5, 1), (11, 2), (1109, 1), (3637, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1017742123 : Nat.Prime 1017742123 :=
  gb_lucas_cert 1017742123 5 [(2, 1), (3, 2), (3677, 1), (15377, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_30073060607559451 : Nat.Prime 30073060607559451 :=
  gb_lucas_cert 30073060607559451 11 [(2, 1), (3, 1), (5, 2), (13, 1), (59, 2), (661, 1), (1811, 1), (3701, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_452647820561 : Nat.Prime 452647820561 :=
  gb_lucas_cert 452647820561 7 [(2, 4), (5, 1), (13, 1), (37, 1), (3163, 1), (3719, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_103938577 : Nat.Prime 103938577 :=
  gb_lucas_cert 103938577 5 [(2, 4), (3, 1), (7, 1), (83, 1), (3727, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_278317005286147859 : Nat.Prime 278317005286147859 :=
  gb_lucas_cert 278317005286147859 6 [(2, 1), (3767, 1), (2009881, 1), (18379927, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_3720619693979 : Nat.Prime 3720619693979 :=
  gb_lucas_cert 3720619693979 6 [(2, 1), (11, 1), (3767, 1), (44894897, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_248767952816470123 : Nat.Prime 248767952816470123 :=
  gb_lucas_cert 248767952816470123 11 [(2, 1), (3, 3), (7, 1), (773, 1), (947, 1), (3779, 1), (237901, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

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
theorem gbp_5588067427 : Nat.Prime 5588067427 :=
  gb_lucas_cert 5588067427 3 [(2, 1), (3, 1), (233, 1), (1031, 1), (3877, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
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
theorem gbp_2827782322058633 : Nat.Prime 2827782322058633 :=
  gb_lucas_cert 2827782322058633 3 [(2, 3), (2437, 1), (4423, 1), (32793179, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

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
theorem gbp_2101732393 : Nat.Prime 2101732393 :=
  gb_lucas_cert 2101732393 5 [(2, 3), (3, 1), (4481, 1), (19543, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1050866197 : Nat.Prime 1050866197 :=
  gb_lucas_cert 1050866197 2 [(2, 2), (3, 1), (4481, 1), (19543, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_525433099 : Nat.Prime 525433099 :=
  gb_lucas_cert 525433099 7 [(2, 1), (3, 1), (4481, 1), (19543, 1)] (by norm_num)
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
theorem gbp_7763157682619 : Nat.Prime 7763157682619 :=
  gb_lucas_cert 7763157682619 2 [(2, 1), (13, 1), (751, 1), (14437, 1), (27539, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5256896226853170685138931 : Nat.Prime 5256896226853170685138931 :=
  gb_lucas_cert 5256896226853170685138931 6 [(2, 1), (5, 1), (137, 1), (4649, 1), (106319, 1), (7763157682619, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_7763157682619 | norm_num)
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
theorem gbp_191885099401 : Nat.Prime 191885099401 :=
  gb_lucas_cert 191885099401 33 [(2, 3), (3, 2), (5, 2), (4723, 1), (22571, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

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
theorem gbk_3623 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3623) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3623) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g81006573434313583697 : 81006573434313583697 ∈ P := S2 81006573434313583697 gbp_81006573434313583697 (by norm_num) (hnz (by norm_num)) (R 81006573434313583697 (gd (by decide +kernel)))
  have g256901 : 256901 ∈ P := S1 256901 (by norm_num) (by norm_num) (hnz (by norm_num)) 81006573434313583697 g81006573434313583697 (gd (by decide +kernel))
  have g10565935538455296775479673 : 10565935538455296775479673 ∈ P := S2 10565935538455296775479673 gbp_10565935538455296775479673 (by norm_num) (hnz (by norm_num)) (R 10565935538455296775479673 (gd (by decide +kernel)))
  exact absurd (S3 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 10565935538455296775479673 g10565935538455296775479673 256901 g256901 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3637 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3637) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3637) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g39043631441 : 39043631441 ∈ P := S2 39043631441 gbp_39043631441 (by norm_num) (hnz (by norm_num)) (R 39043631441 (gd (by decide +kernel)))
  have g2269 : 2269 ∈ P := S1 2269 (by norm_num) (by norm_num) (hnz (by norm_num)) 39043631441 g39043631441 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2269 g2269 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3677 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3677) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3677) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1017742123 : 1017742123 ∈ P := S2 1017742123 gbp_1017742123 (by norm_num) (hnz (by norm_num)) (R 1017742123 (gd (by decide +kernel)))
  have g1253377 : 1253377 ∈ P := S1 1253377 (by norm_num) (by norm_num) (hnz (by norm_num)) 1017742123 g1017742123 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1017742123 g1017742123 1253377 g1253377 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3691 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3691) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3691) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g22147 : 22147 ∈ P := S2 22147 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22147 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 22147 g22147 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3701 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3701) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3701) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g30073060607559451 : 30073060607559451 ∈ P := S2 30073060607559451 gbp_30073060607559451 (by norm_num) (hnz (by norm_num)) (R 30073060607559451 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 30073060607559451 g30073060607559451 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3709 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3709) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3709) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3538387 : 3538387 ∈ P := S2 3538387 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3538387 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3538387 g3538387 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3719 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3719) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3719) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g452647820561 : 452647820561 ∈ P := S2 452647820561 gbp_452647820561 (by norm_num) (hnz (by norm_num)) (R 452647820561 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 452647820561 g452647820561 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3727 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3727) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3727) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g103938577 : 103938577 ∈ P := S2 103938577 gbp_103938577 (by norm_num) (hnz (by norm_num)) (R 103938577 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 103938577 g103938577 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3761 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3761) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3761) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g30089 : 30089 ∈ P := S2 30089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30089 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 30089 g30089 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3767 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3767) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3767) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g278317005286147859 : 278317005286147859 ∈ P := S2 278317005286147859 gbp_278317005286147859 (by norm_num) (hnz (by norm_num)) (R 278317005286147859 (gd (by decide +kernel)))
  have g3720619693979 : 3720619693979 ∈ P := S2 3720619693979 gbp_3720619693979 (by norm_num) (hnz (by norm_num)) (R 3720619693979 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3720619693979 g3720619693979 278317005286147859 g278317005286147859 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3769 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3769) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3769) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g37691 : 37691 ∈ P := S2 37691 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37691 (gd (by decide +kernel)))
  have g349 : 349 ∈ P := S1 349 (by norm_num) (by norm_num) (hnz (by norm_num)) 37691 g37691 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 349 g349 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3779 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3779) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3779) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g248767952816470123 : 248767952816470123 ∈ P := S2 248767952816470123 gbp_248767952816470123 (by norm_num) (hnz (by norm_num)) (R 248767952816470123 (gd (by decide +kernel)))
  have g40559 : 40559 ∈ P := S1 40559 (by norm_num) (by norm_num) (hnz (by norm_num)) 248767952816470123 g248767952816470123 (gd (by decide +kernel))
  have g1229 : 1229 ∈ P := S1 1229 (by norm_num) (by norm_num) (hnz (by norm_num)) 248767952816470123 g248767952816470123 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1229 g1229 40559 g40559 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3797 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3797) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3797) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g82867550762433259 : 82867550762433259 ∈ P := S2 82867550762433259 gbp_82867550762433259 (by norm_num) (hnz (by norm_num)) (R 82867550762433259 (gd (by decide +kernel)))
  have g1039 : 1039 ∈ P := S1 1039 (by norm_num) (by norm_num) (hnz (by norm_num)) 82867550762433259 g82867550762433259 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 82867550762433259 g82867550762433259 1039 g1039 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3803 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3803) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3803) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g16794049 : 16794049 ∈ P := S2 16794049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16794049 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 16794049 g16794049 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3821 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3821) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3821) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7643 : 7643 ∈ P := S2 7643 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7643 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 7643 g7643 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3823 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3823) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3823) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2819623067 : 2819623067 ∈ P := S2 2819623067 gbp_2819623067 (by norm_num) (hnz (by norm_num)) (R 2819623067 (gd (by decide +kernel)))
  have g144241 : 144241 ∈ P := S1 144241 (by norm_num) (by norm_num) (hnz (by norm_num)) 2819623067 g2819623067 (gd (by decide +kernel))
  have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 2819623067 g2819623067 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 144241 g144241 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3833 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3833) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3833) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g9159375131 : 9159375131 ∈ P := S2 9159375131 gbp_9159375131 (by norm_num) (hnz (by norm_num)) (R 9159375131 (gd (by decide +kernel)))
  have g1031 : 1031 ∈ P := S1 1031 (by norm_num) (by norm_num) (hnz (by norm_num)) 9159375131 g9159375131 (gd (by decide +kernel))
  exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 9159375131 g9159375131 1031 g1031 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3853 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3853) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3853) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g187664764003650429629363 : 187664764003650429629363 ∈ P := S2 187664764003650429629363 gbp_187664764003650429629363 (by norm_num) (hnz (by norm_num)) (R 187664764003650429629363 (gd (by decide +kernel)))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 187664764003650429629363 g187664764003650429629363 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3863 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3863) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3863) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g25055419 : 25055419 ∈ P := S2 25055419 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25055419 (gd (by decide +kernel)))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 25055419 g25055419 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 25055419 g25055419 29 g29 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3877 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3877) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3877) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g5588067427 : 5588067427 ∈ P := S2 5588067427 gbp_5588067427 (by norm_num) (hnz (by norm_num)) (R 5588067427 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 5588067427 g5588067427 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3881 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3881) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3881) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g69859 : 69859 ∈ P := S2 69859 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 69859 (gd (by decide +kernel)))
  have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 69859 g69859 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3889 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3889) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3889) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g173290653358849764593 : 173290653358849764593 ∈ P := S2 173290653358849764593 gbp_173290653358849764593 (by norm_num) (hnz (by norm_num)) (R 173290653358849764593 (gd (by decide +kernel)))
  have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 173290653358849764593 g173290653358849764593 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 113 g113 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3907 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3907) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3907) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1753130341099 : 1753130341099 ∈ P := S2 1753130341099 gbp_1753130341099 (by norm_num) (hnz (by norm_num)) (R 1753130341099 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1753130341099 g1753130341099 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3917 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3917) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3917) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g31337 : 31337 ∈ P := S2 31337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31337 (gd (by decide +kernel)))
  have g1741 : 1741 ∈ P := S1 1741 (by norm_num) (by norm_num) (hnz (by norm_num)) 31337 g31337 (gd (by decide +kernel))
  have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 1741 g1741 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3919 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3919) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3919) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g30967939 : 30967939 ∈ P := S2 30967939 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30967939 (gd (by decide +kernel)))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 30967939 g30967939 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 30967939 g30967939 29 g29 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3923 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3923) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3923) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (gd (by decide +kernel))
  have g10953017 : 10953017 ∈ P := S2 10953017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10953017 (gd (by decide +kernel)))
  have g467 : 467 ∈ P := S1 467 (by norm_num) (by norm_num) (hnz (by norm_num)) 10953017 g10953017 (gd (by decide +kernel))
  exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 467 g467 103 g103 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3929 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3929) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3929) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g86445859 : 86445859 ∈ P := S2 86445859 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 86445859 (gd (by decide +kernel)))
  have g2640289 : 2640289 ∈ P := S2 2640289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2640289 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2640289 g2640289 86445859 g86445859 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3943 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3943) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3943) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g201061457 : 201061457 ∈ P := S2 201061457 gbp_201061457 (by norm_num) (hnz (by norm_num)) (R 201061457 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 201061457 g201061457 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3947 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3947) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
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
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3967) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3967) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g111607579 : 111607579 ∈ P := S2 111607579 gbp_111607579 (by norm_num) (hnz (by norm_num)) (R 111607579 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 111607579 g111607579 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3989 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3989) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3989) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10626791737 : 10626791737 ∈ P := S2 10626791737 gbp_10626791737 (by norm_num) (hnz (by norm_num)) (R 10626791737 (gd (by decide +kernel)))
  exact S6 269 (by norm_num) (by norm_num) (hnz (by norm_num)) 10626791737 g10626791737 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4001 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4001) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4001) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g248774179 : 248774179 ∈ P := S2 248774179 gbp_248774179 (by norm_num) (hnz (by norm_num)) (R 248774179 (gd (by decide +kernel)))
  have g32009 : 32009 ∈ P := S2 32009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32009 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 32009 g32009 248774179 g248774179 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4003 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4003) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4003) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g53455032844993876913249 : 53455032844993876913249 ∈ P := S2 53455032844993876913249 gbp_53455032844993876913249 (by norm_num) (hnz (by norm_num)) (R 53455032844993876913249 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 53455032844993876913249 g53455032844993876913249 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4007 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4007) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4007) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8751289 : 8751289 ∈ P := S2 8751289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8751289 (gd (by decide +kernel)))
  have g875129 : 875129 ∈ P := S1 875129 (by norm_num) (by norm_num) (hnz (by norm_num)) 8751289 g8751289 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8751289 g8751289 875129 g875129 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4013 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4013) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4013) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g2094787 : 2094787 ∈ P := S2 2094787 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2094787 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2094787 g2094787 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4019 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4019) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4019) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g17839485885409 : 17839485885409 ∈ P := S2 17839485885409 gbp_17839485885409 (by norm_num) (hnz (by norm_num)) (R 17839485885409 (gd (by decide +kernel)))
  have g1286081 : 1286081 ∈ P := S2 1286081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1286081 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1286081 g1286081 17839485885409 g17839485885409 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4027 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4027) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4027) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2673929 : 2673929 ∈ P := S2 2673929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2673929 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2673929 g2673929 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4049 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4049) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4049) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3984217 : 3984217 ∈ P := S2 3984217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3984217 (gd (by decide +kernel)))
  have g72883 : 72883 ∈ P := S2 72883 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 72883 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 72883 g72883 3984217 g3984217 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4051 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4051) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4051) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g211069654173443835689 : 211069654173443835689 ∈ P := S2 211069654173443835689 gbp_211069654173443835689 (by norm_num) (hnz (by norm_num)) (R 211069654173443835689 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 211069654173443835689 g211069654173443835689 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4073 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4073) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4073) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8147 : 8147 ∈ P := S2 8147 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8147 (gd (by decide +kernel)))
  have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 8147 g8147 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4079 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4079) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4079) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g16373107 : 16373107 ∈ P := S2 16373107 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16373107 (gd (by decide +kernel)))
  exact S6 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 16373107 g16373107 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4093 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4093) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4093) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g37246502627771491 : 37246502627771491 ∈ P := S2 37246502627771491 gbp_37246502627771491 (by norm_num) (hnz (by norm_num)) (R 37246502627771491 (gd (by decide +kernel)))
  have g3732912210059 : 3732912210059 ∈ P := S2 3732912210059 gbp_3732912210059 (by norm_num) (hnz (by norm_num)) (R 3732912210059 (gd (by decide +kernel)))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3732912210059 g3732912210059 37246502627771491 g37246502627771491 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4099 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4099) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4099) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2164273 : 2164273 ∈ P := S2 2164273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2164273 (gd (by decide +kernel)))
  have g154591 : 154591 ∈ P := S1 154591 (by norm_num) (by norm_num) (hnz (by norm_num)) 2164273 g2164273 (gd (by decide +kernel))
  have g4831 : 4831 ∈ P := S1 4831 (by norm_num) (by norm_num) (hnz (by norm_num)) 154591 g154591 (gd (by decide +kernel))
  have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 4831 g4831 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 151 g151 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4111 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4111) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4111) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1265281146289 : 1265281146289 ∈ P := S2 1265281146289 gbp_1265281146289 (by norm_num) (hnz (by norm_num)) (R 1265281146289 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1265281146289 g1265281146289 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4127 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4127) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4127) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g4192070530160467 : 4192070530160467 ∈ P := S2 4192070530160467 gbp_4192070530160467 (by norm_num) (hnz (by norm_num)) (R 4192070530160467 (gd (by decide +kernel)))
  have g69389 : 69389 ∈ P := S1 69389 (by norm_num) (by norm_num) (hnz (by norm_num)) 4192070530160467 g4192070530160467 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 69389 g69389 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4129 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4129) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4129) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g6354709500402617 : 6354709500402617 ∈ P := S2 6354709500402617 gbp_6354709500402617 (by norm_num) (hnz (by norm_num)) (R 6354709500402617 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 6354709500402617 g6354709500402617 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4133 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4133) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4133) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1333239673 : 1333239673 ∈ P := S2 1333239673 gbp_1333239673 (by norm_num) (hnz (by norm_num)) (R 1333239673 (gd (by decide +kernel)))
  have g51278449 : 51278449 ∈ P := S1 51278449 (by norm_num) (by norm_num) (hnz (by norm_num)) 1333239673 g1333239673 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 51278449 g51278449 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4139 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4139) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4139) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g461122296518072569213727753 : 461122296518072569213727753 ∈ P := S2 461122296518072569213727753 gbp_461122296518072569213727753 (by norm_num) (hnz (by norm_num)) (R 461122296518072569213727753 (gd (by decide +kernel)))
  have g221552393 : 221552393 ∈ P := S2 221552393 gbp_221552393 (by norm_num) (hnz (by norm_num)) (R 221552393 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 221552393 g221552393 461122296518072569213727753 g461122296518072569213727753 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4157 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4157) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4157) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g21549889 : 21549889 ∈ P := S2 21549889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21549889 (gd (by decide +kernel)))
  have g7669 : 7669 ∈ P := S1 7669 (by norm_num) (by norm_num) (hnz (by norm_num)) 21549889 g21549889 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 21549889 g21549889 7669 g7669 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4159 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4159) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4159) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g70251253534806467 : 70251253534806467 ∈ P := S2 70251253534806467 gbp_70251253534806467 (by norm_num) (hnz (by norm_num)) (R 70251253534806467 (gd (by decide +kernel)))
  have g2079839 : 2079839 ∈ P := S1 2079839 (by norm_num) (by norm_num) (hnz (by norm_num)) 70251253534806467 g70251253534806467 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2079839 g2079839 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4177 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4177) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4177) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g813512377176339192519769546537 : 813512377176339192519769546537 ∈ P := S2 813512377176339192519769546537 gbp_813512377176339192519769546537 (by norm_num) (hnz (by norm_num)) (R 813512377176339192519769546537 (gd (by decide +kernel)))
  have g27234041 : 27234041 ∈ P := S2 27234041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27234041 (gd (by decide +kernel)))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 27234041 g27234041 813512377176339192519769546537 g813512377176339192519769546537 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4201 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4201) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4201) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g67217 : 67217 ∈ P := S2 67217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 67217 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67217 g67217 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4211 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4211) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4211) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g386895730205194667970592249 : 386895730205194667970592249 ∈ P := S2 386895730205194667970592249 gbp_386895730205194667970592249 (by norm_num) (hnz (by norm_num)) (R 386895730205194667970592249 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 386895730205194667970592249 g386895730205194667970592249 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4217 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4217) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4217) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g110503684913 : 110503684913 ∈ P := S2 110503684913 gbp_110503684913 (by norm_num) (hnz (by norm_num)) (R 110503684913 (gd (by decide +kernel)))
  have g2631040117 : 2631040117 ∈ P := S1 2631040117 gbp_2631040117 (by norm_num) (hnz (by norm_num)) 110503684913 g110503684913 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 110503684913 g110503684913 2631040117 g2631040117 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4229 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4229) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4229) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g76243795607559716908169 : 76243795607559716908169 ∈ P := S2 76243795607559716908169 gbp_76243795607559716908169 (by norm_num) (hnz (by norm_num)) (R 76243795607559716908169 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 76243795607559716908169 g76243795607559716908169 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4241 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4241) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4241) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g27572276243 : 27572276243 ∈ P := S2 27572276243 gbp_27572276243 (by norm_num) (hnz (by norm_num)) (R 27572276243 (gd (by decide +kernel)))
  have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 27572276243 g27572276243 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 227 g227 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4243 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4243) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4243) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1104306100903744227061387 : 1104306100903744227061387 ∈ P := S2 1104306100903744227061387 gbp_1104306100903744227061387 (by norm_num) (hnz (by norm_num)) (R 1104306100903744227061387 (gd (by decide +kernel)))
  have g859 : 859 ∈ P := S1 859 (by norm_num) (by norm_num) (hnz (by norm_num)) 1104306100903744227061387 g1104306100903744227061387 (gd (by decide +kernel))
  have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 1104306100903744227061387 g1104306100903744227061387 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 859 g859 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4253 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4253) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4253) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6992931471271979 : 6992931471271979 ∈ P := S2 6992931471271979 gbp_6992931471271979 (by norm_num) (hnz (by norm_num)) (R 6992931471271979 (gd (by decide +kernel)))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 6992931471271979 g6992931471271979 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4259 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4259) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4259) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g102217 : 102217 ∈ P := S2 102217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 102217 (gd (by decide +kernel)))
  have g51109 : 51109 ∈ P := S1 51109 (by norm_num) (by norm_num) (hnz (by norm_num)) 102217 g102217 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 51109 g51109 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4261 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4261) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4261) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g52563697 : 52563697 ∈ P := S2 52563697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 52563697 (gd (by decide +kernel)))
  have g2389259 : 2389259 ∈ P := S1 2389259 (by norm_num) (by norm_num) (hnz (by norm_num)) 52563697 g52563697 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2389259 g2389259 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4271 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4271) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4271) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g69220088459 : 69220088459 ∈ P := S2 69220088459 gbp_69220088459 (by norm_num) (hnz (by norm_num)) (R 69220088459 (gd (by decide +kernel)))
  have g1324684819 : 1324684819 ∈ P := S2 1324684819 gbp_1324684819 (by norm_num) (hnz (by norm_num)) (R 1324684819 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1324684819 g1324684819 69220088459 g69220088459 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4273 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4273) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4273) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g1329236849491 : 1329236849491 ∈ P := S2 1329236849491 gbp_1329236849491 (by norm_num) (hnz (by norm_num)) (R 1329236849491 (gd (by decide +kernel)))
  have g682359779 : 682359779 ∈ P := S1 682359779 gbp_682359779 (by norm_num) (hnz (by norm_num)) 1329236849491 g1329236849491 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 682359779 g682359779 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4283 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4283) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4283) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g37193678228979011 : 37193678228979011 ∈ P := S2 37193678228979011 gbp_37193678228979011 (by norm_num) (hnz (by norm_num)) (R 37193678228979011 (gd (by decide +kernel)))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 37193678228979011 g37193678228979011 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4327 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4327) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4327) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g12449497283 : 12449497283 ∈ P := S2 12449497283 gbp_12449497283 (by norm_num) (hnz (by norm_num)) (R 12449497283 (gd (by decide +kernel)))
  have g173081 : 173081 ∈ P := S2 173081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 173081 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 173081 g173081 12449497283 g12449497283 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4349 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4349) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4349) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8699 : 8699 ∈ P := S2 8699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8699 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8699 g8699 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4363 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4363) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4363) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7743499102871545721 : 7743499102871545721 ∈ P := S2 7743499102871545721 gbp_7743499102871545721 (by norm_num) (hnz (by norm_num)) (R 7743499102871545721 (gd (by decide +kernel)))
  have g45744273342499 : 45744273342499 ∈ P := S1 45744273342499 gbp_45744273342499 (by norm_num) (hnz (by norm_num)) 7743499102871545721 g7743499102871545721 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 45744273342499 g45744273342499 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4373 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4373) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4373) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g979553 : 979553 ∈ P := S2 979553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 979553 (gd (by decide +kernel)))
  have g163259 : 163259 ∈ P := S1 163259 (by norm_num) (by norm_num) (hnz (by norm_num)) 979553 g979553 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 163259 g163259 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4391 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4391) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4391) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g81356449 : 81356449 ∈ P := S2 81356449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 81356449 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 81356449 g81356449 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4397 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4397) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4397) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g39032268125969 : 39032268125969 ∈ P := S2 39032268125969 gbp_39032268125969 (by norm_num) (hnz (by norm_num)) (R 39032268125969 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 39032268125969 g39032268125969 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4409 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4409) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4409) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8819 : 8819 ∈ P := S2 8819 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8819 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 8819 g8819 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4421 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4421) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4421) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g52456092836056939 : 52456092836056939 ∈ P := S2 52456092836056939 gbp_52456092836056939 (by norm_num) (hnz (by norm_num)) (R 52456092836056939 (gd (by decide +kernel)))
  have g79579 : 79579 ∈ P := S2 79579 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 79579 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79579 g79579 52456092836056939 g52456092836056939 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4423 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4423) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4423) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2827782322058633 : 2827782322058633 ∈ P := S2 2827782322058633 gbp_2827782322058633 (by norm_num) (hnz (by norm_num)) (R 2827782322058633 (gd (by decide +kernel)))
  have g1738993 : 1738993 ∈ P := S1 1738993 (by norm_num) (by norm_num) (hnz (by norm_num)) 2827782322058633 g2827782322058633 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 1738993 g1738993 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4441 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4441) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4441) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g62564809 : 62564809 ∈ P := S2 62564809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 62564809 (gd (by decide +kernel)))
  have g79939 : 79939 ∈ P := S2 79939 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 79939 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79939 g79939 62564809 g62564809 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4447 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4447) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4447) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3917379560334902750321 : 3917379560334902750321 ∈ P := S2 3917379560334902750321 gbp_3917379560334902750321 (by norm_num) (hnz (by norm_num)) (R 3917379560334902750321 (gd (by decide +kernel)))
  have g5402189956049 : 5402189956049 ∈ P := S1 5402189956049 gbp_5402189956049 (by norm_num) (hnz (by norm_num)) 3917379560334902750321 g3917379560334902750321 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5402189956049 g5402189956049 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4451 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4451) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4451) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4094921 : 4094921 ∈ P := S2 4094921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4094921 (gd (by decide +kernel)))
  have g1117 : 1117 ∈ P := S1 1117 (by norm_num) (by norm_num) (hnz (by norm_num)) 4094921 g4094921 (gd (by decide +kernel))
  exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 4094921 g4094921 1117 g1117 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4457 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4457) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4457) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g47146147 : 47146147 ∈ P := S2 47146147 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47146147 (gd (by decide +kernel)))
  have g18919 : 18919 ∈ P := S1 18919 (by norm_num) (by norm_num) (hnz (by norm_num)) 47146147 g47146147 (gd (by decide +kernel))
  have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 47146147 g47146147 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 18919 g18919 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4463 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4463) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4463) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g856897 : 856897 ∈ P := S2 856897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 856897 (gd (by decide +kernel)))
  have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 856897 g856897 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4481 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4481) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4481) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2101732393 : 2101732393 ∈ P := S2 2101732393 gbp_2101732393 (by norm_num) (hnz (by norm_num)) (R 2101732393 (gd (by decide +kernel)))
  have g1050866197 : 1050866197 ∈ P := S1 1050866197 gbp_1050866197 (by norm_num) (hnz (by norm_num)) 2101732393 g2101732393 (gd (by decide +kernel))
  have g525433099 : 525433099 ∈ P := S1 525433099 gbp_525433099 (by norm_num) (hnz (by norm_num)) 1050866197 g1050866197 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 525433099 g525433099 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4483 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4483) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4483) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2716699 : 2716699 ∈ P := S2 2716699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2716699 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2716699 g2716699 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4493 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4493) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4493) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5400587 : 5400587 ∈ P := S2 5400587 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5400587 (gd (by decide +kernel)))
  have g1069 : 1069 ∈ P := S1 1069 (by norm_num) (by norm_num) (hnz (by norm_num)) 5400587 g5400587 (gd (by decide +kernel))
  have g4387888917696970619 : 4387888917696970619 ∈ P := S2 4387888917696970619 gbp_4387888917696970619 (by norm_num) (hnz (by norm_num)) (R 4387888917696970619 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4387888917696970619 g4387888917696970619 1069 g1069 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4507 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4507) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4507) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g97378243 : 97378243 ∈ P := S2 97378243 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 97378243 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 97378243 g97378243 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4513 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4513) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4513) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g153443 : 153443 ∈ P := S2 153443 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 153443 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 153443 g153443 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4517 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4517) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4517) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g36137 : 36137 ∈ P := S2 36137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36137 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 36137 g36137 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4523 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4523) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4523) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g22070068961 : 22070068961 ∈ P := S2 22070068961 gbp_22070068961 (by norm_num) (hnz (by norm_num)) (R 22070068961 (gd (by decide +kernel)))
  have g2134849 : 2134849 ∈ P := S1 2134849 (by norm_num) (by norm_num) (hnz (by norm_num)) 22070068961 g22070068961 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2134849 g2134849 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4547 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4547) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4547) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g27283 : 27283 ∈ P := S2 27283 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27283 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 27283 g27283 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4561 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4561) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4561) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g957811 : 957811 ∈ P := S2 957811 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 957811 (gd (by decide +kernel)))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 957811 g957811 (gd (by decide +kernel))
  have g393828579799417739 : 393828579799417739 ∈ P := S2 393828579799417739 gbp_393828579799417739 (by norm_num) (hnz (by norm_num)) (R 393828579799417739 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 393828579799417739 g393828579799417739 29 g29 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4567 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4567) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4567) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g761834731944953 : 761834731944953 ∈ P := S2 761834731944953 gbp_761834731944953 (by norm_num) (hnz (by norm_num)) (R 761834731944953 (gd (by decide +kernel)))
  have g12269 : 12269 ∈ P := S1 12269 (by norm_num) (by norm_num) (hnz (by norm_num)) 761834731944953 g761834731944953 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12269 g12269 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4583 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4583) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4583) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4331732443 : 4331732443 ∈ P := S2 4331732443 gbp_4331732443 (by norm_num) (hnz (by norm_num)) (R 4331732443 (gd (by decide +kernel)))
  have g83302547 : 83302547 ∈ P := S1 83302547 (by norm_num) (by norm_num) (hnz (by norm_num)) 4331732443 g4331732443 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83302547 g83302547 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4591 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4591) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4591) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g1041501812293153 : 1041501812293153 ∈ P := S2 1041501812293153 gbp_1041501812293153 (by norm_num) (hnz (by norm_num)) (R 1041501812293153 (gd (by decide +kernel)))
  have g313139450479 : 313139450479 ∈ P := S1 313139450479 gbp_313139450479 (by norm_num) (hnz (by norm_num)) 1041501812293153 g1041501812293153 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 313139450479 g313139450479 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4603 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4603) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4603) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g191926409868329 : 191926409868329 ∈ P := S2 191926409868329 gbp_191926409868329 (by norm_num) (hnz (by norm_num)) (R 191926409868329 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 191926409868329 g191926409868329 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4621 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4621) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4621) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g1718777210686801 : 1718777210686801 ∈ P := S2 1718777210686801 gbp_1718777210686801 (by norm_num) (hnz (by norm_num)) (R 1718777210686801 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1718777210686801 g1718777210686801 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4639 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4639) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4639) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g8044027 : 8044027 ∈ P := S2 8044027 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8044027 (gd (by decide +kernel)))
  have g24229 : 24229 ∈ P := S1 24229 (by norm_num) (by norm_num) (hnz (by norm_num)) 8044027 g8044027 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 24229 g24229 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4643 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4643) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4643) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g65003 : 65003 ∈ P := S2 65003 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 65003 (gd (by decide +kernel)))
  have g5417 : 5417 ∈ P := S1 5417 (by norm_num) (by norm_num) (hnz (by norm_num)) 65003 g65003 (gd (by decide +kernel))
  have g151576833468012495731803 : 151576833468012495731803 ∈ P := S2 151576833468012495731803 gbp_151576833468012495731803 (by norm_num) (hnz (by norm_num)) (R 151576833468012495731803 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 151576833468012495731803 g151576833468012495731803 5417 g5417 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4649 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4649) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4649) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g5256896226853170685138931 : 5256896226853170685138931 ∈ P := S2 5256896226853170685138931 gbp_5256896226853170685138931 (by norm_num) (hnz (by norm_num)) (R 5256896226853170685138931 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 5256896226853170685138931 g5256896226853170685138931 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4651 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4651) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4651) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4678826633721672646448008499 : 4678826633721672646448008499 ∈ P := S2 4678826633721672646448008499 gbp_4678826633721672646448008499 (by norm_num) (hnz (by norm_num)) (R 4678826633721672646448008499 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4678826633721672646448008499 g4678826633721672646448008499 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4657 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4657) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4657) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g298049 : 298049 ∈ P := S2 298049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 298049 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 298049 g298049 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4663 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4663) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4663) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g74609 : 74609 ∈ P := S2 74609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 74609 (gd (by decide +kernel)))
  have g829 : 829 ∈ P := S1 829 (by norm_num) (by norm_num) (hnz (by norm_num)) 74609 g74609 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 74609 g74609 829 g829 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4673 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4673) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4673) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g79156073686648567719857 : 79156073686648567719857 ∈ P := S2 79156073686648567719857 gbp_79156073686648567719857 (by norm_num) (hnz (by norm_num)) (R 79156073686648567719857 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 79156073686648567719857 g79156073686648567719857 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4679 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4679) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4679) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g83099041 : 83099041 ∈ P := S2 83099041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 83099041 (gd (by decide +kernel)))
  have g252667 : 252667 ∈ P := S2 252667 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 252667 (gd (by decide +kernel)))
  exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 252667 g252667 83099041 g83099041 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4703 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4703) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4703) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g28219 : 28219 ∈ P := S2 28219 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28219 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 28219 g28219 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4721 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4721) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4721) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g74525707 : 74525707 ∈ P := S2 74525707 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 74525707 (gd (by decide +kernel)))
  have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 74525707 g74525707 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4723 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4723) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4723) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g191885099401 : 191885099401 ∈ P := S2 191885099401 gbp_191885099401 (by norm_num) (hnz (by norm_num)) (R 191885099401 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 191885099401 g191885099401 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4729 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4729) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4729) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g113497 : 113497 ∈ P := S2 113497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 113497 (gd (by decide +kernel)))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 113497 g113497 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4733 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4733) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4733) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g9467 : 9467 ∈ P := S2 9467 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9467 (gd (by decide +kernel)))
  have g263 : 263 ∈ P := S1 263 (by norm_num) (by norm_num) (hnz (by norm_num)) 9467 g9467 (gd (by decide +kernel))
  have g1612746083826217 : 1612746083826217 ∈ P := S2 1612746083826217 gbp_1612746083826217 (by norm_num) (hnz (by norm_num)) (R 1612746083826217 (gd (by decide +kernel)))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1612746083826217 g1612746083826217 263 g263 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4751 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4751) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4751) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g329645483441618940793 : 329645483441618940793 ∈ P := S2 329645483441618940793 gbp_329645483441618940793 (by norm_num) (hnz (by norm_num)) (R 329645483441618940793 (gd (by decide +kernel)))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 329645483441618940793 g329645483441618940793 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4759 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4759) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4759) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g406371011 : 406371011 ∈ P := S2 406371011 gbp_406371011 (by norm_num) (hnz (by norm_num)) (R 406371011 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 406371011 g406371011 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4783 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4783) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4783) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g105227 : 105227 ∈ P := S2 105227 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 105227 (gd (by decide +kernel)))
  have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 105227 g105227 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4787 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4787) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4787) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3750978313 : 3750978313 ∈ P := S2 3750978313 gbp_3750978313 (by norm_num) (hnz (by norm_num)) (R 3750978313 (gd (by decide +kernel)))
  have g665303 : 665303 ∈ P := S1 665303 (by norm_num) (by norm_num) (hnz (by norm_num)) 3750978313 g3750978313 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 665303 g665303 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4789 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4789) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4789) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g17649763721 : 17649763721 ∈ P := S2 17649763721 gbp_17649763721 (by norm_num) (hnz (by norm_num)) (R 17649763721 (gd (by decide +kernel)))
  exact S6 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 17649763721 g17649763721 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4793 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4793) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4793) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1335396456216183649 : 1335396456216183649 ∈ P := S2 1335396456216183649 gbp_1335396456216183649 (by norm_num) (hnz (by norm_num)) (R 1335396456216183649 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1335396456216183649 g1335396456216183649 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4799 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4799) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4799) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g12521634938927879119370822473 : 12521634938927879119370822473 ∈ P := S2 12521634938927879119370822473 gbp_12521634938927879119370822473 (by norm_num) (hnz (by norm_num)) (R 12521634938927879119370822473 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 12521634938927879119370822473 g12521634938927879119370822473 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4813 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4813) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4813) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g121129408048681 : 121129408048681 ∈ P := S2 121129408048681 gbp_121129408048681 (by norm_num) (hnz (by norm_num)) (R 121129408048681 (gd (by decide +kernel)))
  have g1021 : 1021 ∈ P := S1 1021 (by norm_num) (by norm_num) (hnz (by norm_num)) 121129408048681 g121129408048681 (gd (by decide +kernel))
  have g48131 : 48131 ∈ P := S2 48131 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48131 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 48131 g48131 1021 g1021 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4817 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4817) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4817) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g125243 : 125243 ∈ P := S2 125243 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 125243 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 125243 g125243 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4831 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4831) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4831) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g370055179721 : 370055179721 ∈ P := S2 370055179721 gbp_370055179721 (by norm_num) (hnz (by norm_num)) (R 370055179721 (gd (by decide +kernel)))
  have g1989543977 : 1989543977 ∈ P := S1 1989543977 gbp_1989543977 (by norm_num) (hnz (by norm_num)) 370055179721 g370055179721 (gd (by decide +kernel))
  exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 370055179721 g370055179721 1989543977 g1989543977 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4861 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4861) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4861) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g11651646940174548353 : 11651646940174548353 ∈ P := S2 11651646940174548353 gbp_11651646940174548353 (by norm_num) (hnz (by norm_num)) (R 11651646940174548353 (gd (by decide +kernel)))
  have g193 : 193 ∈ P := S1 193 (by norm_num) (by norm_num) (hnz (by norm_num)) 11651646940174548353 g11651646940174548353 (gd (by decide +kernel))
  have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 193 g193 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4877 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4877) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4877) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g17332859 : 17332859 ∈ P := S2 17332859 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17332859 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 17332859 g17332859 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4889 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4889) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4889) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g495706700473 : 495706700473 ∈ P := S2 495706700473 gbp_495706700473 (by norm_num) (hnz (by norm_num)) (R 495706700473 (gd (by decide +kernel)))
  exact S6 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 495706700473 g495706700473 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4903 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4903) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4903) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g10024252994048198512205096321 : 10024252994048198512205096321 ∈ P := S2 10024252994048198512205096321 gbp_10024252994048198512205096321 (by norm_num) (hnz (by norm_num)) (R 10024252994048198512205096321 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 10024252994048198512205096321 g10024252994048198512205096321 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4919 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4919) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4919) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g304979 : 304979 ∈ P := S2 304979 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 304979 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 304979 g304979 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4931 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4931) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4931) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g835359462368243 : 835359462368243 ∈ P := S2 835359462368243 gbp_835359462368243 (by norm_num) (hnz (by norm_num)) (R 835359462368243 (gd (by decide +kernel)))
  have g1181017 : 1181017 ∈ P := S1 1181017 (by norm_num) (by norm_num) (hnz (by norm_num)) 835359462368243 g835359462368243 (gd (by decide +kernel))
  have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 1181017 g1181017 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 271 g271 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4933 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4933) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4933) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (gd (by decide +kernel))
  have g404507 : 404507 ∈ P := S2 404507 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 404507 (gd (by decide +kernel)))
  exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 404507 g404507 103 g103 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4943 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4943) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4943) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g151288226081 : 151288226081 ∈ P := S2 151288226081 gbp_151288226081 (by norm_num) (hnz (by norm_num)) (R 151288226081 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 151288226081 g151288226081 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4951 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4951) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4951) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3900843250223369 : 3900843250223369 ∈ P := S2 3900843250223369 gbp_3900843250223369 (by norm_num) (hnz (by norm_num)) (R 3900843250223369 (gd (by decide +kernel)))
  have g22418129 : 22418129 ∈ P := S2 22418129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22418129 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 22418129 g22418129 3900843250223369 g3900843250223369 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4957 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4957) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4957) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (gd (by decide +kernel))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (gd (by decide +kernel))
  have g198281 : 198281 ∈ P := S2 198281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 198281 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 198281 g198281 13 g13 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4967 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4967) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4967) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3670234911961 : 3670234911961 ∈ P := S2 3670234911961 gbp_3670234911961 (by norm_num) (hnz (by norm_num)) (R 3670234911961 (gd (by decide +kernel)))
  have g733753481 : 733753481 ∈ P := S1 733753481 gbp_733753481 (by norm_num) (hnz (by norm_num)) 3670234911961 g3670234911961 (gd (by decide +kernel))
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 3670234911961 g3670234911961 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 733753481 g733753481 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4973 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4973) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4973) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g368169896229773152784099 : 368169896229773152784099 ∈ P := S2 368169896229773152784099 gbp_368169896229773152784099 (by norm_num) (hnz (by norm_num)) (R 368169896229773152784099 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 368169896229773152784099 g368169896229773152784099 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4987 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4987) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4987) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g82587069555233 : 82587069555233 ∈ P := S2 82587069555233 gbp_82587069555233 (by norm_num) (hnz (by norm_num)) (R 82587069555233 (gd (by decide +kernel)))
  have g2277871 : 2277871 ∈ P := S1 2277871 (by norm_num) (by norm_num) (hnz (by norm_num)) 82587069555233 g82587069555233 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 2277871 g2277871 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4993 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4993) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4993) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g65881544462662723 : 65881544462662723 ∈ P := S2 65881544462662723 gbp_65881544462662723 (by norm_num) (hnz (by norm_num)) (R 65881544462662723 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 65881544462662723 g65881544462662723 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_4999 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (4999) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (4999) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7512807139 : 7512807139 ∈ P := S2 7512807139 gbp_7512807139 (by norm_num) (hnz (by norm_num)) (R 7512807139 (gd (by decide +kernel)))
  have g212317529 : 212317529 ∈ P := S2 212317529 gbp_212317529 (by norm_num) (hnz (by norm_num)) (R 212317529 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 212317529 g212317529 7512807139 g7512807139 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5011 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5011) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5011) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g230507 : 230507 ∈ P := S2 230507 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 230507 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 230507 g230507 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5021 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5021) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5021) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2189109945102978940739 : 2189109945102978940739 ∈ P := S2 2189109945102978940739 gbp_2189109945102978940739 (by norm_num) (hnz (by norm_num)) (R 2189109945102978940739 (gd (by decide +kernel)))
  have g659 : 659 ∈ P := S1 659 (by norm_num) (by norm_num) (hnz (by norm_num)) 2189109945102978940739 g2189109945102978940739 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2189109945102978940739 g2189109945102978940739 659 g659 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5039 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5039) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5039) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g111881409118819 : 111881409118819 ∈ P := S2 111881409118819 gbp_111881409118819 (by norm_num) (hnz (by norm_num)) (R 111881409118819 (gd (by decide +kernel)))
  have g3789329 : 3789329 ∈ P := S2 3789329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3789329 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3789329 g3789329 111881409118819 g111881409118819 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5051 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5051) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5051) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g220670509473477955369 : 220670509473477955369 ∈ P := S2 220670509473477955369 gbp_220670509473477955369 (by norm_num) (hnz (by norm_num)) (R 220670509473477955369 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 220670509473477955369 g220670509473477955369 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5059 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5059) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5059) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g7764092788452170564675921 : 7764092788452170564675921 ∈ P := S2 7764092788452170564675921 gbp_7764092788452170564675921 (by norm_num) (hnz (by norm_num)) (R 7764092788452170564675921 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 7764092788452170564675921 g7764092788452170564675921 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5081 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5081) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5081) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10163 : 10163 ∈ P := S2 10163 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10163 (gd (by decide +kernel)))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 10163 g10163 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5099 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5099) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5099) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g77137673 : 77137673 ∈ P := S2 77137673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 77137673 (gd (by decide +kernel)))
  exact S6 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 77137673 g77137673 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5101 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5101) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5101) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g217472507589993611 : 217472507589993611 ∈ P := S2 217472507589993611 gbp_217472507589993611 (by norm_num) (hnz (by norm_num)) (R 217472507589993611 (gd (by decide +kernel)))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 217472507589993611 g217472507589993611 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5107 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5107) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5107) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g4643260184543803077093887219 : 4643260184543803077093887219 ∈ P := S2 4643260184543803077093887219 gbp_4643260184543803077093887219 (by norm_num) (hnz (by norm_num)) (R 4643260184543803077093887219 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 4643260184543803077093887219 g4643260184543803077093887219 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5113 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5113) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5113) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10399843 : 10399843 ∈ P := S2 10399843 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10399843 (gd (by decide +kernel)))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 10399843 g10399843 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 10399843 g10399843 13 g13 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5147 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5147) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5147) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g55124371 : 55124371 ∈ P := S2 55124371 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55124371 (gd (by decide +kernel)))
  have g6079 : 6079 ∈ P := S1 6079 (by norm_num) (by norm_num) (hnz (by norm_num)) 55124371 g55124371 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 6079 g6079 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5153 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5153) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5153) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g51636283387009 : 51636283387009 ∈ P := S2 51636283387009 gbp_51636283387009 (by norm_num) (hnz (by norm_num)) (R 51636283387009 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 51636283387009 g51636283387009 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5167 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5167) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5167) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g148913160827616795386223669977 : 148913160827616795386223669977 ∈ P := S2 148913160827616795386223669977 gbp_148913160827616795386223669977 (by norm_num) (hnz (by norm_num)) (R 148913160827616795386223669977 (gd (by decide +kernel)))
  have g62636487137657 : 62636487137657 ∈ P := S2 62636487137657 gbp_62636487137657 (by norm_num) (hnz (by norm_num)) (R 62636487137657 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 62636487137657 g62636487137657 148913160827616795386223669977 g148913160827616795386223669977 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5171 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5171) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5171) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g33679389759083 : 33679389759083 ∈ P := S2 33679389759083 gbp_33679389759083 (by norm_num) (hnz (by norm_num)) (R 33679389759083 (gd (by decide +kernel)))
  have g311846201473 : 311846201473 ∈ P := S1 311846201473 gbp_311846201473 (by norm_num) (hnz (by norm_num)) 33679389759083 g33679389759083 (gd (by decide +kernel))
  have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 311846201473 g311846201473 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 113 g113 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5189 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5189) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5189) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g259451 : 259451 ∈ P := S2 259451 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 259451 (gd (by decide +kernel)))
  have g7207 : 7207 ∈ P := S1 7207 (by norm_num) (by norm_num) (hnz (by norm_num)) 259451 g259451 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 7207 g7207 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5197 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5197) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5197) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1539883780681 : 1539883780681 ∈ P := S2 1539883780681 gbp_1539883780681 (by norm_num) (hnz (by norm_num)) (R 1539883780681 (gd (by decide +kernel)))
  have g540677 : 540677 ∈ P := S1 540677 (by norm_num) (by norm_num) (hnz (by norm_num)) 1539883780681 g1539883780681 (gd (by decide +kernel))
  have g2213923 : 2213923 ∈ P := S2 2213923 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2213923 (gd (by decide +kernel)))
  have g553481 : 553481 ∈ P := S1 553481 (by norm_num) (by norm_num) (hnz (by norm_num)) 2213923 g2213923 (gd (by decide +kernel))
  exact absurd (S3 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 553481 g553481 540677 g540677 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

theorem gbc_0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([3623, 3637, 3677, 3691, 3701, 3709, 3719, 3727, 3761, 3767, 3769, 3779] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_3623 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3637 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3677 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3691 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3701 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3709 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3719 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3727 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3761 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3767 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3769 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3779 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([3797, 3803, 3821, 3823, 3833, 3853, 3863, 3877, 3881, 3889, 3907, 3917] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_3797 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3803 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3821 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3823 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3833 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3853 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3863 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3877 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3881 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3889 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3907 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_3917 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([3919, 3923, 3929, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact gbk_4019 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([4027, 4049, 4051, 4073, 4079, 4093, 4099, 4111, 4127, 4129, 4133, 4139] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_4027 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4049 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4051 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4073 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4079 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4093 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4099 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4111 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4127 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4129 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4133 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4139 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([4157, 4159, 4177, 4201, 4211, 4217, 4229, 4241, 4243, 4253, 4259, 4261] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact gbk_4259 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4261 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([4271, 4273, 4283, 4327, 4349, 4363, 4373, 4391, 4397, 4409, 4421, 4423] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_4271 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4273 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4283 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4327 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4349 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4363 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4373 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4391 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4397 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4409 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4421 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4423 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4523] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_4441 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4447 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4451 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4457 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4463 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4481 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4483 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4493 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4507 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4513 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4517 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4523 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([4547, 4561, 4567, 4583, 4591, 4603, 4621, 4639, 4643, 4649, 4651, 4657] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_4547 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4561 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4567 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4583 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4591 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4603 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4621 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4639 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4643 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4649 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4651 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4657 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([4663, 4673, 4679, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_4663 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4673 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4679 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4703 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4721 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4723 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4729 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4733 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4751 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4759 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4783 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4787 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_9 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([4789, 4793, 4799, 4813, 4817, 4831, 4861, 4877, 4889, 4903, 4919, 4931] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_4789 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4793 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4799 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4813 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4817 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4831 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4861 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4877 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4889 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4903 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4919 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4931 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_10 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([4933, 4943, 4951, 4957, 4967, 4973, 4987, 4993, 4999, 5011, 5021, 5039] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_4933 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4943 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4951 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4957 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4967 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4973 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4987 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4993 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_4999 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5011 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5021 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5039 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_11 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([5051, 5059, 5081, 5099, 5101, 5107, 5113, 5147, 5153, 5167, 5171, 5189] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_5051 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5059 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5081 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5099 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5101 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5107 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5113 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5147 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5153 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5167 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5171 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5189 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_12 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([5197] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl
  · exact gbk_5197 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gb_killS {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([3623, 3637, 3677, 3691, 3701, 3709, 3719, 3727, 3761, 3767, 3769, 3779, 3797, 3803, 3821, 3823, 3833, 3853, 3863, 3877, 3881, 3889, 3907, 3917, 3919, 3923, 3929, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4229, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4327, 4349, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4523, 4547, 4561, 4567, 4583, 4591, 4603, 4621, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4813, 4817, 4831, 4861, 4877, 4889, 4903, 4919, 4931, 4933, 4943, 4951, 4957, 4967, 4973, 4987, 4993, 4999, 5011, 5021, 5039, 5051, 5059, 5081, 5099, 5101, 5107, 5113, 5147, 5153, 5167, 5171, 5189, 5197] : List ℕ)) (hqa : q ∣ m) : False := by
  have hs' : q ∈ ([3623, 3637, 3677, 3691, 3701, 3709, 3719, 3727, 3761, 3767, 3769, 3779] : List ℕ) ++ ([3797, 3803, 3821, 3823, 3833, 3853, 3863, 3877, 3881, 3889, 3907, 3917] : List ℕ) ++ ([3919, 3923, 3929, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019] : List ℕ) ++ ([4027, 4049, 4051, 4073, 4079, 4093, 4099, 4111, 4127, 4129, 4133, 4139] : List ℕ) ++ ([4157, 4159, 4177, 4201, 4211, 4217, 4229, 4241, 4243, 4253, 4259, 4261] : List ℕ) ++ ([4271, 4273, 4283, 4327, 4349, 4363, 4373, 4391, 4397, 4409, 4421, 4423] : List ℕ) ++ ([4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4523] : List ℕ) ++ ([4547, 4561, 4567, 4583, 4591, 4603, 4621, 4639, 4643, 4649, 4651, 4657] : List ℕ) ++ ([4663, 4673, 4679, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787] : List ℕ) ++ ([4789, 4793, 4799, 4813, 4817, 4831, 4861, 4877, 4889, 4903, 4919, 4931] : List ℕ) ++ ([4933, 4943, 4951, 4957, 4967, 4973, 4987, 4993, 4999, 5011, 5021, 5039] : List ℕ) ++ ([5051, 5059, 5081, 5099, 5101, 5107, 5113, 5147, 5153, 5167, 5171, 5189] : List ℕ) ++ ([5197] : List ℕ) := hs
  simp only [List.mem_append] at hs'
  rcases hs' with (((((((((((c0 | c1) | c2) | c3) | c4) | c5) | c6) | c7) | c8) | c9) | c10) | c11) | c12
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
  · exact gbc_12 hP hzP E hpar q c12 hqa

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

theorem gb_v0 : (List.range' 3614 400).all (fun k => (List.range' 2 72).any (fun f => k % f == 0) ||
    ([3617, 3631, 3643, 3659, 3671, 3673, 3697, 3733, 3739, 3793, 3847, 3851, 3911, 3931, 4021, 4057, 4091, 4153, 4219, 4231, 4289, 4297, 4337, 4339, 4357, 4519, 4549, 4597, 4637, 4691, 4801, 4871, 4909, 4937, 4969, 5003, 5009, 5023, 5077, 5087, 5119, 5179] : List ℕ).elem k || ([3623, 3637, 3677, 3691, 3701, 3709, 3719, 3727, 3761, 3767, 3769, 3779, 3797, 3803, 3821, 3823, 3833, 3853, 3863, 3877, 3881, 3889, 3907, 3917, 3919, 3923, 3929, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4229, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4327, 4349, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4523, 4547, 4561, 4567, 4583, 4591, 4603, 4621, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4813, 4817, 4831, 4861, 4877, 4889, 4903, 4919, 4931, 4933, 4943, 4951, 4957, 4967, 4973, 4987, 4993, 4999, 5011, 5021, 5039, 5051, 5059, 5081, 5099, 5101, 5107, 5113, 5147, 5153, 5167, 5171, 5189, 5197] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v1 : (List.range' 4014 400).all (fun k => (List.range' 2 72).any (fun f => k % f == 0) ||
    ([3617, 3631, 3643, 3659, 3671, 3673, 3697, 3733, 3739, 3793, 3847, 3851, 3911, 3931, 4021, 4057, 4091, 4153, 4219, 4231, 4289, 4297, 4337, 4339, 4357, 4519, 4549, 4597, 4637, 4691, 4801, 4871, 4909, 4937, 4969, 5003, 5009, 5023, 5077, 5087, 5119, 5179] : List ℕ).elem k || ([3623, 3637, 3677, 3691, 3701, 3709, 3719, 3727, 3761, 3767, 3769, 3779, 3797, 3803, 3821, 3823, 3833, 3853, 3863, 3877, 3881, 3889, 3907, 3917, 3919, 3923, 3929, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4229, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4327, 4349, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4523, 4547, 4561, 4567, 4583, 4591, 4603, 4621, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4813, 4817, 4831, 4861, 4877, 4889, 4903, 4919, 4931, 4933, 4943, 4951, 4957, 4967, 4973, 4987, 4993, 4999, 5011, 5021, 5039, 5051, 5059, 5081, 5099, 5101, 5107, 5113, 5147, 5153, 5167, 5171, 5189, 5197] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v2 : (List.range' 4414 400).all (fun k => (List.range' 2 72).any (fun f => k % f == 0) ||
    ([3617, 3631, 3643, 3659, 3671, 3673, 3697, 3733, 3739, 3793, 3847, 3851, 3911, 3931, 4021, 4057, 4091, 4153, 4219, 4231, 4289, 4297, 4337, 4339, 4357, 4519, 4549, 4597, 4637, 4691, 4801, 4871, 4909, 4937, 4969, 5003, 5009, 5023, 5077, 5087, 5119, 5179] : List ℕ).elem k || ([3623, 3637, 3677, 3691, 3701, 3709, 3719, 3727, 3761, 3767, 3769, 3779, 3797, 3803, 3821, 3823, 3833, 3853, 3863, 3877, 3881, 3889, 3907, 3917, 3919, 3923, 3929, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4229, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4327, 4349, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4523, 4547, 4561, 4567, 4583, 4591, 4603, 4621, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4813, 4817, 4831, 4861, 4877, 4889, 4903, 4919, 4931, 4933, 4943, 4951, 4957, 4967, 4973, 4987, 4993, 4999, 5011, 5021, 5039, 5051, 5059, 5081, 5099, 5101, 5107, 5113, 5147, 5153, 5167, 5171, 5189, 5197] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v3 : (List.range' 4814 387).all (fun k => (List.range' 2 72).any (fun f => k % f == 0) ||
    ([3617, 3631, 3643, 3659, 3671, 3673, 3697, 3733, 3739, 3793, 3847, 3851, 3911, 3931, 4021, 4057, 4091, 4153, 4219, 4231, 4289, 4297, 4337, 4339, 4357, 4519, 4549, 4597, 4637, 4691, 4801, 4871, 4909, 4937, 4969, 5003, 5009, 5023, 5077, 5087, 5119, 5179] : List ℕ).elem k || ([3623, 3637, 3677, 3691, 3701, 3709, 3719, 3727, 3761, 3767, 3769, 3779, 3797, 3803, 3821, 3823, 3833, 3853, 3863, 3877, 3881, 3889, 3907, 3917, 3919, 3923, 3929, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4229, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4327, 4349, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4523, 4547, 4561, 4567, 4583, 4591, 4603, 4621, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4813, 4817, 4831, 4861, 4877, 4889, 4903, 4919, 4931, 4933, 4943, 4951, 4957, 4967, 4973, 4987, 4993, 4999, 5011, 5021, 5039, 5051, 5059, 5081, 5099, 5101, 5107, 5113, 5147, 5153, 5167, 5171, 5189, 5197] : List ℕ).elem k) = true := by decide +kernel

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨A1 + A2, fun n h hiff he hpar x4 x5 x6 x7 hgt x9 => ?_⟩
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
  have hcov : ∀ q, q.Prime → 3613 < q → q ≤ 5200 → q ∈ ([3617, 3631, 3643, 3659, 3671, 3673, 3697, 3733, 3739, 3793, 3847, 3851, 3911, 3931, 4021, 4057, 4091, 4153, 4219, 4231, 4289, 4297, 4337, 4339, 4357, 4519, 4549, 4597, 4637, 4691, 4801, 4871, 4909, 4937, 4969, 5003, 5009, 5023, 5077, 5087, 5119, 5179] : List ℕ) ∨ q ∈ ([3623, 3637, 3677, 3691, 3701, 3709, 3719, 3727, 3761, 3767, 3769, 3779, 3797, 3803, 3821, 3823, 3833, 3853, 3863, 3877, 3881, 3889, 3907, 3917, 3919, 3923, 3929, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4229, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4327, 4349, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4523, 4547, 4561, 4567, 4583, 4591, 4603, 4621, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4813, 4817, 4831, 4861, 4877, 4889, 4903, 4919, 4931, 4933, 4943, 4951, 4957, 4967, 4973, 4987, 4993, 4999, 5011, 5021, 5039, 5051, 5059, 5081, 5099, 5101, 5107, 5113, 5147, 5153, 5167, 5171, 5189, 5197] : List ℕ) := by
    intro q hq hlo hhi
    by_cases b0 : q < 4014
    · exact gb_cov gb_v0 q hq (by omega) (by omega) b0
    by_cases b1 : q < 4414
    · exact gb_cov gb_v1 q hq (by omega) (by omega) b1
    by_cases b2 : q < 4814
    · exact gb_cov gb_v2 q hq (by omega) (by omega) b2
    exact gb_cov gb_v3 q hq (by omega) (by omega) (by omega)
  have hK : ∀ q, q.Prime → 401 ≤ q → q ≤ 5200 → q ∉ ([3617, 3631, 3643, 3659, 3671, 3673, 3697, 3733, 3739, 3793, 3847, 3851, 3911, 3931, 4021, 4057, 4091, 4153, 4219, 4231, 4289, 4297, 4337, 4339, 4357, 4519, 4549, 4597, 4637, 4691, 4801, 4871, 4909, 4937, 4969, 5003, 5009, 5023, 5077, 5087, 5119, 5179] : List ℕ) → ¬ q ∣ padicValNat 2 n := by
    intro q hq h7 hY hR hqa
    by_cases hX : q ≤ 3613
    · exact hgt q hq h7 hX hqa
    · rcases hcov q hq (by omega) hY with hr | hk
      · exact hR hr
      · exact gb_killS hP hzP E hpar q hk hqa
  by_cases hy : ∃ q, q.Prime ∧ 401 ≤ q ∧ q ≤ 5200 ∧ q ∣ padicValNat 2 n
  · have := h1 n h hiff he hpar x4 x5 x6 x7 hK hy x9
    omega
  · have := h2 n h hiff he hpar x4 x5 x6 x7 (fun q hq h7 hY hd => hy ⟨q, hq, h7, hY, hd⟩) x9
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
