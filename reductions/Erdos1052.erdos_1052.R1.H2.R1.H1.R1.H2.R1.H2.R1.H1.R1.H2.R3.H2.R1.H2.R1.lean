import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H2.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H2.R1 (5 is the only repeated odd prime of n, 5^4 exactly divides n, a = padicValNat 2 n = 2 mod 4, the parent's conditions, and no prime 7..11400 divides a) by extending the prime sieve on a
-- from 11400 to 13000: of the 171 primes q in (11400, 13000], 158 are shown not to divide a.
--
-- Notation as in the parent files: P = the simple odd primes of n, balance equation
--   (2^a + 1)(1 + 5^4) prod_P (p + 1) = 2^(a+1) 5^4 prod_P p.
--
-- PROVED BELOW, no hypothesis needed:
--   kill lemmas, one for each of the 158 primes q: the chain starts at a prime r of 2^(2q) + 1 (a = 2 mod 4, an odd multiple of 2q),
--     taken from the known factorizations (factordb) and re-checked by divisibility in Lean (kernel arithmetic),
--     or at the forced primes of the kernel; odd primes other than the repeated one of p + 1 for a simple p are
--     simple again; each chain ends in a square dividing some p + 1 or 2^a + 1 (83), a prime with two
--     sources (70), or the 5-adic budget (5).  Primes below 10^8 are checked by norm_num, larger ones by a
--     Lucas (Pratt) certificate (lucas_cert, from Mathlib lucas_primality).
--   gb_v<i>, gb_cov: kernel computations that every prime in (11400, 13000] is killed or in R (trial division by
--     2..113 rules out composite numbers).
--
-- R = the 13 primes in (11400, 13000] left open: 11597, 11789, 11969, 11971, 12037, 12149, 12457, 12511, 12553, 12743, 12823, 12911, 12979.
-- H1 (OPEN): the parent conditions with the sieve extended to 13000 (no prime 7..13000 outside R divides a), and some prime 7..13000 (necessarily in R) divides a.
-- H2 (OPEN): the parent conditions with the bound raised: no prime 7..13000 divides a.
-- Both keep all parent conditions. No known unitary perfect number satisfies them.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup mod_of_dvd_two_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (tpd budget_kernel5 bud5_cons)

-- H1: a prime of R divides a.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 →
    128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n →
    ¬ 25 ∣ padicValNat 2 n →
    ¬ 27 ∣ padicValNat 2 n →
    (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n →
    (∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ padicValNat 2 n) →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 13000 → q ∉ ([11597, 11789, 11969, 11971, 12037, 12149, 12457, 12511, 12553, 12743, 12823, 12911, 12979] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q, q.Prime ∧ 7 ≤ q ∧ q ≤ 13000 ∧ q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

-- H2: the parent family with the sieve bound raised to 13000.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 →
    128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n →
    ¬ 25 ∣ padicValNat 2 n →
    ¬ 27 ∣ padicValNat 2 n →
    (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n →
    (∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ padicValNat 2 n) →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 13000 → ¬ q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A


theorem lucas_cert (p a : ℕ) (fs : List (ℕ × ℕ))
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
theorem pr_1799012656433 : Nat.Prime 1799012656433 :=
  lucas_cert 1799012656433 3 [(2, 4), (23, 1), (281, 1), (1523, 1), (11423, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1665935483197 : Nat.Prime 1665935483197 :=
  lucas_cert 1665935483197 5 [(2, 2), (3, 1), (11423, 1), (12153371, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_6821172301 : Nat.Prime 6821172301 :=
  lucas_cert 6821172301 7 [(2, 2), (3, 1), (5, 2), (1987, 1), (11443, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_7682916007157 : Nat.Prime 7682916007157 :=
  lucas_cert 7682916007157 3 [(2, 2), (13, 1), (11467, 1), (12884659, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_158777981 : Nat.Prime 158777981 :=
  lucas_cert 158777981 3 [(2, 2), (5, 1), (691, 1), (11489, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_14052877970077 : Nat.Prime 14052877970077 :=
  lucas_cert 14052877970077 22 [(2, 2), (3, 2), (11, 2), (31, 1), (83, 1), (109, 1), (11503, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_7026438985039 : Nat.Prime 7026438985039 :=
  lucas_cert 7026438985039 13 [(2, 1), (3, 2), (11, 2), (31, 1), (83, 1), (109, 1), (11503, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_271115041 : Nat.Prime 271115041 :=
  lucas_cert 271115041 13 [(2, 5), (3, 1), (5, 1), (7, 2), (11527, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_25786180109058058513753 : Nat.Prime 25786180109058058513753 :=
  lucas_cert 25786180109058058513753 7 [(2, 3), (3, 1), (397, 1), (1231, 1), (11549, 1), (79559, 1), (2392729, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1130739067 : Nat.Prime 1130739067 :=
  lucas_cert 1130739067 2 [(2, 1), (3, 2), (47, 1), (61, 1), (21911, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_38445128279 : Nat.Prime 38445128279 :=
  lucas_cert 38445128279 29 [(2, 1), (17, 1), (1130739067, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact pr_1130739067)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_4228964110691 : Nat.Prime 4228964110691 :=
  lucas_cert 4228964110691 2 [(2, 1), (5, 1), (11, 1), (38445128279, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_38445128279)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_53428273455673 : Nat.Prime 53428273455673 :=
  lucas_cert 53428273455673 5 [(2, 3), (3, 2), (11551, 1), (64242001, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_134472299657 : Nat.Prime 134472299657 :=
  lucas_cert 134472299657 3 [(2, 3), (751, 1), (1933, 1), (11579, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_4269545011 : Nat.Prime 4269545011 :=
  lucas_cert 4269545011 2 [(2, 1), (3, 2), (5, 1), (29, 1), (1279, 2)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_48308911265022449 : Nat.Prime 48308911265022449 :=
  lucas_cert 48308911265022449 3 [(2, 4), (61, 1), (11593, 1), (4269545011, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_4269545011)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_115701834901 : Nat.Prime 115701834901 :=
  lucas_cert 115701834901 6 [(2, 2), (3, 1), (5, 2), (11617, 1), (33199, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_312264961 : Nat.Prime 312264961 :=
  lucas_cert 312264961 13 [(2, 8), (3, 1), (5, 1), (7, 1), (11617, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_23884315913 : Nat.Prime 23884315913 :=
  lucas_cert 23884315913 3 [(2, 3), (199, 1), (1291, 1), (11621, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_229635421 : Nat.Prime 229635421 :=
  lucas_cert 229635421 10 [(2, 2), (3, 1), (5, 1), (7, 1), (47, 1), (11633, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_844293809 : Nat.Prime 844293809 :=
  lucas_cert 844293809 3 [(2, 4), (4519, 1), (11677, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_5809445262949 : Nat.Prime 5809445262949 :=
  lucas_cert 5809445262949 6 [(2, 2), (3, 1), (373, 1), (11701, 1), (110923, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_721670219 : Nat.Prime 721670219 :=
  lucas_cert 721670219 2 [(2, 1), (23, 1), (211, 1), (74353, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_4912537097393 : Nat.Prime 4912537097393 :=
  lucas_cert 4912537097393 3 [(2, 4), (1033, 1), (11717, 1), (25367, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_44143915450889 : Nat.Prime 44143915450889 :=
  lucas_cert 44143915450889 3 [(2, 3), (11, 3), (11731, 1), (353401, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_4819796921 : Nat.Prime 4819796921 :=
  lucas_cert 4819796921 3 [(2, 3), (5, 1), (31, 1), (331, 1), (11743, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2603552663747164460197 : Nat.Prime 2603552663747164460197 :=
  lucas_cert 2603552663747164460197 5 [(2, 2), (3, 1), (2111, 1), (11777, 1), (2468021, 1), (3536009, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1379057992721 : Nat.Prime 1379057992721 :=
  lucas_cert 1379057992721 3 [(2, 4), (5, 1), (11779, 1), (1463471, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_581561749 : Nat.Prime 581561749 :=
  lucas_cert 581561749 6 [(2, 2), (3, 3), (457, 1), (11783, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_974668193 : Nat.Prime 974668193 :=
  lucas_cert 974668193 3 [(2, 5), (29, 1), (89, 1), (11801, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_5400789723898781 : Nat.Prime 5400789723898781 :=
  lucas_cert 5400789723898781 10 [(2, 2), (5, 1), (569, 1), (11821, 1), (40147711, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_135251993 : Nat.Prime 135251993 :=
  lucas_cert 135251993 3 [(2, 3), (1429, 1), (11831, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_7830082777409 : Nat.Prime 7830082777409 :=
  lucas_cert 7830082777409 3 [(2, 6), (11833, 1), (10339309, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_303847329837677 : Nat.Prime 303847329837677 :=
  lucas_cert 303847329837677 3 [(2, 2), (157, 1), (2237, 1), (11839, 1), (18269, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_10155866849 : Nat.Prime 10155866849 :=
  lucas_cert 10155866849 3 [(2, 5), (31, 1), (863, 1), (11863, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1058966412613 : Nat.Prime 1058966412613 :=
  lucas_cert 1058966412613 6 [(2, 2), (3, 1), (19, 1), (11867, 1), (391387, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_6338490337 : Nat.Prime 6338490337 :=
  lucas_cert 6338490337 5 [(2, 5), (3, 2), (43, 2), (11903, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3169245169 : Nat.Prime 3169245169 :=
  lucas_cert 3169245169 7 [(2, 4), (3, 2), (43, 2), (11903, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_415243013 : Nat.Prime 415243013 :=
  lucas_cert 415243013 3 [(2, 2), (23, 1), (379, 1), (11909, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_93001132789 : Nat.Prime 93001132789 :=
  lucas_cert 93001132789 7 [(2, 2), (3, 1), (11939, 1), (649141, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2353237969 : Nat.Prime 2353237969 :=
  lucas_cert 2353237969 7 [(2, 4), (3, 1), (41, 1), (1195751, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_77100105253584506141 : Nat.Prime 77100105253584506141 :=
  lucas_cert 77100105253584506141 3 [(2, 2), (5, 1), (31, 1), (4421, 1), (11953, 1), (2353237969, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_2353237969)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_7411038742379365529 : Nat.Prime 7411038742379365529 :=
  lucas_cert 7411038742379365529 3 [(2, 3), (11959, 1), (2377721, 1), (32578669, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_15363977641 : Nat.Prime 15363977641 :=
  lucas_cert 15363977641 7 [(2, 3), (3, 1), (5, 1), (11, 1), (971, 1), (11987, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_505238158438001 : Nat.Prime 505238158438001 :=
  lucas_cert 505238158438001 3 [(2, 4), (5, 3), (13, 2), (12007, 1), (124493, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_119809709 : Nat.Prime 119809709 :=
  lucas_cert 119809709 2 [(2, 2), (41, 1), (149, 1), (4903, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1217578865145459821 : Nat.Prime 1217578865145459821 :=
  lucas_cert 1217578865145459821 3 [(2, 2), (5, 1), (12043, 1), (42193, 1), (119809709, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_119809709)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_699709529 : Nat.Prime 699709529 :=
  lucas_cert 699709529 3 [(2, 3), (7, 1), (17, 1), (61, 1), (12049, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_84978005209 : Nat.Prime 84978005209 :=
  lucas_cert 84978005209 19 [(2, 3), (3, 1), (47, 1), (79, 2), (12071, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_80551748652157 : Nat.Prime 80551748652157 :=
  lucas_cert 80551748652157 6 [(2, 2), (3, 3), (12073, 1), (61778309, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_14085655011469 : Nat.Prime 14085655011469 :=
  lucas_cert 14085655011469 10 [(2, 2), (3, 2), (12073, 1), (32408531, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_220739330069 : Nat.Prime 220739330069 :=
  lucas_cert 220739330069 3 [(2, 2), (151, 1), (12097, 1), (30211, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_122074889 : Nat.Prime 122074889 :=
  lucas_cert 122074889 3 [(2, 3), (13, 1), (97, 1), (12101, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_10998216007 : Nat.Prime 10998216007 :=
  lucas_cert 10998216007 7 [(2, 1), (3, 1), (19, 1), (96475579, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_21233492896438382537 : Nat.Prime 21233492896438382537 :=
  lucas_cert 21233492896438382537 3 [(2, 3), (31, 1), (643, 1), (12107, 1), (10998216007, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_10998216007)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_62720466379 : Nat.Prime 62720466379 :=
  lucas_cert 62720466379 2 [(2, 1), (3, 1), (53, 1), (227, 1), (868873, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_97486671774745217 : Nat.Prime 97486671774745217 :=
  lucas_cert 97486671774745217 3 [(2, 7), (12143, 1), (62720466379, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact pr_62720466379)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_385779418529 : Nat.Prime 385779418529 :=
  lucas_cert 385779418529 3 [(2, 5), (7, 1), (12143, 1), (141829, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_5240765399 : Nat.Prime 5240765399 :=
  lucas_cert 5240765399 7 [(2, 1), (11, 1), (53, 1), (4494653, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_249669476832246204135821 : Nat.Prime 249669476832246204135821 :=
  lucas_cert 249669476832246204135821 10 [(2, 2), (5, 1), (11, 1), (19, 1), (79, 1), (11867, 1), (12157, 1), (5240765399, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_5240765399)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_585432248861 : Nat.Prime 585432248861 :=
  lucas_cert 585432248861 3 [(2, 2), (5, 1), (12157, 1), (2407799, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_225746568794702573 : Nat.Prime 225746568794702573 :=
  lucas_cert 225746568794702573 3 [(2, 2), (73, 1), (2477, 1), (12161, 1), (25665103, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_8183655617 : Nat.Prime 8183655617 :=
  lucas_cert 8183655617 3 [(2, 6), (10513, 1), (12163, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_26522439263941 : Nat.Prime 26522439263941 :=
  lucas_cert 26522439263941 7 [(2, 2), (3, 1), (5, 1), (12203, 1), (36223933, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_47246087122121 : Nat.Prime 47246087122121 :=
  lucas_cert 47246087122121 3 [(2, 3), (5, 1), (31, 1), (12203, 1), (3122321, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_199478897 : Nat.Prime 199478897 :=
  lucas_cert 199478897 3 [(2, 4), (1021, 1), (12211, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_106062401 : Nat.Prime 106062401 :=
  lucas_cert 106062401 3 [(2, 6), (5, 2), (151, 1), (439, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_5031680910864761 : Nat.Prime 5031680910864761 :=
  lucas_cert 5031680910864761 7 [(2, 3), (5, 1), (97, 1), (12227, 1), (106062401, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_106062401)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_670697201 : Nat.Prime 670697201 :=
  lucas_cert 670697201 3 [(2, 4), (5, 2), (137, 1), (12239, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_10104810913 : Nat.Prime 10104810913 :=
  lucas_cert 10104810913 5 [(2, 5), (3, 5), (7, 1), (185641, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_46998388627077098681 : Nat.Prime 46998388627077098681 :=
  lucas_cert 46998388627077098681 13 [(2, 3), (5, 1), (7, 1), (23, 1), (59, 1), (12241, 1), (10104810913, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_10104810913)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1976329981 : Nat.Prime 1976329981 :=
  lucas_cert 1976329981 6 [(2, 2), (3, 2), (5, 1), (31, 1), (354181, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3509184826822352017 : Nat.Prime 3509184826822352017 :=
  lucas_cert 3509184826822352017 11 [(2, 4), (3, 1), (3019, 1), (12253, 1), (1976329981, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_1976329981)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_11079573563 : Nat.Prime 11079573563 :=
  lucas_cert 11079573563 2 [(2, 1), (1399, 1), (3959819, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_392713696453430494773451841 : Nat.Prime 392713696453430494773451841 :=
  lucas_cert 392713696453430494773451841 3 [(2, 6), (5, 1), (29, 1), (233, 1), (12269, 1), (1336103, 1), (11079573563, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_11079573563)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1853993129 : Nat.Prime 1853993129 :=
  lucas_cert 1853993129 3 [(2, 3), (13, 1), (1453, 1), (12269, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1922336587 : Nat.Prime 1922336587 :=
  lucas_cert 1922336587 3 [(2, 1), (3, 2), (43, 1), (103, 1), (24113, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_338423180957001923917 : Nat.Prime 338423180957001923917 :=
  lucas_cert 338423180957001923917 5 [(2, 2), (3, 1), (7, 1), (347, 1), (491, 1), (12301, 1), (1922336587, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_1922336587)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_34745655809 : Nat.Prime 34745655809 :=
  lucas_cert 34745655809 3 [(2, 9), (293, 1), (231613, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_8598159986495141 : Nat.Prime 8598159986495141 :=
  lucas_cert 8598159986495141 3 [(2, 2), (5, 1), (12373, 1), (34745655809, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_34745655809)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_24212761858333 : Nat.Prime 24212761858333 :=
  lucas_cert 24212761858333 7 [(2, 2), (3, 3), (1289, 1), (12373, 1), (14057, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_22508746177 : Nat.Prime 22508746177 :=
  lucas_cert 22508746177 5 [(2, 6), (3, 1), (7, 1), (821, 1), (20399, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_8914904045847329 : Nat.Prime 8914904045847329 :=
  lucas_cert 8914904045847329 3 [(2, 5), (12377, 1), (22508746177, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact pr_22508746177)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_297163468194911 : Nat.Prime 297163468194911 :=
  lucas_cert 297163468194911 13 [(2, 1), (5, 1), (53, 1), (473659, 1), (1183733, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_42130441021 : Nat.Prime 42130441021 :=
  lucas_cert 42130441021 6 [(2, 2), (3, 1), (5, 1), (131, 1), (433, 1), (12379, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_40500429577 : Nat.Prime 40500429577 :=
  lucas_cert 40500429577 5 [(2, 3), (3, 1), (12391, 1), (136189, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_923747384684497 : Nat.Prime 923747384684497 :=
  lucas_cert 923747384684497 5 [(2, 4), (3, 1), (79, 1), (3583, 1), (5479, 1), (12409, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_941203313 : Nat.Prime 941203313 :=
  lucas_cert 941203313 3 [(2, 4), (7, 1), (677, 1), (12413, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_13995138173 : Nat.Prime 13995138173 :=
  lucas_cert 13995138173 3 [(2, 2), (12421, 1), (281683, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_263275517 : Nat.Prime 263275517 :=
  lucas_cert 263275517 3 [(2, 2), (7, 1), (757, 1), (12421, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_129838657556525654982001 : Nat.Prime 129838657556525654982001 :=
  lucas_cert 129838657556525654982001 37 [(2, 4), (3, 1), (5, 3), (7, 1), (17, 1), (12437, 1), (655223, 1), (22315213, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_232288943 : Nat.Prime 232288943 :=
  lucas_cert 232288943 5 [(2, 1), (7759, 1), (14969, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_554683696145473 : Nat.Prime 554683696145473 :=
  lucas_cert 554683696145473 5 [(2, 6), (3, 1), (12437, 1), (232288943, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_232288943)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2035973809 : Nat.Prime 2035973809 :=
  lucas_cert 2035973809 29 [(2, 4), (3, 2), (11, 1), (103, 1), (12479, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_727775281 : Nat.Prime 727775281 :=
  lucas_cert 727775281 11 [(2, 4), (3, 6), (5, 1), (12479, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_914845086941 : Nat.Prime 914845086941 :=
  lucas_cert 914845086941 3 [(2, 2), (5, 1), (1753, 1), (2089, 1), (12491, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_16769645668877 : Nat.Prime 16769645668877 :=
  lucas_cert 16769645668877 3 [(2, 2), (17, 1), (12497, 1), (19733731, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1853801230901 : Nat.Prime 1853801230901 :=
  lucas_cert 1853801230901 3 [(2, 2), (5, 2), (12497, 1), (1483397, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_873562504697 : Nat.Prime 873562504697 :=
  lucas_cert 873562504697 3 [(2, 3), (7, 1), (17, 1), (79, 1), (929, 1), (12503, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3507217287373 : Nat.Prime 3507217287373 :=
  lucas_cert 3507217287373 5 [(2, 2), (3, 2), (12517, 1), (7783231, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_9062081909 : Nat.Prime 9062081909 :=
  lucas_cert 9062081909 3 [(2, 2), (11, 1), (41, 1), (401, 1), (12527, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_7461300103 : Nat.Prime 7461300103 :=
  lucas_cert 7461300103 3 [(2, 1), (3, 1), (17, 1), (47, 1), (139, 1), (11197, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1871144839830341 : Nat.Prime 1871144839830341 :=
  lucas_cert 1871144839830341 3 [(2, 2), (5, 1), (12539, 1), (7461300103, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_7461300103)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_144371993 : Nat.Prime 144371993 :=
  lucas_cert 144371993 3 [(2, 3), (1439, 1), (12541, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_730877483239469 : Nat.Prime 730877483239469 :=
  lucas_cert 730877483239469 3 [(2, 2), (19, 1), (79, 1), (139, 1), (223, 1), (313, 1), (12547, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_171537281 : Nat.Prime 171537281 :=
  lucas_cert 171537281 6 [(2, 7), (5, 1), (433, 1), (619, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_9684985965321389 : Nat.Prime 9684985965321389 :=
  lucas_cert 9684985965321389 3 [(2, 2), (1123, 1), (12569, 1), (171537281, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_171537281)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_322832865510713 : Nat.Prime 322832865510713 :=
  lucas_cert 322832865510713 3 [(2, 3), (23, 2), (1229, 1), (62069779, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2443156049 : Nat.Prime 2443156049 :=
  lucas_cert 2443156049 3 [(2, 4), (23, 1), (6639011, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_131930426647 : Nat.Prime 131930426647 :=
  lucas_cert 131930426647 3 [(2, 1), (3, 3), (2443156049, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact pr_2443156049)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_26561288935987217 : Nat.Prime 26561288935987217 :=
  lucas_cert 26561288935987217 3 [(2, 4), (12583, 1), (131930426647, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact pr_131930426647)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_971500997 : Nat.Prime 971500997 :=
  lucas_cert 971500997 3 [(2, 2), (12611, 1), (19259, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_230817901 : Nat.Prime 230817901 :=
  lucas_cert 230817901 11 [(2, 2), (3, 1), (5, 2), (61, 1), (12613, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_23230849841 : Nat.Prime 23230849841 :=
  lucas_cert 23230849841 7 [(2, 4), (5, 1), (11, 1), (2089, 1), (12637, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1941578619949 : Nat.Prime 1941578619949 :=
  lucas_cert 1941578619949 6 [(2, 2), (3, 2), (11, 1), (12647, 1), (387679, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_38831572399 : Nat.Prime 38831572399 :=
  lucas_cert 38831572399 3 [(2, 1), (3, 1), (1123, 1), (5763071, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_202676891 : Nat.Prime 202676891 :=
  lucas_cert 202676891 2 [(2, 1), (5, 1), (13, 1), (17, 1), (293, 1), (313, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_344088178981570257239539133 : Nat.Prime 344088178981570257239539133 :=
  lucas_cert 344088178981570257239539133 3 [(2, 2), (653, 1), (1117, 1), (6469, 1), (7109, 1), (12653, 1), (202676891, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_202676891)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_33998782661 : Nat.Prime 33998782661 :=
  lucas_cert 33998782661 3 [(2, 2), (5, 1), (12659, 1), (134287, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1194409789071911021 : Nat.Prime 1194409789071911021 :=
  lucas_cert 1194409789071911021 3 [(2, 2), (5, 1), (7, 1), (229, 1), (1163, 1), (12671, 1), (2528129, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_572629193 : Nat.Prime 572629193 :=
  lucas_cert 572629193 3 [(2, 3), (5641, 1), (12689, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1680168617 : Nat.Prime 1680168617 :=
  lucas_cert 1680168617 3 [(2, 3), (7, 1), (17, 1), (139, 1), (12697, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_201266333 : Nat.Prime 201266333 :=
  lucas_cert 201266333 3 [(2, 2), (17, 1), (233, 1), (12703, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_11821852098497797879801 : Nat.Prime 11821852098497797879801 :=
  lucas_cert 11821852098497797879801 21 [(2, 3), (3, 1), (5, 2), (97, 1), (131, 1), (12713, 1), (78941, 1), (1545043, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_588676997 : Nat.Prime 588676997 :=
  lucas_cert 588676997 3 [(2, 2), (23, 1), (503, 1), (12721, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1850669216161 : Nat.Prime 1850669216161 :=
  lucas_cert 1850669216161 7 [(2, 5), (3, 1), (5, 1), (173, 1), (1747, 1), (12757, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_4083819216617509 : Nat.Prime 4083819216617509 :=
  lucas_cert 4083819216617509 6 [(2, 2), (3, 1), (4957, 1), (12763, 1), (5379149, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_212789284157 : Nat.Prime 212789284157 :=
  lucas_cert 212789284157 3 [(2, 2), (12781, 1), (4162219, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_528571037 : Nat.Prime 528571037 :=
  lucas_cert 528571037 3 [(2, 2), (7, 2), (211, 1), (12781, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2903730292469 : Nat.Prime 2903730292469 :=
  lucas_cert 2903730292469 3 [(2, 2), (193, 1), (12791, 1), (294059, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_276234437 : Nat.Prime 276234437 :=
  lucas_cert 276234437 3 [(2, 2), (5399, 1), (12791, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_537207410561 : Nat.Prime 537207410561 :=
  lucas_cert 537207410561 3 [(2, 7), (5, 1), (19, 1), (3449, 1), (12809, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_58152209701 : Nat.Prime 58152209701 :=
  lucas_cert 58152209701 7 [(2, 2), (3, 1), (5, 2), (13, 1), (1163, 1), (12821, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_153801547 : Nat.Prime 153801547 :=
  lucas_cert 153801547 2 [(2, 1), (3, 1), (25633591, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_7892480185853 : Nat.Prime 7892480185853 :=
  lucas_cert 7892480185853 3 [(2, 2), (12829, 1), (153801547, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact pr_153801547)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_231427355087609 : Nat.Prime 231427355087609 :=
  lucas_cert 231427355087609 3 [(2, 3), (2609, 1), (12841, 1), (863479, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_64813934870611093229 : Nat.Prime 64813934870611093229 :=
  lucas_cert 64813934870611093229 3 [(2, 2), (23, 1), (12893, 1), (859381, 1), (63582973, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_6803923427552509 : Nat.Prime 6803923427552509 :=
  lucas_cert 6803923427552509 6 [(2, 2), (3, 1), (37, 1), (59, 1), (1601, 1), (12577, 1), (12899, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_315289304833 : Nat.Prime 315289304833 :=
  lucas_cert 315289304833 5 [(2, 8), (3, 1), (17, 1), (1871, 1), (12907, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_126055492709 : Nat.Prime 126055492709 :=
  lucas_cert 126055492709 3 [(2, 2), (23, 1), (83, 1), (1279, 1), (12907, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2312916251 : Nat.Prime 2312916251 :=
  lucas_cert 2312916251 2 [(2, 1), (5, 4), (37, 1), (43, 1), (1163, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_5855684085976733 : Nat.Prime 5855684085976733 :=
  lucas_cert 5855684085976733 3 [(2, 2), (7, 2), (12917, 1), (2312916251, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_2312916251)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_399558833 : Nat.Prime 399558833 :=
  lucas_cert 399558833 3 [(2, 4), (1933, 1), (12919, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_670343801 : Nat.Prime 670343801 :=
  lucas_cert 670343801 3 [(2, 3), (5, 2), (7, 1), (37, 1), (12941, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_187952693081 : Nat.Prime 187952693081 :=
  lucas_cert 187952693081 7 [(2, 3), (5, 1), (12953, 1), (362759, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_632141111468924021 : Nat.Prime 632141111468924021 :=
  lucas_cert 632141111468924021 7 [(2, 2), (5, 1), (29, 1), (137, 1), (433, 1), (12959, 1), (1417771, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1001949924529817 : Nat.Prime 1001949924529817 :=
  lucas_cert 1001949924529817 3 [(2, 3), (139, 1), (149, 1), (439, 1), (1061, 1), (12983, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11411 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11411) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11411) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g31174853 : 31174853 ∈ P := S2 31174853 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31174853 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g3788453 : 3788453 ∈ P := S2 3788453 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3788453 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3788453 g3788453 31174853 g31174853 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11423 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11423) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11423) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1799012656433 : 1799012656433 ∈ P := S2 1799012656433 pr_1799012656433 (by norm_num) (hnz (by norm_num)) (R 1799012656433 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1665935483197 : 1665935483197 ∈ P := S2 1665935483197 pr_1665935483197 (by norm_num) (hnz (by norm_num)) (R 1665935483197 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1665935483197 g1665935483197 1799012656433 g1799012656433 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11437 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11437) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11437) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g320237 : 320237 ∈ P := S2 320237 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 320237 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 320237 g320237 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11443 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11443) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11443) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6821172301 : 6821172301 ∈ P := S2 6821172301 pr_6821172301 (by norm_num) (hnz (by norm_num)) (R 6821172301 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 6821172301 g6821172301 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11447 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11447) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11447) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g91577 : 91577 ∈ P := S2 91577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 91577 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g15263 : 15263 ∈ P := S1 15263 (by norm_num) (by norm_num) (hnz (by norm_num)) 91577 g91577 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 15263 g15263 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11467 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11467) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11467) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7682916007157 : 7682916007157 ∈ P := S2 7682916007157 pr_7682916007157 (by norm_num) (hnz (by norm_num)) (R 7682916007157 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g45869 : 45869 ∈ P := S2 45869 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 45869 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 45869 g45869 7682916007157 g7682916007157 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11471 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11471) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11471) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g550609 : 550609 ∈ P := S2 550609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 550609 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g55061 : 55061 ∈ P := S1 55061 (by norm_num) (by norm_num) (hnz (by norm_num)) 550609 g550609 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 55061 g55061 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11483 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11483) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11483) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67198517 : 67198517 ∈ P := S2 67198517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 67198517 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 67198517 g67198517 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11489 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11489) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11489) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g158777981 : 158777981 ∈ P := S2 158777981 pr_158777981 (by norm_num) (hnz (by norm_num)) (R 158777981 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 158777981 g158777981 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11491 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11491) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11491) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g87193709 : 87193709 ∈ P := S2 87193709 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 87193709 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 87193709 g87193709 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11497 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11497) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11497) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g45989 : 45989 ∈ P := S2 45989 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 45989 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 45989 g45989 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11503 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11503) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11503) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g62162213 : 62162213 ∈ P := S2 62162213 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 62162213 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g10360369 : 10360369 ∈ P := S1 10360369 (by norm_num) (by norm_num) (hnz (by norm_num)) 62162213 g62162213 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 10360369 g10360369 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g14052877970077 : 14052877970077 ∈ P := S2 14052877970077 pr_14052877970077 (by norm_num) (hnz (by norm_num)) (R 14052877970077 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g7026438985039 : 7026438985039 ∈ P := S1 7026438985039 pr_7026438985039 (by norm_num) (hnz (by norm_num)) 14052877970077 g14052877970077 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 7026438985039 g7026438985039 37 g37 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11519 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11519) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11519) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g92153 : 92153 ∈ P := S2 92153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 92153 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g15359 : 15359 ∈ P := S1 15359 (by norm_num) (by norm_num) (hnz (by norm_num)) 92153 g92153 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 92153 g92153 15359 g15359 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11527 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11527) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11527) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g271115041 : 271115041 ∈ P := S2 271115041 pr_271115041 (by norm_num) (hnz (by norm_num)) (R 271115041 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 271115041 g271115041 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11549 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11549) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11549) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g25786180109058058513753 : 25786180109058058513753 ∈ P := S2 25786180109058058513753 pr_25786180109058058513753 (by norm_num) (hnz (by norm_num)) (R 25786180109058058513753 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g4228964110691 : 4228964110691 ∈ P := S1 4228964110691 pr_4228964110691 (by norm_num) (hnz (by norm_num)) 25786180109058058513753 g25786180109058058513753 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4228964110691 g4228964110691 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11551 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11551) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11551) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g53428273455673 : 53428273455673 ∈ P := S2 53428273455673 pr_53428273455673 (by norm_num) (hnz (by norm_num)) (R 53428273455673 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 53428273455673 g53428273455673 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11579 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11579) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11579) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g277897 : 277897 ∈ P := S2 277897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 277897 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 277897 g277897 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g134472299657 : 134472299657 ∈ P := S2 134472299657 pr_134472299657 (by norm_num) (hnz (by norm_num)) (R 134472299657 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 134472299657 g134472299657 41 g41 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11587 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11587) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11587) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g46349 : 46349 ∈ P := S2 46349 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 46349 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 46349 g46349 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11593 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11593) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11593) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g48308911265022449 : 48308911265022449 ∈ P := S2 48308911265022449 pr_48308911265022449 (by norm_num) (hnz (by norm_num)) (R 48308911265022449 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1993997 : 1993997 ∈ P := S2 1993997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1993997 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1993997 g1993997 48308911265022449 g48308911265022449 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11617 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11617) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11617) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g115701834901 : 115701834901 ∈ P := S2 115701834901 pr_115701834901 (by norm_num) (hnz (by norm_num)) (R 115701834901 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g312264961 : 312264961 ∈ P := S2 312264961 pr_312264961 (by norm_num) (hnz (by norm_num)) (R 312264961 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 312264961 g312264961 115701834901 g115701834901 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11621 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11621) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11621) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g23884315913 : 23884315913 ∈ P := S2 23884315913 pr_23884315913 (by norm_num) (hnz (by norm_num)) (R 23884315913 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g14177621 : 14177621 ∈ P := S2 14177621 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14177621 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 14177621 g14177621 23884315913 g23884315913 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11633 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11633) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11633) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g229635421 : 229635421 ∈ P := S2 229635421 pr_229635421 (by norm_num) (hnz (by norm_num)) (R 229635421 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 229635421 g229635421 313 g313 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11657 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11657) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11657) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1398841 : 1398841 ∈ P := S2 1398841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1398841 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 1398841 g1398841 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11677 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11677) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11677) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g280249 : 280249 ∈ P := S2 280249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 280249 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g844293809 : 844293809 ∈ P := S2 844293809 pr_844293809 (by norm_num) (hnz (by norm_num)) (R 844293809 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have b0 : (∅ : Finset ℕ) ⊆ P ∧ 5 ^ 1 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
    ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact R _ (Nat.dvd_of_mod_eq_zero (by decide +kernel))⟩
  have b1 := bud5_cons b0 g280249 (by simp) (show 5 ^ 3 ∣ 280249 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have b2 := bud5_cons b1 g844293809 (by simp) (show 5 ^ 1 ∣ 844293809 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact budget_kernel5 hP h5 E b2.1 ((pow_dvd_pow 5 (by norm_num : 5 ≤ 5)).trans b2.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11681 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11681) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11681) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g934481 : 934481 ∈ P := S2 934481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 934481 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g155747 : 155747 ∈ P := S1 155747 (by norm_num) (by norm_num) (hnz (by norm_num)) 934481 g934481 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 934481 g934481 155747 g155747 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11689 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11689) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11689) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g140269 : 140269 ∈ P := S2 140269 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 140269 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 140269 g140269 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11699 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11699) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11699) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3743681 : 3743681 ∈ P := S2 3743681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3743681 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g623947 : 623947 ∈ P := S1 623947 (by norm_num) (by norm_num) (hnz (by norm_num)) 3743681 g3743681 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 623947 g623947 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11701 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11701) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11701) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5809445262949 : 5809445262949 ∈ P := S2 5809445262949 pr_5809445262949 (by norm_num) (hnz (by norm_num)) (R 5809445262949 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g721670219 : 721670219 ∈ P := S1 721670219 pr_721670219 (by norm_num) (hnz (by norm_num)) 5809445262949 g5809445262949 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 721670219 g721670219 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11717 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11717) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11717) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4912537097393 : 4912537097393 ∈ P := S2 4912537097393 pr_4912537097393 (by norm_num) (hnz (by norm_num)) (R 4912537097393 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4912537097393 g4912537097393 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11719 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11719) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11719) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g23250497 : 23250497 ∈ P := S2 23250497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23250497 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g46877 : 46877 ∈ P := S2 46877 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 46877 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 46877 g46877 23250497 g23250497 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11731 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11731) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11731) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g140773 : 140773 ∈ P := S2 140773 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 140773 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 140773 g140773 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g44143915450889 : 44143915450889 ∈ P := S2 44143915450889 pr_44143915450889 (by norm_num) (hnz (by norm_num)) (R 44143915450889 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 44143915450889 g44143915450889 59 g59 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11743 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11743) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11743) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4819796921 : 4819796921 ∈ P := S2 4819796921 pr_4819796921 (by norm_num) (hnz (by norm_num)) (R 4819796921 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 4819796921 g4819796921 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11777 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11777) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11777) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2603552663747164460197 : 2603552663747164460197 ∈ P := S2 2603552663747164460197 pr_2603552663747164460197 (by norm_num) (hnz (by norm_num)) (R 2603552663747164460197 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2603552663747164460197 g2603552663747164460197 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11779 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11779) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11779) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1379057992721 : 1379057992721 ∈ P := S2 1379057992721 pr_1379057992721 (by norm_num) (hnz (by norm_num)) (R 1379057992721 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1379057992721 g1379057992721 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11783 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11783) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11783) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g581561749 : 581561749 ∈ P := S2 581561749 pr_581561749 (by norm_num) (hnz (by norm_num)) (R 581561749 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g235661 : 235661 ∈ P := S2 235661 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 235661 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 235661 g235661 581561749 g581561749 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11801 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11801) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11801) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g974668193 : 974668193 ∈ P := S2 974668193 pr_974668193 (by norm_num) (hnz (by norm_num)) (R 974668193 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 974668193 g974668193 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11807 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11807) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11807) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4061609 : 4061609 ∈ P := S2 4061609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4061609 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4061609 g4061609 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11813 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11813) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11813) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1417561 : 1417561 ∈ P := S2 1417561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1417561 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1417561 g1417561 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11821 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11821) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11821) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g5400789723898781 : 5400789723898781 ∈ P := S2 5400789723898781 pr_5400789723898781 (by norm_num) (hnz (by norm_num)) (R 5400789723898781 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 5400789723898781 g5400789723898781 313 g313 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11827 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11827) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11827) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1608473 : 1608473 ∈ P := S2 1608473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1608473 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g47309 : 47309 ∈ P := S2 47309 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47309 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 47309 g47309 1608473 g1608473 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11831 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11831) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11831) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g135251993 : 135251993 ∈ P := S2 135251993 pr_135251993 (by norm_num) (hnz (by norm_num)) (R 135251993 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g94649 : 94649 ∈ P := S2 94649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 94649 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 94649 g94649 135251993 g135251993 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11833 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11833) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11833) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7830082777409 : 7830082777409 ∈ P := S2 7830082777409 pr_7830082777409 (by norm_num) (hnz (by norm_num)) (R 7830082777409 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7830082777409 g7830082777409 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11839 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11839) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11839) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g303847329837677 : 303847329837677 ∈ P := S2 303847329837677 pr_303847329837677 (by norm_num) (hnz (by norm_num)) (R 303847329837677 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g5114449 : 5114449 ∈ P := S2 5114449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5114449 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 5114449 g5114449 303847329837677 g303847329837677 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11863 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11863) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11863) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10155866849 : 10155866849 ∈ P := S2 10155866849 pr_10155866849 (by norm_num) (hnz (by norm_num)) (R 10155866849 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 10155866849 g10155866849 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11867 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11867) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11867) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1058966412613 : 1058966412613 ∈ P := S2 1058966412613 pr_1058966412613 (by norm_num) (hnz (by norm_num)) (R 1058966412613 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1058966412613 g1058966412613 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11887 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11887) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11887) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g760769 : 760769 ∈ P := S2 760769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 760769 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 760769 g760769 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11897 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11897) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11897) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1380053 : 1380053 ∈ P := S2 1380053 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1380053 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g95177 : 95177 ∈ P := S2 95177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 95177 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 95177 g95177 1380053 g1380053 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11903 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11903) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11903) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6338490337 : 6338490337 ∈ P := S2 6338490337 pr_6338490337 (by norm_num) (hnz (by norm_num)) (R 6338490337 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g3169245169 : 3169245169 ∈ P := S1 3169245169 pr_3169245169 (by norm_num) (hnz (by norm_num)) 6338490337 g6338490337 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3169245169 g3169245169 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11909 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11909) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11909) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g415243013 : 415243013 ∈ P := S2 415243013 pr_415243013 (by norm_num) (hnz (by norm_num)) (R 415243013 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 415243013 g415243013 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 415243013 g415243013 131 g131 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11923 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11923) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11923) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4196897 : 4196897 ∈ P := S2 4196897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4196897 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4196897 g4196897 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11927 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11927) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11927) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g286249 : 286249 ∈ P := S2 286249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 286249 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have b0 : (∅ : Finset ℕ) ⊆ P ∧ 5 ^ 1 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
    ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact R _ (Nat.dvd_of_mod_eq_zero (by decide +kernel))⟩
  have b1 := bud5_cons b0 g286249 (by simp) (show 5 ^ 4 ∣ 286249 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact budget_kernel5 hP h5 E b1.1 ((pow_dvd_pow 5 (by norm_num : 5 ≤ 5)).trans b1.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11933 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11933) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11933) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3102581 : 3102581 ∈ P := S2 3102581 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3102581 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3102581 g3102581 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11939 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11939) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11939) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g93001132789 : 93001132789 ∈ P := S2 93001132789 pr_93001132789 (by norm_num) (hnz (by norm_num)) (R 93001132789 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 93001132789 g93001132789 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11941 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11941) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11941) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g37160393 : 37160393 ∈ P := S2 37160393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37160393 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g6193399 : 6193399 ∈ P := S1 6193399 (by norm_num) (by norm_num) (hnz (by norm_num)) 37160393 g37160393 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 6193399 g6193399 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 37160393 g37160393 173 g173 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11953 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11953) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11953) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g77100105253584506141 : 77100105253584506141 ∈ P := S2 77100105253584506141 pr_77100105253584506141 (by norm_num) (hnz (by norm_num)) (R 77100105253584506141 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g51111029 : 51111029 ∈ P := S2 51111029 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 51111029 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 51111029 g51111029 77100105253584506141 g77100105253584506141 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11959 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11959) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11959) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7411038742379365529 : 7411038742379365529 ∈ P := S2 7411038742379365529 pr_7411038742379365529 (by norm_num) (hnz (by norm_num)) (R 7411038742379365529 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g47837 : 47837 ∈ P := S2 47837 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47837 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 47837 g47837 7411038742379365529 g7411038742379365529 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11981 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11981) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11981) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g91438993 : 91438993 ∈ P := S2 91438993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 91438993 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g45719497 : 45719497 ∈ P := S1 45719497 (by norm_num) (by norm_num) (hnz (by norm_num)) 91438993 g91438993 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g2078159 : 2078159 ∈ P := S1 2078159 (by norm_num) (by norm_num) (hnz (by norm_num)) 45719497 g45719497 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 45719497 g45719497 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 2078159 g2078159 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11987 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11987) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11987) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g15363977641 : 15363977641 ∈ P := S2 15363977641 pr_15363977641 (by norm_num) (hnz (by norm_num)) (R 15363977641 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g287689 : 287689 ∈ P := S2 287689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 287689 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 287689 g287689 15363977641 g15363977641 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12007 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12007) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12007) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g505238158438001 : 505238158438001 ∈ P := S2 505238158438001 pr_505238158438001 (by norm_num) (hnz (by norm_num)) (R 505238158438001 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 505238158438001 g505238158438001 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12011 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12011) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12011) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1681541 : 1681541 ∈ P := S2 1681541 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1681541 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1681541 g1681541 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12041 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12041) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12041) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g96329 : 96329 ∈ P := S2 96329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 96329 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 96329 g96329 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12043 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12043) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12043) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1217578865145459821 : 1217578865145459821 ∈ P := S2 1217578865145459821 pr_1217578865145459821 (by norm_num) (hnz (by norm_num)) (R 1217578865145459821 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1217578865145459821 g1217578865145459821 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12049 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12049) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12049) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g699709529 : 699709529 ∈ P := S2 699709529 pr_699709529 (by norm_num) (hnz (by norm_num)) (R 699709529 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g48197 : 48197 ∈ P := S2 48197 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48197 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 48197 g48197 699709529 g699709529 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12071 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12071) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12071) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g84978005209 : 84978005209 ∈ P := S2 84978005209 pr_84978005209 (by norm_num) (hnz (by norm_num)) (R 84978005209 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g63893237 : 63893237 ∈ P := S1 63893237 (by norm_num) (by norm_num) (hnz (by norm_num)) 84978005209 g84978005209 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g241421 : 241421 ∈ P := S2 241421 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 241421 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 241421 g241421 63893237 g63893237 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12073 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12073) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12073) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g80551748652157 : 80551748652157 ∈ P := S2 80551748652157 pr_80551748652157 (by norm_num) (hnz (by norm_num)) (R 80551748652157 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g14085655011469 : 14085655011469 ∈ P := S2 14085655011469 pr_14085655011469 (by norm_num) (hnz (by norm_num)) (R 14085655011469 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 14085655011469 g14085655011469 80551748652157 g80551748652157 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12097 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12097) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12097) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g220739330069 : 220739330069 ∈ P := S2 220739330069 pr_220739330069 (by norm_num) (hnz (by norm_num)) (R 220739330069 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 220739330069 g220739330069 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12101 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12101) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12101) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1887757 : 1887757 ∈ P := S2 1887757 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1887757 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g281 : 281 ∈ P := S1 281 (by norm_num) (by norm_num) (hnz (by norm_num)) 1887757 g1887757 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g122074889 : 122074889 ∈ P := S2 122074889 pr_122074889 (by norm_num) (hnz (by norm_num)) (R 122074889 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 122074889 g122074889 281 g281 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12107 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12107) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12107) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g21233492896438382537 : 21233492896438382537 ∈ P := S2 21233492896438382537 pr_21233492896438382537 (by norm_num) (hnz (by norm_num)) (R 21233492896438382537 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 21233492896438382537 g21233492896438382537 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 21233492896438382537 g21233492896438382537 11 g11 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12109 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12109) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12109) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g48437 : 48437 ∈ P := S2 48437 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48437 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 48437 g48437 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12113 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12113) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12113) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1114397 : 1114397 ∈ P := S2 1114397 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1114397 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1114397 g1114397 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12119 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12119) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12119) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g533237 : 533237 ∈ P := S2 533237 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 533237 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g96953 : 96953 ∈ P := S2 96953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 96953 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 96953 g96953 533237 g533237 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12143 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12143) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12143) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g97486671774745217 : 97486671774745217 ∈ P := S2 97486671774745217 pr_97486671774745217 (by norm_num) (hnz (by norm_num)) (R 97486671774745217 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g385779418529 : 385779418529 ∈ P := S2 385779418529 pr_385779418529 (by norm_num) (hnz (by norm_num)) (R 385779418529 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 385779418529 g385779418529 97486671774745217 g97486671774745217 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12157 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12157) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12157) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g249669476832246204135821 : 249669476832246204135821 ∈ P := S2 249669476832246204135821 pr_249669476832246204135821 (by norm_num) (hnz (by norm_num)) (R 249669476832246204135821 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g585432248861 : 585432248861 ∈ P := S2 585432248861 pr_585432248861 (by norm_num) (hnz (by norm_num)) (R 585432248861 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 585432248861 g585432248861 249669476832246204135821 g249669476832246204135821 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12161 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12161) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12161) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g225746568794702573 : 225746568794702573 ∈ P := S2 225746568794702573 pr_225746568794702573 (by norm_num) (hnz (by norm_num)) (R 225746568794702573 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 225746568794702573 g225746568794702573 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12163 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12163) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12163) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8183655617 : 8183655617 ∈ P := S2 8183655617 pr_8183655617 (by norm_num) (hnz (by norm_num)) (R 8183655617 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g194609 : 194609 ∈ P := S2 194609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 194609 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 194609 g194609 8183655617 g8183655617 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12197 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12197) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12197) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5366681 : 5366681 ∈ P := S2 5366681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5366681 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5366681 g5366681 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12203 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12203) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12203) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g26522439263941 : 26522439263941 ∈ P := S2 26522439263941 pr_26522439263941 (by norm_num) (hnz (by norm_num)) (R 26522439263941 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 26522439263941 g26522439263941 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g47246087122121 : 47246087122121 ∈ P := S2 47246087122121 pr_47246087122121 (by norm_num) (hnz (by norm_num)) (R 47246087122121 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 47246087122121 g47246087122121 307 g307 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12211 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12211) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12211) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g199478897 : 199478897 ∈ P := S2 199478897 pr_199478897 (by norm_num) (hnz (by norm_num)) (R 199478897 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 199478897 g199478897 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12227 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12227) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12227) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g66319249 : 66319249 ∈ P := S2 66319249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 66319249 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g265277 : 265277 ∈ P := S1 265277 (by norm_num) (by norm_num) (hnz (by norm_num)) 66319249 g66319249 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g5031680910864761 : 5031680910864761 ∈ P := S2 5031680910864761 pr_5031680910864761 (by norm_num) (hnz (by norm_num)) (R 5031680910864761 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5031680910864761 g5031680910864761 265277 g265277 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12239 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12239) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12239) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g670697201 : 670697201 ∈ P := S2 670697201 pr_670697201 (by norm_num) (hnz (by norm_num)) (R 670697201 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 670697201 g670697201 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12241 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12241) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12241) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g46998388627077098681 : 46998388627077098681 ∈ P := S2 46998388627077098681 pr_46998388627077098681 (by norm_num) (hnz (by norm_num)) (R 46998388627077098681 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 46998388627077098681 g46998388627077098681 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12251 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12251) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12251) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g980081 : 980081 ∈ P := S2 980081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 980081 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 980081 g980081 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12253 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12253) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12253) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3509184826822352017 : 3509184826822352017 ∈ P := S2 3509184826822352017 pr_3509184826822352017 (by norm_num) (hnz (by norm_num)) (R 3509184826822352017 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g5679143 : 5679143 ∈ P := S1 5679143 (by norm_num) (by norm_num) (hnz (by norm_num)) 3509184826822352017 g3509184826822352017 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5679143 g5679143 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12263 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12263) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12263) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g686729 : 686729 ∈ P := S2 686729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 686729 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g245261 : 245261 ∈ P := S2 245261 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 245261 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 245261 g245261 686729 g686729 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12269 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12269) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12269) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g392713696453430494773451841 : 392713696453430494773451841 ∈ P := S2 392713696453430494773451841 pr_392713696453430494773451841 (by norm_num) (hnz (by norm_num)) (R 392713696453430494773451841 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1853993129 : 1853993129 ∈ P := S2 1853993129 pr_1853993129 (by norm_num) (hnz (by norm_num)) (R 1853993129 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1853993129 g1853993129 392713696453430494773451841 g392713696453430494773451841 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12277 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12277) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12277) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g49109 : 49109 ∈ P := S2 49109 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 49109 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1637 : 1637 ∈ P := S1 1637 (by norm_num) (by norm_num) (hnz (by norm_num)) 49109 g49109 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1637 g1637 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12281 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12281) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12281) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1326349 : 1326349 ∈ P := S2 1326349 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1326349 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 1326349 g1326349 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g2800069 : 2800069 ∈ P := S2 2800069 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2800069 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2800069 g2800069 41 g41 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12289 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12289) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12289) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g49157 : 49157 ∈ P := S2 49157 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 49157 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 49157 g49157 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12301 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12301) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12301) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g338423180957001923917 : 338423180957001923917 ∈ P := S2 338423180957001923917 pr_338423180957001923917 (by norm_num) (hnz (by norm_num)) (R 338423180957001923917 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 338423180957001923917 g338423180957001923917 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 338423180957001923917 g338423180957001923917 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 101 g101 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12323 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12323) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12323) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g23610869 : 23610869 ∈ P := S2 23610869 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23610869 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23610869 g23610869 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12329 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12329) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12329) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g22931941 : 22931941 ∈ P := S2 22931941 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22931941 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g147949 : 147949 ∈ P := S2 147949 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 147949 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 147949 g147949 22931941 g22931941 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12343 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12343) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12343) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g444349 : 444349 ∈ P := S2 444349 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 444349 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g8887 : 8887 ∈ P := S1 8887 (by norm_num) (by norm_num) (hnz (by norm_num)) 444349 g444349 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 8887 g8887 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 8887 g8887 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 101 g101 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12347 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12347) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12347) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1580417 : 1580417 ∈ P := S2 1580417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1580417 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1580417 g1580417 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12373 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12373) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12373) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8598159986495141 : 8598159986495141 ∈ P := S2 8598159986495141 pr_8598159986495141 (by norm_num) (hnz (by norm_num)) (R 8598159986495141 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g24212761858333 : 24212761858333 ∈ P := S2 24212761858333 pr_24212761858333 (by norm_num) (hnz (by norm_num)) (R 24212761858333 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 24212761858333 g24212761858333 8598159986495141 g8598159986495141 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12377 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12377) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12377) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8914904045847329 : 8914904045847329 ∈ P := S2 8914904045847329 pr_8914904045847329 (by norm_num) (hnz (by norm_num)) (R 8914904045847329 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g297163468194911 : 297163468194911 ∈ P := S1 297163468194911 pr_297163468194911 (by norm_num) (hnz (by norm_num)) 8914904045847329 g8914904045847329 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 297163468194911 g297163468194911 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12379 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12379) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12379) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g148549 : 148549 ∈ P := S2 148549 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 148549 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g42130441021 : 42130441021 ∈ P := S2 42130441021 pr_42130441021 (by norm_num) (hnz (by norm_num)) (R 42130441021 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 42130441021 g42130441021 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g559219 : 559219 ∈ P := S1 559219 (by norm_num) (by norm_num) (hnz (by norm_num)) 42130441021 g42130441021 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have b0 : (∅ : Finset ℕ) ⊆ P ∧ 5 ^ 1 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
    ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact R _ (Nat.dvd_of_mod_eq_zero (by decide +kernel))⟩
  have b1 := bud5_cons b0 g148549 (by simp) (show 5 ^ 2 ∣ 148549 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have b2 := bud5_cons b1 g139 (by simp) (show 5 ^ 1 ∣ 139 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have b3 := bud5_cons b2 g559219 (by simp) (show 5 ^ 1 ∣ 559219 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact budget_kernel5 hP h5 E b3.1 ((pow_dvd_pow 5 (by norm_num : 5 ≤ 5)).trans b3.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12391 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12391) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12391) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g40500429577 : 40500429577 ∈ P := S2 40500429577 pr_40500429577 (by norm_num) (hnz (by norm_num)) (R 40500429577 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g148693 : 148693 ∈ P := S2 148693 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 148693 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 148693 g148693 40500429577 g40500429577 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12401 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12401) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12401) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g396833 : 396833 ∈ P := S2 396833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 396833 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 396833 g396833 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12409 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12409) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12409) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g923747384684497 : 923747384684497 ∈ P := S2 923747384684497 pr_923747384684497 (by norm_num) (hnz (by norm_num)) (R 923747384684497 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g4861 : 4861 ∈ P := S1 4861 (by norm_num) (by norm_num) (hnz (by norm_num)) 923747384684497 g923747384684497 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 923747384684497 g923747384684497 4861 g4861 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12413 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12413) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12413) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g941203313 : 941203313 ∈ P := S2 941203313 pr_941203313 (by norm_num) (hnz (by norm_num)) (R 941203313 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 941203313 g941203313 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12421 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12421) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12421) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13995138173 : 13995138173 ∈ P := S2 13995138173 pr_13995138173 (by norm_num) (hnz (by norm_num)) (R 13995138173 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g263275517 : 263275517 ∈ P := S2 263275517 pr_263275517 (by norm_num) (hnz (by norm_num)) (R 263275517 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 263275517 g263275517 13995138173 g13995138173 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12433 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12433) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12433) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g79720397 : 79720397 ∈ P := S2 79720397 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 79720397 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 79720397 g79720397 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12437 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12437) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12437) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g129838657556525654982001 : 129838657556525654982001 ∈ P := S2 129838657556525654982001 pr_129838657556525654982001 (by norm_num) (hnz (by norm_num)) (R 129838657556525654982001 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g7014769 : 7014769 ∈ P := S1 7014769 (by norm_num) (by norm_num) (hnz (by norm_num)) 129838657556525654982001 g129838657556525654982001 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g554683696145473 : 554683696145473 ∈ P := S2 554683696145473 pr_554683696145473 (by norm_num) (hnz (by norm_num)) (R 554683696145473 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 554683696145473 g554683696145473 7014769 g7014769 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12451 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12451) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12451) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g12152177 : 12152177 ∈ P := S2 12152177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12152177 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12152177 g12152177 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12473 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12473) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12473) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g55829149 : 55829149 ∈ P := S2 55829149 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55829149 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 55829149 g55829149 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12479 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12479) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12479) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2035973809 : 2035973809 ∈ P := S2 2035973809 pr_2035973809 (by norm_num) (hnz (by norm_num)) (R 2035973809 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g727775281 : 727775281 ∈ P := S2 727775281 pr_727775281 (by norm_num) (hnz (by norm_num)) (R 727775281 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 727775281 g727775281 2035973809 g2035973809 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12487 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12487) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12487) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4545269 : 4545269 ∈ P := S2 4545269 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4545269 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4545269 g4545269 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12491 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12491) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12491) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g914845086941 : 914845086941 ∈ P := S2 914845086941 pr_914845086941 (by norm_num) (hnz (by norm_num)) (R 914845086941 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g99929 : 99929 ∈ P := S2 99929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 99929 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 99929 g99929 914845086941 g914845086941 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12497 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12497) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12497) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g16769645668877 : 16769645668877 ∈ P := S2 16769645668877 pr_16769645668877 (by norm_num) (hnz (by norm_num)) (R 16769645668877 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1853801230901 : 1853801230901 ∈ P := S2 1853801230901 pr_1853801230901 (by norm_num) (hnz (by norm_num)) (R 1853801230901 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1853801230901 g1853801230901 16769645668877 g16769645668877 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12503 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12503) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12503) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g873562504697 : 873562504697 ∈ P := S2 873562504697 pr_873562504697 (by norm_num) (hnz (by norm_num)) (R 873562504697 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 873562504697 g873562504697 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12517 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12517) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12517) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g50069 : 50069 ∈ P := S2 50069 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 50069 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1669 : 1669 ∈ P := S1 1669 (by norm_num) (by norm_num) (hnz (by norm_num)) 50069 g50069 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g3507217287373 : 3507217287373 ∈ P := S2 3507217287373 pr_3507217287373 (by norm_num) (hnz (by norm_num)) (R 3507217287373 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 167 (by norm_num) (by norm_num) (hnz (by norm_num)) 3507217287373 g3507217287373 1669 g1669 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12527 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12527) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12527) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g9062081909 : 9062081909 ∈ P := S2 9062081909 pr_9062081909 (by norm_num) (hnz (by norm_num)) (R 9062081909 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9062081909 g9062081909 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12539 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12539) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12539) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1871144839830341 : 1871144839830341 ∈ P := S2 1871144839830341 pr_1871144839830341 (by norm_num) (hnz (by norm_num)) (R 1871144839830341 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g347 : 347 ∈ P := S1 347 (by norm_num) (by norm_num) (hnz (by norm_num)) 1871144839830341 g1871144839830341 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1871144839830341 g1871144839830341 347 g347 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12541 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12541) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12541) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g144371993 : 144371993 ∈ P := S2 144371993 pr_144371993 (by norm_num) (hnz (by norm_num)) (R 144371993 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1597 : 1597 ∈ P := S1 1597 (by norm_num) (by norm_num) (hnz (by norm_num)) 144371993 g144371993 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1597 g1597 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12547 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12547) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12547) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g730877483239469 : 730877483239469 ∈ P := S2 730877483239469 pr_730877483239469 (by norm_num) (hnz (by norm_num)) (R 730877483239469 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 730877483239469 g730877483239469 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12569 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12569) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12569) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g9684985965321389 : 9684985965321389 ∈ P := S2 9684985965321389 pr_9684985965321389 (by norm_num) (hnz (by norm_num)) (R 9684985965321389 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g322832865510713 : 322832865510713 ∈ P := S1 322832865510713 pr_322832865510713 (by norm_num) (hnz (by norm_num)) 9684985965321389 g9684985965321389 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9684985965321389 g9684985965321389 322832865510713 g322832865510713 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12577 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12577) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12577) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6087269 : 6087269 ∈ P := S2 6087269 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6087269 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g3521561 : 3521561 ∈ P := S2 3521561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3521561 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3521561 g3521561 6087269 g6087269 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12583 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12583) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12583) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g26561288935987217 : 26561288935987217 ∈ P := S2 26561288935987217 pr_26561288935987217 (by norm_num) (hnz (by norm_num)) (R 26561288935987217 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 26561288935987217 g26561288935987217 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12589 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12589) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12589) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5337737 : 5337737 ∈ P := S2 5337737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5337737 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5337737 g5337737 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12601 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12601) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12601) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g151213 : 151213 ∈ P := S2 151213 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 151213 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 151213 g151213 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12611 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12611) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12611) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g971500997 : 971500997 ∈ P := S2 971500997 pr_971500997 (by norm_num) (hnz (by norm_num)) (R 971500997 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 971500997 g971500997 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 971500997 g971500997 47 g47 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12613 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12613) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12613) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g230817901 : 230817901 ∈ P := S2 230817901 pr_230817901 (by norm_num) (hnz (by norm_num)) (R 230817901 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g96615581 : 96615581 ∈ P := S2 96615581 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 96615581 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 96615581 g96615581 230817901 g230817901 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12619 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12619) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12619) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g40784609 : 40784609 ∈ P := S2 40784609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40784609 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1261901 : 1261901 ∈ P := S2 1261901 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1261901 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1261901 g1261901 40784609 g40784609 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12637 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12637) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12637) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g23230849841 : 23230849841 ∈ P := S2 23230849841 pr_23230849841 (by norm_num) (hnz (by norm_num)) (R 23230849841 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23230849841 g23230849841 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12641 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12641) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12641) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g404513 : 404513 ∈ P := S2 404513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 404513 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 404513 g404513 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12647 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12647) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12647) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1941578619949 : 1941578619949 ∈ P := S2 1941578619949 pr_1941578619949 (by norm_num) (hnz (by norm_num)) (R 1941578619949 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g38831572399 : 38831572399 ∈ P := S1 38831572399 pr_38831572399 (by norm_num) (hnz (by norm_num)) 1941578619949 g1941578619949 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have b0 : (∅ : Finset ℕ) ⊆ P ∧ 5 ^ 1 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
    ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact R _ (Nat.dvd_of_mod_eq_zero (by decide +kernel))⟩
  have b1 := bud5_cons b0 g1941578619949 (by simp) (show 5 ^ 2 ∣ 1941578619949 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have b2 := bud5_cons b1 g38831572399 (by simp) (show 5 ^ 2 ∣ 38831572399 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact budget_kernel5 hP h5 E b2.1 ((pow_dvd_pow 5 (by norm_num : 5 ≤ 5)).trans b2.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12653 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12653) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12653) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g344088178981570257239539133 : 344088178981570257239539133 ∈ P := S2 344088178981570257239539133 pr_344088178981570257239539133 (by norm_num) (hnz (by norm_num)) (R 344088178981570257239539133 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 344088178981570257239539133 g344088178981570257239539133 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12659 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12659) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12659) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g33998782661 : 33998782661 ∈ P := S2 33998782661 pr_33998782661 (by norm_num) (hnz (by norm_num)) (R 33998782661 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 33998782661 g33998782661 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12671 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12671) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12671) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6234133 : 6234133 ∈ P := S2 6234133 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6234133 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g797 : 797 ∈ P := S1 797 (by norm_num) (by norm_num) (hnz (by norm_num)) 6234133 g6234133 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g1194409789071911021 : 1194409789071911021 ∈ P := S2 1194409789071911021 pr_1194409789071911021 (by norm_num) (hnz (by norm_num)) (R 1194409789071911021 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1194409789071911021 g1194409789071911021 797 g797 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12689 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12689) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12689) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g572629193 : 572629193 ∈ P := S2 572629193 pr_572629193 (by norm_num) (hnz (by norm_num)) (R 572629193 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 572629193 g572629193 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12697 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12697) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12697) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1680168617 : 1680168617 ∈ P := S2 1680168617 pr_1680168617 (by norm_num) (hnz (by norm_num)) (R 1680168617 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1680168617 g1680168617 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12703 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12703) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12703) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g201266333 : 201266333 ∈ P := S2 201266333 pr_201266333 (by norm_num) (hnz (by norm_num)) (R 201266333 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 201266333 g201266333 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12713 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12713) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12713) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g11821852098497797879801 : 11821852098497797879801 ∈ P := S2 11821852098497797879801 pr_11821852098497797879801 (by norm_num) (hnz (by norm_num)) (R 11821852098497797879801 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g16959221 : 16959221 ∈ P := S1 16959221 (by norm_num) (by norm_num) (hnz (by norm_num)) 11821852098497797879801 g11821852098497797879801 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 16959221 g16959221 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12721 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12721) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12721) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g588676997 : 588676997 ∈ P := S2 588676997 pr_588676997 (by norm_num) (hnz (by norm_num)) (R 588676997 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 588676997 g588676997 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 588676997 g588676997 13 g13 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12739 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12739) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12739) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g50957 : 50957 ∈ P := S2 50957 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 50957 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 50957 g50957 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12757 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12757) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12757) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1850669216161 : 1850669216161 ∈ P := S2 1850669216161 pr_1850669216161 (by norm_num) (hnz (by norm_num)) (R 1850669216161 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 1850669216161 g1850669216161 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1850669216161 g1850669216161 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 181 g181 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12763 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12763) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12763) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4083819216617509 : 4083819216617509 ∈ P := S2 4083819216617509 pr_4083819216617509 (by norm_num) (hnz (by norm_num)) (R 4083819216617509 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 4083819216617509 g4083819216617509 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12781 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12781) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12781) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g212789284157 : 212789284157 ∈ P := S2 212789284157 pr_212789284157 (by norm_num) (hnz (by norm_num)) (R 212789284157 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g528571037 : 528571037 ∈ P := S2 528571037 pr_528571037 (by norm_num) (hnz (by norm_num)) (R 528571037 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 528571037 g528571037 212789284157 g212789284157 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12791 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12791) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12791) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2903730292469 : 2903730292469 ∈ P := S2 2903730292469 pr_2903730292469 (by norm_num) (hnz (by norm_num)) (R 2903730292469 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g276234437 : 276234437 ∈ P := S2 276234437 pr_276234437 (by norm_num) (hnz (by norm_num)) (R 276234437 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 276234437 g276234437 2903730292469 g2903730292469 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12799 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12799) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12799) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g511961 : 511961 ∈ P := S2 511961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 511961 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g51197 : 51197 ∈ P := S2 51197 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 51197 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 51197 g51197 511961 g511961 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12809 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12809) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12809) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g537207410561 : 537207410561 ∈ P := S2 537207410561 pr_537207410561 (by norm_num) (hnz (by norm_num)) (R 537207410561 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g409889 : 409889 ∈ P := S2 409889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 409889 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 409889 g409889 537207410561 g537207410561 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12821 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12821) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12821) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g58152209701 : 58152209701 ∈ P := S2 58152209701 pr_58152209701 (by norm_num) (hnz (by norm_num)) (R 58152209701 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g29989 : 29989 ∈ P := S1 29989 (by norm_num) (by norm_num) (hnz (by norm_num)) 58152209701 g58152209701 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g969559 : 969559 ∈ P := S1 969559 (by norm_num) (by norm_num) (hnz (by norm_num)) 58152209701 g58152209701 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g2999 : 2999 ∈ P := S1 2999 (by norm_num) (by norm_num) (hnz (by norm_num)) 29989 g29989 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have b0 : (∅ : Finset ℕ) ⊆ P ∧ 5 ^ 1 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
    ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact R _ (Nat.dvd_of_mod_eq_zero (by decide +kernel))⟩
  have b1 := bud5_cons b0 g29989 (by simp) (show 5 ^ 1 ∣ 29989 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have b2 := bud5_cons b1 g969559 (by simp) (show 5 ^ 1 ∣ 969559 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have b3 := bud5_cons b2 g2999 (by simp) (show 5 ^ 3 ∣ 2999 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact budget_kernel5 hP h5 E b3.1 ((pow_dvd_pow 5 (by norm_num : 5 ≤ 6)).trans b3.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12829 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12829) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12829) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7892480185853 : 7892480185853 ∈ P := S2 7892480185853 pr_7892480185853 (by norm_num) (hnz (by norm_num)) (R 7892480185853 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 7892480185853 g7892480185853 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12841 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12841) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12841) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g231427355087609 : 231427355087609 ∈ P := S2 231427355087609 pr_231427355087609 (by norm_num) (hnz (by norm_num)) (R 231427355087609 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 231427355087609 g231427355087609 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12853 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12853) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12853) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2981897 : 2981897 ∈ P := S2 2981897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2981897 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2981897 g2981897 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12889 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12889) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12889) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g26963789 : 26963789 ∈ P := S2 26963789 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26963789 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g128399 : 128399 ∈ P := S1 128399 (by norm_num) (by norm_num) (hnz (by norm_num)) 26963789 g26963789 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 26963789 g26963789 128399 g128399 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12893 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12893) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12893) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g64813934870611093229 : 64813934870611093229 ∈ P := S2 64813934870611093229 pr_64813934870611093229 (by norm_num) (hnz (by norm_num)) (R 64813934870611093229 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g257861 : 257861 ∈ P := S2 257861 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257861 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 257861 g257861 64813934870611093229 g64813934870611093229 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12899 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12899) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12899) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6803923427552509 : 6803923427552509 ∈ P := S2 6803923427552509 pr_6803923427552509 (by norm_num) (hnz (by norm_num)) (R 6803923427552509 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 6803923427552509 g6803923427552509 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12907 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12907) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12907) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g315289304833 : 315289304833 ∈ P := S2 315289304833 pr_315289304833 (by norm_num) (hnz (by norm_num)) (R 315289304833 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g126055492709 : 126055492709 ∈ P := S2 126055492709 pr_126055492709 (by norm_num) (hnz (by norm_num)) (R 126055492709 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 126055492709 g126055492709 315289304833 g315289304833 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12917 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12917) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12917) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5855684085976733 : 5855684085976733 ∈ P := S2 5855684085976733 pr_5855684085976733 (by norm_num) (hnz (by norm_num)) (R 5855684085976733 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5855684085976733 g5855684085976733 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12919 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12919) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12919) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g399558833 : 399558833 ∈ P := S2 399558833 pr_399558833 (by norm_num) (hnz (by norm_num)) (R 399558833 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 399558833 g399558833 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12923 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12923) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12923) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2326141 : 2326141 ∈ P := S2 2326141 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2326141 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2326141 g2326141 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2326141 g2326141 13 g13 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12941 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12941) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12941) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g670343801 : 670343801 ∈ P := S2 670343801 pr_670343801 (by norm_num) (hnz (by norm_num)) (R 670343801 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 670343801 g670343801 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12953 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12953) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12953) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g187952693081 : 187952693081 ∈ P := S2 187952693081 pr_187952693081 (by norm_num) (hnz (by norm_num)) (R 187952693081 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 187952693081 g187952693081 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12959 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12959) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12959) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g632141111468924021 : 632141111468924021 ∈ P := S2 632141111468924021 pr_632141111468924021 (by norm_num) (hnz (by norm_num)) (R 632141111468924021 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g51421313 : 51421313 ∈ P := S2 51421313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 51421313 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 51421313 g51421313 632141111468924021 g632141111468924021 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12967 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12967) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12967) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10892281 : 10892281 ∈ P := S2 10892281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10892281 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g51869 : 51869 ∈ P := S2 51869 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 51869 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 51869 g51869 10892281 g10892281 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12973 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12973) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12973) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g51893 : 51893 ∈ P := S2 51893 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 51893 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 51893 g51893 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q12983 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 12983) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 12983) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1001949924529817 : 1001949924529817 ∈ P := S2 1001949924529817 pr_1001949924529817 (by norm_num) (hnz (by norm_num)) (R 1001949924529817 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1001949924529817 g1001949924529817 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

theorem gbc_0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q11411 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11423 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11437 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11443 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11447 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11467 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11471 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11483 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11489 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11491 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11497 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11503 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([11519, 11527, 11549, 11551, 11579, 11587, 11593, 11617, 11621, 11633, 11657, 11677] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q11519 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11527 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11549 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11551 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11579 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11587 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11593 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11617 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11621 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11633 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11657 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11677 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11801] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q11681 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11689 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11699 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11701 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11717 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11719 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11731 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11743 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11777 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11779 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11783 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11801 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q11807 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11813 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11821 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11827 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11831 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11833 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11839 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11863 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11867 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11887 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11897 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11903 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11981, 11987, 12007, 12011] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q11909 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11923 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11927 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11933 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11939 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11941 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11953 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11959 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11981 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11987 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12007 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12011 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q12041 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12043 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12049 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12071 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12073 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12097 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12101 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12107 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12109 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12113 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12119 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12143 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q12157 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12161 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12163 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12197 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12203 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12211 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12227 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12239 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12241 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12251 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12253 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12263 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q12269 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12277 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12281 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12289 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12301 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12323 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12329 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12343 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12347 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12373 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12377 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12379 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12473, 12479, 12487, 12491] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q12391 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12401 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12409 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12413 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12421 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12433 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12437 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12451 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12473 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12479 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12487 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12491 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_9 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([12497, 12503, 12517, 12527, 12539, 12541, 12547, 12569, 12577, 12583, 12589, 12601] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q12497 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12503 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12517 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12527 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12539 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12541 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12547 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12569 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12577 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12583 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12589 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12601 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_10 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q12611 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12613 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12619 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12637 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12641 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12647 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12653 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12659 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12671 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12689 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12697 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12703 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_11 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([12713, 12721, 12739, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12829, 12841] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q12713 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12721 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12739 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12757 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12763 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12781 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12791 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12799 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12809 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12821 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12829 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12841 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_12 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([12853, 12889, 12893, 12899, 12907, 12917, 12919, 12923, 12941, 12953, 12959, 12967] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q12853 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12889 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12893 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12899 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12907 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12917 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12919 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12923 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12941 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12953 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12959 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12967 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_13 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([12973, 12983] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl
  · exact k_q12973 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q12983 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gb_killS {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11981, 11987, 12007, 12011, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12473, 12479, 12487, 12491, 12497, 12503, 12517, 12527, 12539, 12541, 12547, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12983] : List ℕ)) (hqa : q ∣ m) : False := by
  have hs' : q ∈ ([11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503] : List ℕ) ++ ([11519, 11527, 11549, 11551, 11579, 11587, 11593, 11617, 11621, 11633, 11657, 11677] : List ℕ) ++ ([11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11801] : List ℕ) ++ ([11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903] : List ℕ) ++ ([11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11981, 11987, 12007, 12011] : List ℕ) ++ ([12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143] : List ℕ) ++ ([12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263] : List ℕ) ++ ([12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379] : List ℕ) ++ ([12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12473, 12479, 12487, 12491] : List ℕ) ++ ([12497, 12503, 12517, 12527, 12539, 12541, 12547, 12569, 12577, 12583, 12589, 12601] : List ℕ) ++ ([12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703] : List ℕ) ++ ([12713, 12721, 12739, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12829, 12841] : List ℕ) ++ ([12853, 12889, 12893, 12899, 12907, 12917, 12919, 12923, 12941, 12953, 12959, 12967] : List ℕ) ++ ([12973, 12983] : List ℕ) := hs
  simp only [List.mem_append] at hs'
  rcases hs' with ((((((((((((c0 | c1) | c2) | c3) | c4) | c5) | c6) | c7) | c8) | c9) | c10) | c11) | c12) | c13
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
  · exact gbc_13 hP hzP E hpar q c13 hqa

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

theorem gb_v0 : (List.range' 11401 400).all (fun k => (List.range' 2 112).any (fun f => k % f == 0) ||
    ([11597, 11789, 11969, 11971, 12037, 12149, 12457, 12511, 12553, 12743, 12823, 12911, 12979] : List ℕ).elem k || ([11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11981, 11987, 12007, 12011, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12473, 12479, 12487, 12491, 12497, 12503, 12517, 12527, 12539, 12541, 12547, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12983] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v1 : (List.range' 11801 400).all (fun k => (List.range' 2 112).any (fun f => k % f == 0) ||
    ([11597, 11789, 11969, 11971, 12037, 12149, 12457, 12511, 12553, 12743, 12823, 12911, 12979] : List ℕ).elem k || ([11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11981, 11987, 12007, 12011, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12473, 12479, 12487, 12491, 12497, 12503, 12517, 12527, 12539, 12541, 12547, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12983] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v2 : (List.range' 12201 400).all (fun k => (List.range' 2 112).any (fun f => k % f == 0) ||
    ([11597, 11789, 11969, 11971, 12037, 12149, 12457, 12511, 12553, 12743, 12823, 12911, 12979] : List ℕ).elem k || ([11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11981, 11987, 12007, 12011, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12473, 12479, 12487, 12491, 12497, 12503, 12517, 12527, 12539, 12541, 12547, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12983] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v3 : (List.range' 12601 400).all (fun k => (List.range' 2 112).any (fun f => k % f == 0) ||
    ([11597, 11789, 11969, 11971, 12037, 12149, 12457, 12511, 12553, 12743, 12823, 12911, 12979] : List ℕ).elem k || ([11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11981, 11987, 12007, 12011, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12473, 12479, 12487, 12491, 12497, 12503, 12517, 12527, 12539, 12541, 12547, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12983] : List ℕ).elem k) = true := by decide +kernel

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨A1 + A2, fun n h hiff he hpar x4 x5 x6 x7 x8 x9 x10 x11 x12 hgt => ?_⟩
  obtain ⟨hP, hzP, E⟩ := setup h hiff
  rw [he] at E
  have hcov : ∀ q, q.Prime → 11400 < q → q ≤ 13000 → q ∈ ([11597, 11789, 11969, 11971, 12037, 12149, 12457, 12511, 12553, 12743, 12823, 12911, 12979] : List ℕ) ∨ q ∈ ([11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11981, 11987, 12007, 12011, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12473, 12479, 12487, 12491, 12497, 12503, 12517, 12527, 12539, 12541, 12547, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12983] : List ℕ) := by
    intro q hq hlo hhi
    by_cases b0 : q < 11801
    · exact gb_cov gb_v0 q hq (by omega) (by omega) b0
    by_cases b1 : q < 12201
    · exact gb_cov gb_v1 q hq (by omega) (by omega) b1
    by_cases b2 : q < 12601
    · exact gb_cov gb_v2 q hq (by omega) (by omega) b2
    exact gb_cov gb_v3 q hq (by omega) (by omega) (by omega)
  have hK : ∀ q, q.Prime → 7 ≤ q → q ≤ 13000 → q ∉ ([11597, 11789, 11969, 11971, 12037, 12149, 12457, 12511, 12553, 12743, 12823, 12911, 12979] : List ℕ) → ¬ q ∣ padicValNat 2 n := by
    intro q hq h7 hY hR hqa
    by_cases hX : q ≤ 11400
    · exact hgt q hq h7 hX hqa
    · rcases hcov q hq (by omega) hY with hr | hk
      · exact hR hr
      · exact gb_killS hP hzP E hpar q hk hqa
  by_cases hy : ∃ q, q.Prime ∧ 7 ≤ q ∧ q ≤ 13000 ∧ q ∣ padicValNat 2 n
  · have := h1 n h hiff he hpar x4 x5 x6 x7 x8 x9 x10 x11 x12 hK hy 
    omega
  · have := h2 n h hiff he hpar x4 x5 x6 x7 x8 x9 x10 x11 x12 (fun q hq h7 hY hd => hy ⟨q, hq, h7, hY, hd⟩) 
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R1
