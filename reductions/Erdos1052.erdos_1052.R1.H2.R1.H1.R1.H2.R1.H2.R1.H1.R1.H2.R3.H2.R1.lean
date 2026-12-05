import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3 (5 is the only repeated odd prime of n, 5^4 exactly divides n, a = padicValNat 2 n = 2 mod 4, the parent's conditions, and no prime 7..10000 divides a) by extending the prime sieve on a
-- from 10000 to 11400: of the 147 primes q in (10000, 11400], 138 are shown not to divide a.
--
-- Notation as in the parent files: P = the simple odd primes of n, balance equation
--   (2^a + 1)(1 + 5^4) prod_P (p + 1) = 2^(a+1) 5^4 prod_P p.
--
-- PROVED BELOW, no hypothesis needed:
--   kill lemmas, one for each of the 138 primes q: the chain starts at a prime r of 2^(2q) + 1 (a = 2 mod 4, an odd multiple of 2q),
--     taken from the known factorizations (factordb) and re-checked by divisibility in Lean (kernel arithmetic),
--     or at the forced primes of the kernel; odd primes other than the repeated one of p + 1 for a simple p are
--     simple again; each chain ends in a square dividing some p + 1 or 2^a + 1 (78), a prime with two
--     sources (58), or the 5-adic budget (2).  Primes below 10^8 are checked by norm_num, larger ones by a
--     Lucas (Pratt) certificate (lucas_cert, from Mathlib lucas_primality).
--   gb_v<i>, gb_cov: kernel computations that every prime in (10000, 11400] is killed or in R (trial division by
--     2..103 rules out composite numbers).
--
-- R = the 9 primes in (10000, 11400] left open: 10487, 10559, 10651, 10667, 10909, 10979, 11027, 11119, 11321.
-- H1 (OPEN): the parent conditions with the sieve extended to 11400 (no prime 7..11400 outside R divides a), and some prime 7..11400 (necessarily in R) divides a.
-- H2 (OPEN): the parent conditions with the bound raised: no prime 7..11400 divides a.
-- Both keep all parent conditions. No known unitary perfect number satisfies them.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1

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
    (∀ q, q.Prime → 7 ≤ q → q ≤ 11400 → q ∉ ([10487, 10559, 10651, 10667, 10909, 10979, 11027, 11119, 11321] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q, q.Prime ∧ 7 ≤ q ∧ q ≤ 11400 ∧ q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

-- H2: the parent family with the sieve bound raised to 11400.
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
    (∀ q, q.Prime → 7 ≤ q → q ≤ 11400 → ¬ q ∣ padicValNat 2 n) →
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
theorem pr_15203278877 : Nat.Prime 15203278877 :=
  lucas_cert 15203278877 2 [(2, 2), (367, 1), (10356457, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_143010859018810661 : Nat.Prime 143010859018810661 :=
  lucas_cert 143010859018810661 3 [(2, 2), (5, 1), (47, 1), (10007, 1), (15203278877, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_15203278877)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_5886039224346413309 : Nat.Prime 5886039224346413309 :=
  lucas_cert 5886039224346413309 14 [(2, 2), (11, 1), (331, 1), (10037, 1), (199751, 1), (201581, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1006751077 : Nat.Prime 1006751077 :=
  lucas_cert 1006751077 5 [(2, 2), (3, 1), (61, 1), (137, 1), (10039, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_32435712929 : Nat.Prime 32435712929 :=
  lucas_cert 32435712929 3 [(2, 5), (107, 1), (941, 1), (10067, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2111953661 : Nat.Prime 2111953661 :=
  lucas_cert 2111953661 3 [(2, 2), (5, 1), (10079, 1), (10477, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_710979528437 : Nat.Prime 710979528437 :=
  lucas_cert 710979528437 3 [(2, 2), (10091, 1), (17614199, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_4664217119 : Nat.Prime 4664217119 :=
  lucas_cert 4664217119 11 [(2, 1), (11, 1), (241, 1), (879709, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_249650822029339301 : Nat.Prime 249650822029339301 :=
  lucas_cert 249650822029339301 3 [(2, 2), (5, 2), (53, 1), (10099, 1), (4664217119, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_4664217119)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_249304820549 : Nat.Prime 249304820549 :=
  lucas_cert 249304820549 3 [(2, 2), (7, 1), (17, 1), (47, 1), (1103, 1), (10103, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_114970277 : Nat.Prime 114970277 :=
  lucas_cert 114970277 2 [(2, 2), (28742569, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_39402895700440313 : Nat.Prime 39402895700440313 :=
  lucas_cert 39402895700440313 3 [(2, 3), (19, 1), (223, 1), (10111, 1), (114970277, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_114970277)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_81515210289869 : Nat.Prime 81515210289869 :=
  lucas_cert 81515210289869 3 [(2, 2), (89, 1), (1013, 1), (10133, 1), (22307, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_58302413369 : Nat.Prime 58302413369 :=
  lucas_cert 58302413369 3 [(2, 3), (19, 1), (10139, 1), (37831, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_208615903 : Nat.Prime 208615903 :=
  lucas_cert 208615903 3 [(2, 1), (3, 1), (11, 1), (277, 1), (11411, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_331104032067998308573 : Nat.Prime 331104032067998308573 :=
  lucas_cert 331104032067998308573 6 [(2, 2), (3, 2), (23, 1), (10151, 1), (188833, 1), (208615903, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_208615903)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3976061058737 : Nat.Prime 3976061058737 :=
  lucas_cert 3976061058737 3 [(2, 4), (13, 1), (10163, 1), (1880909, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_7647926477 : Nat.Prime 7647926477 :=
  lucas_cert 7647926477 3 [(2, 2), (17, 1), (10181, 1), (11047, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_34588537438981 : Nat.Prime 34588537438981 :=
  lucas_cert 34588537438981 6 [(2, 2), (3, 1), (5, 1), (7, 1), (10193, 1), (8079433, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_560052929 : Nat.Prime 560052929 :=
  lucas_cert 560052929 3 [(2, 6), (857, 1), (10211, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_494654957 : Nat.Prime 494654957 :=
  lucas_cert 494654957 3 [(2, 2), (10243, 1), (12073, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_100933402841 : Nat.Prime 100933402841 :=
  lucas_cert 100933402841 7 [(2, 3), (5, 1), (19, 1), (10253, 1), (12953, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2926136069 : Nat.Prime 2926136069 :=
  lucas_cert 2926136069 3 [(2, 2), (43, 1), (1657, 1), (10267, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1813098135161 : Nat.Prime 1813098135161 :=
  lucas_cert 1813098135161 7 [(2, 3), (5, 1), (13, 1), (17, 1), (19, 1), (1051, 1), (10271, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_113386195198597 : Nat.Prime 113386195198597 :=
  lucas_cert 113386195198597 6 [(2, 2), (3, 1), (23, 1), (47, 1), (313, 1), (2711, 1), (10301, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_961014077281 : Nat.Prime 961014077281 :=
  lucas_cert 961014077281 7 [(2, 5), (3, 2), (5, 1), (17, 1), (37, 1), (103, 1), (10301, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1783125538529 : Nat.Prime 1783125538529 :=
  lucas_cert 1783125538529 3 [(2, 5), (10303, 1), (5408393, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_195131929 : Nat.Prime 195131929 :=
  lucas_cert 195131929 13 [(2, 3), (3, 1), (787, 1), (10331, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1241168007349 : Nat.Prime 1241168007349 :=
  lucas_cert 1241168007349 6 [(2, 2), (3, 2), (10357, 1), (3328849, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3636330658578949 : Nat.Prime 3636330658578949 :=
  lucas_cert 3636330658578949 10 [(2, 2), (3, 1), (11, 2), (149, 1), (1033, 1), (1571, 1), (10357, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2112749648520461 : Nat.Prime 2112749648520461 :=
  lucas_cert 2112749648520461 3 [(2, 2), (5, 1), (139, 1), (197, 1), (10369, 1), (372049, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_11082125907521 : Nat.Prime 11082125907521 :=
  lucas_cert 11082125907521 3 [(2, 6), (5, 1), (269, 1), (10427, 1), (12347, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1567205168189 : Nat.Prime 1567205168189 :=
  lucas_cert 1567205168189 7 [(2, 2), (11, 2), (71, 1), (4373, 1), (10429, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1124021141 : Nat.Prime 1124021141 :=
  lucas_cert 1124021141 2 [(2, 2), (5, 1), (11, 1), (523, 1), (9769, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_140722950768637 : Nat.Prime 140722950768637 :=
  lucas_cert 140722950768637 5 [(2, 2), (3, 1), (10433, 1), (1124021141, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_1124021141)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_193842120077 : Nat.Prime 193842120077 :=
  lucas_cert 193842120077 3 [(2, 2), (11, 1), (53, 1), (7949, 1), (10457, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_623272729 : Nat.Prime 623272729 :=
  lucas_cert 623272729 11 [(2, 3), (3, 1), (13, 1), (191, 1), (10459, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_37276040183489 : Nat.Prime 37276040183489 :=
  lucas_cert 37276040183489 3 [(2, 6), (53, 1), (109, 1), (9623, 1), (10477, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_4328313680161764089 : Nat.Prime 4328313680161764089 :=
  lucas_cert 4328313680161764089 3 [(2, 3), (17, 1), (47, 1), (10499, 1), (21961, 1), (2936851, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2507708278417 : Nat.Prime 2507708278417 :=
  lucas_cert 2507708278417 5 [(2, 4), (3, 1), (11, 1), (83, 1), (5443, 1), (10513, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_179122019887 : Nat.Prime 179122019887 :=
  lucas_cert 179122019887 3 [(2, 1), (3, 2), (8087, 1), (1230521, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_17940578797941373771119941 : Nat.Prime 17940578797941373771119941 :=
  lucas_cert 17940578797941373771119941 3 [(2, 2), (5, 1), (17, 1), (31, 1), (37, 1), (3607, 1), (10529, 1), (266117, 1), (4551853, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_103412011 : Nat.Prime 103412011 :=
  lucas_cert 103412011 2 [(2, 1), (3, 1), (5, 1), (13, 1), (53, 1), (5003, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_630375213601756888637 : Nat.Prime 630375213601756888637 :=
  lucas_cert 630375213601756888637 5 [(2, 2), (7, 1), (71, 1), (10531, 1), (291167, 1), (103412011, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_103412011)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_530909623381 : Nat.Prime 530909623381 :=
  lucas_cert 530909623381 6 [(2, 2), (3, 1), (5, 1), (37, 1), (10531, 1), (22709, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_390435640334053 : Nat.Prime 390435640334053 :=
  lucas_cert 390435640334053 5 [(2, 2), (3, 1), (19, 1), (31, 1), (10597, 1), (5212787, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_15895819913 : Nat.Prime 15895819913 :=
  lucas_cert 15895819913 3 [(2, 3), (7, 2), (3823, 1), (10607, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1021284389 : Nat.Prime 1021284389 :=
  lucas_cert 1021284389 3 [(2, 2), (10607, 1), (24071, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_426227717 : Nat.Prime 426227717 :=
  lucas_cert 426227717 3 [(2, 2), (37, 1), (271, 1), (10627, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_255936697 : Nat.Prime 255936697 :=
  lucas_cert 255936697 5 [(2, 3), (3, 1), (37, 1), (491, 1), (587, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_21889753821017 : Nat.Prime 21889753821017 :=
  lucas_cert 21889753821017 3 [(2, 3), (10691, 1), (255936697, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact pr_255936697)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_52499066777 : Nat.Prime 52499066777 :=
  lucas_cert 52499066777 3 [(2, 3), (13, 1), (10711, 1), (47129, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_5572056829 : Nat.Prime 5572056829 :=
  lucas_cert 5572056829 10 [(2, 2), (3, 1), (13, 1), (3331, 1), (10723, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_12863191981 : Nat.Prime 12863191981 :=
  lucas_cert 12863191981 11 [(2, 2), (3, 1), (5, 1), (67, 1), (313, 1), (10223, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_551728030449053 : Nat.Prime 551728030449053 :=
  lucas_cert 551728030449053 3 [(2, 2), (10723, 1), (12863191981, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact pr_12863191981)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_57876871089435901 : Nat.Prime 57876871089435901 :=
  lucas_cert 57876871089435901 7 [(2, 2), (3, 1), (5, 2), (59, 2), (10729, 1), (5165597, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_26164468973 : Nat.Prime 26164468973 :=
  lucas_cert 26164468973 3 [(2, 2), (29, 1), (10729, 1), (21023, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_160022449 : Nat.Prime 160022449 :=
  lucas_cert 160022449 7 [(2, 4), (3, 2), (103, 1), (10789, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1456914689 : Nat.Prime 1456914689 :=
  lucas_cert 1456914689 3 [(2, 8), (17, 1), (31, 1), (10799, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_126376109 : Nat.Prime 126376109 :=
  lucas_cert 126376109 3 [(2, 2), (2917, 1), (10831, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_256152067 : Nat.Prime 256152067 :=
  lucas_cert 256152067 3 [(2, 1), (3, 1), (42692011, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_40880488105651127184992393 : Nat.Prime 40880488105651127184992393 :=
  lucas_cert 40880488105651127184992393 3 [(2, 3), (269, 1), (9749, 1), (10837, 1), (701951, 1), (256152067, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_256152067)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_14878831453 : Nat.Prime 14878831453 :=
  lucas_cert 14878831453 5 [(2, 2), (3, 1), (10861, 1), (114161, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_158285441 : Nat.Prime 158285441 :=
  lucas_cert 158285441 6 [(2, 7), (5, 1), (109, 1), (2269, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_126284915309640751217 : Nat.Prime 126284915309640751217 :=
  lucas_cert 126284915309640751217 5 [(2, 4), (7, 1), (67, 1), (10867, 1), (189671, 1), (8164847, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_265473671 : Nat.Prime 265473671 :=
  lucas_cert 265473671 7 [(2, 1), (5, 1), (7, 2), (11, 1), (49253, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3445765421794649 : Nat.Prime 3445765421794649 :=
  lucas_cert 3445765421794649 3 [(2, 3), (149, 1), (10889, 1), (265473671, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_265473671)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1463612310965420752537 : Nat.Prime 1463612310965420752537 :=
  lucas_cert 1463612310965420752537 5 [(2, 3), (3, 2), (149, 1), (10891, 1), (174989, 1), (71586113, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_53752704757 : Nat.Prime 53752704757 :=
  lucas_cert 53752704757 6 [(2, 2), (3, 1), (19, 1), (10891, 1), (21647, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_8242066363 : Nat.Prime 8242066363 :=
  lucas_cert 8242066363 2 [(2, 1), (3, 1), (61, 1), (1627, 1), (13841, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_14077811998923973 : Nat.Prime 14077811998923973 :=
  lucas_cert 14077811998923973 5 [(2, 2), (3, 1), (13, 1), (10949, 1), (8242066363, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_8242066363)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_103747424328755168712160267541 : Nat.Prime 103747424328755168712160267541 :=
  lucas_cert 103747424328755168712160267541 3 [(2, 2), (5, 1), (31, 1), (181, 1), (863, 1), (4019, 1), (10957, 1), (575359, 1), (42281237, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3626084916227693 : Nat.Prime 3626084916227693 :=
  lucas_cert 3626084916227693 3 [(2, 2), (17, 1), (859, 1), (10973, 1), (5657317, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_494930932337 : Nat.Prime 494930932337 :=
  lucas_cert 494930932337 3 [(2, 4), (571, 1), (4937, 1), (10973, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_9340175422135301 : Nat.Prime 9340175422135301 :=
  lucas_cert 9340175422135301 3 [(2, 2), (5, 2), (23, 1), (11003, 1), (13367, 1), (27611, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1005833177 : Nat.Prime 1005833177 :=
  lucas_cert 1005833177 3 [(2, 3), (83, 1), (137, 1), (11057, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_196673993 : Nat.Prime 196673993 :=
  lucas_cert 196673993 3 [(2, 3), (2221, 1), (11069, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3258150341918657 : Nat.Prime 3258150341918657 :=
  lucas_cert 3258150341918657 3 [(2, 6), (11093, 1), (22679, 1), (202357, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_659987353001 : Nat.Prime 659987353001 :=
  lucas_cert 659987353001 3 [(2, 3), (5, 3), (11149, 1), (59197, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3176840657 : Nat.Prime 3176840657 :=
  lucas_cert 3176840657 3 [(2, 4), (11, 1), (1619, 1), (11149, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_12391206418616453 : Nat.Prime 12391206418616453 :=
  lucas_cert 12391206418616453 3 [(2, 2), (7, 1), (7393, 1), (11159, 1), (5364257, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_385233077 : Nat.Prime 385233077 :=
  lucas_cert 385233077 3 [(2, 2), (8629, 1), (11161, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1404596857 : Nat.Prime 1404596857 :=
  lucas_cert 1404596857 7 [(2, 3), (3, 1), (13, 2), (31, 1), (11171, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_5623549669 : Nat.Prime 5623549669 :=
  lucas_cert 5623549669 7 [(2, 2), (3, 2), (11, 1), (31, 1), (41, 1), (11173, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_562354967 : Nat.Prime 562354967 :=
  lucas_cert 562354967 5 [(2, 1), (131, 1), (2146393, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_59156686733 : Nat.Prime 59156686733 :=
  lucas_cert 59156686733 5 [(2, 2), (11, 1), (13, 1), (19, 1), (487, 1), (11177, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_26591956219904617 : Nat.Prime 26591956219904617 :=
  lucas_cert 26591956219904617 5 [(2, 3), (3, 2), (467, 1), (563, 1), (11239, 1), (124987, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2017789321342037 : Nat.Prime 2017789321342037 :=
  lucas_cert 2017789321342037 3 [(2, 2), (11, 1), (17, 1), (23, 1), (11239, 1), (10435631, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_14501312429 : Nat.Prime 14501312429 :=
  lucas_cert 14501312429 3 [(2, 2), (11257, 1), (322051, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_13644612880817033 : Nat.Prime 13644612880817033 :=
  lucas_cert 13644612880817033 3 [(2, 3), (83, 1), (281, 1), (11273, 1), (6487051, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1857770018417 : Nat.Prime 1857770018417 :=
  lucas_cert 1857770018417 3 [(2, 4), (13, 1), (11273, 1), (792299, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1490111141 : Nat.Prime 1490111141 :=
  lucas_cert 1490111141 3 [(2, 2), (5, 1), (7, 1), (941, 1), (11311, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_468863573 : Nat.Prime 468863573 :=
  lucas_cert 468863573 3 [(2, 2), (43, 1), (241, 1), (11311, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_481198841 : Nat.Prime 481198841 :=
  lucas_cert 481198841 3 [(2, 3), (5, 1), (1063, 1), (11317, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1374143835353 : Nat.Prime 1374143835353 :=
  lucas_cert 1374143835353 3 [(2, 3), (149, 1), (11369, 1), (101399, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1940233541 : Nat.Prime 1940233541 :=
  lucas_cert 1940233541 10 [(2, 2), (5, 1), (7, 1), (23, 1), (53, 1), (11369, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_287722483 : Nat.Prime 287722483 :=
  lucas_cert 287722483 3 [(2, 1), (3, 1), (61, 1), (786127, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_5336620221077333 : Nat.Prime 5336620221077333 :=
  lucas_cert 5336620221077333 3 [(2, 2), (11, 1), (37, 1), (11393, 1), (287722483, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_287722483)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2137130117 : Nat.Prime 2137130117 :=
  lucas_cert 2137130117 3 [(2, 2), (11, 1), (4261, 1), (11399, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10007 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10007) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10007) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g143010859018810661 : 143010859018810661 ∈ P := S2 143010859018810661 pr_143010859018810661 (by norm_num) (hnz (by norm_num)) (R 143010859018810661 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 143010859018810661 g143010859018810661 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10009 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10009) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10009) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7486733 : 7486733 ∈ P := S2 7486733 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7486733 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g40037 : 40037 ∈ P := S2 40037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40037 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 40037 g40037 7486733 g7486733 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10037 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10037) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10037) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5886039224346413309 : 5886039224346413309 ∈ P := S2 5886039224346413309 pr_5886039224346413309 (by norm_num) (hnz (by norm_num)) (R 5886039224346413309 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5886039224346413309 g5886039224346413309 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10039 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10039) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10039) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1006751077 : 1006751077 ∈ P := S2 1006751077 pr_1006751077 (by norm_num) (hnz (by norm_num)) (R 1006751077 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g21885893 : 21885893 ∈ P := S1 21885893 (by norm_num) (by norm_num) (hnz (by norm_num)) 1006751077 g1006751077 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 21885893 g21885893 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10061 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10061) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10061) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3581717 : 3581717 ∈ P := S2 3581717 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3581717 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g80489 : 80489 ∈ P := S2 80489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 80489 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 80489 g80489 3581717 g3581717 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10067 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10067) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10067) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g32435712929 : 32435712929 ∈ P := S2 32435712929 pr_32435712929 (by norm_num) (hnz (by norm_num)) (R 32435712929 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g80537 : 80537 ∈ P := S2 80537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 80537 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 80537 g80537 32435712929 g32435712929 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10069 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10069) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10069) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g40277 : 40277 ∈ P := S2 40277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40277 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 40277 g40277 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10079 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10079) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10079) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2111953661 : 2111953661 ∈ P := S2 2111953661 pr_2111953661 (by norm_num) (hnz (by norm_num)) (R 2111953661 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2111953661 g2111953661 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10091 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10091) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10091) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g710979528437 : 710979528437 ∈ P := S2 710979528437 pr_710979528437 (by norm_num) (hnz (by norm_num)) (R 710979528437 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 710979528437 g710979528437 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10093 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10093) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10093) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5490593 : 5490593 ∈ P := S2 5490593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5490593 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5490593 g5490593 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10099 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10099) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10099) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5938213 : 5938213 ∈ P := S2 5938213 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5938213 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 5938213 g5938213 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g249650822029339301 : 249650822029339301 ∈ P := S2 249650822029339301 pr_249650822029339301 (by norm_num) (hnz (by norm_num)) (R 249650822029339301 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 249650822029339301 g249650822029339301 29 g29 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10103 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10103) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10103) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g249304820549 : 249304820549 ∈ P := S2 249304820549 pr_249304820549 (by norm_num) (hnz (by norm_num)) (R 249304820549 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 249304820549 g249304820549 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10111 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10111) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10111) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g39402895700440313 : 39402895700440313 ∈ P := S2 39402895700440313 pr_39402895700440313 (by norm_num) (hnz (by norm_num)) (R 39402895700440313 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 39402895700440313 g39402895700440313 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10133 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10133) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10133) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g81515210289869 : 81515210289869 ∈ P := S2 81515210289869 pr_81515210289869 (by norm_num) (hnz (by norm_num)) (R 81515210289869 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g39478169 : 39478169 ∈ P := S2 39478169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39478169 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 39478169 g39478169 81515210289869 g81515210289869 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10139 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10139) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10139) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g58302413369 : 58302413369 ∈ P := S2 58302413369 pr_58302413369 (by norm_num) (hnz (by norm_num)) (R 58302413369 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 58302413369 g58302413369 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10141 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10141) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10141) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g283949 : 283949 ∈ P := S2 283949 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 283949 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 283949 g283949 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10151 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10151) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10151) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g331104032067998308573 : 331104032067998308573 ∈ P := S2 331104032067998308573 pr_331104032067998308573 (by norm_num) (hnz (by norm_num)) (R 331104032067998308573 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 331104032067998308573 g331104032067998308573 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 331104032067998308573 g331104032067998308573 13 g13 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10159 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10159) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10159) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1137809 : 1137809 ∈ P := S2 1137809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1137809 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g40637 : 40637 ∈ P := S2 40637 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40637 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 40637 g40637 1137809 g1137809 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10163 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10163) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10163) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3976061058737 : 3976061058737 ∈ P := S2 3976061058737 pr_3976061058737 (by norm_num) (hnz (by norm_num)) (R 3976061058737 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3976061058737 g3976061058737 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10169 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10169) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10169) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g81353 : 81353 ∈ P := S2 81353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 81353 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 81353 g81353 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 81353 g81353 13 g13 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10177 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10177) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10177) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3460181 : 3460181 ∈ P := S2 3460181 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3460181 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g40709 : 40709 ∈ P := S2 40709 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40709 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 40709 g40709 3460181 g3460181 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10181 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10181) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10181) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7647926477 : 7647926477 ∈ P := S2 7647926477 pr_7647926477 (by norm_num) (hnz (by norm_num)) (R 7647926477 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g8633489 : 8633489 ∈ P := S2 8633489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8633489 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 8633489 g8633489 7647926477 g7647926477 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10193 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10193) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10193) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g34588537438981 : 34588537438981 ∈ P := S2 34588537438981 pr_34588537438981 (by norm_num) (hnz (by norm_num)) (R 34588537438981 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g4517 : 4517 ∈ P := S1 4517 (by norm_num) (by norm_num) (hnz (by norm_num)) 34588537438981 g34588537438981 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4517 g4517 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10211 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10211) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10211) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g560052929 : 560052929 ∈ P := S2 560052929 pr_560052929 (by norm_num) (hnz (by norm_num)) (R 560052929 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g3022457 : 3022457 ∈ P := S2 3022457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3022457 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3022457 g3022457 560052929 g560052929 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10223 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10223) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10223) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g204461 : 204461 ∈ P := S2 204461 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 204461 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 204461 g204461 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10243 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10243) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10243) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g494654957 : 494654957 ∈ P := S2 494654957 pr_494654957 (by norm_num) (hnz (by norm_num)) (R 494654957 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 494654957 g494654957 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10247 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10247) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10247) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4877573 : 4877573 ∈ P := S2 4877573 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4877573 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g819761 : 819761 ∈ P := S2 819761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 819761 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 819761 g819761 4877573 g4877573 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10253 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10253) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10253) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g100933402841 : 100933402841 ∈ P := S2 100933402841 pr_100933402841 (by norm_num) (hnz (by norm_num)) (R 100933402841 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 100933402841 g100933402841 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10259 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10259) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10259) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g29627993 : 29627993 ∈ P := S2 29627993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29627993 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g27288941 : 27288941 ∈ P := S2 27288941 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27288941 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 27288941 g27288941 29627993 g29627993 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10267 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10267) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10267) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2926136069 : 2926136069 ∈ P := S2 2926136069 pr_2926136069 (by norm_num) (hnz (by norm_num)) (R 2926136069 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2926136069 g2926136069 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10271 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10271) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10271) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1813098135161 : 1813098135161 ∈ P := S2 1813098135161 pr_1813098135161 (by norm_num) (hnz (by norm_num)) (R 1813098135161 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g37537 : 37537 ∈ P := S1 37537 (by norm_num) (by norm_num) (hnz (by norm_num)) 1813098135161 g1813098135161 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 37537 g37537 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10273 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10273) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10273) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1602589 : 1602589 ∈ P := S2 1602589 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1602589 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1602589 g1602589 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10289 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10289) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10289) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3786353 : 3786353 ∈ P := S2 3786353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3786353 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3786353 g3786353 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10301 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10301) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10301) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g113386195198597 : 113386195198597 ∈ P := S2 113386195198597 pr_113386195198597 (by norm_num) (hnz (by norm_num)) (R 113386195198597 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g961014077281 : 961014077281 ∈ P := S2 961014077281 pr_961014077281 (by norm_num) (hnz (by norm_num)) (R 961014077281 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 961014077281 g961014077281 113386195198597 g113386195198597 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10303 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10303) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10303) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1783125538529 : 1783125538529 ∈ P := S2 1783125538529 pr_1783125538529 (by norm_num) (hnz (by norm_num)) (R 1783125538529 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g41213 : 41213 ∈ P := S2 41213 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41213 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41213 g41213 1783125538529 g1783125538529 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10313 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10313) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10313) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g330017 : 330017 ∈ P := S2 330017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 330017 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g4231 : 4231 ∈ P := S1 4231 (by norm_num) (by norm_num) (hnz (by norm_num)) 330017 g330017 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 4231 g4231 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10321 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10321) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10321) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g288989 : 288989 ∈ P := S2 288989 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 288989 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 288989 g288989 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10331 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10331) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10331) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g195131929 : 195131929 ∈ P := S2 195131929 pr_195131929 (by norm_num) (hnz (by norm_num)) (R 195131929 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g3803 : 3803 ∈ P := S1 3803 (by norm_num) (by norm_num) (hnz (by norm_num)) 195131929 g195131929 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g317 : 317 ∈ P := S1 317 (by norm_num) (by norm_num) (hnz (by norm_num)) 3803 g3803 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3803 g3803 317 g317 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10333 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10333) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10333) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41333 : 41333 ∈ P := S2 41333 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41333 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 41333 g41333 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10337 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10337) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10337) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7029161 : 7029161 ∈ P := S2 7029161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7029161 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7029161 g7029161 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10343 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10343) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10343) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g455093 : 455093 ∈ P := S2 455093 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 455093 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 455093 g455093 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10357 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10357) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10357) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1241168007349 : 1241168007349 ∈ P := S2 1241168007349 pr_1241168007349 (by norm_num) (hnz (by norm_num)) (R 1241168007349 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g3636330658578949 : 3636330658578949 ∈ P := S2 3636330658578949 pr_3636330658578949 (by norm_num) (hnz (by norm_num)) (R 3636330658578949 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have b0 : (∅ : Finset ℕ) ⊆ P ∧ 5 ^ 1 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
    ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact R _ (Nat.dvd_of_mod_eq_zero (by decide +kernel))⟩
  have b1 := bud5_cons b0 g1241168007349 (by simp) (show 5 ^ 2 ∣ 1241168007349 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have b2 := bud5_cons b1 g3636330658578949 (by simp) (show 5 ^ 2 ∣ 3636330658578949 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact budget_kernel5 hP h5 E b2.1 ((pow_dvd_pow 5 (by norm_num : 5 ≤ 5)).trans b2.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10369 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10369) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10369) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2112749648520461 : 2112749648520461 ∈ P := S2 2112749648520461 pr_2112749648520461 (by norm_num) (hnz (by norm_num)) (R 2112749648520461 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2112749648520461 g2112749648520461 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10391 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10391) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10391) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4862989 : 4862989 ∈ P := S2 4862989 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4862989 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 4862989 g4862989 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10399 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10399) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10399) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41597 : 41597 ∈ P := S2 41597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41597 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41597 g41597 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10427 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10427) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10427) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g11082125907521 : 11082125907521 ∈ P := S2 11082125907521 pr_11082125907521 (by norm_num) (hnz (by norm_num)) (R 11082125907521 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11082125907521 g11082125907521 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10429 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10429) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10429) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1501777 : 1501777 ∈ P := S2 1501777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1501777 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 1501777 g1501777 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g1567205168189 : 1567205168189 ∈ P := S2 1567205168189 pr_1567205168189 (by norm_num) (hnz (by norm_num)) (R 1567205168189 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1567205168189 g1567205168189 617 g617 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10433 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10433) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10433) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g140722950768637 : 140722950768637 ∈ P := S2 140722950768637 pr_140722950768637 (by norm_num) (hnz (by norm_num)) (R 140722950768637 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 140722950768637 g140722950768637 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10453 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10453) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10453) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41813 : 41813 ∈ P := S2 41813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41813 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41813 g41813 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10457 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10457) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10457) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g193842120077 : 193842120077 ∈ P := S2 193842120077 pr_193842120077 (by norm_num) (hnz (by norm_num)) (R 193842120077 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 193842120077 g193842120077 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10459 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10459) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10459) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g623272729 : 623272729 ∈ P := S2 623272729 pr_623272729 (by norm_num) (hnz (by norm_num)) (R 623272729 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 623272729 g623272729 313 g313 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10463 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10463) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10463) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g15945613 : 15945613 ∈ P := S2 15945613 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15945613 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g877 : 877 ∈ P := S1 877 (by norm_num) (by norm_num) (hnz (by norm_num)) 15945613 g15945613 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 877 g877 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 439 g439 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g9091 : 9091 ∈ P := S1 9091 (by norm_num) (by norm_num) (hnz (by norm_num)) 15945613 g15945613 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g2273 : 2273 ∈ P := S1 2273 (by norm_num) (by norm_num) (hnz (by norm_num)) 9091 g9091 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2273 g2273 11 g11 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10477 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10477) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10477) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g37276040183489 : 37276040183489 ∈ P := S2 37276040183489 pr_37276040183489 (by norm_num) (hnz (by norm_num)) (R 37276040183489 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 37276040183489 g37276040183489 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10499 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10499) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10499) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4328313680161764089 : 4328313680161764089 ∈ P := S2 4328313680161764089 pr_4328313680161764089 (by norm_num) (hnz (by norm_num)) (R 4328313680161764089 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4328313680161764089 g4328313680161764089 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10501 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10501) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10501) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1260121 : 1260121 ∈ P := S2 1260121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1260121 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 1260121 g1260121 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10513 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10513) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10513) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2507708278417 : 2507708278417 ∈ P := S2 2507708278417 pr_2507708278417 (by norm_num) (hnz (by norm_num)) (R 2507708278417 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g179122019887 : 179122019887 ∈ P := S1 179122019887 pr_179122019887 (by norm_num) (hnz (by norm_num)) 2507708278417 g2507708278417 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2507708278417 g2507708278417 179122019887 g179122019887 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10529 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10529) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10529) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g17940578797941373771119941 : 17940578797941373771119941 ∈ P := S2 17940578797941373771119941 pr_17940578797941373771119941 (by norm_num) (hnz (by norm_num)) (R 17940578797941373771119941 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g347 : 347 ∈ P := S1 347 (by norm_num) (by norm_num) (hnz (by norm_num)) 17940578797941373771119941 g17940578797941373771119941 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17940578797941373771119941 g17940578797941373771119941 347 g347 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10531 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10531) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10531) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g630375213601756888637 : 630375213601756888637 ∈ P := S2 630375213601756888637 pr_630375213601756888637 (by norm_num) (hnz (by norm_num)) (R 630375213601756888637 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g530909623381 : 530909623381 ∈ P := S2 530909623381 pr_530909623381 (by norm_num) (hnz (by norm_num)) (R 530909623381 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 530909623381 g530909623381 630375213601756888637 g630375213601756888637 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10567 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10567) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10567) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g32123681 : 32123681 ∈ P := S2 32123681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32123681 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 32123681 g32123681 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10589 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10589) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10589) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g211781 : 211781 ∈ P := S2 211781 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 211781 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g84713 : 84713 ∈ P := S2 84713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 84713 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 84713 g84713 211781 g211781 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10597 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10597) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10597) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g390435640334053 : 390435640334053 ∈ P := S2 390435640334053 pr_390435640334053 (by norm_num) (hnz (by norm_num)) (R 390435640334053 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g648953 : 648953 ∈ P := S1 648953 (by norm_num) (by norm_num) (hnz (by norm_num)) 390435640334053 g390435640334053 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 648953 g648953 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10601 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10601) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10601) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1611353 : 1611353 ∈ P := S2 1611353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1611353 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g84809 : 84809 ∈ P := S2 84809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 84809 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 84809 g84809 1611353 g1611353 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10607 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10607) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10607) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g15895819913 : 15895819913 ∈ P := S2 15895819913 pr_15895819913 (by norm_num) (hnz (by norm_num)) (R 15895819913 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1021284389 : 1021284389 ∈ P := S2 1021284389 pr_1021284389 (by norm_num) (hnz (by norm_num)) (R 1021284389 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1021284389 g1021284389 15895819913 g15895819913 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10613 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10613) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10613) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g83757797 : 83757797 ∈ P := S2 83757797 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 83757797 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 83757797 g83757797 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10627 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10627) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10627) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g426227717 : 426227717 ∈ P := S2 426227717 pr_426227717 (by norm_num) (hnz (by norm_num)) (R 426227717 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g42509 : 42509 ∈ P := S2 42509 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42509 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 42509 g42509 426227717 g426227717 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10631 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10631) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10631) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g85049 : 85049 ∈ P := S2 85049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 85049 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 85049 g85049 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10639 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10639) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10639) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g30682877 : 30682877 ∈ P := S2 30682877 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30682877 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g42557 : 42557 ∈ P := S2 42557 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42557 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 42557 g42557 30682877 g30682877 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10657 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10657) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10657) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3623381 : 3623381 ∈ P := S2 3623381 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3623381 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3623381 g3623381 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10663 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10663) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10663) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g35230553 : 35230553 ∈ P := S2 35230553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35230553 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 35230553 g35230553 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10687 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10687) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10687) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g812213 : 812213 ∈ P := S2 812213 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 812213 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 812213 g812213 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10691 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10691) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10691) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g21889753821017 : 21889753821017 ∈ P := S2 21889753821017 pr_21889753821017 (by norm_num) (hnz (by norm_num)) (R 21889753821017 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 21889753821017 g21889753821017 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10709 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10709) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10709) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2141801 : 2141801 ∈ P := S2 2141801 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2141801 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2141801 g2141801 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10711 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10711) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10711) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g52499066777 : 52499066777 ∈ P := S2 52499066777 pr_52499066777 (by norm_num) (hnz (by norm_num)) (R 52499066777 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 52499066777 g52499066777 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10723 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10723) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10723) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5572056829 : 5572056829 ∈ P := S2 5572056829 pr_5572056829 (by norm_num) (hnz (by norm_num)) (R 5572056829 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g389927 : 389927 ∈ P := S1 389927 (by norm_num) (by norm_num) (hnz (by norm_num)) 5572056829 g5572056829 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g551728030449053 : 551728030449053 ∈ P := S2 551728030449053 pr_551728030449053 (by norm_num) (hnz (by norm_num)) (R 551728030449053 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 551728030449053 g551728030449053 389927 g389927 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10729 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10729) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10729) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g57876871089435901 : 57876871089435901 ∈ P := S2 57876871089435901 pr_57876871089435901 (by norm_num) (hnz (by norm_num)) (R 57876871089435901 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g26164468973 : 26164468973 ∈ P := S2 26164468973 pr_26164468973 (by norm_num) (hnz (by norm_num)) (R 26164468973 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 26164468973 g26164468973 57876871089435901 g57876871089435901 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10733 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10733) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10733) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g9359177 : 9359177 ∈ P := S2 9359177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9359177 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1049 : 1049 ∈ P := S1 1049 (by norm_num) (by norm_num) (hnz (by norm_num)) 9359177 g9359177 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9359177 g9359177 1049 g1049 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10739 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10739) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10739) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5884973 : 5884973 ∈ P := S2 5884973 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5884973 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5884973 g5884973 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10753 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10753) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10753) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10236857 : 10236857 ∈ P := S2 10236857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10236857 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g43013 : 43013 ∈ P := S2 43013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43013 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 43013 g43013 10236857 g10236857 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10771 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10771) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10771) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1077101 : 1077101 ∈ P := S2 1077101 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1077101 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1077101 g1077101 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10781 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10781) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10781) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g86249 : 86249 ∈ P := S2 86249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 86249 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have b0 : (∅ : Finset ℕ) ⊆ P ∧ 5 ^ 1 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
    ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact R _ (Nat.dvd_of_mod_eq_zero (by decide +kernel))⟩
  have b1 := bud5_cons b0 g86249 (by simp) (show 5 ^ 4 ∣ 86249 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact budget_kernel5 hP h5 E b1.1 ((pow_dvd_pow 5 (by norm_num : 5 ≤ 5)).trans b1.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10789 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10789) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10789) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g160022449 : 160022449 ∈ P := S2 160022449 pr_160022449 (by norm_num) (hnz (by norm_num)) (R 160022449 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1913 : 1913 ∈ P := S1 1913 (by norm_num) (by norm_num) (hnz (by norm_num)) 160022449 g160022449 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 160022449 g160022449 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 239 g239 1913 g1913 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10799 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10799) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10799) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1456914689 : 1456914689 ∈ P := S2 1456914689 pr_1456914689 (by norm_num) (hnz (by norm_num)) (R 1456914689 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1456914689 g1456914689 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10831 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10831) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10831) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g126376109 : 126376109 ∈ P := S2 126376109 pr_126376109 (by norm_num) (hnz (by norm_num)) (R 126376109 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 126376109 g126376109 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10837 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10837) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10837) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g40880488105651127184992393 : 40880488105651127184992393 ∈ P := S2 40880488105651127184992393 pr_40880488105651127184992393 (by norm_num) (hnz (by norm_num)) (R 40880488105651127184992393 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 40880488105651127184992393 g40880488105651127184992393 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10847 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10847) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10847) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2603281 : 2603281 ∈ P := S2 2603281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2603281 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2603281 g2603281 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g88598297 : 88598297 ∈ P := S2 88598297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 88598297 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 88598297 g88598297 11 g11 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10853 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10853) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10853) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2865193 : 2865193 ∈ P := S2 2865193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2865193 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g6311 : 6311 ∈ P := S1 6311 (by norm_num) (by norm_num) (hnz (by norm_num)) 2865193 g2865193 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 2865193 g2865193 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 227 g227 6311 g6311 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10859 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10859) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10859) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g347489 : 347489 ∈ P := S2 347489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 347489 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 347489 g347489 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10861 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10861) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10861) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g14878831453 : 14878831453 ∈ P := S2 14878831453 pr_14878831453 (by norm_num) (hnz (by norm_num)) (R 14878831453 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g158285441 : 158285441 ∈ P := S1 158285441 pr_158285441 (by norm_num) (hnz (by norm_num)) 14878831453 g14878831453 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 14878831453 g14878831453 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 47 g47 158285441 g158285441 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10867 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10867) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10867) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2347273 : 2347273 ∈ P := S2 2347273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2347273 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 2347273 g2347273 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g126284915309640751217 : 126284915309640751217 ∈ P := S2 126284915309640751217 pr_126284915309640751217 (by norm_num) (hnz (by norm_num)) (R 126284915309640751217 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 126284915309640751217 g126284915309640751217 47 g47 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10883 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10883) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10883) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1958941 : 1958941 ∈ P := S2 1958941 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1958941 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g979471 : 979471 ∈ P := S1 979471 (by norm_num) (by norm_num) (hnz (by norm_num)) 1958941 g1958941 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g217661 : 217661 ∈ P := S2 217661 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 217661 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g36277 : 36277 ∈ P := S1 36277 (by norm_num) (by norm_num) (hnz (by norm_num)) 217661 g217661 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 36277 g36277 979471 g979471 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10889 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10889) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10889) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3445765421794649 : 3445765421794649 ∈ P := S2 3445765421794649 pr_3445765421794649 (by norm_num) (hnz (by norm_num)) (R 3445765421794649 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3445765421794649 g3445765421794649 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10891 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10891) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10891) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1463612310965420752537 : 1463612310965420752537 ∈ P := S2 1463612310965420752537 pr_1463612310965420752537 (by norm_num) (hnz (by norm_num)) (R 1463612310965420752537 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1359349 : 1359349 ∈ P := S1 1359349 (by norm_num) (by norm_num) (hnz (by norm_num)) 1463612310965420752537 g1463612310965420752537 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g53752704757 : 53752704757 ∈ P := S2 53752704757 pr_53752704757 (by norm_num) (hnz (by norm_num)) (R 53752704757 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 53752704757 g53752704757 1359349 g1359349 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10903 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10903) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10903) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g43613 : 43613 ∈ P := S2 43613 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43613 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 43613 g43613 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10937 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10937) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10937) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g17717941 : 17717941 ∈ P := S2 17717941 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17717941 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 17717941 g17717941 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10939 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10939) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10939) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g65021417 : 65021417 ∈ P := S2 65021417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 65021417 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 65021417 g65021417 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10949 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10949) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10949) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g14077811998923973 : 14077811998923973 ∈ P := S2 14077811998923973 pr_14077811998923973 (by norm_num) (hnz (by norm_num)) (R 14077811998923973 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 14077811998923973 g14077811998923973 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10957 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10957) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10957) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g103747424328755168712160267541 : 103747424328755168712160267541 ∈ P := S2 103747424328755168712160267541 pr_103747424328755168712160267541 (by norm_num) (hnz (by norm_num)) (R 103747424328755168712160267541 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g964217 : 964217 ∈ P := S2 964217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 964217 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 964217 g964217 103747424328755168712160267541 g103747424328755168712160267541 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10973 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10973) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10973) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3626084916227693 : 3626084916227693 ∈ P := S2 3626084916227693 pr_3626084916227693 (by norm_num) (hnz (by norm_num)) (R 3626084916227693 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g494930932337 : 494930932337 ∈ P := S2 494930932337 pr_494930932337 (by norm_num) (hnz (by norm_num)) (R 494930932337 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 494930932337 g494930932337 3626084916227693 g3626084916227693 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10987 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10987) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10987) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10547521 : 10547521 ∈ P := S2 10547521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10547521 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 10547521 g10547521 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 251 g251 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q10993 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 10993) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 10993) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g43973 : 43973 ∈ P := S2 43973 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43973 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 43973 g43973 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11003 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11003) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11003) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g9340175422135301 : 9340175422135301 ∈ P := S2 9340175422135301 pr_9340175422135301 (by norm_num) (hnz (by norm_num)) (R 9340175422135301 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g4181141 : 4181141 ∈ P := S2 4181141 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4181141 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4181141 g4181141 9340175422135301 g9340175422135301 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11047 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11047) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11047) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g44189 : 44189 ∈ P := S2 44189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44189 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 44189 g44189 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11057 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11057) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11057) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1005833177 : 1005833177 ∈ P := S2 1005833177 pr_1005833177 (by norm_num) (hnz (by norm_num)) (R 1005833177 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1005833177 g1005833177 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11059 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11059) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11059) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g54852641 : 54852641 ∈ P := S2 54852641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 54852641 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 54852641 g54852641 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11069 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11069) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11069) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g196673993 : 196673993 ∈ P := S2 196673993 pr_196673993 (by norm_num) (hnz (by norm_num)) (R 196673993 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 196673993 g196673993 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11071 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11071) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11071) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g48668117 : 48668117 ∈ P := S2 48668117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48668117 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g841397 : 841397 ∈ P := S2 841397 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 841397 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 841397 g841397 48668117 g48668117 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11083 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11083) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11083) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g25180577 : 25180577 ∈ P := S2 25180577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25180577 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 25180577 g25180577 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11087 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11087) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11087) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41465381 : 41465381 ∈ P := S2 41465381 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41465381 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1153049 : 1153049 ∈ P := S2 1153049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1153049 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1153049 g1153049 41465381 g41465381 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11093 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11093) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11093) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3258150341918657 : 3258150341918657 ∈ P := S2 3258150341918657 pr_3258150341918657 (by norm_num) (hnz (by norm_num)) (R 3258150341918657 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g887441 : 887441 ∈ P := S2 887441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 887441 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 887441 g887441 3258150341918657 g3258150341918657 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11113 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11113) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11113) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3778421 : 3778421 ∈ P := S2 3778421 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3778421 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g44453 : 44453 ∈ P := S2 44453 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44453 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 44453 g44453 3778421 g3778421 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11117 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11117) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11117) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g88937 : 88937 ∈ P := S2 88937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 88937 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 88937 g88937 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11131 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11131) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11131) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g20570089 : 20570089 ∈ P := S2 20570089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20570089 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g2057009 : 2057009 ∈ P := S1 2057009 (by norm_num) (by norm_num) (hnz (by norm_num)) 20570089 g20570089 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g68567 : 68567 ∈ P := S1 68567 (by norm_num) (by norm_num) (hnz (by norm_num)) 2057009 g2057009 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2057009 g2057009 68567 g68567 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11149 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11149) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11149) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g659987353001 : 659987353001 ∈ P := S2 659987353001 pr_659987353001 (by norm_num) (hnz (by norm_num)) (R 659987353001 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g3176840657 : 3176840657 ∈ P := S2 3176840657 pr_3176840657 (by norm_num) (hnz (by norm_num)) (R 3176840657 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3176840657 g3176840657 659987353001 g659987353001 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11159 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11159) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11159) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g12391206418616453 : 12391206418616453 ∈ P := S2 12391206418616453 pr_12391206418616453 (by norm_num) (hnz (by norm_num)) (R 12391206418616453 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12391206418616453 g12391206418616453 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11161 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11161) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11161) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g385233077 : 385233077 ∈ P := S2 385233077 pr_385233077 (by norm_num) (hnz (by norm_num)) (R 385233077 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g12902117 : 12902117 ∈ P := S2 12902117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12902117 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12902117 g12902117 385233077 g385233077 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11171 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11171) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11171) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1404596857 : 1404596857 ∈ P := S2 1404596857 pr_1404596857 (by norm_num) (hnz (by norm_num)) (R 1404596857 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1404596857 g1404596857 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11173 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11173) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11173) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5623549669 : 5623549669 ∈ P := S2 5623549669 pr_5623549669 (by norm_num) (hnz (by norm_num)) (R 5623549669 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g562354967 : 562354967 ∈ P := S1 562354967 pr_562354967 (by norm_num) (hnz (by norm_num)) 5623549669 g5623549669 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g715073 : 715073 ∈ P := S2 715073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 715073 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 715073 g715073 562354967 g562354967 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11177 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11177) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11177) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g59156686733 : 59156686733 ∈ P := S2 59156686733 pr_59156686733 (by norm_num) (hnz (by norm_num)) (R 59156686733 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g89417 : 89417 ∈ P := S2 89417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 89417 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 89417 g89417 59156686733 g59156686733 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11197 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11197) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11197) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g313517 : 313517 ∈ P := S2 313517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 313517 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g44789 : 44789 ∈ P := S2 44789 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44789 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 44789 g44789 313517 g313517 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11213 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11213) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11213) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g672781 : 672781 ∈ P := S2 672781 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 672781 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 672781 g672781 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11239 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11239) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11239) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g26591956219904617 : 26591956219904617 ∈ P := S2 26591956219904617 pr_26591956219904617 (by norm_num) (hnz (by norm_num)) (R 26591956219904617 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 26591956219904617 g26591956219904617 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g2017789321342037 : 2017789321342037 ∈ P := S2 2017789321342037 pr_2017789321342037 (by norm_num) (hnz (by norm_num)) (R 2017789321342037 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2017789321342037 g2017789321342037 83 g83 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11243 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11243) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11243) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g629609 : 629609 ∈ P := S2 629609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 629609 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g677 : 677 ∈ P := S1 677 (by norm_num) (by norm_num) (hnz (by norm_num)) 629609 g629609 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 629609 g629609 677 g677 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11251 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11251) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11251) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4230377 : 4230377 ∈ P := S2 4230377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4230377 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4230377 g4230377 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11257 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11257) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11257) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g14501312429 : 14501312429 ∈ P := S2 14501312429 pr_14501312429 (by norm_num) (hnz (by norm_num)) (R 14501312429 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 14501312429 g14501312429 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 14501312429 g14501312429 11 g11 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11261 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11261) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11261) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g90089 : 90089 ∈ P := S2 90089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 90089 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 90089 g90089 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11273 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11273) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11273) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13644612880817033 : 13644612880817033 ∈ P := S2 13644612880817033 pr_13644612880817033 (by norm_num) (hnz (by norm_num)) (R 13644612880817033 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1857770018417 : 1857770018417 ∈ P := S2 1857770018417 pr_1857770018417 (by norm_num) (hnz (by norm_num)) (R 1857770018417 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1857770018417 g1857770018417 13644612880817033 g13644612880817033 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11279 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11279) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11279) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1443713 : 1443713 ∈ P := S2 1443713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1443713 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 1443713 g1443713 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11287 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11287) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11287) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2437993 : 2437993 ∈ P := S2 2437993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2437993 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2437993 g2437993 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11299 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11299) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11299) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g45197 : 45197 ∈ P := S2 45197 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 45197 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 45197 g45197 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11311 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11311) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11311) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1490111141 : 1490111141 ∈ P := S2 1490111141 pr_1490111141 (by norm_num) (hnz (by norm_num)) (R 1490111141 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g468863573 : 468863573 ∈ P := S2 468863573 pr_468863573 (by norm_num) (hnz (by norm_num)) (R 468863573 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 468863573 g468863573 1490111141 g1490111141 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11317 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11317) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11317) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g481198841 : 481198841 ∈ P := S2 481198841 pr_481198841 (by norm_num) (hnz (by norm_num)) (R 481198841 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 481198841 g481198841 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11329 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11329) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11329) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g725057 : 725057 ∈ P := S2 725057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 725057 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 725057 g725057 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11351 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11351) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11351) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g908081 : 908081 ∈ P := S2 908081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 908081 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 908081 g908081 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11353 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11353) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11353) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g45413 : 45413 ∈ P := S2 45413 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 45413 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 45413 g45413 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11369 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11369) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11369) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1374143835353 : 1374143835353 ∈ P := S2 1374143835353 pr_1374143835353 (by norm_num) (hnz (by norm_num)) (R 1374143835353 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1940233541 : 1940233541 ∈ P := S2 1940233541 pr_1940233541 (by norm_num) (hnz (by norm_num)) (R 1940233541 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1940233541 g1940233541 1374143835353 g1374143835353 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11383 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11383) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11383) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g182129 : 182129 ∈ P := S2 182129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 182129 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g45533 : 45533 ∈ P := S2 45533 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 45533 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 45533 g45533 182129 g182129 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11393 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11393) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11393) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5336620221077333 : 5336620221077333 ∈ P := S2 5336620221077333 pr_5336620221077333 (by norm_num) (hnz (by norm_num)) (R 5336620221077333 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5336620221077333 g5336620221077333 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q11399 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 11399) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 11399) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2137130117 : 2137130117 ∈ P := S2 2137130117 pr_2137130117 (by norm_num) (hnz (by norm_num)) (R 2137130117 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2137130117 g2137130117 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

theorem gbc_0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q10007 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10009 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10037 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10039 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10061 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10067 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10069 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10079 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10091 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10093 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10099 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10103 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q10111 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10133 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10139 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10141 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10151 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10159 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10163 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10169 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10177 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10181 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10193 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10211 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q10223 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10243 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10247 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10253 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10259 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10267 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10271 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10273 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10289 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10301 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10303 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10313 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q10321 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10331 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10333 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10337 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10343 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10357 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10369 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10391 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10399 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10427 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10429 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10433 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([10453, 10457, 10459, 10463, 10477, 10499, 10501, 10513, 10529, 10531, 10567, 10589] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q10453 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10457 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10459 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10463 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10477 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10499 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10501 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10513 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10529 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10531 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10567 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10589 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([10597, 10601, 10607, 10613, 10627, 10631, 10639, 10657, 10663, 10687, 10691, 10709] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q10597 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10601 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10607 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10613 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10627 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10631 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10639 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10657 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10663 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10687 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10691 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10709 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q10711 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10723 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10729 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10733 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10739 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10753 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10771 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10781 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10789 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10799 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10831 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10837 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10937, 10939, 10949] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q10847 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10853 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10859 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10861 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10867 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10883 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10889 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10891 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10903 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10937 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10939 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10949 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([10957, 10973, 10987, 10993, 11003, 11047, 11057, 11059, 11069, 11071, 11083, 11087] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q10957 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10973 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10987 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q10993 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11003 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11047 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11057 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11059 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11069 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11071 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11083 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11087 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_9 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([11093, 11113, 11117, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q11093 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11113 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11117 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11131 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11149 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11159 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11161 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11171 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11173 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11177 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11197 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11213 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_10 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11329] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q11239 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11243 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11251 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11257 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11261 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11273 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11279 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11287 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11299 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11311 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11317 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11329 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_11 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([11351, 11353, 11369, 11383, 11393, 11399] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q11351 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11353 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11369 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11383 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11393 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q11399 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gb_killS {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10499, 10501, 10513, 10529, 10531, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10657, 10663, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10937, 10939, 10949, 10957, 10973, 10987, 10993, 11003, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11329, 11351, 11353, 11369, 11383, 11393, 11399] : List ℕ)) (hqa : q ∣ m) : False := by
  have hs' : q ∈ ([10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103] : List ℕ) ++ ([10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211] : List ℕ) ++ ([10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313] : List ℕ) ++ ([10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433] : List ℕ) ++ ([10453, 10457, 10459, 10463, 10477, 10499, 10501, 10513, 10529, 10531, 10567, 10589] : List ℕ) ++ ([10597, 10601, 10607, 10613, 10627, 10631, 10639, 10657, 10663, 10687, 10691, 10709] : List ℕ) ++ ([10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837] : List ℕ) ++ ([10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10937, 10939, 10949] : List ℕ) ++ ([10957, 10973, 10987, 10993, 11003, 11047, 11057, 11059, 11069, 11071, 11083, 11087] : List ℕ) ++ ([11093, 11113, 11117, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213] : List ℕ) ++ ([11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11329] : List ℕ) ++ ([11351, 11353, 11369, 11383, 11393, 11399] : List ℕ) := hs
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

theorem gb_v0 : (List.range' 10001 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([10487, 10559, 10651, 10667, 10909, 10979, 11027, 11119, 11321] : List ℕ).elem k || ([10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10499, 10501, 10513, 10529, 10531, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10657, 10663, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10937, 10939, 10949, 10957, 10973, 10987, 10993, 11003, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11329, 11351, 11353, 11369, 11383, 11393, 11399] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v1 : (List.range' 10401 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([10487, 10559, 10651, 10667, 10909, 10979, 11027, 11119, 11321] : List ℕ).elem k || ([10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10499, 10501, 10513, 10529, 10531, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10657, 10663, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10937, 10939, 10949, 10957, 10973, 10987, 10993, 11003, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11329, 11351, 11353, 11369, 11383, 11393, 11399] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v2 : (List.range' 10801 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([10487, 10559, 10651, 10667, 10909, 10979, 11027, 11119, 11321] : List ℕ).elem k || ([10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10499, 10501, 10513, 10529, 10531, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10657, 10663, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10937, 10939, 10949, 10957, 10973, 10987, 10993, 11003, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11329, 11351, 11353, 11369, 11383, 11393, 11399] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v3 : (List.range' 11201 200).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([10487, 10559, 10651, 10667, 10909, 10979, 11027, 11119, 11321] : List ℕ).elem k || ([10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10499, 10501, 10513, 10529, 10531, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10657, 10663, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10937, 10939, 10949, 10957, 10973, 10987, 10993, 11003, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11329, 11351, 11353, 11369, 11383, 11393, 11399] : List ℕ).elem k) = true := by decide +kernel

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨A1 + A2, fun n h hiff he hpar x4 x5 x6 x7 x8 x9 x10 x11 x12 hgt => ?_⟩
  obtain ⟨hP, hzP, E⟩ := setup h hiff
  rw [he] at E
  have hcov : ∀ q, q.Prime → 10000 < q → q ≤ 11400 → q ∈ ([10487, 10559, 10651, 10667, 10909, 10979, 11027, 11119, 11321] : List ℕ) ∨ q ∈ ([10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10499, 10501, 10513, 10529, 10531, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10657, 10663, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10937, 10939, 10949, 10957, 10973, 10987, 10993, 11003, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11329, 11351, 11353, 11369, 11383, 11393, 11399] : List ℕ) := by
    intro q hq hlo hhi
    by_cases b0 : q < 10401
    · exact gb_cov gb_v0 q hq (by omega) (by omega) b0
    by_cases b1 : q < 10801
    · exact gb_cov gb_v1 q hq (by omega) (by omega) b1
    by_cases b2 : q < 11201
    · exact gb_cov gb_v2 q hq (by omega) (by omega) b2
    exact gb_cov gb_v3 q hq (by omega) (by omega) (by omega)
  have hK : ∀ q, q.Prime → 7 ≤ q → q ≤ 11400 → q ∉ ([10487, 10559, 10651, 10667, 10909, 10979, 11027, 11119, 11321] : List ℕ) → ¬ q ∣ padicValNat 2 n := by
    intro q hq h7 hY hR hqa
    by_cases hX : q ≤ 10000
    · exact hgt q hq h7 hX hqa
    · rcases hcov q hq (by omega) hY with hr | hk
      · exact hR hr
      · exact gb_killS hP hzP E hpar q hk hqa
  by_cases hy : ∃ q, q.Prime ∧ 7 ≤ q ∧ q ≤ 11400 ∧ q ∣ padicValNat 2 n
  · have := h1 n h hiff he hpar x4 x5 x6 x7 x8 x9 x10 x11 x12 hK hy 
    omega
  · have := h2 n h hiff he hpar x4 x5 x6 x7 x8 x9 x10 x11 x12 (fun q hq h7 hY hd => hy ⟨q, hq, h7, hY, hd⟩) 
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1
