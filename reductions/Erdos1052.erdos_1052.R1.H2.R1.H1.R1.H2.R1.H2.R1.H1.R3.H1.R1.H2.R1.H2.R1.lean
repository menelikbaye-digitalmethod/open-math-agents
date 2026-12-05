import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R3.H1.R1.H2.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R3.H1.R1.H2.R1 (5 is the only repeated odd prime of n, 5^4 exactly divides n, a = padicValNat 2 n = 2 mod 4, the parent's conditions, and no prime 7..5200 divides a) by extending the prime sieve on a
-- from 5200 to 7400: of the 247 primes q in (5200, 7400], 78 are shown not to divide a.
--
-- Notation as in the parent files: P = the simple odd primes of n, balance equation
--   (2^a + 1)(1 + 5^4) prod_P (p + 1) = 2^(a+1) 5^4 prod_P p.
--
-- PROVED BELOW, no hypothesis needed:
--   kill lemmas, one for each of the 78 primes q: the chain starts at a prime r of 2^(2q) + 1 (a = 2 mod 4, an odd multiple of 2q),
--     taken from the known factorizations (factordb) and re-checked by divisibility in Lean (kernel arithmetic),
--     or at the forced primes of the kernel; odd primes other than the repeated one of p + 1 for a simple p are
--     simple again; each chain ends in a square dividing some p + 1 or 2^a + 1 (46), a prime with two
--     sources (29), or the 5-adic budget (3).  Primes below 10^8 are checked by norm_num, larger ones by a
--     Lucas (Pratt) certificate (lucas_cert, from Mathlib lucas_primality).
--   gb_v<i>, gb_cov: kernel computations that every prime in (5200, 7400] is killed or in R (trial division by
--     2..83 rules out composite numbers).
--
-- R = the 169 primes in (5200, 7400] left open: 5209, 5227, 5233, 5237, 5273, 5281, 5297, 5309, 5323, 5347, 5351, 5387, 5407, 5417, 5431, 5441, 5443, 5449, 5477, 5483, 5501, 5503, 5507, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5639, 5651, 5653, 5657, 5659, 5669, 5683, 5693, 5701, 5711, 5717, 5737, 5743, 5749, 5779, 5783, 5791, 5807, 5821, 5839, 5843, 5849, 5851, 5857, 5861, 5869, 5879, 5881, 5897, 5923, 5927, 5939, 5953, 6007, 6029, 6037, 6043, 6047, 6053, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6197, 6203, 6229, 6247, 6257, 6271, 6277, 6317, 6329, 6337, 6343, 6359, 6361, 6367, 6379, 6389, 6427, 6449, 6451, 6473, 6481, 6491, 6521, 6547, 6571, 6577, 6599, 6607, 6637, 6653, 6661, 6673, 6679, 6701, 6703, 6709, 6761, 6763, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6883, 6899, 6911, 6917, 6947, 6977, 6983, 6991, 6997, 7001, 7027, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7237, 7243, 7247, 7283, 7297, 7307, 7321, 7331, 7333, 7351, 7369, 7393.
-- H1 (OPEN): the parent conditions with the sieve extended to 7400 (no prime 7..7400 outside R divides a), and some prime 7..7400 (necessarily in R) divides a.
-- H2 (OPEN): the parent conditions with the bound raised: no prime 7..7400 divides a.
-- Both keep all parent conditions. No known unitary perfect number satisfies them.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1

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
    ¬ 15 ∣ padicValNat 2 n →
    ¬ 25 ∣ padicValNat 2 n →
    ¬ 27 ∣ padicValNat 2 n →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 7400 → q ∉ ([5209, 5227, 5233, 5237, 5273, 5281, 5297, 5309, 5323, 5347, 5351, 5387, 5407, 5417, 5431, 5441, 5443, 5449, 5477, 5483, 5501, 5503, 5507, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5639, 5651, 5653, 5657, 5659, 5669, 5683, 5693, 5701, 5711, 5717, 5737, 5743, 5749, 5779, 5783, 5791, 5807, 5821, 5839, 5843, 5849, 5851, 5857, 5861, 5869, 5879, 5881, 5897, 5923, 5927, 5939, 5953, 6007, 6029, 6037, 6043, 6047, 6053, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6197, 6203, 6229, 6247, 6257, 6271, 6277, 6317, 6329, 6337, 6343, 6359, 6361, 6367, 6379, 6389, 6427, 6449, 6451, 6473, 6481, 6491, 6521, 6547, 6571, 6577, 6599, 6607, 6637, 6653, 6661, 6673, 6679, 6701, 6703, 6709, 6761, 6763, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6883, 6899, 6911, 6917, 6947, 6977, 6983, 6991, 6997, 7001, 7027, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7237, 7243, 7247, 7283, 7297, 7307, 7321, 7331, 7333, 7351, 7369, 7393] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q, q.Prime ∧ 7 ≤ q ∧ q ≤ 7400 ∧ q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

-- H2: the parent family with the sieve bound raised to 7400.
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
    (∀ q, q.Prime → 7 ≤ q → q ≤ 7400 → ¬ q ∣ padicValNat 2 n) →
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
theorem pr_151283652427421 : Nat.Prime 151283652427421 :=
  lucas_cert 151283652427421 3 [(2, 2), (5, 1), (19, 1), (23, 1), (5231, 1), (3308993, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2609287649 : Nat.Prime 2609287649 :=
  lucas_cert 2609287649 3 [(2, 5), (11, 1), (1409, 1), (5261, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_6903985686461 : Nat.Prime 6903985686461 :=
  lucas_cert 6903985686461 3 [(2, 2), (5, 1), (5279, 1), (6661, 1), (9817, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_279913553 : Nat.Prime 279913553 :=
  lucas_cert 279913553 3 [(2, 4), (3299, 1), (5303, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_21116824117 : Nat.Prime 21116824117 :=
  lucas_cert 21116824117 6 [(2, 2), (3, 1), (311, 1), (1061, 1), (5333, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_463905308369 : Nat.Prime 463905308369 :=
  lucas_cert 463905308369 3 [(2, 4), (23, 1), (5381, 1), (234271, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_19046108655173 : Nat.Prime 19046108655173 :=
  lucas_cert 19046108655173 3 [(2, 2), (41, 1), (193, 1), (5393, 1), (111577, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_605526041 : Nat.Prime 605526041 :=
  lucas_cert 605526041 3 [(2, 3), (5, 1), (7, 1), (401, 1), (5393, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1218547189 : Nat.Prime 1218547189 :=
  lucas_cert 1218547189 2 [(2, 2), (3, 2), (109, 1), (193, 1), (1609, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3789467293484737 : Nat.Prime 3789467293484737 :=
  lucas_cert 3789467293484737 5 [(2, 6), (3, 2), (5399, 1), (1218547189, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_1218547189)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_38656796809 : Nat.Prime 38656796809 :=
  lucas_cert 38656796809 29 [(2, 3), (3, 1), (7, 1), (17, 1), (23, 1), (109, 1), (5399, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_58739193529669 : Nat.Prime 58739193529669 :=
  lucas_cert 58739193529669 2 [(2, 2), (3, 3), (689041, 1), (789331, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1271821018304393189 : Nat.Prime 1271821018304393189 :=
  lucas_cert 1271821018304393189 3 [(2, 2), (5413, 1), (58739193529669, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact pr_58739193529669)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_47425202189 : Nat.Prime 47425202189 :=
  lucas_cert 47425202189 3 [(2, 2), (7, 1), (13, 1), (5419, 1), (24043, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_508402997 : Nat.Prime 508402997 :=
  lucas_cert 508402997 3 [(2, 2), (97, 1), (241, 1), (5437, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1238904241 : Nat.Prime 1238904241 :=
  lucas_cert 1238904241 29 [(2, 4), (3, 1), (5, 1), (7, 2), (17, 1), (6197, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_54224360820089 : Nat.Prime 54224360820089 :=
  lucas_cert 54224360820089 3 [(2, 3), (5471, 1), (1238904241, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact pr_1238904241)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3121136589097 : Nat.Prime 3121136589097 :=
  lucas_cert 3121136589097 5 [(2, 3), (3, 3), (29, 1), (211, 1), (431, 1), (5479, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_4551144491420249 : Nat.Prime 4551144491420249 :=
  lucas_cert 4551144491420249 3 [(2, 3), (131, 1), (631, 1), (5519, 1), (1247009, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_116804117 : Nat.Prime 116804117 :=
  lucas_cert 116804117 3 [(2, 2), (11, 1), (13, 1), (37, 1), (5519, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_8632178183 : Nat.Prime 8632178183 :=
  lucas_cert 8632178183 5 [(2, 1), (317, 1), (1483, 1), (9181, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1050752425245825313373 : Nat.Prime 1050752425245825313373 :=
  lucas_cert 1050752425245825313373 3 [(2, 2), (5623, 1), (5411927, 1), (8632178183, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_8632178183)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_145487119 : Nat.Prime 145487119 :=
  lucas_cert 145487119 3 [(2, 1), (3, 1), (7, 1), (173, 1), (20023, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3272296280549 : Nat.Prime 3272296280549 :=
  lucas_cert 3272296280549 3 [(2, 2), (5623, 1), (145487119, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact pr_145487119)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_472124137 : Nat.Prime 472124137 :=
  lucas_cert 472124137 10 [(2, 3), (3, 1), (11, 1), (17, 1), (59, 1), (1783, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2832744823 : Nat.Prime 2832744823 :=
  lucas_cert 2832744823 5 [(2, 1), (3, 1), (472124137, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact pr_472124137)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_19151850308453700245321 : Nat.Prime 19151850308453700245321 :=
  lucas_cert 19151850308453700245321 3 [(2, 3), (5, 1), (11, 1), (43, 1), (5641, 1), (63347, 1), (2832744823, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_2832744823)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_981943277201 : Nat.Prime 981943277201 :=
  lucas_cert 981943277201 3 [(2, 4), (5, 2), (5647, 1), (434719, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_6198513234437 : Nat.Prime 6198513234437 :=
  lucas_cert 6198513234437 3 [(2, 2), (233, 1), (439, 1), (2663, 1), (5689, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_240803993 : Nat.Prime 240803993 :=
  lucas_cert 240803993 3 [(2, 3), (11, 1), (13, 1), (37, 1), (5689, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_988482373 : Nat.Prime 988482373 :=
  lucas_cert 988482373 2 [(2, 2), (3, 1), (19, 1), (911, 1), (4759, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_155572391191948063 : Nat.Prime 155572391191948063 :=
  lucas_cert 155572391191948063 7 [(2, 1), (3, 1), (19, 1), (1380571, 1), (988482373, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_988482373)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_102703502366577930855865901417 : Nat.Prime 102703502366577930855865901417 :=
  lucas_cert 102703502366577930855865901417 3 [(2, 3), (7, 1), (23, 1), (73, 1), (1223, 1), (5741, 1), (155572391191948063, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_155572391191948063)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_65471366651 : Nat.Prime 65471366651 :=
  lucas_cert 65471366651 2 [(2, 1), (5, 2), (2707, 1), (483719, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_37979939794245101 : Nat.Prime 37979939794245101 :=
  lucas_cert 37979939794245101 3 [(2, 2), (5, 2), (5801, 1), (65471366651, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_65471366651)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_238027051 : Nat.Prime 238027051 :=
  lucas_cert 238027051 3 [(2, 1), (3, 2), (5, 2), (547, 1), (967, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2380270511 : Nat.Prime 2380270511 :=
  lucas_cert 2380270511 11 [(2, 1), (5, 1), (238027051, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact pr_238027051)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_32749232327305564883149 : Nat.Prime 32749232327305564883149 :=
  lucas_cert 32749232327305564883149 6 [(2, 2), (3, 3), (7, 1), (173, 1), (5813, 1), (18097, 1), (2380270511, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_2380270511)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_264497357 : Nat.Prime 264497357 :=
  lucas_cert 264497357 2 [(2, 2), (17, 1), (3889667, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2115978857 : Nat.Prime 2115978857 :=
  lucas_cert 2115978857 3 [(2, 3), (264497357, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · norm_num
        · exact pr_264497357)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1270721478867353 : Nat.Prime 1270721478867353 :=
  lucas_cert 1270721478867353 3 [(2, 3), (271, 1), (277, 1), (2115978857, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_2115978857)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_372137545340303432276337830141 : Nat.Prime 372137545340303432276337830141 :=
  lucas_cert 372137545340303432276337830141 3 [(2, 2), (5, 1), (17, 1), (151, 1), (5813, 1), (981289, 1), (1270721478867353, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_1270721478867353)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_9315632614949 : Nat.Prime 9315632614949 :=
  lucas_cert 9315632614949 3 [(2, 2), (11, 1), (181, 1), (191, 1), (1051, 1), (5827, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_503083517 : Nat.Prime 503083517 :=
  lucas_cert 503083517 3 [(2, 2), (13, 1), (17, 1), (97, 1), (5867, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_464220509 : Nat.Prime 464220509 :=
  lucas_cert 464220509 3 [(2, 2), (131, 1), (151, 1), (5867, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_13900165634821 : Nat.Prime 13900165634821 :=
  lucas_cert 13900165634821 6 [(2, 2), (3, 1), (5, 1), (181, 1), (5903, 1), (216829, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_6253829297 : Nat.Prime 6253829297 :=
  lucas_cert 6253829297 3 [(2, 4), (11, 1), (13, 1), (457, 1), (5981, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_184327757 : Nat.Prime 184327757 :=
  lucas_cert 184327757 3 [(2, 2), (43, 1), (179, 1), (5987, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_90778759541 : Nat.Prime 90778759541 :=
  lucas_cert 90778759541 2 [(2, 2), (5, 1), (7, 1), (103, 1), (6295337, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_578411391017008061 : Nat.Prime 578411391017008061 :=
  lucas_cert 578411391017008061 3 [(2, 2), (5, 1), (53, 1), (6011, 1), (90778759541, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_90778759541)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2811940189 : Nat.Prime 2811940189 :=
  lucas_cert 2811940189 2 [(2, 2), (3, 1), (19, 2), (31, 1), (20939, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1299116367319 : Nat.Prime 1299116367319 :=
  lucas_cert 1299116367319 3 [(2, 1), (3, 1), (7, 1), (11, 1), (2811940189, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_2811940189)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_150399106556823905814957653 : Nat.Prime 150399106556823905814957653 :=
  lucas_cert 150399106556823905814957653 3 [(2, 2), (137, 1), (6067, 1), (34821113, 1), (1299116367319, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_1299116367319)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_49301421379574629 : Nat.Prime 49301421379574629 :=
  lucas_cert 49301421379574629 6 [(2, 2), (3, 1), (11, 1), (613, 1), (2687, 1), (6163, 1), (36793, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_146823539 : Nat.Prime 146823539 :=
  lucas_cert 146823539 2 [(2, 1), (73411769, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_100840329046810721833 : Nat.Prime 100840329046810721833 :=
  lucas_cert 100840329046810721833 5 [(2, 3), (3, 1), (23, 1), (1483, 1), (838993, 1), (146823539, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_146823539)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_229075345243794231602040113 : Nat.Prime 229075345243794231602040113 :=
  lucas_cert 229075345243794231602040113 3 [(2, 4), (23, 1), (6173, 1), (100840329046810721833, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_100840329046810721833)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_820289263 : Nat.Prime 820289263 :=
  lucas_cert 820289263 3 [(2, 1), (3, 1), (13, 1), (347, 1), (30307, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_354829114092575921 : Nat.Prime 354829114092575921 :=
  lucas_cert 354829114092575921 3 [(2, 4), (5, 1), (7, 1), (772439, 1), (820289263, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_820289263)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_14042154970011062009237137 : Nat.Prime 14042154970011062009237137 :=
  lucas_cert 14042154970011062009237137 15 [(2, 4), (3, 1), (7, 1), (19, 1), (6199, 1), (354829114092575921, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_354829114092575921)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_586848607 : Nat.Prime 586848607 :=
  lucas_cert 586848607 3 [(2, 1), (3, 1), (43, 1), (73, 1), (31159, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_676360724789973191 : Nat.Prime 676360724789973191 :=
  lucas_cert 676360724789973191 11 [(2, 1), (5, 1), (11, 1), (107, 1), (181, 1), (541, 1), (586848607, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_586848607)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_11721331360610235400031 : Nat.Prime 11721331360610235400031 :=
  lucas_cert 11721331360610235400031 14 [(2, 1), (5, 1), (1733, 1), (676360724789973191, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_676360724789973191)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_342201257 : Nat.Prime 342201257 :=
  lucas_cert 342201257 3 [(2, 3), (71, 1), (97, 1), (6211, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1869377297 : Nat.Prime 1869377297 :=
  lucas_cert 1869377297 3 [(2, 4), (6217, 1), (18793, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_139534349 : Nat.Prime 139534349 :=
  lucas_cert 139534349 3 [(2, 2), (31, 1), (181, 1), (6217, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_151667981 : Nat.Prime 151667981 :=
  lucas_cert 151667981 3 [(2, 2), (5, 1), (23, 1), (53, 1), (6221, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1453369547377133 : Nat.Prime 1453369547377133 :=
  lucas_cert 1453369547377133 5 [(2, 2), (7, 1), (11, 1), (53, 1), (6263, 1), (14215661, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_835106029 : Nat.Prime 835106029 :=
  lucas_cert 835106029 6 [(2, 2), (3, 1), (17, 1), (653, 1), (6269, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_532538780903 : Nat.Prime 532538780903 :=
  lucas_cert 532538780903 5 [(2, 1), (29, 1), (59509, 1), (154291, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_10355735576972769698961101 : Nat.Prime 10355735576972769698961101 :=
  lucas_cert 10355735576972769698961101 13 [(2, 2), (5, 2), (6287, 1), (30930451, 1), (532538780903, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_532538780903)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_11418057852564677837 : Nat.Prime 11418057852564677837 :=
  lucas_cert 11418057852564677837 3 [(2, 2), (3407, 1), (4831, 1), (6287, 1), (27585421, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_210925021718989 : Nat.Prime 210925021718989 :=
  lucas_cert 210925021718989 2 [(2, 2), (3, 3), (17, 1), (199373, 1), (576221, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_55914816401368222339553488877 : Nat.Prime 55914816401368222339553488877 :=
  lucas_cert 55914816401368222339553488877 3 [(2, 2), (37, 1), (269, 1), (6299, 1), (1057093, 1), (210925021718989, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_210925021718989)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_788888565293 : Nat.Prime 788888565293 :=
  lucas_cert 788888565293 2 [(2, 2), (62201, 1), (3170723, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_10205062480630249 : Nat.Prime 10205062480630249 :=
  lucas_cert 10205062480630249 23 [(2, 3), (3, 1), (7, 2), (11, 1), (788888565293, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_788888565293)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_442712383956032981037601456457 : Nat.Prime 442712383956032981037601456457 :=
  lucas_cert 442712383956032981037601456457 3 [(2, 3), (29, 1), (127, 1), (181, 1), (1291, 1), (6301, 1), (10205062480630249, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_10205062480630249)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_464400034289 : Nat.Prime 464400034289 :=
  lucas_cert 464400034289 3 [(2, 4), (83, 1), (6311, 1), (55411, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2614147441 : Nat.Prime 2614147441 :=
  lucas_cert 2614147441 7 [(2, 4), (3, 1), (5, 1), (10892281, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1205908274481483509 : Nat.Prime 1205908274481483509 :=
  lucas_cert 1205908274481483509 3 [(2, 2), (13, 1), (23, 1), (61, 1), (6323, 1), (2614147441, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_2614147441)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_43565394637 : Nat.Prime 43565394637 :=
  lucas_cert 43565394637 6 [(2, 2), (3, 2), (6373, 1), (189887, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2948889061 : Nat.Prime 2948889061 :=
  lucas_cert 2948889061 10 [(2, 2), (3, 2), (5, 1), (13, 1), (197, 1), (6397, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_93748259589561749 : Nat.Prime 93748259589561749 :=
  lucas_cert 93748259589561749 3 [(2, 2), (29, 1), (6421, 1), (146767, 1), (857579, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_130470799 : Nat.Prime 130470799 :=
  lucas_cert 130470799 3 [(2, 1), (3, 1), (21745133, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_653420753 : Nat.Prime 653420753 :=
  lucas_cert 653420753 3 [(2, 4), (59, 1), (107, 1), (6469, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_15527809294296725599 : Nat.Prime 15527809294296725599 :=
  lucas_cert 15527809294296725599 3 [(2, 1), (3, 1), (19, 1), (101, 1), (263, 1), (569, 1), (1129, 1), (1459, 1), (5471, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_29197747262149436573530849 : Nat.Prime 29197747262149436573530849 :=
  lucas_cert 29197747262149436573530849 7 [(2, 5), (3, 2), (6529, 1), (15527809294296725599, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_15527809294296725599)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_5116223533 : Nat.Prime 5116223533 :=
  lucas_cert 5116223533 2 [(2, 2), (3, 1), (7, 1), (6869, 1), (8867, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_20464894133 : Nat.Prime 20464894133 :=
  lucas_cert 20464894133 2 [(2, 2), (5116223533, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · norm_num
        · exact pr_5116223533)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_40929788267 : Nat.Prime 40929788267 :=
  lucas_cert 40929788267 2 [(2, 1), (20464894133, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · norm_num
        · exact pr_20464894133)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_91914860333449855758761 : Nat.Prime 91914860333449855758761 :=
  lucas_cert 91914860333449855758761 3 [(2, 3), (5, 1), (11, 1), (293, 1), (2659, 1), (6551, 1), (40929788267, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_40929788267)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1140224858182693 : Nat.Prime 1140224858182693 :=
  lucas_cert 1140224858182693 6 [(2, 2), (3, 2), (173, 1), (2207, 1), (6553, 1), (12659, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1040921520461 : Nat.Prime 1040921520461 :=
  lucas_cert 1040921520461 2 [(2, 2), (5, 1), (43, 1), (21467, 1), (56383, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_301867240933691 : Nat.Prime 301867240933691 :=
  lucas_cert 301867240933691 2 [(2, 1), (5, 1), (29, 1), (1040921520461, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_1040921520461)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_350464152806673692141440733 : Nat.Prime 350464152806673692141440733 :=
  lucas_cert 350464152806673692141440733 3 [(2, 2), (6553, 1), (44292221, 1), (301867240933691, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_301867240933691)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_9614480707167151 : Nat.Prime 9614480707167151 :=
  lucas_cert 9614480707167151 3 [(2, 1), (3, 1), (5, 2), (181, 1), (199, 1), (7499, 1), (237301, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_470504690902248160231078657 : Nat.Prime 470504690902248160231078657 :=
  lucas_cert 470504690902248160231078657 5 [(2, 8), (3, 1), (7, 1), (19, 1), (73, 1), (6563, 1), (9614480707167151, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_9614480707167151)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_50672240449 : Nat.Prime 50672240449 :=
  lucas_cert 50672240449 7 [(2, 6), (3, 1), (6563, 1), (40213, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_51397005701310387389 : Nat.Prime 51397005701310387389 :=
  lucas_cert 51397005701310387389 3 [(2, 2), (373, 1), (953, 1), (6569, 1), (6607, 1), (832861, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_52960042168072374689 : Nat.Prime 52960042168072374689 :=
  lucas_cert 52960042168072374689 3 [(2, 5), (79, 1), (109, 1), (353, 1), (6581, 1), (82732883, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2326845242656768470101 : Nat.Prime 2326845242656768470101 :=
  lucas_cert 2326845242656768470101 10 [(2, 2), (5, 2), (6619, 1), (10321, 1), (175993, 1), (1935343, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_411941765229769 : Nat.Prime 411941765229769 :=
  lucas_cert 411941765229769 13 [(2, 3), (3, 2), (47, 1), (3907, 1), (4679, 1), (6659, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3107536414091 : Nat.Prime 3107536414091 :=
  lucas_cert 3107536414091 2 [(2, 1), (5, 1), (19, 1), (53, 1), (2963, 1), (104149, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_258587887490577835937911249 : Nat.Prime 258587887490577835937911249 :=
  lucas_cert 258587887490577835937911249 11 [(2, 4), (3, 1), (7, 2), (607, 1), (6659, 1), (8753, 1), (3107536414091, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_3107536414091)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_39187379703317 : Nat.Prime 39187379703317 :=
  lucas_cert 39187379703317 3 [(2, 2), (13, 1), (17, 1), (127, 1), (6689, 1), (52183, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_55876481233 : Nat.Prime 55876481233 :=
  lucas_cert 55876481233 5 [(2, 4), (3, 1), (11, 1), (13, 1), (1217, 1), (6689, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1472181094095077 : Nat.Prime 1472181094095077 :=
  lucas_cert 1472181094095077 3 [(2, 2), (6691, 1), (111847, 1), (491797, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_838666123 : Nat.Prime 838666123 :=
  lucas_cert 838666123 7 [(2, 1), (3, 1), (7, 1), (19968241, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3354664493 : Nat.Prime 3354664493 :=
  lucas_cert 3354664493 2 [(2, 2), (838666123, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · norm_num
        · exact pr_838666123)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_266170952303177 : Nat.Prime 266170952303177 :=
  lucas_cert 266170952303177 3 [(2, 3), (1237, 1), (6719, 1), (4003099, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_84841248203069 : Nat.Prime 84841248203069 :=
  lucas_cert 84841248203069 10 [(2, 2), (7, 1), (17, 1), (137, 1), (227, 1), (853, 1), (6719, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2358164519537 : Nat.Prime 2358164519537 :=
  lucas_cert 2358164519537 3 [(2, 4), (7, 1), (6733, 1), (3127141, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_171852829 : Nat.Prime 171852829 :=
  lucas_cert 171852829 2 [(2, 2), (3, 1), (7, 1), (83, 1), (157, 2)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3243819465852577 : Nat.Prime 3243819465852577 :=
  lucas_cert 3243819465852577 5 [(2, 5), (3, 1), (13, 1), (23, 1), (6733, 1), (16784393, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3274879940243 : Nat.Prime 3274879940243 :=
  lucas_cert 3274879940243 2 [(2, 1), (19, 1), (17539, 1), (4913681, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_882514646296683641 : Nat.Prime 882514646296683641 :=
  lucas_cert 882514646296683641 3 [(2, 3), (5, 1), (6737, 1), (3274879940243, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_3274879940243)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2404440473009 : Nat.Prime 2404440473009 :=
  lucas_cert 2404440473009 3 [(2, 4), (7, 1), (6779, 1), (3166871, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_6415999465613 : Nat.Prime 6415999465613 :=
  lucas_cert 6415999465613 3 [(2, 2), (11, 2), (727, 1), (2689, 1), (6781, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_4944119641 : Nat.Prime 4944119641 :=
  lucas_cert 4944119641 13 [(2, 3), (3, 1), (5, 1), (6067, 1), (6791, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2066134072259 : Nat.Prime 2066134072259 :=
  lucas_cert 2066134072259 2 [(2, 1), (67, 1), (613, 1), (25153199, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3697384112720781163 : Nat.Prime 3697384112720781163 :=
  lucas_cert 3697384112720781163 2 [(2, 1), (3, 1), (101, 1), (2953, 1), (2066134072259, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_2066134072259)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_21073326958660064436252096509 : Nat.Prime 21073326958660064436252096509 :=
  lucas_cert 21073326958660064436252096509 3 [(2, 2), (6791, 1), (209819, 1), (3697384112720781163, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_3697384112720781163)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_60222061313 : Nat.Prime 60222061313 :=
  lucas_cert 60222061313 3 [(2, 8), (7, 1), (67, 1), (73, 1), (6871, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_18423980453 : Nat.Prime 18423980453 :=
  lucas_cert 18423980453 3 [(2, 2), (17, 1), (6907, 1), (39227, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_201715573 : Nat.Prime 201715573 :=
  lucas_cert 201715573 5 [(2, 2), (3, 1), (41, 1), (59, 1), (6949, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2599604041 : Nat.Prime 2599604041 :=
  lucas_cert 2599604041 7 [(2, 3), (3, 1), (5, 1), (11, 1), (283, 1), (6959, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_185686003 : Nat.Prime 185686003 :=
  lucas_cert 185686003 2 [(2, 1), (3, 2), (17, 1), (47, 1), (12911, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1338028599563 : Nat.Prime 1338028599563 :=
  lucas_cert 1338028599563 2 [(2, 1), (181, 1), (2477, 1), (1492213, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_79765242286463080253 : Nat.Prime 79765242286463080253 :=
  lucas_cert 79765242286463080253 3 [(2, 2), (2141, 1), (6961, 1), (1338028599563, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_1338028599563)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_16739304353 : Nat.Prime 16739304353 :=
  lucas_cert 16739304353 3 [(2, 5), (6967, 1), (75083, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_453533261 : Nat.Prime 453533261 :=
  lucas_cert 453533261 3 [(2, 2), (5, 1), (3253, 1), (6971, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_121713661 : Nat.Prime 121713661 :=
  lucas_cert 121713661 10 [(2, 2), (3, 2), (5, 1), (97, 1), (6971, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_250051226899049 : Nat.Prime 250051226899049 :=
  lucas_cert 250051226899049 3 [(2, 3), (17, 1), (61, 1), (7013, 1), (4297901, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_148718573 : Nat.Prime 148718573 :=
  lucas_cert 148718573 3 [(2, 2), (5297, 1), (7019, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_732608837 : Nat.Prime 732608837 :=
  lucas_cert 732608837 2 [(2, 2), (307, 1), (596587, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_23471946967013551661 : Nat.Prime 23471946967013551661 :=
  lucas_cert 23471946967013551661 3 [(2, 2), (5, 1), (7039, 1), (227581, 1), (732608837, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_732608837)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_314389218172457 : Nat.Prime 314389218172457 :=
  lucas_cert 314389218172457 3 [(2, 3), (7, 1), (2659, 1), (7039, 1), (299951, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_121607564977 : Nat.Prime 121607564977 :=
  lucas_cert 121607564977 13 [(2, 4), (3, 3), (7103, 1), (39631, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_60803782489 : Nat.Prime 60803782489 :=
  lucas_cert 60803782489 13 [(2, 3), (3, 3), (7103, 1), (39631, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_37841194921 : Nat.Prime 37841194921 :=
  lucas_cert 37841194921 7 [(2, 3), (3, 1), (5, 1), (2111, 1), (149381, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2497518864787 : Nat.Prime 2497518864787 :=
  lucas_cert 2497518864787 2 [(2, 1), (3, 1), (11, 1), (37841194921, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_37841194921)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_369632791988477 : Nat.Prime 369632791988477 :=
  lucas_cert 369632791988477 2 [(2, 2), (37, 1), (2497518864787, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact pr_2497518864787)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_415467258195048149 : Nat.Prime 415467258195048149 :=
  lucas_cert 415467258195048149 2 [(2, 2), (281, 1), (369632791988477, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact pr_369632791988477)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_30508453768649054921382533 : Nat.Prime 30508453768649054921382533 :=
  lucas_cert 30508453768649054921382533 3 [(2, 2), (2543, 1), (7219, 1), (415467258195048149, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_415467258195048149)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_174419092928329 : Nat.Prime 174419092928329 :=
  lucas_cert 174419092928329 11 [(2, 3), (3, 1), (4057, 1), (7229, 1), (247799, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_35886117313 : Nat.Prime 35886117313 :=
  lucas_cert 35886117313 11 [(2, 6), (3, 3), (71, 1), (367, 1), (797, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_5188414841113541 : Nat.Prime 5188414841113541 :=
  lucas_cert 5188414841113541 3 [(2, 2), (5, 1), (7229, 1), (35886117313, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_35886117313)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_664926029 : Nat.Prime 664926029 :=
  lucas_cert 664926029 3 [(2, 2), (13, 1), (41, 1), (43, 1), (7253, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_5560979561 : Nat.Prime 5560979561 :=
  lucas_cert 5560979561 3 [(2, 3), (5, 1), (23, 1), (827, 1), (7309, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1410807078341 : Nat.Prime 1410807078341 :=
  lucas_cert 1410807078341 3 [(2, 2), (5, 1), (11, 1), (41, 1), (7349, 1), (21283, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5231 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5231) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5231) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g151283652427421 : 151283652427421 ∈ P := S2 151283652427421 pr_151283652427421 (by norm_num) (hnz (by norm_num)) (R 151283652427421 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 151283652427421 g151283652427421 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5261 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5261) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5261) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2609287649 : 2609287649 ∈ P := S2 2609287649 pr_2609287649 (by norm_num) (hnz (by norm_num)) (R 2609287649 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2609287649 g2609287649 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5279 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5279) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5279) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6903985686461 : 6903985686461 ∈ P := S2 6903985686461 pr_6903985686461 (by norm_num) (hnz (by norm_num)) (R 6903985686461 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6903985686461 g6903985686461 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5303 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5303) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5303) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g279913553 : 279913553 ∈ P := S2 279913553 pr_279913553 (by norm_num) (hnz (by norm_num)) (R 279913553 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 279913553 g279913553 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5333 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5333) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5333) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g21116824117 : 21116824117 ∈ P := S2 21116824117 pr_21116824117 (by norm_num) (hnz (by norm_num)) (R 21116824117 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 21116824117 g21116824117 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5381 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5381) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5381) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g463905308369 : 463905308369 ∈ P := S2 463905308369 pr_463905308369 (by norm_num) (hnz (by norm_num)) (R 463905308369 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 463905308369 g463905308369 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5393 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5393) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5393) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g19046108655173 : 19046108655173 ∈ P := S2 19046108655173 pr_19046108655173 (by norm_num) (hnz (by norm_num)) (R 19046108655173 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g605526041 : 605526041 ∈ P := S2 605526041 pr_605526041 (by norm_num) (hnz (by norm_num)) (R 605526041 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 605526041 g605526041 19046108655173 g19046108655173 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5399 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5399) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5399) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3789467293484737 : 3789467293484737 ∈ P := S2 3789467293484737 pr_3789467293484737 (by norm_num) (hnz (by norm_num)) (R 3789467293484737 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g38656796809 : 38656796809 ∈ P := S2 38656796809 pr_38656796809 (by norm_num) (hnz (by norm_num)) (R 38656796809 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 653 (by norm_num) (by norm_num) (hnz (by norm_num)) 38656796809 g38656796809 3789467293484737 g3789467293484737 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5413 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5413) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5413) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1271821018304393189 : 1271821018304393189 ∈ P := S2 1271821018304393189 pr_1271821018304393189 (by norm_num) (hnz (by norm_num)) (R 1271821018304393189 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1271821018304393189 g1271821018304393189 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5419 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5419) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5419) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g47425202189 : 47425202189 ∈ P := S2 47425202189 pr_47425202189 (by norm_num) (hnz (by norm_num)) (R 47425202189 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 47425202189 g47425202189 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5437 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5437) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5437) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g508402997 : 508402997 ∈ P := S2 508402997 pr_508402997 (by norm_num) (hnz (by norm_num)) (R 508402997 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 508402997 g508402997 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5471 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5471) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5471) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g54224360820089 : 54224360820089 ∈ P := S2 54224360820089 pr_54224360820089 (by norm_num) (hnz (by norm_num)) (R 54224360820089 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 54224360820089 g54224360820089 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5479 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5479) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5479) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3121136589097 : 3121136589097 ∈ P := S2 3121136589097 pr_3121136589097 (by norm_num) (hnz (by norm_num)) (R 3121136589097 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g11466083 : 11466083 ∈ P := S1 11466083 (by norm_num) (by norm_num) (hnz (by norm_num)) 3121136589097 g3121136589097 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3121136589097 g3121136589097 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 11466083 g11466083 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5519 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5519) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5519) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4551144491420249 : 4551144491420249 ∈ P := S2 4551144491420249 pr_4551144491420249 (by norm_num) (hnz (by norm_num)) (R 4551144491420249 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g116804117 : 116804117 ∈ P := S2 116804117 pr_116804117 (by norm_num) (hnz (by norm_num)) (R 116804117 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 116804117 g116804117 4551144491420249 g4551144491420249 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5623 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5623) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5623) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1050752425245825313373 : 1050752425245825313373 ∈ P := S2 1050752425245825313373 pr_1050752425245825313373 (by norm_num) (hnz (by norm_num)) (R 1050752425245825313373 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g3272296280549 : 3272296280549 ∈ P := S2 3272296280549 pr_3272296280549 (by norm_num) (hnz (by norm_num)) (R 3272296280549 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3272296280549 g3272296280549 1050752425245825313373 g1050752425245825313373 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5641 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5641) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5641) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g19151850308453700245321 : 19151850308453700245321 ∈ P := S2 19151850308453700245321 pr_19151850308453700245321 (by norm_num) (hnz (by norm_num)) (R 19151850308453700245321 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g77800673 : 77800673 ∈ P := S2 77800673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 77800673 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 77800673 g77800673 19151850308453700245321 g19151850308453700245321 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5647 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5647) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5647) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g981943277201 : 981943277201 ∈ P := S2 981943277201 pr_981943277201 (by norm_num) (hnz (by norm_num)) (R 981943277201 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 981943277201 g981943277201 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5689 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5689) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5689) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6198513234437 : 6198513234437 ∈ P := S2 6198513234437 pr_6198513234437 (by norm_num) (hnz (by norm_num)) (R 6198513234437 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g240803993 : 240803993 ∈ P := S2 240803993 pr_240803993 (by norm_num) (hnz (by norm_num)) (R 240803993 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 240803993 g240803993 6198513234437 g6198513234437 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5741 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5741) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5741) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g102703502366577930855865901417 : 102703502366577930855865901417 ∈ P := S2 102703502366577930855865901417 pr_102703502366577930855865901417 (by norm_num) (hnz (by norm_num)) (R 102703502366577930855865901417 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 102703502366577930855865901417 g102703502366577930855865901417 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5801 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5801) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5801) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g37979939794245101 : 37979939794245101 ∈ P := S2 37979939794245101 pr_37979939794245101 (by norm_num) (hnz (by norm_num)) (R 37979939794245101 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 37979939794245101 g37979939794245101 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5813 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5813) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5813) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g32749232327305564883149 : 32749232327305564883149 ∈ P := S2 32749232327305564883149 pr_32749232327305564883149 (by norm_num) (hnz (by norm_num)) (R 32749232327305564883149 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 32749232327305564883149 g32749232327305564883149 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g372137545340303432276337830141 : 372137545340303432276337830141 ∈ P := S2 372137545340303432276337830141 pr_372137545340303432276337830141 (by norm_num) (hnz (by norm_num)) (R 372137545340303432276337830141 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 372137545340303432276337830141 g372137545340303432276337830141 13 g13 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5827 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5827) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5827) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g9315632614949 : 9315632614949 ∈ P := S2 9315632614949 pr_9315632614949 (by norm_num) (hnz (by norm_num)) (R 9315632614949 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9315632614949 g9315632614949 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5867 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5867) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5867) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g503083517 : 503083517 ∈ P := S2 503083517 pr_503083517 (by norm_num) (hnz (by norm_num)) (R 503083517 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g464220509 : 464220509 ∈ P := S2 464220509 pr_464220509 (by norm_num) (hnz (by norm_num)) (R 464220509 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 464220509 g464220509 503083517 g503083517 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5903 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5903) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5903) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g13900165634821 : 13900165634821 ∈ P := S2 13900165634821 pr_13900165634821 (by norm_num) (hnz (by norm_num)) (R 13900165634821 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 13900165634821 g13900165634821 313 g313 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5981 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5981) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5981) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6253829297 : 6253829297 ∈ P := S2 6253829297 pr_6253829297 (by norm_num) (hnz (by norm_num)) (R 6253829297 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6253829297 g6253829297 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q5987 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 5987) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 5987) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g184327757 : 184327757 ∈ P := S2 184327757 pr_184327757 (by norm_num) (hnz (by norm_num)) (R 184327757 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 184327757 g184327757 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6011 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6011) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6011) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g578411391017008061 : 578411391017008061 ∈ P := S2 578411391017008061 pr_578411391017008061 (by norm_num) (hnz (by norm_num)) (R 578411391017008061 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 578411391017008061 g578411391017008061 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6067 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6067) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6067) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g150399106556823905814957653 : 150399106556823905814957653 ∈ P := S2 150399106556823905814957653 pr_150399106556823905814957653 (by norm_num) (hnz (by norm_num)) (R 150399106556823905814957653 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 150399106556823905814957653 g150399106556823905814957653 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6163 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6163) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6163) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g49301421379574629 : 49301421379574629 ∈ P := S2 49301421379574629 pr_49301421379574629 (by norm_num) (hnz (by norm_num)) (R 49301421379574629 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 49301421379574629 g49301421379574629 313 g313 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6173 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6173) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6173) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g229075345243794231602040113 : 229075345243794231602040113 ∈ P := S2 229075345243794231602040113 pr_229075345243794231602040113 (by norm_num) (hnz (by norm_num)) (R 229075345243794231602040113 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 229075345243794231602040113 g229075345243794231602040113 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6199 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6199) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6199) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g14042154970011062009237137 : 14042154970011062009237137 ∈ P := S2 14042154970011062009237137 pr_14042154970011062009237137 (by norm_num) (hnz (by norm_num)) (R 14042154970011062009237137 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g11721331360610235400031 : 11721331360610235400031 ∈ P := S1 11721331360610235400031 pr_11721331360610235400031 (by norm_num) (hnz (by norm_num)) 14042154970011062009237137 g14042154970011062009237137 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11721331360610235400031 g11721331360610235400031 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6211 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6211) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6211) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g342201257 : 342201257 ∈ P := S2 342201257 pr_342201257 (by norm_num) (hnz (by norm_num)) (R 342201257 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 342201257 g342201257 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6217 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6217) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6217) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1869377297 : 1869377297 ∈ P := S2 1869377297 pr_1869377297 (by norm_num) (hnz (by norm_num)) (R 1869377297 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g139534349 : 139534349 ∈ P := S2 139534349 pr_139534349 (by norm_num) (hnz (by norm_num)) (R 139534349 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 139534349 g139534349 1869377297 g1869377297 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6221 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6221) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6221) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g151667981 : 151667981 ∈ P := S2 151667981 pr_151667981 (by norm_num) (hnz (by norm_num)) (R 151667981 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 151667981 g151667981 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6263 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6263) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6263) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1453369547377133 : 1453369547377133 ∈ P := S2 1453369547377133 pr_1453369547377133 (by norm_num) (hnz (by norm_num)) (R 1453369547377133 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1453369547377133 g1453369547377133 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6269 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6269) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6269) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g835106029 : 835106029 ∈ P := S2 835106029 pr_835106029 (by norm_num) (hnz (by norm_num)) (R 835106029 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g7591873 : 7591873 ∈ P := S1 7591873 (by norm_num) (by norm_num) (hnz (by norm_num)) 835106029 g835106029 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g3795937 : 3795937 ∈ P := S1 3795937 (by norm_num) (by norm_num) (hnz (by norm_num)) 7591873 g7591873 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g1897969 : 1897969 ∈ P := S1 1897969 (by norm_num) (by norm_num) (hnz (by norm_num)) 3795937 g3795937 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g189797 : 189797 ∈ P := S1 189797 (by norm_num) (by norm_num) (hnz (by norm_num)) 1897969 g1897969 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 835106029 g835106029 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 189797 g189797 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6287 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6287) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6287) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10355735576972769698961101 : 10355735576972769698961101 ∈ P := S2 10355735576972769698961101 pr_10355735576972769698961101 (by norm_num) (hnz (by norm_num)) (R 10355735576972769698961101 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g11418057852564677837 : 11418057852564677837 ∈ P := S2 11418057852564677837 pr_11418057852564677837 (by norm_num) (hnz (by norm_num)) (R 11418057852564677837 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11418057852564677837 g11418057852564677837 10355735576972769698961101 g10355735576972769698961101 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6299 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6299) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6299) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g55914816401368222339553488877 : 55914816401368222339553488877 ∈ P := S2 55914816401368222339553488877 pr_55914816401368222339553488877 (by norm_num) (hnz (by norm_num)) (R 55914816401368222339553488877 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 55914816401368222339553488877 g55914816401368222339553488877 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 55914816401368222339553488877 g55914816401368222339553488877 11 g11 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6301 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6301) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6301) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g442712383956032981037601456457 : 442712383956032981037601456457 ∈ P := S2 442712383956032981037601456457 pr_442712383956032981037601456457 (by norm_num) (hnz (by norm_num)) (R 442712383956032981037601456457 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 442712383956032981037601456457 g442712383956032981037601456457 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6311 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6311) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6311) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g464400034289 : 464400034289 ∈ P := S2 464400034289 pr_464400034289 (by norm_num) (hnz (by norm_num)) (R 464400034289 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 464400034289 g464400034289 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6323 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6323) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6323) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1205908274481483509 : 1205908274481483509 ∈ P := S2 1205908274481483509 pr_1205908274481483509 (by norm_num) (hnz (by norm_num)) (R 1205908274481483509 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1205908274481483509 g1205908274481483509 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6353 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6353) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6353) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g80403569 : 80403569 ∈ P := S2 80403569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 80403569 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 80403569 g80403569 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6373 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6373) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6373) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g43565394637 : 43565394637 ∈ P := S2 43565394637 pr_43565394637 (by norm_num) (hnz (by norm_num)) (R 43565394637 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g153409 : 153409 ∈ P := S1 153409 (by norm_num) (by norm_num) (hnz (by norm_num)) 43565394637 g43565394637 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 153409 g153409 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6397 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6397) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6397) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g25589 : 25589 ∈ P := S2 25589 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25589 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g853 : 853 ∈ P := S1 853 (by norm_num) (by norm_num) (hnz (by norm_num)) 25589 g25589 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g2948889061 : 2948889061 ∈ P := S2 2948889061 pr_2948889061 (by norm_num) (hnz (by norm_num)) (R 2948889061 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2948889061 g2948889061 853 g853 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6421 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6421) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6421) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g93748259589561749 : 93748259589561749 ∈ P := S2 93748259589561749 pr_93748259589561749 (by norm_num) (hnz (by norm_num)) (R 93748259589561749 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g130470799 : 130470799 ∈ P := S1 130470799 pr_130470799 (by norm_num) (hnz (by norm_num)) 93748259589561749 g93748259589561749 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have b0 : (∅ : Finset ℕ) ⊆ P ∧ 5 ^ 1 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
    ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact R _ (Nat.dvd_of_mod_eq_zero (by decide +kernel))⟩
  have b1 := bud5_cons b0 g93748259589561749 (by simp) (show 5 ^ 3 ∣ 93748259589561749 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have b2 := bud5_cons b1 g130470799 (by simp) (show 5 ^ 2 ∣ 130470799 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact budget_kernel5 hP h5 E b2.1 ((pow_dvd_pow 5 (by norm_num : 5 ≤ 6)).trans b2.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6469 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6469) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6469) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g653420753 : 653420753 ∈ P := S2 653420753 pr_653420753 (by norm_num) (hnz (by norm_num)) (R 653420753 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 653420753 g653420753 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6529 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6529) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6529) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g29197747262149436573530849 : 29197747262149436573530849 ∈ P := S2 29197747262149436573530849 pr_29197747262149436573530849 (by norm_num) (hnz (by norm_num)) (R 29197747262149436573530849 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 29197747262149436573530849 g29197747262149436573530849 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g578729 : 578729 ∈ P := S1 578729 (by norm_num) (by norm_num) (hnz (by norm_num)) 29197747262149436573530849 g29197747262149436573530849 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have b0 : (∅ : Finset ℕ) ⊆ P ∧ 5 ^ 1 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
    ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact R _ (Nat.dvd_of_mod_eq_zero (by decide +kernel))⟩
  have b1 := bud5_cons b0 g29197747262149436573530849 (by simp) (show 5 ^ 2 ∣ 29197747262149436573530849 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have b2 := bud5_cons b1 g19 (by simp) (show 5 ^ 1 ∣ 19 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have b3 := bud5_cons b2 g578729 (by simp) (show 5 ^ 1 ∣ 578729 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact budget_kernel5 hP h5 E b3.1 ((pow_dvd_pow 5 (by norm_num : 5 ≤ 5)).trans b3.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6551 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6551) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6551) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g91914860333449855758761 : 91914860333449855758761 ∈ P := S2 91914860333449855758761 pr_91914860333449855758761 (by norm_num) (hnz (by norm_num)) (R 91914860333449855758761 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 91914860333449855758761 g91914860333449855758761 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6553 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6553) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6553) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1140224858182693 : 1140224858182693 ∈ P := S2 1140224858182693 pr_1140224858182693 (by norm_num) (hnz (by norm_num)) (R 1140224858182693 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g20477 : 20477 ∈ P := S1 20477 (by norm_num) (by norm_num) (hnz (by norm_num)) 1140224858182693 g1140224858182693 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g350464152806673692141440733 : 350464152806673692141440733 ∈ P := S2 350464152806673692141440733 pr_350464152806673692141440733 (by norm_num) (hnz (by norm_num)) (R 350464152806673692141440733 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 350464152806673692141440733 g350464152806673692141440733 20477 g20477 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6563 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6563) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6563) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g470504690902248160231078657 : 470504690902248160231078657 ∈ P := S2 470504690902248160231078657 pr_470504690902248160231078657 (by norm_num) (hnz (by norm_num)) (R 470504690902248160231078657 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g4871 : 4871 ∈ P := S1 4871 (by norm_num) (by norm_num) (hnz (by norm_num)) 470504690902248160231078657 g470504690902248160231078657 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g50672240449 : 50672240449 ∈ P := S2 50672240449 pr_50672240449 (by norm_num) (hnz (by norm_num)) (R 50672240449 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 50672240449 g50672240449 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 4871 g4871 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6569 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6569) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6569) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g51397005701310387389 : 51397005701310387389 ∈ P := S2 51397005701310387389 pr_51397005701310387389 (by norm_num) (hnz (by norm_num)) (R 51397005701310387389 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 51397005701310387389 g51397005701310387389 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6581 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6581) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6581) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g52960042168072374689 : 52960042168072374689 ∈ P := S2 52960042168072374689 pr_52960042168072374689 (by norm_num) (hnz (by norm_num)) (R 52960042168072374689 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 52960042168072374689 g52960042168072374689 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6619 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6619) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6619) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2326845242656768470101 : 2326845242656768470101 ∈ P := S2 2326845242656768470101 pr_2326845242656768470101 (by norm_num) (hnz (by norm_num)) (R 2326845242656768470101 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2326845242656768470101 g2326845242656768470101 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6659 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6659) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6659) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g411941765229769 : 411941765229769 ∈ P := S2 411941765229769 pr_411941765229769 (by norm_num) (hnz (by norm_num)) (R 411941765229769 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g258587887490577835937911249 : 258587887490577835937911249 ∈ P := S2 258587887490577835937911249 pr_258587887490577835937911249 (by norm_num) (hnz (by norm_num)) (R 258587887490577835937911249 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have b0 : (∅ : Finset ℕ) ⊆ P ∧ 5 ^ 1 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
    ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact R _ (Nat.dvd_of_mod_eq_zero (by decide +kernel))⟩
  have b1 := bud5_cons b0 g411941765229769 (by simp) (show 5 ^ 1 ∣ 411941765229769 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have b2 := bud5_cons b1 g258587887490577835937911249 (by simp) (show 5 ^ 4 ∣ 258587887490577835937911249 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact budget_kernel5 hP h5 E b2.1 ((pow_dvd_pow 5 (by norm_num : 5 ≤ 6)).trans b2.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6689 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6689) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6689) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g39187379703317 : 39187379703317 ∈ P := S2 39187379703317 pr_39187379703317 (by norm_num) (hnz (by norm_num)) (R 39187379703317 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g55876481233 : 55876481233 ∈ P := S2 55876481233 pr_55876481233 (by norm_num) (hnz (by norm_num)) (R 55876481233 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 55876481233 g55876481233 39187379703317 g39187379703317 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6691 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6691) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6691) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1472181094095077 : 1472181094095077 ∈ P := S2 1472181094095077 pr_1472181094095077 (by norm_num) (hnz (by norm_num)) (R 1472181094095077 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g3354664493 : 3354664493 ∈ P := S1 3354664493 pr_3354664493 (by norm_num) (hnz (by norm_num)) 1472181094095077 g1472181094095077 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1472181094095077 g1472181094095077 3354664493 g3354664493 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6719 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6719) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6719) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g266170952303177 : 266170952303177 ∈ P := S2 266170952303177 pr_266170952303177 (by norm_num) (hnz (by norm_num)) (R 266170952303177 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g84841248203069 : 84841248203069 ∈ P := S2 84841248203069 pr_84841248203069 (by norm_num) (hnz (by norm_num)) (R 84841248203069 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 84841248203069 g84841248203069 266170952303177 g266170952303177 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6733 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6733) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6733) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2358164519537 : 2358164519537 ∈ P := S2 2358164519537 pr_2358164519537 (by norm_num) (hnz (by norm_num)) (R 2358164519537 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g171852829 : 171852829 ∈ P := S1 171852829 pr_171852829 (by norm_num) (hnz (by norm_num)) 2358164519537 g2358164519537 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g3243819465852577 : 3243819465852577 ∈ P := S2 3243819465852577 pr_3243819465852577 (by norm_num) (hnz (by norm_num)) (R 3243819465852577 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 3243819465852577 g3243819465852577 171852829 g171852829 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6737 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6737) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6737) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g882514646296683641 : 882514646296683641 ∈ P := S2 882514646296683641 pr_882514646296683641 (by norm_num) (hnz (by norm_num)) (R 882514646296683641 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 882514646296683641 g882514646296683641 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6779 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6779) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6779) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2404440473009 : 2404440473009 ∈ P := S2 2404440473009 pr_2404440473009 (by norm_num) (hnz (by norm_num)) (R 2404440473009 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 2404440473009 g2404440473009 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6781 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6781) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6781) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6415999465613 : 6415999465613 ∈ P := S2 6415999465613 pr_6415999465613 (by norm_num) (hnz (by norm_num)) (R 6415999465613 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 6415999465613 g6415999465613 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6791 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6791) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6791) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4944119641 : 4944119641 ∈ P := S2 4944119641 pr_4944119641 (by norm_num) (hnz (by norm_num)) (R 4944119641 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 4944119641 g4944119641 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g21073326958660064436252096509 : 21073326958660064436252096509 ∈ P := S2 21073326958660064436252096509 pr_21073326958660064436252096509 (by norm_num) (hnz (by norm_num)) (R 21073326958660064436252096509 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 21073326958660064436252096509 g21073326958660064436252096509 11 g11 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6871 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6871) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6871) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g60222061313 : 60222061313 ∈ P := S2 60222061313 pr_60222061313 (by norm_num) (hnz (by norm_num)) (R 60222061313 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 60222061313 g60222061313 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6907 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6907) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6907) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g18423980453 : 18423980453 ∈ P := S2 18423980453 pr_18423980453 (by norm_num) (hnz (by norm_num)) (R 18423980453 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 18423980453 g18423980453 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 18423980453 g18423980453 11 g11 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6949 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6949) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6949) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g201715573 : 201715573 ∈ P := S2 201715573 pr_201715573 (by norm_num) (hnz (by norm_num)) (R 201715573 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 201715573 g201715573 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6959 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6959) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6959) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2599604041 : 2599604041 ∈ P := S2 2599604041 pr_2599604041 (by norm_num) (hnz (by norm_num)) (R 2599604041 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g185686003 : 185686003 ∈ P := S1 185686003 pr_185686003 (by norm_num) (hnz (by norm_num)) 2599604041 g2599604041 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2599604041 g2599604041 185686003 g185686003 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6961 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6961) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6961) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g79765242286463080253 : 79765242286463080253 ∈ P := S2 79765242286463080253 pr_79765242286463080253 (by norm_num) (hnz (by norm_num)) (R 79765242286463080253 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 79765242286463080253 g79765242286463080253 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6967 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6967) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6967) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g16739304353 : 16739304353 ∈ P := S2 16739304353 pr_16739304353 (by norm_num) (hnz (by norm_num)) (R 16739304353 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 16739304353 g16739304353 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q6971 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 6971) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 6971) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g453533261 : 453533261 ∈ P := S2 453533261 pr_453533261 (by norm_num) (hnz (by norm_num)) (R 453533261 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g121713661 : 121713661 ∈ P := S2 121713661 pr_121713661 (by norm_num) (hnz (by norm_num)) (R 121713661 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 121713661 g121713661 453533261 g453533261 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q7013 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7013) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 7013) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g250051226899049 : 250051226899049 ∈ P := S2 250051226899049 pr_250051226899049 (by norm_num) (hnz (by norm_num)) (R 250051226899049 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 250051226899049 g250051226899049 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q7019 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7019) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 7019) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g148718573 : 148718573 ∈ P := S2 148718573 pr_148718573 (by norm_num) (hnz (by norm_num)) (R 148718573 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 148718573 g148718573 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q7039 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7039) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 7039) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g23471946967013551661 : 23471946967013551661 ∈ P := S2 23471946967013551661 pr_23471946967013551661 (by norm_num) (hnz (by norm_num)) (R 23471946967013551661 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g314389218172457 : 314389218172457 ∈ P := S2 314389218172457 pr_314389218172457 (by norm_num) (hnz (by norm_num)) (R 314389218172457 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 314389218172457 g314389218172457 23471946967013551661 g23471946967013551661 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q7103 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7103) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 7103) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g121607564977 : 121607564977 ∈ P := S2 121607564977 pr_121607564977 (by norm_num) (hnz (by norm_num)) (R 121607564977 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g60803782489 : 60803782489 ∈ P := S1 60803782489 pr_60803782489 (by norm_num) (hnz (by norm_num)) 121607564977 g121607564977 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g10531 : 10531 ∈ P := S1 10531 (by norm_num) (by norm_num) (hnz (by norm_num)) 60803782489 g60803782489 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g2633 : 2633 ∈ P := S1 2633 (by norm_num) (by norm_num) (hnz (by norm_num)) 10531 g10531 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 60803782489 g60803782489 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 2633 g2633 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q7219 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7219) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 7219) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g30508453768649054921382533 : 30508453768649054921382533 ∈ P := S2 30508453768649054921382533 pr_30508453768649054921382533 (by norm_num) (hnz (by norm_num)) (R 30508453768649054921382533 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 30508453768649054921382533 g30508453768649054921382533 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q7229 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7229) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 7229) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g174419092928329 : 174419092928329 ∈ P := S2 174419092928329 pr_174419092928329 (by norm_num) (hnz (by norm_num)) (R 174419092928329 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 174419092928329 g174419092928329 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g5188414841113541 : 5188414841113541 ∈ P := S2 5188414841113541 pr_5188414841113541 (by norm_num) (hnz (by norm_num)) (R 5188414841113541 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5188414841113541 g5188414841113541 47 g47 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q7253 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7253) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 7253) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g664926029 : 664926029 ∈ P := S2 664926029 pr_664926029 (by norm_num) (hnz (by norm_num)) (R 664926029 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 664926029 g664926029 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q7309 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7309) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 7309) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5560979561 : 5560979561 ∈ P := S2 5560979561 pr_5560979561 (by norm_num) (hnz (by norm_num)) (R 5560979561 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5560979561 g5560979561 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q7349 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7349) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 7349) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1410807078341 : 1410807078341 ∈ P := S2 1410807078341 pr_1410807078341 (by norm_num) (hnz (by norm_num)) (R 1410807078341 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1410807078341 g1410807078341 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

theorem gbc_0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([5231, 5261, 5279, 5303, 5333, 5381, 5393, 5399, 5413, 5419, 5437, 5471] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q5231 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q5261 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q5279 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q5303 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q5333 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q5381 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q5393 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q5399 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q5413 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q5419 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q5437 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q5471 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([5479, 5519, 5623, 5641, 5647, 5689, 5741, 5801, 5813, 5827, 5867, 5903] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q5479 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q5519 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q5623 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q5641 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q5647 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q5689 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q5741 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q5801 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q5813 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q5827 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q5867 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q5903 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([5981, 5987, 6011, 6067, 6163, 6173, 6199, 6211, 6217, 6221, 6263, 6269] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q5981 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q5987 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6011 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6067 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6163 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6173 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6199 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6211 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6217 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6221 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6263 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6269 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([6287, 6299, 6301, 6311, 6323, 6353, 6373, 6397, 6421, 6469, 6529, 6551] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q6287 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6299 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6301 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6311 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6323 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6353 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6373 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6397 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6421 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6469 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6529 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6551 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([6553, 6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q6553 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6563 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6569 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6581 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6619 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6659 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6689 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6691 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6719 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6733 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6737 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6779 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([6781, 6791, 6871, 6907, 6949, 6959, 6961, 6967, 6971, 7013, 7019, 7039] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q6781 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6791 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6871 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6907 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6949 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6959 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6961 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6967 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q6971 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q7013 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q7019 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q7039 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([7103, 7219, 7229, 7253, 7309, 7349] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q7103 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q7219 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q7229 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q7253 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q7309 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q7349 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gb_killS {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([5231, 5261, 5279, 5303, 5333, 5381, 5393, 5399, 5413, 5419, 5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5741, 5801, 5813, 5827, 5867, 5903, 5981, 5987, 6011, 6067, 6163, 6173, 6199, 6211, 6217, 6221, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6397, 6421, 6469, 6529, 6551, 6553, 6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6871, 6907, 6949, 6959, 6961, 6967, 6971, 7013, 7019, 7039, 7103, 7219, 7229, 7253, 7309, 7349] : List ℕ)) (hqa : q ∣ m) : False := by
  have hs' : q ∈ ([5231, 5261, 5279, 5303, 5333, 5381, 5393, 5399, 5413, 5419, 5437, 5471] : List ℕ) ++ ([5479, 5519, 5623, 5641, 5647, 5689, 5741, 5801, 5813, 5827, 5867, 5903] : List ℕ) ++ ([5981, 5987, 6011, 6067, 6163, 6173, 6199, 6211, 6217, 6221, 6263, 6269] : List ℕ) ++ ([6287, 6299, 6301, 6311, 6323, 6353, 6373, 6397, 6421, 6469, 6529, 6551] : List ℕ) ++ ([6553, 6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779] : List ℕ) ++ ([6781, 6791, 6871, 6907, 6949, 6959, 6961, 6967, 6971, 7013, 7019, 7039] : List ℕ) ++ ([7103, 7219, 7229, 7253, 7309, 7349] : List ℕ) := hs
  simp only [List.mem_append] at hs'
  rcases hs' with (((((c0 | c1) | c2) | c3) | c4) | c5) | c6
  · exact gbc_0 hP hzP E hpar q c0 hqa
  · exact gbc_1 hP hzP E hpar q c1 hqa
  · exact gbc_2 hP hzP E hpar q c2 hqa
  · exact gbc_3 hP hzP E hpar q c3 hqa
  · exact gbc_4 hP hzP E hpar q c4 hqa
  · exact gbc_5 hP hzP E hpar q c5 hqa
  · exact gbc_6 hP hzP E hpar q c6 hqa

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

theorem gb_v0 : (List.range' 5201 400).all (fun k => (List.range' 2 82).any (fun f => k % f == 0) ||
    ([5209, 5227, 5233, 5237, 5273, 5281, 5297, 5309, 5323, 5347, 5351, 5387, 5407, 5417, 5431, 5441, 5443, 5449, 5477, 5483, 5501, 5503, 5507, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5639, 5651, 5653, 5657, 5659, 5669, 5683, 5693, 5701, 5711, 5717, 5737, 5743, 5749, 5779, 5783, 5791, 5807, 5821, 5839, 5843, 5849, 5851, 5857, 5861, 5869, 5879, 5881, 5897, 5923, 5927, 5939, 5953, 6007, 6029, 6037, 6043, 6047, 6053, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6197, 6203, 6229, 6247, 6257, 6271, 6277, 6317, 6329, 6337, 6343, 6359, 6361, 6367, 6379, 6389, 6427, 6449, 6451, 6473, 6481, 6491, 6521, 6547, 6571, 6577, 6599, 6607, 6637, 6653, 6661, 6673, 6679, 6701, 6703, 6709, 6761, 6763, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6883, 6899, 6911, 6917, 6947, 6977, 6983, 6991, 6997, 7001, 7027, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7237, 7243, 7247, 7283, 7297, 7307, 7321, 7331, 7333, 7351, 7369, 7393] : List ℕ).elem k || ([5231, 5261, 5279, 5303, 5333, 5381, 5393, 5399, 5413, 5419, 5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5741, 5801, 5813, 5827, 5867, 5903, 5981, 5987, 6011, 6067, 6163, 6173, 6199, 6211, 6217, 6221, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6397, 6421, 6469, 6529, 6551, 6553, 6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6871, 6907, 6949, 6959, 6961, 6967, 6971, 7013, 7019, 7039, 7103, 7219, 7229, 7253, 7309, 7349] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v1 : (List.range' 5601 400).all (fun k => (List.range' 2 82).any (fun f => k % f == 0) ||
    ([5209, 5227, 5233, 5237, 5273, 5281, 5297, 5309, 5323, 5347, 5351, 5387, 5407, 5417, 5431, 5441, 5443, 5449, 5477, 5483, 5501, 5503, 5507, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5639, 5651, 5653, 5657, 5659, 5669, 5683, 5693, 5701, 5711, 5717, 5737, 5743, 5749, 5779, 5783, 5791, 5807, 5821, 5839, 5843, 5849, 5851, 5857, 5861, 5869, 5879, 5881, 5897, 5923, 5927, 5939, 5953, 6007, 6029, 6037, 6043, 6047, 6053, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6197, 6203, 6229, 6247, 6257, 6271, 6277, 6317, 6329, 6337, 6343, 6359, 6361, 6367, 6379, 6389, 6427, 6449, 6451, 6473, 6481, 6491, 6521, 6547, 6571, 6577, 6599, 6607, 6637, 6653, 6661, 6673, 6679, 6701, 6703, 6709, 6761, 6763, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6883, 6899, 6911, 6917, 6947, 6977, 6983, 6991, 6997, 7001, 7027, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7237, 7243, 7247, 7283, 7297, 7307, 7321, 7331, 7333, 7351, 7369, 7393] : List ℕ).elem k || ([5231, 5261, 5279, 5303, 5333, 5381, 5393, 5399, 5413, 5419, 5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5741, 5801, 5813, 5827, 5867, 5903, 5981, 5987, 6011, 6067, 6163, 6173, 6199, 6211, 6217, 6221, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6397, 6421, 6469, 6529, 6551, 6553, 6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6871, 6907, 6949, 6959, 6961, 6967, 6971, 7013, 7019, 7039, 7103, 7219, 7229, 7253, 7309, 7349] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v2 : (List.range' 6001 400).all (fun k => (List.range' 2 82).any (fun f => k % f == 0) ||
    ([5209, 5227, 5233, 5237, 5273, 5281, 5297, 5309, 5323, 5347, 5351, 5387, 5407, 5417, 5431, 5441, 5443, 5449, 5477, 5483, 5501, 5503, 5507, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5639, 5651, 5653, 5657, 5659, 5669, 5683, 5693, 5701, 5711, 5717, 5737, 5743, 5749, 5779, 5783, 5791, 5807, 5821, 5839, 5843, 5849, 5851, 5857, 5861, 5869, 5879, 5881, 5897, 5923, 5927, 5939, 5953, 6007, 6029, 6037, 6043, 6047, 6053, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6197, 6203, 6229, 6247, 6257, 6271, 6277, 6317, 6329, 6337, 6343, 6359, 6361, 6367, 6379, 6389, 6427, 6449, 6451, 6473, 6481, 6491, 6521, 6547, 6571, 6577, 6599, 6607, 6637, 6653, 6661, 6673, 6679, 6701, 6703, 6709, 6761, 6763, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6883, 6899, 6911, 6917, 6947, 6977, 6983, 6991, 6997, 7001, 7027, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7237, 7243, 7247, 7283, 7297, 7307, 7321, 7331, 7333, 7351, 7369, 7393] : List ℕ).elem k || ([5231, 5261, 5279, 5303, 5333, 5381, 5393, 5399, 5413, 5419, 5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5741, 5801, 5813, 5827, 5867, 5903, 5981, 5987, 6011, 6067, 6163, 6173, 6199, 6211, 6217, 6221, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6397, 6421, 6469, 6529, 6551, 6553, 6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6871, 6907, 6949, 6959, 6961, 6967, 6971, 7013, 7019, 7039, 7103, 7219, 7229, 7253, 7309, 7349] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v3 : (List.range' 6401 400).all (fun k => (List.range' 2 82).any (fun f => k % f == 0) ||
    ([5209, 5227, 5233, 5237, 5273, 5281, 5297, 5309, 5323, 5347, 5351, 5387, 5407, 5417, 5431, 5441, 5443, 5449, 5477, 5483, 5501, 5503, 5507, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5639, 5651, 5653, 5657, 5659, 5669, 5683, 5693, 5701, 5711, 5717, 5737, 5743, 5749, 5779, 5783, 5791, 5807, 5821, 5839, 5843, 5849, 5851, 5857, 5861, 5869, 5879, 5881, 5897, 5923, 5927, 5939, 5953, 6007, 6029, 6037, 6043, 6047, 6053, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6197, 6203, 6229, 6247, 6257, 6271, 6277, 6317, 6329, 6337, 6343, 6359, 6361, 6367, 6379, 6389, 6427, 6449, 6451, 6473, 6481, 6491, 6521, 6547, 6571, 6577, 6599, 6607, 6637, 6653, 6661, 6673, 6679, 6701, 6703, 6709, 6761, 6763, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6883, 6899, 6911, 6917, 6947, 6977, 6983, 6991, 6997, 7001, 7027, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7237, 7243, 7247, 7283, 7297, 7307, 7321, 7331, 7333, 7351, 7369, 7393] : List ℕ).elem k || ([5231, 5261, 5279, 5303, 5333, 5381, 5393, 5399, 5413, 5419, 5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5741, 5801, 5813, 5827, 5867, 5903, 5981, 5987, 6011, 6067, 6163, 6173, 6199, 6211, 6217, 6221, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6397, 6421, 6469, 6529, 6551, 6553, 6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6871, 6907, 6949, 6959, 6961, 6967, 6971, 7013, 7019, 7039, 7103, 7219, 7229, 7253, 7309, 7349] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v4 : (List.range' 6801 400).all (fun k => (List.range' 2 82).any (fun f => k % f == 0) ||
    ([5209, 5227, 5233, 5237, 5273, 5281, 5297, 5309, 5323, 5347, 5351, 5387, 5407, 5417, 5431, 5441, 5443, 5449, 5477, 5483, 5501, 5503, 5507, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5639, 5651, 5653, 5657, 5659, 5669, 5683, 5693, 5701, 5711, 5717, 5737, 5743, 5749, 5779, 5783, 5791, 5807, 5821, 5839, 5843, 5849, 5851, 5857, 5861, 5869, 5879, 5881, 5897, 5923, 5927, 5939, 5953, 6007, 6029, 6037, 6043, 6047, 6053, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6197, 6203, 6229, 6247, 6257, 6271, 6277, 6317, 6329, 6337, 6343, 6359, 6361, 6367, 6379, 6389, 6427, 6449, 6451, 6473, 6481, 6491, 6521, 6547, 6571, 6577, 6599, 6607, 6637, 6653, 6661, 6673, 6679, 6701, 6703, 6709, 6761, 6763, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6883, 6899, 6911, 6917, 6947, 6977, 6983, 6991, 6997, 7001, 7027, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7237, 7243, 7247, 7283, 7297, 7307, 7321, 7331, 7333, 7351, 7369, 7393] : List ℕ).elem k || ([5231, 5261, 5279, 5303, 5333, 5381, 5393, 5399, 5413, 5419, 5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5741, 5801, 5813, 5827, 5867, 5903, 5981, 5987, 6011, 6067, 6163, 6173, 6199, 6211, 6217, 6221, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6397, 6421, 6469, 6529, 6551, 6553, 6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6871, 6907, 6949, 6959, 6961, 6967, 6971, 7013, 7019, 7039, 7103, 7219, 7229, 7253, 7309, 7349] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v5 : (List.range' 7201 200).all (fun k => (List.range' 2 82).any (fun f => k % f == 0) ||
    ([5209, 5227, 5233, 5237, 5273, 5281, 5297, 5309, 5323, 5347, 5351, 5387, 5407, 5417, 5431, 5441, 5443, 5449, 5477, 5483, 5501, 5503, 5507, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5639, 5651, 5653, 5657, 5659, 5669, 5683, 5693, 5701, 5711, 5717, 5737, 5743, 5749, 5779, 5783, 5791, 5807, 5821, 5839, 5843, 5849, 5851, 5857, 5861, 5869, 5879, 5881, 5897, 5923, 5927, 5939, 5953, 6007, 6029, 6037, 6043, 6047, 6053, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6197, 6203, 6229, 6247, 6257, 6271, 6277, 6317, 6329, 6337, 6343, 6359, 6361, 6367, 6379, 6389, 6427, 6449, 6451, 6473, 6481, 6491, 6521, 6547, 6571, 6577, 6599, 6607, 6637, 6653, 6661, 6673, 6679, 6701, 6703, 6709, 6761, 6763, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6883, 6899, 6911, 6917, 6947, 6977, 6983, 6991, 6997, 7001, 7027, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7237, 7243, 7247, 7283, 7297, 7307, 7321, 7331, 7333, 7351, 7369, 7393] : List ℕ).elem k || ([5231, 5261, 5279, 5303, 5333, 5381, 5393, 5399, 5413, 5419, 5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5741, 5801, 5813, 5827, 5867, 5903, 5981, 5987, 6011, 6067, 6163, 6173, 6199, 6211, 6217, 6221, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6397, 6421, 6469, 6529, 6551, 6553, 6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6871, 6907, 6949, 6959, 6961, 6967, 6971, 7013, 7019, 7039, 7103, 7219, 7229, 7253, 7309, 7349] : List ℕ).elem k) = true := by decide +kernel

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨A1 + A2, fun n h hiff he hpar x4 x5 x6 x7 x8 hgt => ?_⟩
  obtain ⟨hP, hzP, E⟩ := setup h hiff
  rw [he] at E
  have hcov : ∀ q, q.Prime → 5200 < q → q ≤ 7400 → q ∈ ([5209, 5227, 5233, 5237, 5273, 5281, 5297, 5309, 5323, 5347, 5351, 5387, 5407, 5417, 5431, 5441, 5443, 5449, 5477, 5483, 5501, 5503, 5507, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5639, 5651, 5653, 5657, 5659, 5669, 5683, 5693, 5701, 5711, 5717, 5737, 5743, 5749, 5779, 5783, 5791, 5807, 5821, 5839, 5843, 5849, 5851, 5857, 5861, 5869, 5879, 5881, 5897, 5923, 5927, 5939, 5953, 6007, 6029, 6037, 6043, 6047, 6053, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6197, 6203, 6229, 6247, 6257, 6271, 6277, 6317, 6329, 6337, 6343, 6359, 6361, 6367, 6379, 6389, 6427, 6449, 6451, 6473, 6481, 6491, 6521, 6547, 6571, 6577, 6599, 6607, 6637, 6653, 6661, 6673, 6679, 6701, 6703, 6709, 6761, 6763, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6883, 6899, 6911, 6917, 6947, 6977, 6983, 6991, 6997, 7001, 7027, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7237, 7243, 7247, 7283, 7297, 7307, 7321, 7331, 7333, 7351, 7369, 7393] : List ℕ) ∨ q ∈ ([5231, 5261, 5279, 5303, 5333, 5381, 5393, 5399, 5413, 5419, 5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5741, 5801, 5813, 5827, 5867, 5903, 5981, 5987, 6011, 6067, 6163, 6173, 6199, 6211, 6217, 6221, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6397, 6421, 6469, 6529, 6551, 6553, 6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6871, 6907, 6949, 6959, 6961, 6967, 6971, 7013, 7019, 7039, 7103, 7219, 7229, 7253, 7309, 7349] : List ℕ) := by
    intro q hq hlo hhi
    by_cases b0 : q < 5601
    · exact gb_cov gb_v0 q hq (by omega) (by omega) b0
    by_cases b1 : q < 6001
    · exact gb_cov gb_v1 q hq (by omega) (by omega) b1
    by_cases b2 : q < 6401
    · exact gb_cov gb_v2 q hq (by omega) (by omega) b2
    by_cases b3 : q < 6801
    · exact gb_cov gb_v3 q hq (by omega) (by omega) b3
    by_cases b4 : q < 7201
    · exact gb_cov gb_v4 q hq (by omega) (by omega) b4
    exact gb_cov gb_v5 q hq (by omega) (by omega) (by omega)
  have hK : ∀ q, q.Prime → 7 ≤ q → q ≤ 7400 → q ∉ ([5209, 5227, 5233, 5237, 5273, 5281, 5297, 5309, 5323, 5347, 5351, 5387, 5407, 5417, 5431, 5441, 5443, 5449, 5477, 5483, 5501, 5503, 5507, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5639, 5651, 5653, 5657, 5659, 5669, 5683, 5693, 5701, 5711, 5717, 5737, 5743, 5749, 5779, 5783, 5791, 5807, 5821, 5839, 5843, 5849, 5851, 5857, 5861, 5869, 5879, 5881, 5897, 5923, 5927, 5939, 5953, 6007, 6029, 6037, 6043, 6047, 6053, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6197, 6203, 6229, 6247, 6257, 6271, 6277, 6317, 6329, 6337, 6343, 6359, 6361, 6367, 6379, 6389, 6427, 6449, 6451, 6473, 6481, 6491, 6521, 6547, 6571, 6577, 6599, 6607, 6637, 6653, 6661, 6673, 6679, 6701, 6703, 6709, 6761, 6763, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6883, 6899, 6911, 6917, 6947, 6977, 6983, 6991, 6997, 7001, 7027, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7237, 7243, 7247, 7283, 7297, 7307, 7321, 7331, 7333, 7351, 7369, 7393] : List ℕ) → ¬ q ∣ padicValNat 2 n := by
    intro q hq h7 hY hR hqa
    by_cases hX : q ≤ 5200
    · exact hgt q hq h7 hX hqa
    · rcases hcov q hq (by omega) hY with hr | hk
      · exact hR hr
      · exact gb_killS hP hzP E hpar q hk hqa
  by_cases hy : ∃ q, q.Prime ∧ 7 ≤ q ∧ q ≤ 7400 ∧ q ∣ padicValNat 2 n
  · have := h1 n h hiff he hpar x4 x5 x6 x7 x8 hK hy 
    omega
  · have := h2 n h hiff he hpar x4 x5 x6 x7 x8 (fun q hq h7 hY hd => hy ⟨q, hq, h7, hY, hd⟩) 
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1
