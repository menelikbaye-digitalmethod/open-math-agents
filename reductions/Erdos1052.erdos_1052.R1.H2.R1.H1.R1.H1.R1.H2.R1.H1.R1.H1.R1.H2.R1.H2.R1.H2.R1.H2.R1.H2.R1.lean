import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 (3 is the only repeated odd prime of n, its exponent is 11, a = padicValNat 2 n is odd, the parent's conditions, and every prime factor of a exceeds 7000) by extending the prime sieve on a
-- from 7000 to 9000: of the 217 primes q in (7000, 9000], 147 are shown not to divide a.
--
-- Notation as in the parent files: P = the simple odd primes of n, balance equation
--   (2^a + 1)(1 + 3^11) prod_P (p + 1) = 2^(a+1) 3^11 prod_P p.
--
-- PROVED BELOW, no hypothesis needed:
--   kill lemmas, one for each of the 147 primes q: the chain starts at a prime r of 2^q + 1 (q odd, a odd multiple of q),
--     taken from the known factorizations (factordb) and re-checked by divisibility in Lean (kernel arithmetic),
--     or at the forced primes of the kernel; odd primes other than the repeated one of p + 1 for a simple p are
--     simple again; each chain ends in a square dividing some p + 1 or 2^a + 1 (61), a prime with two
--     sources (86), or the 5-adic budget (0).  Primes below 10^8 are checked by norm_num, larger ones by a
--     Lucas (Pratt) certificate (gb_lucas_cert, from Mathlib lucas_primality).
--   gb_v<i>, gb_cov: kernel computations that every prime in (7000, 9000] is killed or in R (trial division by
--     2..93 rules out composite numbers).
--
-- R = the 70 primes in (7000, 9000] left open: 7013, 7027, 7039, 7043, 7069, 7109, 7121, 7127, 7177, 7187, 7211, 7237, 7331, 7369, 7393, 7477, 7481, 7499, 7523, 7537, 7583, 7591, 7621, 7639, 7643, 7727, 7741, 7759, 7789, 7793, 7867, 7877, 7883, 7927, 8017, 8081, 8089, 8101, 8191, 8219, 8287, 8291, 8317, 8329, 8419, 8423, 8443, 8501, 8599, 8609, 8627, 8629, 8641, 8669, 8699, 8713, 8783, 8807, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8971.
-- H1 (OPEN): the parent conditions, every prime factor of a up to 9000 lies in R, and one does.
-- H2 (OPEN): the parent conditions with the bound raised: every prime factor of a exceeds 9000.
-- Both keep all parent conditions. No known unitary perfect number satisfies them.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

-- H1: a prime of R divides a.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 →
    ¬ Nat.Prime (padicValNat 2 n) →
    409 ^ 2 ≤ padicValNat 2 n →
    (∀ q, q.Prime → q ∣ padicValNat 2 n → 409 ≤ q) →
    (∀ q, q.Prime → q ∣ padicValNat 2 n → 7000 < q) →
    (∀ q, q.Prime → q ∣ padicValNat 2 n → q ≤ 9000 → q ∈ ([7013, 7027, 7039, 7043, 7069, 7109, 7121, 7127, 7177, 7187, 7211, 7237, 7331, 7369, 7393, 7477, 7481, 7499, 7523, 7537, 7583, 7591, 7621, 7639, 7643, 7727, 7741, 7759, 7789, 7793, 7867, 7877, 7883, 7927, 8017, 8081, 8089, 8101, 8191, 8219, 8287, 8291, 8317, 8329, 8419, 8423, 8443, 8501, 8599, 8609, 8627, 8629, 8641, 8669, 8699, 8713, 8783, 8807, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8971] : List ℕ)) →
    (∃ q, q.Prime ∧ q ∣ padicValNat 2 n ∧ q ≤ 9000) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 7) →
    padicValNat 2 n ≤ A

-- H2: the parent family with the sieve bound raised to 9000.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 →
    ¬ Nat.Prime (padicValNat 2 n) →
    409 ^ 2 ≤ padicValNat 2 n →
    (∀ q, q.Prime → q ∣ padicValNat 2 n → 409 ≤ q) →
    (∀ q, q.Prime → q ∣ padicValNat 2 n → 9000 < q) →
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
theorem gbp_138430681 : Nat.Prime 138430681 :=
  gb_lucas_cert 138430681 31 [(2, 3), (3, 1), (5, 1), (1153589, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1138969983478095313 : Nat.Prime 1138969983478095313 :=
  gb_lucas_cert 1138969983478095313 5 [(2, 4), (3, 1), (7019, 1), (24421, 1), (138430681, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_138430681 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_456856067 : Nat.Prime 456856067 :=
  gb_lucas_cert 456856067 5 [(2, 1), (7057, 1), (32369, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_13065108944577495569 : Nat.Prime 13065108944577495569 :=
  gb_lucas_cert 13065108944577495569 3 [(2, 4), (7, 1), (79, 1), (7129, 1), (147541, 1), (1403869, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1229171089 : Nat.Prime 1229171089 :=
  gb_lucas_cert 1229171089 7 [(2, 4), (3, 1), (3581, 1), (7151, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_132950017 : Nat.Prime 132950017 :=
  gb_lucas_cert 132950017 11 [(2, 11), (3, 2), (7213, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1233437225089 : Nat.Prime 1233437225089 :=
  gb_lucas_cert 1233437225089 7 [(2, 7), (3, 1), (137, 1), (23445811, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_17790558289179147019 : Nat.Prime 17790558289179147019 :=
  gb_lucas_cert 17790558289179147019 7 [(2, 1), (3, 3), (37, 1), (7219, 1), (1233437225089, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_1233437225089 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_160388993 : Nat.Prime 160388993 :=
  gb_lucas_cert 160388993 3 [(2, 7), (173, 1), (7243, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_260650591 : Nat.Prime 260650591 :=
  gb_lucas_cert 260650591 3 [(2, 1), (3, 1), (5, 1), (8688353, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_78688118131136496670619 : Nat.Prime 78688118131136496670619 :=
  gb_lucas_cert 78688118131136496670619 6 [(2, 1), (7, 2), (29, 1), (7247, 1), (14657777, 1), (260650591, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_260650591 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_806265773 : Nat.Prime 806265773 :=
  gb_lucas_cert 806265773 2 [(2, 2), (13, 1), (29, 1), (534659, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4837594639 : Nat.Prime 4837594639 :=
  gb_lucas_cert 4837594639 6 [(2, 1), (3, 1), (806265773, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_806265773 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_73877955416791571 : Nat.Prime 73877955416791571 :=
  gb_lucas_cert 73877955416791571 11 [(2, 1), (5, 1), (11, 1), (19, 1), (7307, 1), (4837594639, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_4837594639 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_755036747125690411 : Nat.Prime 755036747125690411 :=
  gb_lucas_cert 755036747125690411 7 [(2, 1), (3, 2), (5, 1), (1787, 1), (7321, 1), (21383, 1), (29989, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_290263009 : Nat.Prime 290263009 :=
  gb_lucas_cert 290263009 17 [(2, 5), (3, 1), (7, 1), (59, 1), (7321, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_137816190577538690453 : Nat.Prime 137816190577538690453 :=
  gb_lucas_cert 137816190577538690453 2 [(2, 2), (41, 1), (2687, 1), (8639713, 1), (36198403, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_218826752458065173320320649 : Nat.Prime 218826752458065173320320649 :=
  gb_lucas_cert 218826752458065173320320649 13 [(2, 3), (3, 3), (7351, 1), (137816190577538690453, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_137816190577538690453 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_7259207899 : Nat.Prime 7259207899 :=
  gb_lucas_cert 7259207899 3 [(2, 1), (3, 1), (59, 1), (2767, 1), (7411, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_105325179364569449 : Nat.Prime 105325179364569449 :=
  gb_lucas_cert 105325179364569449 3 [(2, 3), (17, 1), (59, 1), (7417, 1), (7673, 1), (230647, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_83846691365280424409 : Nat.Prime 83846691365280424409 :=
  gb_lucas_cert 83846691365280424409 3 [(2, 3), (53, 1), (307, 1), (7433, 1), (195809, 1), (442573, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_114304381 : Nat.Prime 114304381 :=
  gb_lucas_cert 114304381 2 [(2, 2), (3, 1), (5, 1), (19, 1), (100267, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_936071699818352467 : Nat.Prime 936071699818352467 :=
  gb_lucas_cert 936071699818352467 3 [(2, 1), (3, 1), (83, 1), (2207, 1), (7451, 1), (114304381, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_114304381 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_559931051947 : Nat.Prime 559931051947 :=
  gb_lucas_cert 559931051947 3 [(2, 1), (3, 1), (7, 1), (233, 1), (7457, 1), (7673, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_76326559627 : Nat.Prime 76326559627 :=
  gb_lucas_cert 76326559627 3 [(2, 1), (3, 1), (163, 1), (7459, 1), (10463, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_852364237972622085870619 : Nat.Prime 852364237972622085870619 :=
  gb_lucas_cert 852364237972622085870619 3 [(2, 1), (3, 1), (41, 1), (7487, 1), (72421, 1), (597827, 1), (10689127, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_142612607617 : Nat.Prime 142612607617 :=
  gb_lucas_cert 142612607617 5 [(2, 7), (3, 1), (101, 1), (491, 1), (7489, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_141991441 : Nat.Prime 141991441 :=
  gb_lucas_cert 141991441 23 [(2, 4), (3, 1), (5, 1), (79, 1), (7489, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1283843719579 : Nat.Prime 1283843719579 :=
  gb_lucas_cert 1283843719579 3 [(2, 1), (3, 1), (7, 1), (1319, 1), (3083, 1), (7517, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_9153856819 : Nat.Prime 9153856819 :=
  gb_lucas_cert 9153856819 3 [(2, 1), (3, 4), (7517, 2)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_642988420531 : Nat.Prime 642988420531 :=
  gb_lucas_cert 642988420531 7 [(2, 1), (3, 1), (5, 1), (7529, 1), (2846719, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_156487271 : Nat.Prime 156487271 :=
  gb_lucas_cert 156487271 39 [(2, 1), (5, 1), (53, 1), (295259, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5575641465731 : Nat.Prime 5575641465731 :=
  gb_lucas_cert 5575641465731 2 [(2, 1), (5, 1), (7, 1), (509, 1), (156487271, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_156487271 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_39478673653021343464921537 : Nat.Prime 39478673653021343464921537 :=
  gb_lucas_cert 39478673653021343464921537 5 [(2, 6), (3, 1), (7541, 1), (4890323, 1), (5575641465731, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_5575641465731 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_476955307 : Nat.Prime 476955307 :=
  gb_lucas_cert 476955307 3 [(2, 1), (3, 2), (3511, 1), (7547, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_124974374411 : Nat.Prime 124974374411 :=
  gb_lucas_cert 124974374411 6 [(2, 1), (5, 1), (7549, 1), (1655509, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_10414531201 : Nat.Prime 10414531201 :=
  gb_lucas_cert 10414531201 11 [(2, 7), (3, 1), (5, 2), (43, 1), (25229, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_57989531291099 : Nat.Prime 57989531291099 :=
  gb_lucas_cert 57989531291099 6 [(2, 1), (11, 1), (41, 1), (103, 1), (7573, 1), (82421, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2629156284483796409 : Nat.Prime 2629156284483796409 :=
  gb_lucas_cert 2629156284483796409 3 [(2, 3), (11, 1), (7577, 1), (952667, 1), (4138999, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_167613619 : Nat.Prime 167613619 :=
  gb_lucas_cert 167613619 2 [(2, 1), (3, 1), (27935603, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1928056789594114787281 : Nat.Prime 1928056789594114787281 :=
  gb_lucas_cert 1928056789594114787281 13 [(2, 4), (3, 1), (5, 1), (29, 1), (7669, 1), (1444957, 1), (24998671, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_148626011 : Nat.Prime 148626011 :=
  gb_lucas_cert 148626011 6 [(2, 1), (5, 1), (13, 1), (149, 1), (7673, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_9305174548531 : Nat.Prime 9305174548531 :=
  gb_lucas_cert 9305174548531 19 [(2, 1), (3, 4), (5, 1), (7, 1), (19, 1), (7673, 1), (11257, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_145953217 : Nat.Prime 145953217 :=
  gb_lucas_cert 145953217 5 [(2, 6), (3, 2), (23, 2), (479, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_184901089144156034468921 : Nat.Prime 184901089144156034468921 :=
  gb_lucas_cert 184901089144156034468921 13 [(2, 3), (5, 1), (31, 1), (109, 1), (139, 1), (7681, 1), (8779, 1), (145953217, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_145953217 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_22099494667 : Nat.Prime 22099494667 :=
  gb_lucas_cert 22099494667 3 [(2, 1), (3, 1), (7687, 1), (479153, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_6898810089761 : Nat.Prime 6898810089761 :=
  gb_lucas_cert 6898810089761 3 [(2, 5), (5, 1), (31, 1), (7723, 1), (180097, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_7184426989178939 : Nat.Prime 7184426989178939 :=
  gb_lucas_cert 7184426989178939 6 [(2, 1), (43, 1), (283, 1), (1367, 1), (7723, 1), (27961, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2241716429 : Nat.Prime 2241716429 :=
  gb_lucas_cert 2241716429 2 [(2, 2), (7, 1), (80061301, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4483432859 : Nat.Prime 4483432859 :=
  gb_lucas_cert 4483432859 2 [(2, 1), (2241716429, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> first | exact gbp_2241716429 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1793427168777646769923 : Nat.Prime 1793427168777646769923 :=
  gb_lucas_cert 1793427168777646769923 3 [(2, 1), (3, 1), (7753, 1), (8599081, 1), (4483432859, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_4483432859 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_20205930049 : Nat.Prime 20205930049 :=
  gb_lucas_cert 20205930049 11 [(2, 6), (3, 1), (7757, 1), (13567, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_635160391777 : Nat.Prime 635160391777 :=
  gb_lucas_cert 635160391777 5 [(2, 5), (3, 2), (19, 1), (31, 1), (479, 1), (7817, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_40364236417 : Nat.Prime 40364236417 :=
  gb_lucas_cert 40364236417 5 [(2, 7), (3, 1), (7, 1), (17, 1), (113, 1), (7817, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_265590851 : Nat.Prime 265590851 :=
  gb_lucas_cert 265590851 7 [(2, 1), (5, 2), (7, 1), (97, 1), (7823, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_740261796083 : Nat.Prime 740261796083 :=
  gb_lucas_cert 740261796083 2 [(2, 1), (2539, 1), (3659, 1), (39841, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_139092230436811369 : Nat.Prime 139092230436811369 :=
  gb_lucas_cert 139092230436811369 17 [(2, 3), (3, 1), (7829, 1), (740261796083, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_740261796083 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_425976498287705055527 : Nat.Prime 425976498287705055527 :=
  gb_lucas_cert 425976498287705055527 5 [(2, 1), (11, 1), (118213, 1), (7167019, 1), (22853839, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_213765230276729301784781249 : Nat.Prime 213765230276729301784781249 :=
  gb_lucas_cert 213765230276729301784781249 3 [(2, 6), (7841, 1), (425976498287705055527, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_425976498287705055527 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1726841114972741 : Nat.Prime 1726841114972741 :=
  gb_lucas_cert 1726841114972741 2 [(2, 2), (5, 1), (13, 1), (503, 1), (1163, 1), (11353541, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_69771679829892248113962595249 : Nat.Prime 69771679829892248113962595249 :=
  gb_lucas_cert 69771679829892248113962595249 23 [(2, 4), (3, 1), (19, 1), (137, 1), (7853, 1), (41179, 1), (1726841114972741, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_1726841114972741 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_755762330883231461 : Nat.Prime 755762330883231461 :=
  gb_lucas_cert 755762330883231461 2 [(2, 2), (5, 1), (3793, 1), (5171, 1), (8839, 1), (217969, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_11900233662087362584907 : Nat.Prime 11900233662087362584907 :=
  gb_lucas_cert 11900233662087362584907 5 [(2, 1), (7873, 1), (755762330883231461, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_755762330883231461 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_9062851267 : Nat.Prime 9062851267 :=
  gb_lucas_cert 9062851267 3 [(2, 1), (3, 3), (7, 1), (17, 1), (179, 1), (7879, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_287466022754641 : Nat.Prime 287466022754641 :=
  gb_lucas_cert 287466022754641 17 [(2, 4), (3, 2), (5, 1), (383, 1), (7901, 1), (131939, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_310507891 : Nat.Prime 310507891 :=
  gb_lucas_cert 310507891 10 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (17, 1), (7907, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_31813331299 : Nat.Prime 31813331299 :=
  gb_lucas_cert 31813331299 7 [(2, 1), (3, 1), (7, 1), (7919, 1), (95651, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_27920806025731211 : Nat.Prime 27920806025731211 :=
  gb_lucas_cert 27920806025731211 10 [(2, 1), (5, 1), (23, 1), (389, 1), (937, 1), (7933, 1), (41983, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_50452463874707 : Nat.Prime 50452463874707 :=
  gb_lucas_cert 50452463874707 5 [(2, 1), (223, 1), (883, 1), (7937, 1), (16141, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_104251635373177 : Nat.Prime 104251635373177 :=
  gb_lucas_cert 104251635373177 5 [(2, 3), (3, 3), (277, 1), (7951, 1), (219143, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_226362163 : Nat.Prime 226362163 :=
  gb_lucas_cert 226362163 3 [(2, 1), (3, 1), (13, 1), (19, 2), (8039, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_3083597147 : Nat.Prime 3083597147 :=
  gb_lucas_cert 3083597147 2 [(2, 1), (7, 2), (67, 1), (469631, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1096899756516683105443 : Nat.Prime 1096899756516683105443 :=
  gb_lucas_cert 1096899756516683105443 3 [(2, 1), (3, 1), (1171, 1), (6287, 1), (8053, 1), (3083597147, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_3083597147 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_100716691891 : Nat.Prime 100716691891 :=
  gb_lucas_cert 100716691891 10 [(2, 1), (3, 1), (5, 1), (8039, 1), (417617, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_339280492738919843 : Nat.Prime 339280492738919843 :=
  gb_lucas_cert 339280492738919843 5 [(2, 1), (11, 1), (19, 1), (8059, 1), (100716691891, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_100716691891 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4683631660681 : Nat.Prime 4683631660681 :=
  gb_lucas_cert 4683631660681 29 [(2, 3), (3, 1), (5, 1), (7, 1), (23, 1), (31, 1), (967, 1), (8087, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_107084567582897 : Nat.Prime 107084567582897 :=
  gb_lucas_cert 107084567582897 3 [(2, 4), (19, 1), (6577, 1), (53558137, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_6410076051081996942951299 : Nat.Prime 6410076051081996942951299 :=
  gb_lucas_cert 6410076051081996942951299 6 [(2, 1), (19, 1), (29, 1), (37, 1), (181, 1), (8111, 1), (107084567582897, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_107084567582897 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_887038277107 : Nat.Prime 887038277107 :=
  gb_lucas_cert 887038277107 3 [(2, 1), (3, 1), (43, 1), (8123, 1), (423259, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_221759569277 : Nat.Prime 221759569277 :=
  gb_lucas_cert 221759569277 2 [(2, 2), (7, 1), (47, 1), (1049, 1), (160639, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_297338609 : Nat.Prime 297338609 :=
  gb_lucas_cert 297338609 3 [(2, 4), (7, 1), (31, 1), (85639, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_96896705900921 : Nat.Prime 96896705900921 :=
  gb_lucas_cert 96896705900921 7 [(2, 3), (5, 1), (8147, 1), (297338609, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_297338609 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_36009514239556873 : Nat.Prime 36009514239556873 :=
  gb_lucas_cert 36009514239556873 13 [(2, 3), (3, 1), (7, 1), (3833, 1), (8161, 1), (6852133, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_147006001 : Nat.Prime 147006001 :=
  gb_lucas_cert 147006001 11 [(2, 4), (3, 2), (5, 3), (8167, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_853836817 : Nat.Prime 853836817 :=
  gb_lucas_cert 853836817 5 [(2, 4), (3, 1), (7, 1), (311, 1), (8171, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_103150363 : Nat.Prime 103150363 :=
  gb_lucas_cert 103150363 5 [(2, 1), (3, 1), (7, 1), (71, 1), (34591, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_54916093193525923063326299 : Nat.Prime 54916093193525923063326299 :=
  gb_lucas_cert 54916093193525923063326299 6 [(2, 1), (61, 1), (8179, 1), (528811, 1), (1008947, 1), (103150363, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_103150363 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1137521131 : Nat.Prime 1137521131 :=
  gb_lucas_cert 1137521131 10 [(2, 1), (3, 1), (5, 1), (31, 1), (149, 1), (8209, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2508874649 : Nat.Prime 2508874649 :=
  gb_lucas_cert 2508874649 3 [(2, 3), (7, 1), (5443, 1), (8231, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_8571096379 : Nat.Prime 8571096379 :=
  gb_lucas_cert 8571096379 3 [(2, 1), (3, 3), (13, 1), (1483, 1), (8233, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_187096312409 : Nat.Prime 187096312409 :=
  gb_lucas_cert 187096312409 3 [(2, 3), (79, 1), (8269, 1), (35801, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_961175261 : Nat.Prime 961175261 :=
  gb_lucas_cert 961175261 2 [(2, 2), (5, 1), (3217, 1), (14939, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1477052818167095910547 : Nat.Prime 1477052818167095910547 :=
  gb_lucas_cert 1477052818167095910547 3 [(2, 1), (3, 1), (13, 1), (1151, 1), (2069, 1), (8273, 1), (961175261, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_961175261 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_138393961 : Nat.Prime 138393961 :=
  gb_lucas_cert 138393961 7 [(2, 3), (3, 1), (5, 1), (139, 1), (8297, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_162573714971 : Nat.Prime 162573714971 :=
  gb_lucas_cert 162573714971 6 [(2, 1), (5, 1), (23, 1), (8311, 1), (85049, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_27060568961 : Nat.Prime 27060568961 :=
  gb_lucas_cert 27060568961 3 [(2, 7), (5, 1), (42282139, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_452073865062467 : Nat.Prime 452073865062467 :=
  gb_lucas_cert 452073865062467 5 [(2, 1), (8353, 1), (27060568961, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_27060568961 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1767402243601 : Nat.Prime 1767402243601 :=
  gb_lucas_cert 1767402243601 13 [(2, 4), (3, 1), (5, 2), (7, 1), (31, 1), (811, 1), (8369, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_17898747474161 : Nat.Prime 17898747474161 :=
  gb_lucas_cert 17898747474161 3 [(2, 4), (5, 1), (7, 1), (17, 1), (23, 1), (139, 1), (191, 1), (3079, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_45661659057643481851055991649 : Nat.Prime 45661659057643481851055991649 :=
  gb_lucas_cert 45661659057643481851055991649 47 [(2, 5), (3, 1), (11, 1), (13, 2), (61, 1), (8387, 1), (27941, 1), (17898747474161, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_17898747474161 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_528859339 : Nat.Prime 528859339 :=
  gb_lucas_cert 528859339 3 [(2, 1), (3, 1), (7, 1), (19, 1), (79, 1), (8389, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_856997505811 : Nat.Prime 856997505811 :=
  gb_lucas_cert 856997505811 15 [(2, 1), (3, 2), (5, 1), (8389, 1), (1135081, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_10809464200741067 : Nat.Prime 10809464200741067 :=
  gb_lucas_cert 10809464200741067 5 [(2, 1), (7, 1), (109, 1), (347, 1), (1129, 1), (2137, 1), (8461, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_24478359931 : Nat.Prime 24478359931 :=
  gb_lucas_cert 24478359931 7 [(2, 1), (3, 2), (5, 1), (173, 1), (1572149, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_39475116174111285136803083 : Nat.Prime 39475116174111285136803083 :=
  gb_lucas_cert 39475116174111285136803083 5 [(2, 1), (7, 2), (23, 1), (53, 1), (109, 1), (8467, 1), (14627, 1), (24478359931, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_24478359931 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1187870598829408035499 : Nat.Prime 1187870598829408035499 :=
  gb_lucas_cert 1187870598829408035499 3 [(2, 1), (3, 1), (11, 1), (19, 1), (173, 1), (191, 1), (8521, 1), (55147, 1), (61007, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_369440803 : Nat.Prime 369440803 :=
  gb_lucas_cert 369440803 7 [(2, 1), (3, 2), (29, 1), (83, 1), (8527, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_324374504702011 : Nat.Prime 324374504702011 :=
  gb_lucas_cert 324374504702011 3 [(2, 1), (3, 1), (5, 1), (7, 1), (23, 1), (8537, 1), (7866731, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_3025014375793 : Nat.Prime 3025014375793 :=
  gb_lucas_cert 3025014375793 15 [(2, 4), (3, 1), (359, 1), (8537, 1), (20563, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_334045681 : Nat.Prime 334045681 :=
  gb_lucas_cert 334045681 11 [(2, 4), (3, 1), (5, 1), (163, 1), (8539, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_273751669883 : Nat.Prime 273751669883 :=
  gb_lucas_cert 273751669883 5 [(2, 1), (8543, 1), (16021987, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_296268041 : Nat.Prime 296268041 :=
  gb_lucas_cert 296268041 3 [(2, 3), (5, 1), (151, 1), (181, 1), (271, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_3978712321 : Nat.Prime 3978712321 :=
  gb_lucas_cert 3978712321 7 [(2, 8), (3, 1), (5, 1), (11, 2), (8563, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_137403350593211321 : Nat.Prime 137403350593211321 :=
  gb_lucas_cert 137403350593211321 3 [(2, 3), (5, 1), (59, 1), (607, 1), (1699, 1), (56455109, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_110195995971542328967836017251 : Nat.Prime 110195995971542328967836017251 :=
  gb_lucas_cert 110195995971542328967836017251 3 [(2, 1), (3, 3), (5, 3), (8573, 1), (13859, 1), (137403350593211321, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_137403350593211321 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_682808129 : Nat.Prime 682808129 :=
  gb_lucas_cert 682808129 3 [(2, 6), (17, 1), (73, 1), (8597, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_83080600915049211639103 : Nat.Prime 83080600915049211639103 :=
  gb_lucas_cert 83080600915049211639103 3 [(2, 1), (3, 1), (7, 1), (73, 1), (23581, 1), (25969997, 1), (44247971, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_24357736737475957966775495747 : Nat.Prime 24357736737475957966775495747 :=
  gb_lucas_cert 24357736737475957966775495747 5 [(2, 1), (17, 1), (8623, 1), (83080600915049211639103, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_83080600915049211639103 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_403768067 : Nat.Prime 403768067 :=
  gb_lucas_cert 403768067 2 [(2, 1), (13, 1), (631, 1), (24611, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_6982764950699 : Nat.Prime 6982764950699 :=
  gb_lucas_cert 6982764950699 6 [(2, 1), (8647, 1), (403768067, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_403768067 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_85994690233 : Nat.Prime 85994690233 :=
  gb_lucas_cert 85994690233 5 [(2, 3), (3, 1), (11, 1), (19, 1), (1979, 1), (8663, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_599582167515551683 : Nat.Prime 599582167515551683 :=
  gb_lucas_cert 599582167515551683 5 [(2, 1), (3, 2), (7, 1), (11, 1), (8677, 1), (93949, 1), (530669, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_19485716875073 : Nat.Prime 19485716875073 :=
  gb_lucas_cert 19485716875073 3 [(2, 6), (7, 2), (127, 1), (241, 1), (203011, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_107244592194050524043 : Nat.Prime 107244592194050524043 :=
  gb_lucas_cert 107244592194050524043 5 [(2, 1), (317, 1), (8681, 1), (19485716875073, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_19485716875073 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_19571885611 : Nat.Prime 19571885611 :=
  gb_lucas_cert 19571885611 21 [(2, 1), (3, 1), (5, 1), (8689, 1), (75083, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4892971403 : Nat.Prime 4892971403 :=
  gb_lucas_cert 4892971403 2 [(2, 1), (11, 1), (263, 1), (845657, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1144770733 : Nat.Prime 1144770733 :=
  gb_lucas_cert 1144770733 2 [(2, 2), (3, 4), (7, 3), (10301, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2423495668551263 : Nat.Prime 2423495668551263 :=
  gb_lucas_cert 2423495668551263 5 [(2, 1), (1058507, 1), (1144770733, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_1144770733 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_494583954526642764519422371 : Nat.Prime 494583954526642764519422371 :=
  gb_lucas_cert 494583954526642764519422371 3 [(2, 1), (3, 2), (5, 1), (139, 1), (1871, 1), (8719, 1), (2423495668551263, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_2423495668551263 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_864532397 : Nat.Prime 864532397 :=
  gb_lucas_cert 864532397 2 [(2, 2), (7, 1), (13, 1), (41, 1), (53, 1), (1093, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_20226666128063536793 : Nat.Prime 20226666128063536793 :=
  gb_lucas_cert 20226666128063536793 5 [(2, 3), (7, 1), (109, 1), (439, 1), (8731, 1), (864532397, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_864532397 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_274318516803649 : Nat.Prime 274318516803649 :=
  gb_lucas_cert 274318516803649 7 [(2, 6), (3, 1), (101, 1), (8737, 1), (1619087, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_39847439363 : Nat.Prime 39847439363 :=
  gb_lucas_cert 39847439363 5 [(2, 1), (977, 1), (2333, 1), (8741, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_38607771011 : Nat.Prime 38607771011 :=
  gb_lucas_cert 38607771011 6 [(2, 1), (5, 1), (571, 1), (773, 1), (8747, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_195024491 : Nat.Prime 195024491 :=
  gb_lucas_cert 195024491 2 [(2, 1), (5, 1), (251, 1), (77699, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_7020881677 : Nat.Prime 7020881677 :=
  gb_lucas_cert 7020881677 6 [(2, 2), (3, 2), (195024491, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_195024491 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1088946174241181642390281 : Nat.Prime 1088946174241181642390281 :=
  gb_lucas_cert 1088946174241181642390281 43 [(2, 3), (3, 3), (5, 1), (919, 1), (8761, 1), (17837, 1), (7020881677, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_7020881677 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_155635093 : Nat.Prime 155635093 :=
  gb_lucas_cert 155635093 2 [(2, 2), (3, 2), (4323197, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_488071651649 : Nat.Prime 488071651649 :=
  gb_lucas_cert 488071651649 3 [(2, 6), (7, 2), (155635093, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_155635093 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_60150926492526059 : Nat.Prime 60150926492526059 :=
  gb_lucas_cert 60150926492526059 6 [(2, 1), (7, 1), (8803, 1), (488071651649, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_488071651649 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_101242121 : Nat.Prime 101242121 :=
  gb_lucas_cert 101242121 3 [(2, 3), (5, 1), (7, 1), (41, 1), (8819, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_201962707 : Nat.Prime 201962707 :=
  gb_lucas_cert 201962707 3 [(2, 1), (3, 1), (11, 1), (31, 1), (98711, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2348883264476348070883 : Nat.Prime 2348883264476348070883 :=
  gb_lucas_cert 2348883264476348070883 3 [(2, 1), (3, 1), (41, 1), (1381, 1), (3881, 1), (8821, 1), (201962707, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_201962707 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_15922645149601812481 : Nat.Prime 15922645149601812481 :=
  gb_lucas_cert 15922645149601812481 7 [(2, 12), (3, 1), (5, 1), (8831, 1), (10993, 1), (2669549, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_485049937 : Nat.Prime 485049937 :=
  gb_lucas_cert 485049937 5 [(2, 4), (3, 1), (7, 1), (19, 1), (75979, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_68597702290289 : Nat.Prime 68597702290289 :=
  gb_lucas_cert 68597702290289 3 [(2, 4), (8839, 1), (485049937, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_485049937 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_849601773571 : Nat.Prime 849601773571 :=
  gb_lucas_cert 849601773571 3 [(2, 1), (3, 1), (5, 1), (11, 1), (79, 1), (3677, 1), (8863, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2996920903860284756473 : Nat.Prime 2996920903860284756473 :=
  gb_lucas_cert 2996920903860284756473 7 [(2, 3), (3, 2), (13, 1), (6599, 1), (8999, 1), (20789, 1), (2593543, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7001 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7001) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7001) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g294043 : 294043 ∈ P := S2 294043 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 294043 (gd (by decide +kernel)))
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 294043 g294043 (gd (by decide +kernel))
  have g126019 : 126019 ∈ P := S2 126019 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 126019 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 126019 g126019 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7019 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7019) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7019) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1138969983478095313 : 1138969983478095313 ∈ P := S2 1138969983478095313 gbp_1138969983478095313 (by norm_num) (hnz (by norm_num)) (R 1138969983478095313 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1138969983478095313 g1138969983478095313 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7057 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7057) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7057) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g456856067 : 456856067 ∈ P := S2 456856067 gbp_456856067 (by norm_num) (hnz (by norm_num)) (R 456856067 (gd (by decide +kernel)))
  have g1801 : 1801 ∈ P := S1 1801 (by norm_num) (by norm_num) (hnz (by norm_num)) 456856067 g456856067 (gd (by decide +kernel))
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 1801 g1801 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7079 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7079) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7079) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3270499 : 3270499 ∈ P := S2 3270499 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3270499 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3270499 g3270499 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7103 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7103) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7103) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g95563763 : 95563763 ∈ P := S2 95563763 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 95563763 (gd (by decide +kernel)))
  have g337 : 337 ∈ P := S1 337 (by norm_num) (by norm_num) (hnz (by norm_num)) 95563763 g95563763 (gd (by decide +kernel))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 337 g337 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7129 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7129) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7129) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13065108944577495569 : 13065108944577495569 ∈ P := S2 13065108944577495569 gbp_13065108944577495569 (by norm_num) (hnz (by norm_num)) (R 13065108944577495569 (gd (by decide +kernel)))
  have g409 : 409 ∈ P := S1 409 (by norm_num) (by norm_num) (hnz (by norm_num)) 13065108944577495569 g13065108944577495569 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 13065108944577495569 g13065108944577495569 409 g409 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7151 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7151) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7151) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1229171089 : 1229171089 ∈ P := S2 1229171089 gbp_1229171089 (by norm_num) (hnz (by norm_num)) (R 1229171089 (gd (by decide +kernel)))
  have g96681521 : 96681521 ∈ P := S2 96681521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 96681521 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 96681521 g96681521 1229171089 g1229171089 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7159 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7159) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7159) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g859081 : 859081 ∈ P := S2 859081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 859081 (gd (by decide +kernel)))
  have g61363 : 61363 ∈ P := S1 61363 (by norm_num) (by norm_num) (hnz (by norm_num)) 859081 g859081 (gd (by decide +kernel))
  exact S6 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 61363 g61363 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7193 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7193) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7193) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g14387 : 14387 ∈ P := S2 14387 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14387 (gd (by decide +kernel)))
  have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 14387 g14387 (gd (by decide +kernel))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 14387 g14387 109 g109 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7207 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7207) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7207) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g562147 : 562147 ∈ P := S2 562147 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 562147 (gd (by decide +kernel)))
  have g449 : 449 ∈ P := S1 449 (by norm_num) (by norm_num) (hnz (by norm_num)) 562147 g562147 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 449 g449 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7213 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7213) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7213) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g132950017 : 132950017 ∈ P := S2 132950017 gbp_132950017 (by norm_num) (hnz (by norm_num)) (R 132950017 (gd (by decide +kernel)))
  have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 132950017 g132950017 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7219 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7219) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7219) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g216571 : 216571 ∈ P := S2 216571 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 216571 (gd (by decide +kernel)))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 216571 g216571 (gd (by decide +kernel))
  have g17790558289179147019 : 17790558289179147019 ∈ P := S2 17790558289179147019 gbp_17790558289179147019 (by norm_num) (hnz (by norm_num)) (R 17790558289179147019 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 17790558289179147019 g17790558289179147019 29 g29 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7229 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7229) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7229) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (gd (by decide +kernel))
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (gd (by decide +kernel))
  have g173497 : 173497 ∈ P := S2 173497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 173497 (gd (by decide +kernel)))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 173497 g173497 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7243 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7243) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7243) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g160388993 : 160388993 ∈ P := S2 160388993 gbp_160388993 (by norm_num) (hnz (by norm_num)) (R 160388993 (gd (by decide +kernel)))
  have g359 : 359 ∈ P := S1 359 (by norm_num) (by norm_num) (hnz (by norm_num)) 160388993 g160388993 (gd (by decide +kernel))
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 160388993 g160388993 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 359 g359 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7247 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7247) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7247) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g78688118131136496670619 : 78688118131136496670619 ∈ P := S2 78688118131136496670619 gbp_78688118131136496670619 (by norm_num) (hnz (by norm_num)) (R 78688118131136496670619 (gd (by decide +kernel)))
  have g87107 : 87107 ∈ P := S1 87107 (by norm_num) (by norm_num) (hnz (by norm_num)) 78688118131136496670619 g78688118131136496670619 (gd (by decide +kernel))
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 87107 g87107 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7253 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7253) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7253) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g188579 : 188579 ∈ P := S2 188579 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 188579 (gd (by decide +kernel)))
  have g449 : 449 ∈ P := S1 449 (by norm_num) (by norm_num) (hnz (by norm_num)) 188579 g188579 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 449 g449 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7283 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7283) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7283) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g757433 : 757433 ∈ P := S2 757433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 757433 (gd (by decide +kernel)))
  have g3079 : 3079 ∈ P := S1 3079 (by norm_num) (by norm_num) (hnz (by norm_num)) 757433 g757433 (gd (by decide +kernel))
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 757433 g757433 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 3079 g3079 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7297 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7297) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7297) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2743673 : 2743673 ∈ P := S2 2743673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2743673 (gd (by decide +kernel)))
  have g457279 : 457279 ∈ P := S1 457279 (by norm_num) (by norm_num) (hnz (by norm_num)) 2743673 g2743673 (gd (by decide +kernel))
  have g1429 : 1429 ∈ P := S1 1429 (by norm_num) (by norm_num) (hnz (by norm_num)) 457279 g457279 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 457279 g457279 1429 g1429 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7307 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7307) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7307) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g73877955416791571 : 73877955416791571 ∈ P := S2 73877955416791571 gbp_73877955416791571 (by norm_num) (hnz (by norm_num)) (R 73877955416791571 (gd (by decide +kernel)))
  have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 73877955416791571 g73877955416791571 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7309 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7309) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7309) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g11694401 : 11694401 ∈ P := S2 11694401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11694401 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 11694401 g11694401 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7321 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7321) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7321) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g755036747125690411 : 755036747125690411 ∈ P := S2 755036747125690411 gbp_755036747125690411 (by norm_num) (hnz (by norm_num)) (R 755036747125690411 (gd (by decide +kernel)))
  have g15889 : 15889 ∈ P := S1 15889 (by norm_num) (by norm_num) (hnz (by norm_num)) 755036747125690411 g755036747125690411 (gd (by decide +kernel))
  have g290263009 : 290263009 ∈ P := S2 290263009 gbp_290263009 (by norm_num) (hnz (by norm_num)) (R 290263009 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 290263009 g290263009 15889 g15889 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7333 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7333) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7333) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g175993 : 175993 ∈ P := S2 175993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 175993 (gd (by decide +kernel)))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 175993 g175993 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 175993 g175993 13 g13 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7349 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7349) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7349) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g14699 : 14699 ∈ P := S2 14699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14699 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 14699 g14699 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7351 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7351) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7351) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g218826752458065173320320649 : 218826752458065173320320649 ∈ P := S2 218826752458065173320320649 gbp_218826752458065173320320649 (by norm_num) (hnz (by norm_num)) (R 218826752458065173320320649 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 218826752458065173320320649 g218826752458065173320320649 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7411 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7411) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7411) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7259207899 : 7259207899 ∈ P := S2 7259207899 gbp_7259207899 (by norm_num) (hnz (by norm_num)) (R 7259207899 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7259207899 g7259207899 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7417 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7417) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7417) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g105325179364569449 : 105325179364569449 ∈ P := S2 105325179364569449 gbp_105325179364569449 (by norm_num) (hnz (by norm_num)) (R 105325179364569449 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 105325179364569449 g105325179364569449 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7433 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7433) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7433) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g83846691365280424409 : 83846691365280424409 ∈ P := S2 83846691365280424409 gbp_83846691365280424409 (by norm_num) (hnz (by norm_num)) (R 83846691365280424409 (gd (by decide +kernel)))
  have g7626259 : 7626259 ∈ P := S2 7626259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7626259 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7626259 g7626259 83846691365280424409 g83846691365280424409 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7451 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7451) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7451) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g936071699818352467 : 936071699818352467 ∈ P := S2 936071699818352467 gbp_936071699818352467 (by norm_num) (hnz (by norm_num)) (R 936071699818352467 (gd (by decide +kernel)))
  exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 936071699818352467 g936071699818352467 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7457 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7457) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7457) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g559931051947 : 559931051947 ∈ P := S2 559931051947 gbp_559931051947 (by norm_num) (hnz (by norm_num)) (R 559931051947 (gd (by decide +kernel)))
  have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 559931051947 g559931051947 (gd (by decide +kernel))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (gd (by decide +kernel))
  have g3834829 : 3834829 ∈ P := S1 3834829 (by norm_num) (by norm_num) (hnz (by norm_num)) 559931051947 g559931051947 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3834829 g3834829 29 g29 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7459 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7459) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7459) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g76326559627 : 76326559627 ∈ P := S2 76326559627 gbp_76326559627 (by norm_num) (hnz (by norm_num)) (R 76326559627 (gd (by decide +kernel)))
  exact S6 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 76326559627 g76326559627 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7487 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7487) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7487) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g852364237972622085870619 : 852364237972622085870619 ∈ P := S2 852364237972622085870619 gbp_852364237972622085870619 (by norm_num) (hnz (by norm_num)) (R 852364237972622085870619 (gd (by decide +kernel)))
  have g56299 : 56299 ∈ P := S1 56299 (by norm_num) (by norm_num) (hnz (by norm_num)) 852364237972622085870619 g852364237972622085870619 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 56299 g56299 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7489 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7489) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7489) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g142612607617 : 142612607617 ∈ P := S2 142612607617 gbp_142612607617 (by norm_num) (hnz (by norm_num)) (R 142612607617 (gd (by decide +kernel)))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 142612607617 g142612607617 (gd (by decide +kernel))
  have g141991441 : 141991441 ∈ P := S2 141991441 gbp_141991441 (by norm_num) (hnz (by norm_num)) (R 141991441 (gd (by decide +kernel)))
  have g70995721 : 70995721 ∈ P := S1 70995721 (by norm_num) (by norm_num) (hnz (by norm_num)) 141991441 g141991441 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 70995721 g70995721 13 g13 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7507 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7507) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7507) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3107899 : 3107899 ∈ P := S2 3107899 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3107899 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3107899 g3107899 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7517 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7517) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7517) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1283843719579 : 1283843719579 ∈ P := S2 1283843719579 gbp_1283843719579 (by norm_num) (hnz (by norm_num)) (R 1283843719579 (gd (by decide +kernel)))
  have g9153856819 : 9153856819 ∈ P := S2 9153856819 gbp_9153856819 (by norm_num) (hnz (by norm_num)) (R 9153856819 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 9153856819 g9153856819 1283843719579 g1283843719579 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7529 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7529) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7529) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g642988420531 : 642988420531 ∈ P := S2 642988420531 gbp_642988420531 (by norm_num) (hnz (by norm_num)) (R 642988420531 (gd (by decide +kernel)))
  have g502553 : 502553 ∈ P := S1 502553 (by norm_num) (by norm_num) (hnz (by norm_num)) 642988420531 g642988420531 (gd (by decide +kernel))
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 502553 g502553 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7541 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7541) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7541) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g39478673653021343464921537 : 39478673653021343464921537 ∈ P := S2 39478673653021343464921537 gbp_39478673653021343464921537 (by norm_num) (hnz (by norm_num)) (R 39478673653021343464921537 (gd (by decide +kernel)))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 39478673653021343464921537 g39478673653021343464921537 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7547 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7547) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7547) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g476955307 : 476955307 ∈ P := S2 476955307 gbp_476955307 (by norm_num) (hnz (by norm_num)) (R 476955307 (gd (by decide +kernel)))
  have g1451 : 1451 ∈ P := S1 1451 (by norm_num) (by norm_num) (hnz (by norm_num)) 476955307 g476955307 (gd (by decide +kernel))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1451 g1451 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7549 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7549) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7549) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g124974374411 : 124974374411 ∈ P := S2 124974374411 gbp_124974374411 (by norm_num) (hnz (by norm_num)) (R 124974374411 (gd (by decide +kernel)))
  have g10414531201 : 10414531201 ∈ P := S1 10414531201 gbp_10414531201 (by norm_num) (hnz (by norm_num)) 124974374411 g124974374411 (gd (by decide +kernel))
  have g3659 : 3659 ∈ P := S1 3659 (by norm_num) (by norm_num) (hnz (by norm_num)) 10414531201 g10414531201 (gd (by decide +kernel))
  have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 10414531201 g10414531201 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 3659 g3659 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7559 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7559) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7559) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1375739 : 1375739 ∈ P := S2 1375739 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1375739 (gd (by decide +kernel)))
  have g771019 : 771019 ∈ P := S2 771019 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 771019 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 771019 g771019 1375739 g1375739 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7561 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7561) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7561) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g136099 : 136099 ∈ P := S2 136099 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 136099 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 136099 g136099 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7573 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7573) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7573) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g57989531291099 : 57989531291099 ∈ P := S2 57989531291099 gbp_57989531291099 (by norm_num) (hnz (by norm_num)) (R 57989531291099 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 57989531291099 g57989531291099 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7577 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7577) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7577) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2629156284483796409 : 2629156284483796409 ∈ P := S2 2629156284483796409 gbp_2629156284483796409 (by norm_num) (hnz (by norm_num)) (R 2629156284483796409 (gd (by decide +kernel)))
  have g167613619 : 167613619 ∈ P := S1 167613619 gbp_167613619 (by norm_num) (hnz (by norm_num)) 2629156284483796409 g2629156284483796409 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2629156284483796409 g2629156284483796409 167613619 g167613619 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7589 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7589) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7589) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5524793 : 5524793 ∈ P := S2 5524793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5524793 (gd (by decide +kernel)))
  have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 5524793 g5524793 (gd (by decide +kernel))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 5524793 g5524793 131 g131 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7603 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7603) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7603) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3588617 : 3588617 ∈ P := S2 3588617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3588617 (gd (by decide +kernel)))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3588617 g3588617 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7607 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7607) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7607) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g289067 : 289067 ∈ P := S2 289067 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 289067 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 289067 g289067 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7649 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7649) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7649) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g15299 : 15299 ∈ P := S2 15299 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15299 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 15299 g15299 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7669 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7669) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7669) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (gd (by decide +kernel))
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (gd (by decide +kernel))
  have g1928056789594114787281 : 1928056789594114787281 ∈ P := S2 1928056789594114787281 gbp_1928056789594114787281 (by norm_num) (hnz (by norm_num)) (R 1928056789594114787281 (gd (by decide +kernel)))
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 1928056789594114787281 g1928056789594114787281 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7673 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7673) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7673) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g148626011 : 148626011 ∈ P := S2 148626011 gbp_148626011 (by norm_num) (hnz (by norm_num)) (R 148626011 (gd (by decide +kernel)))
  have g277 : 277 ∈ P := S1 277 (by norm_num) (by norm_num) (hnz (by norm_num)) 148626011 g148626011 (gd (by decide +kernel))
  have g9305174548531 : 9305174548531 ∈ P := S2 9305174548531 gbp_9305174548531 (by norm_num) (hnz (by norm_num)) (R 9305174548531 (gd (by decide +kernel)))
  exact absurd (S3 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 9305174548531 g9305174548531 277 g277 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7681 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7681) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7681) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g184901089144156034468921 : 184901089144156034468921 ∈ P := S2 184901089144156034468921 gbp_184901089144156034468921 (by norm_num) (hnz (by norm_num)) (R 184901089144156034468921 (gd (by decide +kernel)))
  have g379 : 379 ∈ P := S1 379 (by norm_num) (by norm_num) (hnz (by norm_num)) 184901089144156034468921 g184901089144156034468921 (gd (by decide +kernel))
  have g629843 : 629843 ∈ P := S2 629843 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 629843 (gd (by decide +kernel)))
  have g719 : 719 ∈ P := S1 719 (by norm_num) (by norm_num) (hnz (by norm_num)) 629843 g629843 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 719 g719 379 g379 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7687 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7687) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7687) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g22099494667 : 22099494667 ∈ P := S2 22099494667 gbp_22099494667 (by norm_num) (hnz (by norm_num)) (R 22099494667 (gd (by decide +kernel)))
  exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 22099494667 g22099494667 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7691 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7691) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7691) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g430697 : 430697 ∈ P := S2 430697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 430697 (gd (by decide +kernel)))
  have g3121 : 3121 ∈ P := S1 3121 (by norm_num) (by norm_num) (hnz (by norm_num)) 430697 g430697 (gd (by decide +kernel))
  have g223 : 223 ∈ P := S1 223 (by norm_num) (by norm_num) (hnz (by norm_num)) 3121 g3121 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3121 g3121 223 g223 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7699 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7699) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7699) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g11317531 : 11317531 ∈ P := S2 11317531 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11317531 (gd (by decide +kernel)))
  have g2829383 : 2829383 ∈ P := S1 2829383 (by norm_num) (by norm_num) (hnz (by norm_num)) 11317531 g11317531 (gd (by decide +kernel))
  have g13099 : 13099 ∈ P := S1 13099 (by norm_num) (by norm_num) (hnz (by norm_num)) 2829383 g2829383 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 13099 g13099 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7703 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7703) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7703) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g47696977 : 47696977 ∈ P := S2 47696977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47696977 (gd (by decide +kernel)))
  have g246497 : 246497 ∈ P := S2 246497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 246497 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 246497 g246497 47696977 g47696977 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7717 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7717) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7717) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (gd (by decide +kernel))
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (gd (by decide +kernel))
  have g3843067 : 3843067 ∈ P := S2 3843067 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3843067 (gd (by decide +kernel)))
  have g419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 3843067 g3843067 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 419 g419 83 g83 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7723 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7723) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7723) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6898810089761 : 6898810089761 ∈ P := S2 6898810089761 gbp_6898810089761 (by norm_num) (hnz (by norm_num)) (R 6898810089761 (gd (by decide +kernel)))
  have g619 : 619 ∈ P := S1 619 (by norm_num) (by norm_num) (hnz (by norm_num)) 6898810089761 g6898810089761 (gd (by decide +kernel))
  have g7184426989178939 : 7184426989178939 ∈ P := S2 7184426989178939 gbp_7184426989178939 (by norm_num) (hnz (by norm_num)) (R 7184426989178939 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7184426989178939 g7184426989178939 619 g619 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7753 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7753) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7753) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g1793427168777646769923 : 1793427168777646769923 ∈ P := S2 1793427168777646769923 gbp_1793427168777646769923 (by norm_num) (hnz (by norm_num)) (R 1793427168777646769923 (gd (by decide +kernel)))
  have g6029 : 6029 ∈ P := S1 6029 (by norm_num) (by norm_num) (hnz (by norm_num)) 1793427168777646769923 g1793427168777646769923 (gd (by decide +kernel))
  exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 6029 g6029 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7757 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7757) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7757) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g20205930049 : 20205930049 ∈ P := S2 20205930049 gbp_20205930049 (by norm_num) (hnz (by norm_num)) (R 20205930049 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 20205930049 g20205930049 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7817 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7817) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7817) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g635160391777 : 635160391777 ∈ P := S2 635160391777 gbp_635160391777 (by norm_num) (hnz (by norm_num)) (R 635160391777 (gd (by decide +kernel)))
  have g40364236417 : 40364236417 ∈ P := S2 40364236417 gbp_40364236417 (by norm_num) (hnz (by norm_num)) (R 40364236417 (gd (by decide +kernel)))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 40364236417 g40364236417 635160391777 g635160391777 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7823 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7823) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7823) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g265590851 : 265590851 ∈ P := S2 265590851 gbp_265590851 (by norm_num) (hnz (by norm_num)) (R 265590851 (gd (by decide +kernel)))
  have g4483 : 4483 ∈ P := S1 4483 (by norm_num) (by norm_num) (hnz (by norm_num)) 265590851 g265590851 (gd (by decide +kernel))
  have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 4483 g4483 (gd (by decide +kernel))
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 4483 g4483 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 59 g59 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7829 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7829) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7829) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g139092230436811369 : 139092230436811369 ∈ P := S2 139092230436811369 gbp_139092230436811369 (by norm_num) (hnz (by norm_num)) (R 139092230436811369 (gd (by decide +kernel)))
  have g955139 : 955139 ∈ P := S2 955139 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 955139 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 955139 g955139 139092230436811369 g139092230436811369 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7841 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7841) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7841) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g213765230276729301784781249 : 213765230276729301784781249 ∈ P := S2 213765230276729301784781249 gbp_213765230276729301784781249 (by norm_num) (hnz (by norm_num)) (R 213765230276729301784781249 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 213765230276729301784781249 g213765230276729301784781249 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7853 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7853) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7853) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g69771679829892248113962595249 : 69771679829892248113962595249 ∈ P := S2 69771679829892248113962595249 gbp_69771679829892248113962595249 (by norm_num) (hnz (by norm_num)) (R 69771679829892248113962595249 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 69771679829892248113962595249 g69771679829892248113962595249 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7873 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7873) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7873) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g11900233662087362584907 : 11900233662087362584907 ∈ P := S2 11900233662087362584907 gbp_11900233662087362584907 (by norm_num) (hnz (by norm_num)) (R 11900233662087362584907 (gd (by decide +kernel)))
  have g49927 : 49927 ∈ P := S1 49927 (by norm_num) (by norm_num) (hnz (by norm_num)) 11900233662087362584907 g11900233662087362584907 (gd (by decide +kernel))
  exact S6 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 49927 g49927 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7879 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7879) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7879) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g9062851267 : 9062851267 ∈ P := S2 9062851267 gbp_9062851267 (by norm_num) (hnz (by norm_num)) (R 9062851267 (gd (by decide +kernel)))
  have g521 : 521 ∈ P := S1 521 (by norm_num) (by norm_num) (hnz (by norm_num)) 9062851267 g9062851267 (gd (by decide +kernel))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 521 g521 (gd (by decide +kernel))
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 9062851267 g9062851267 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7901 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7901) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7901) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g287466022754641 : 287466022754641 ∈ P := S2 287466022754641 gbp_287466022754641 (by norm_num) (hnz (by norm_num)) (R 287466022754641 (gd (by decide +kernel)))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 287466022754641 g287466022754641 (gd (by decide +kernel))
  have g15803 : 15803 ∈ P := S2 15803 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15803 (gd (by decide +kernel)))
  have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 15803 g15803 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 439 g439 29 g29 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7907 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7907) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7907) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g310507891 : 310507891 ∈ P := S2 310507891 gbp_310507891 (by norm_num) (hnz (by norm_num)) (R 310507891 (gd (by decide +kernel)))
  have g409 : 409 ∈ P := S1 409 (by norm_num) (by norm_num) (hnz (by norm_num)) 310507891 g310507891 (gd (by decide +kernel))
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 409 g409 (gd (by decide +kernel))
  have g189797 : 189797 ∈ P := S1 189797 (by norm_num) (by norm_num) (hnz (by norm_num)) 310507891 g310507891 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 189797 g189797 41 g41 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7919 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7919) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7919) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g31813331299 : 31813331299 ∈ P := S2 31813331299 gbp_31813331299 (by norm_num) (hnz (by norm_num)) (R 31813331299 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 31813331299 g31813331299 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7933 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7933) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7933) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g27920806025731211 : 27920806025731211 ∈ P := S2 27920806025731211 gbp_27920806025731211 (by norm_num) (hnz (by norm_num)) (R 27920806025731211 (gd (by decide +kernel)))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 27920806025731211 g27920806025731211 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7937 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7937) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7937) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g50452463874707 : 50452463874707 ∈ P := S2 50452463874707 gbp_50452463874707 (by norm_num) (hnz (by norm_num)) (R 50452463874707 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 50452463874707 g50452463874707 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7949 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7949) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7949) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1144657 : 1144657 ∈ P := S2 1144657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1144657 (gd (by decide +kernel)))
  have g572329 : 572329 ∈ P := S1 572329 (by norm_num) (by norm_num) (hnz (by norm_num)) 1144657 g1144657 (gd (by decide +kernel))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 572329 g572329 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7951 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7951) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7951) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g104251635373177 : 104251635373177 ∈ P := S2 104251635373177 gbp_104251635373177 (by norm_num) (hnz (by norm_num)) (R 104251635373177 (gd (by decide +kernel)))
  have g439823 : 439823 ∈ P := S1 439823 (by norm_num) (by norm_num) (hnz (by norm_num)) 104251635373177 g104251635373177 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 439823 g439823 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7963 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7963) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7963) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1082969 : 1082969 ∈ P := S2 1082969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1082969 (gd (by decide +kernel)))
  have g47779 : 47779 ∈ P := S2 47779 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47779 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 47779 g47779 1082969 g1082969 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_7993 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (7993) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (7993) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g12405137 : 12405137 ∈ P := S2 12405137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12405137 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 12405137 g12405137 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8009 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8009) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8009) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g77479067 : 77479067 ∈ P := S2 77479067 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 77479067 (gd (by decide +kernel)))
  exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 77479067 g77479067 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8011 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8011) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8011) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g817123 : 817123 ∈ P := S2 817123 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 817123 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 817123 g817123 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8039 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8039) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8039) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g226362163 : 226362163 ∈ P := S2 226362163 gbp_226362163 (by norm_num) (hnz (by norm_num)) (R 226362163 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 226362163 g226362163 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8053 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8053) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8053) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1096899756516683105443 : 1096899756516683105443 ∈ P := S2 1096899756516683105443 gbp_1096899756516683105443 (by norm_num) (hnz (by norm_num)) (R 1096899756516683105443 (gd (by decide +kernel)))
  have g14107 : 14107 ∈ P := S1 14107 (by norm_num) (by norm_num) (hnz (by norm_num)) 1096899756516683105443 g1096899756516683105443 (gd (by decide +kernel))
  have g3527 : 3527 ∈ P := S1 3527 (by norm_num) (by norm_num) (hnz (by norm_num)) 14107 g14107 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3527 g3527 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8059 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8059) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8059) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g339280492738919843 : 339280492738919843 ∈ P := S2 339280492738919843 gbp_339280492738919843 (by norm_num) (hnz (by norm_num)) (R 339280492738919843 (gd (by decide +kernel)))
  have g328303 : 328303 ∈ P := S1 328303 (by norm_num) (by norm_num) (hnz (by norm_num)) 339280492738919843 g339280492738919843 (gd (by decide +kernel))
  exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 328303 g328303 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8069 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8069) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8069) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g16139 : 16139 ∈ P := S2 16139 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16139 (gd (by decide +kernel)))
  have g269 : 269 ∈ P := S1 269 (by norm_num) (by norm_num) (hnz (by norm_num)) 16139 g16139 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 16139 g16139 269 g269 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8087 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8087) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8087) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g4683631660681 : 4683631660681 ∈ P := S2 4683631660681 gbp_4683631660681 (by norm_num) (hnz (by norm_num)) (R 4683631660681 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 4683631660681 g4683631660681 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8093 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8093) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8093) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g258977 : 258977 ∈ P := S2 258977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 258977 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 258977 g258977 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8111 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8111) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8111) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6410076051081996942951299 : 6410076051081996942951299 ∈ P := S2 6410076051081996942951299 gbp_6410076051081996942951299 (by norm_num) (hnz (by norm_num)) (R 6410076051081996942951299 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6410076051081996942951299 g6410076051081996942951299 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8117 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8117) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8117) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g974041 : 974041 ∈ P := S2 974041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 974041 (gd (by decide +kernel)))
  have g487021 : 487021 ∈ P := S1 487021 (by norm_num) (by norm_num) (hnz (by norm_num)) 974041 g974041 (gd (by decide +kernel))
  have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 487021 g487021 (gd (by decide +kernel))
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 101 g101 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8123 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8123) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8123) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g887038277107 : 887038277107 ∈ P := S2 887038277107 gbp_887038277107 (by norm_num) (hnz (by norm_num)) (R 887038277107 (gd (by decide +kernel)))
  have g221759569277 : 221759569277 ∈ P := S1 221759569277 gbp_221759569277 (by norm_num) (hnz (by norm_num)) 887038277107 g887038277107 (gd (by decide +kernel))
  have g113723 : 113723 ∈ P := S2 113723 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 113723 (gd (by decide +kernel)))
  exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 113723 g113723 221759569277 g221759569277 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8147 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8147) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8147) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g96896705900921 : 96896705900921 ∈ P := S2 96896705900921 gbp_96896705900921 (by norm_num) (hnz (by norm_num)) (R 96896705900921 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 96896705900921 g96896705900921 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8161 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8161) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8161) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g36009514239556873 : 36009514239556873 ∈ P := S2 36009514239556873 gbp_36009514239556873 (by norm_num) (hnz (by norm_num)) (R 36009514239556873 (gd (by decide +kernel)))
  have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 36009514239556873 g36009514239556873 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8167 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8167) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8167) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g147006001 : 147006001 ∈ P := S2 147006001 gbp_147006001 (by norm_num) (hnz (by norm_num)) (R 147006001 (gd (by decide +kernel)))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 147006001 g147006001 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8171 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8171) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8171) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g853836817 : 853836817 ∈ P := S2 853836817 gbp_853836817 (by norm_num) (hnz (by norm_num)) (R 853836817 (gd (by decide +kernel)))
  have g5783 : 5783 ∈ P := S1 5783 (by norm_num) (by norm_num) (hnz (by norm_num)) 853836817 g853836817 (gd (by decide +kernel))
  have g241 : 241 ∈ P := S1 241 (by norm_num) (by norm_num) (hnz (by norm_num)) 5783 g5783 (gd (by decide +kernel))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 241 g241 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8179 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8179) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8179) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g54916093193525923063326299 : 54916093193525923063326299 ∈ P := S2 54916093193525923063326299 gbp_54916093193525923063326299 (by norm_num) (hnz (by norm_num)) (R 54916093193525923063326299 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 54916093193525923063326299 g54916093193525923063326299 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8209 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8209) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8209) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1137521131 : 1137521131 ∈ P := S2 1137521131 gbp_1137521131 (by norm_num) (hnz (by norm_num)) (R 1137521131 (gd (by decide +kernel)))
  have g18041 : 18041 ∈ P := S1 18041 (by norm_num) (by norm_num) (hnz (by norm_num)) 1137521131 g1137521131 (gd (by decide +kernel))
  have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 18041 g18041 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8221 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8221) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8221) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1463339 : 1463339 ∈ P := S2 1463339 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1463339 (gd (by decide +kernel)))
  exact S6 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 1463339 g1463339 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8231 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8231) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8231) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2508874649 : 2508874649 ∈ P := S2 2508874649 gbp_2508874649 (by norm_num) (hnz (by norm_num)) (R 2508874649 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2508874649 g2508874649 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8233 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8233) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8233) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8571096379 : 8571096379 ∈ P := S2 8571096379 gbp_8571096379 (by norm_num) (hnz (by norm_num)) (R 8571096379 (gd (by decide +kernel)))
  have g543379 : 543379 ∈ P := S2 543379 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 543379 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 543379 g543379 8571096379 g8571096379 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8237 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8237) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8237) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g214163 : 214163 ∈ P := S2 214163 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 214163 (gd (by decide +kernel)))
  exact S8 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 214163 g214163 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8243 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8243) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8243) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g1648601 : 1648601 ∈ P := S2 1648601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1648601 (gd (by decide +kernel)))
  exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 1648601 g1648601 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8263 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8263) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8263) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g181787 : 181787 ∈ P := S2 181787 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 181787 (gd (by decide +kernel)))
  have g15149 : 15149 ∈ P := S1 15149 (by norm_num) (by norm_num) (hnz (by norm_num)) 181787 g181787 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 15149 g15149 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8269 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8269) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8269) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g187096312409 : 187096312409 ∈ P := S2 187096312409 gbp_187096312409 (by norm_num) (hnz (by norm_num)) (R 187096312409 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 187096312409 g187096312409 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8273 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8273) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8273) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g1477052818167095910547 : 1477052818167095910547 ∈ P := S2 1477052818167095910547 gbp_1477052818167095910547 (by norm_num) (hnz (by norm_num)) (R 1477052818167095910547 (gd (by decide +kernel)))
  exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 1477052818167095910547 g1477052818167095910547 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8293 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8293) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8293) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g17116753 : 17116753 ∈ P := S2 17116753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17116753 (gd (by decide +kernel)))
  have g10399 : 10399 ∈ P := S1 10399 (by norm_num) (by norm_num) (hnz (by norm_num)) 17116753 g17116753 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 10399 g10399 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8297 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8297) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8297) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g66377 : 66377 ∈ P := S2 66377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 66377 (gd (by decide +kernel)))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 66377 g66377 (gd (by decide +kernel))
  have g138393961 : 138393961 ∈ P := S2 138393961 gbp_138393961 (by norm_num) (hnz (by norm_num)) (R 138393961 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 138393961 g138393961 13 g13 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8311 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8311) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8311) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g162573714971 : 162573714971 ∈ P := S2 162573714971 gbp_162573714971 (by norm_num) (hnz (by norm_num)) (R 162573714971 (gd (by decide +kernel)))
  have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 162573714971 g162573714971 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8353 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8353) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8353) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g452073865062467 : 452073865062467 ∈ P := S2 452073865062467 gbp_452073865062467 (by norm_num) (hnz (by norm_num)) (R 452073865062467 (gd (by decide +kernel)))
  have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 452073865062467 g452073865062467 (gd (by decide +kernel))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 452073865062467 g452073865062467 131 g131 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8363 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8363) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8363) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g200713 : 200713 ∈ P := S2 200713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 200713 (gd (by decide +kernel)))
  have g100357 : 100357 ∈ P := S1 100357 (by norm_num) (by norm_num) (hnz (by norm_num)) 200713 g200713 (gd (by decide +kernel))
  exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 100357 g100357 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8369 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8369) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8369) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1767402243601 : 1767402243601 ∈ P := S2 1767402243601 gbp_1767402243601 (by norm_num) (hnz (by norm_num)) (R 1767402243601 (gd (by decide +kernel)))
  have g1011763 : 1011763 ∈ P := S1 1011763 (by norm_num) (by norm_num) (hnz (by norm_num)) 1767402243601 g1767402243601 (gd (by decide +kernel))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1011763 g1011763 (gd (by decide +kernel))
  have g873427 : 873427 ∈ P := S1 873427 (by norm_num) (by norm_num) (hnz (by norm_num)) 1767402243601 g1767402243601 (gd (by decide +kernel))
  have g218357 : 218357 ∈ P := S1 218357 (by norm_num) (by norm_num) (hnz (by norm_num)) 873427 g873427 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 218357 g218357 13 g13 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8377 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8377) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8377) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g552883 : 552883 ∈ P := S2 552883 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 552883 (gd (by decide +kernel)))
  exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 552883 g552883 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8387 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8387) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8387) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g45661659057643481851055991649 : 45661659057643481851055991649 ∈ P := S2 45661659057643481851055991649 gbp_45661659057643481851055991649 (by norm_num) (hnz (by norm_num)) (R 45661659057643481851055991649 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 45661659057643481851055991649 g45661659057643481851055991649 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8389 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8389) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8389) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g528859339 : 528859339 ∈ P := S2 528859339 gbp_528859339 (by norm_num) (hnz (by norm_num)) (R 528859339 (gd (by decide +kernel)))
  have g1693 : 1693 ∈ P := S1 1693 (by norm_num) (by norm_num) (hnz (by norm_num)) 528859339 g528859339 (gd (by decide +kernel))
  have g856997505811 : 856997505811 ∈ P := S2 856997505811 gbp_856997505811 (by norm_num) (hnz (by norm_num)) (R 856997505811 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 856997505811 g856997505811 1693 g1693 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8429 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8429) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8429) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (gd (by decide +kernel))
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (gd (by decide +kernel))
  have g81322993 : 81322993 ∈ P := S2 81322993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 81322993 (gd (by decide +kernel)))
  have g92623 : 92623 ∈ P := S1 92623 (by norm_num) (by norm_num) (hnz (by norm_num)) 81322993 g81322993 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 92623 g92623 83 g83 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8431 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8431) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8431) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g50587 : 50587 ∈ P := S2 50587 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 50587 (gd (by decide +kernel)))
  have g12647 : 12647 ∈ P := S1 12647 (by norm_num) (by norm_num) (hnz (by norm_num)) 50587 g50587 (gd (by decide +kernel))
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 12647 g12647 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8447 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8447) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8447) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g202729 : 202729 ∈ P := S2 202729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 202729 (gd (by decide +kernel)))
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 202729 g202729 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 202729 g202729 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8461 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8461) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8461) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10809464200741067 : 10809464200741067 ∈ P := S2 10809464200741067 gbp_10809464200741067 (by norm_num) (hnz (by norm_num)) (R 10809464200741067 (gd (by decide +kernel)))
  have g474433 : 474433 ∈ P := S1 474433 (by norm_num) (by norm_num) (hnz (by norm_num)) 10809464200741067 g10809464200741067 (gd (by decide +kernel))
  have g237217 : 237217 ∈ P := S1 237217 (by norm_num) (by norm_num) (hnz (by norm_num)) 474433 g474433 (gd (by decide +kernel))
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 237217 g237217 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8467 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8467) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8467) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g39475116174111285136803083 : 39475116174111285136803083 ∈ P := S2 39475116174111285136803083 gbp_39475116174111285136803083 (by norm_num) (hnz (by norm_num)) (R 39475116174111285136803083 (gd (by decide +kernel)))
  have g2286091 : 2286091 ∈ P := S2 2286091 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2286091 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2286091 g2286091 39475116174111285136803083 g39475116174111285136803083 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8513 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8513) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8513) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g17027 : 17027 ∈ P := S2 17027 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17027 (gd (by decide +kernel)))
  have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 17027 g17027 (gd (by decide +kernel))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 17027 g17027 43 g43 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8521 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8521) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8521) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1187870598829408035499 : 1187870598829408035499 ∈ P := S2 1187870598829408035499 gbp_1187870598829408035499 (by norm_num) (hnz (by norm_num)) (R 1187870598829408035499 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1187870598829408035499 g1187870598829408035499 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8527 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8527) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8527) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g369440803 : 369440803 ∈ P := S2 369440803 gbp_369440803 (by norm_num) (hnz (by norm_num)) (R 369440803 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 369440803 g369440803 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8537 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8537) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8537) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g324374504702011 : 324374504702011 ∈ P := S2 324374504702011 gbp_324374504702011 (by norm_num) (hnz (by norm_num)) (R 324374504702011 (gd (by decide +kernel)))
  have g2089 : 2089 ∈ P := S1 2089 (by norm_num) (by norm_num) (hnz (by norm_num)) 324374504702011 g324374504702011 (gd (by decide +kernel))
  have g3025014375793 : 3025014375793 ∈ P := S2 3025014375793 gbp_3025014375793 (by norm_num) (hnz (by norm_num)) (R 3025014375793 (gd (by decide +kernel)))
  have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 3025014375793 g3025014375793 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 109 g109 2089 g2089 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8539 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8539) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8539) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g334045681 : 334045681 ∈ P := S2 334045681 gbp_334045681 (by norm_num) (hnz (by norm_num)) (R 334045681 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 334045681 g334045681 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8543 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8543) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8543) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g273751669883 : 273751669883 ∈ P := S2 273751669883 gbp_273751669883 (by norm_num) (hnz (by norm_num)) (R 273751669883 (gd (by decide +kernel)))
  have g296268041 : 296268041 ∈ P := S1 296268041 gbp_296268041 (by norm_num) (hnz (by norm_num)) 273751669883 g273751669883 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 273751669883 g273751669883 296268041 g296268041 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8563 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8563) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8563) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g3978712321 : 3978712321 ∈ P := S2 3978712321 gbp_3978712321 (by norm_num) (hnz (by norm_num)) (R 3978712321 (gd (by decide +kernel)))
  exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 3978712321 g3978712321 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8573 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8573) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8573) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g110195995971542328967836017251 : 110195995971542328967836017251 ∈ P := S2 110195995971542328967836017251 gbp_110195995971542328967836017251 (by norm_num) (hnz (by norm_num)) (R 110195995971542328967836017251 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 110195995971542328967836017251 g110195995971542328967836017251 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8581 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8581) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8581) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g16818761 : 16818761 ∈ P := S2 16818761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16818761 (gd (by decide +kernel)))
  have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 16818761 g16818761 (gd (by decide +kernel))
  have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (gd (by decide +kernel))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 16818761 g16818761 37 g37 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8597 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8597) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8597) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g682808129 : 682808129 ∈ P := S2 682808129 gbp_682808129 (by norm_num) (hnz (by norm_num)) (R 682808129 (gd (by decide +kernel)))
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 682808129 g682808129 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 682808129 g682808129 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8623 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8623) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8623) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g24357736737475957966775495747 : 24357736737475957966775495747 ∈ P := S2 24357736737475957966775495747 gbp_24357736737475957966775495747 (by norm_num) (hnz (by norm_num)) (R 24357736737475957966775495747 (gd (by decide +kernel)))
  exact S6 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 24357736737475957966775495747 g24357736737475957966775495747 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8647 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8647) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8647) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6982764950699 : 6982764950699 ∈ P := S2 6982764950699 gbp_6982764950699 (by norm_num) (hnz (by norm_num)) (R 6982764950699 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6982764950699 g6982764950699 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8663 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8663) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8663) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g85994690233 : 85994690233 ∈ P := S2 85994690233 gbp_85994690233 (by norm_num) (hnz (by norm_num)) (R 85994690233 (gd (by decide +kernel)))
  have g4483 : 4483 ∈ P := S1 4483 (by norm_num) (by norm_num) (hnz (by norm_num)) 85994690233 g85994690233 (gd (by decide +kernel))
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 4483 g4483 (gd (by decide +kernel))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 85994690233 g85994690233 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8677 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8677) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8677) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g599582167515551683 : 599582167515551683 ∈ P := S2 599582167515551683 gbp_599582167515551683 (by norm_num) (hnz (by norm_num)) (R 599582167515551683 (gd (by decide +kernel)))
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 599582167515551683 g599582167515551683 (gd (by decide +kernel))
  have g86771 : 86771 ∈ P := S2 86771 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 86771 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 86771 g86771 83 g83 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8681 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8681) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8681) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g107244592194050524043 : 107244592194050524043 ∈ P := S2 107244592194050524043 gbp_107244592194050524043 (by norm_num) (hnz (by norm_num)) (R 107244592194050524043 (gd (by decide +kernel)))
  have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 107244592194050524043 g107244592194050524043 (gd (by decide +kernel))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 107244592194050524043 g107244592194050524043 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 251 g251 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8689 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8689) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8689) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g19571885611 : 19571885611 ∈ P := S2 19571885611 gbp_19571885611 (by norm_num) (hnz (by norm_num)) (R 19571885611 (gd (by decide +kernel)))
  have g4892971403 : 4892971403 ∈ P := S1 4892971403 gbp_4892971403 (by norm_num) (hnz (by norm_num)) 19571885611 g19571885611 (gd (by decide +kernel))
  have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 4892971403 g4892971403 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8693 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8693) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8693) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1269179 : 1269179 ∈ P := S2 1269179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1269179 (gd (by decide +kernel)))
  have g573739 : 573739 ∈ P := S2 573739 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 573739 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 573739 g573739 1269179 g1269179 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8707 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8707) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8707) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g12311699 : 12311699 ∈ P := S2 12311699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12311699 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12311699 g12311699 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8719 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8719) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8719) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g494583954526642764519422371 : 494583954526642764519422371 ∈ P := S2 494583954526642764519422371 gbp_494583954526642764519422371 (by norm_num) (hnz (by norm_num)) (R 494583954526642764519422371 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 494583954526642764519422371 g494583954526642764519422371 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8731 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8731) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8731) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g20226666128063536793 : 20226666128063536793 ∈ P := S2 20226666128063536793 gbp_20226666128063536793 (by norm_num) (hnz (by norm_num)) (R 20226666128063536793 (gd (by decide +kernel)))
  have g223 : 223 ∈ P := S1 223 (by norm_num) (by norm_num) (hnz (by norm_num)) 20226666128063536793 g20226666128063536793 (gd (by decide +kernel))
  have g1239803 : 1239803 ∈ P := S2 1239803 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1239803 (gd (by decide +kernel)))
  have g34439 : 34439 ∈ P := S1 34439 (by norm_num) (by norm_num) (hnz (by norm_num)) 1239803 g1239803 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 34439 g34439 223 g223 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8737 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8737) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8737) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g274318516803649 : 274318516803649 ∈ P := S2 274318516803649 gbp_274318516803649 (by norm_num) (hnz (by norm_num)) (R 274318516803649 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 274318516803649 g274318516803649 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8741 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8741) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8741) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (gd (by decide +kernel))
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (gd (by decide +kernel))
  have g39847439363 : 39847439363 ∈ P := S2 39847439363 gbp_39847439363 (by norm_num) (hnz (by norm_num)) (R 39847439363 (gd (by decide +kernel)))
  have g734813 : 734813 ∈ P := S1 734813 (by norm_num) (by norm_num) (hnz (by norm_num)) 39847439363 g39847439363 (gd (by decide +kernel))
  have g40823 : 40823 ∈ P := S1 40823 (by norm_num) (by norm_num) (hnz (by norm_num)) 734813 g734813 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 40823 g40823 83 g83 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8747 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8747) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8747) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g38607771011 : 38607771011 ∈ P := S2 38607771011 gbp_38607771011 (by norm_num) (hnz (by norm_num)) (R 38607771011 (gd (by decide +kernel)))
  have g264169 : 264169 ∈ P := S1 264169 (by norm_num) (by norm_num) (hnz (by norm_num)) 38607771011 g38607771011 (gd (by decide +kernel))
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 38607771011 g38607771011 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 264169 g264169 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8753 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8753) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8753) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g280097 : 280097 ∈ P := S2 280097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 280097 (gd (by decide +kernel)))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 280097 g280097 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 280097 g280097 13 g13 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8761 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8761) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8761) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g1088946174241181642390281 : 1088946174241181642390281 ∈ P := S2 1088946174241181642390281 gbp_1088946174241181642390281 (by norm_num) (hnz (by norm_num)) (R 1088946174241181642390281 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1088946174241181642390281 g1088946174241181642390281 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8779 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8779) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8779) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g193139 : 193139 ∈ P := S2 193139 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 193139 (gd (by decide +kernel)))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 193139 g193139 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 193139 g193139 29 g29 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8803 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8803) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8803) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g60150926492526059 : 60150926492526059 ∈ P := S2 60150926492526059 gbp_60150926492526059 (by norm_num) (hnz (by norm_num)) (R 60150926492526059 (gd (by decide +kernel)))
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 60150926492526059 g60150926492526059 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 60150926492526059 g60150926492526059 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8819 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8819) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8819) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g101242121 : 101242121 ∈ P := S2 101242121 gbp_101242121 (by norm_num) (hnz (by norm_num)) (R 101242121 (gd (by decide +kernel)))
  have g1861 : 1861 ∈ P := S1 1861 (by norm_num) (by norm_num) (hnz (by norm_num)) 101242121 g101242121 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1861 g1861 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8821 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8821) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8821) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g2348883264476348070883 : 2348883264476348070883 ∈ P := S2 2348883264476348070883 gbp_2348883264476348070883 (by norm_num) (hnz (by norm_num)) (R 2348883264476348070883 (gd (by decide +kernel)))
  exact absurd (S3 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 2348883264476348070883 g2348883264476348070883 661 g661 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8831 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8831) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8831) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g15922645149601812481 : 15922645149601812481 ∈ P := S2 15922645149601812481 gbp_15922645149601812481 (by norm_num) (hnz (by norm_num)) (R 15922645149601812481 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 15922645149601812481 g15922645149601812481 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8839 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8839) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8839) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g68597702290289 : 68597702290289 ∈ P := S2 68597702290289 gbp_68597702290289 (by norm_num) (hnz (by norm_num)) (R 68597702290289 (gd (by decide +kernel)))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 68597702290289 g68597702290289 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 68597702290289 g68597702290289 29 g29 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8863 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8863) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8863) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g849601773571 : 849601773571 ∈ P := S2 849601773571 gbp_849601773571 (by norm_num) (hnz (by norm_num)) (R 849601773571 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 849601773571 g849601773571 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8951 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8951) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8951) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g63659513 : 63659513 ∈ P := S2 63659513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 63659513 (gd (by decide +kernel)))
  exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 63659513 g63659513 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8969 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8969) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8969) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (gd (by decide +kernel))
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (gd (by decide +kernel))
  have g17939 : 17939 ∈ P := S2 17939 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17939 (gd (by decide +kernel)))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 17939 g17939 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_8999 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (8999) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (8999) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2996920903860284756473 : 2996920903860284756473 ∈ P := S2 2996920903860284756473 gbp_2996920903860284756473 (by norm_num) (hnz (by norm_num)) (R 2996920903860284756473 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2996920903860284756473 g2996920903860284756473 (gd (by decide +kernel))

theorem gbc_0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([7001, 7019, 7057, 7079, 7103, 7129, 7151, 7159, 7193, 7207, 7213, 7219] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_7001 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7019 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7057 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7079 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7103 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7129 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7151 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7159 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7193 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7207 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7213 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7219 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([7229, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7333, 7349, 7351] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_7229 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7243 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7247 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7253 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7283 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7297 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7307 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7309 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7321 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7333 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7349 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7351 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([7411, 7417, 7433, 7451, 7457, 7459, 7487, 7489, 7507, 7517, 7529, 7541] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_7411 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7417 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7433 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7451 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7457 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7459 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7487 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7489 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7507 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7517 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7529 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7541 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([7547, 7549, 7559, 7561, 7573, 7577, 7589, 7603, 7607, 7649, 7669, 7673] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_7547 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7549 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7559 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7561 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7573 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7577 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7589 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7603 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7607 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7649 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7669 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7673 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([7681, 7687, 7691, 7699, 7703, 7717, 7723, 7753, 7757, 7817, 7823, 7829] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_7681 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7687 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7691 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7699 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7703 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7717 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7723 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7753 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7757 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7817 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7823 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7829 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([7841, 7853, 7873, 7879, 7901, 7907, 7919, 7933, 7937, 7949, 7951, 7963] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_7841 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7853 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7873 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7879 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7901 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7907 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7919 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7933 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7937 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7949 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7951 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_7963 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([7993, 8009, 8011, 8039, 8053, 8059, 8069, 8087, 8093, 8111, 8117, 8123] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_7993 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8009 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8011 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8039 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8053 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8059 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8069 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8087 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8093 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8111 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8117 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8123 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([8147, 8161, 8167, 8171, 8179, 8209, 8221, 8231, 8233, 8237, 8243, 8263] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_8147 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8161 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8167 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8171 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8179 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8209 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8221 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8231 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8233 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8237 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8243 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8263 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([8269, 8273, 8293, 8297, 8311, 8353, 8363, 8369, 8377, 8387, 8389, 8429] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_8269 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8273 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8293 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8297 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8311 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8353 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8363 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8369 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8377 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8387 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8389 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8429 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_9 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([8431, 8447, 8461, 8467, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_8431 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8447 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8461 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8467 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8513 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8521 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8527 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8537 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8539 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8543 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8563 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8573 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_10 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([8581, 8597, 8623, 8647, 8663, 8677, 8681, 8689, 8693, 8707, 8719, 8731] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_8581 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8597 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8623 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8647 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8663 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8677 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8681 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8689 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8693 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8707 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8719 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8731 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_11 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([8737, 8741, 8747, 8753, 8761, 8779, 8803, 8819, 8821, 8831, 8839, 8863] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_8737 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8741 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8747 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8753 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8761 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8779 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8803 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8819 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8821 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8831 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8839 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8863 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_12 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([8951, 8969, 8999] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact gbk_8951 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8969 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_8999 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gb_killS {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([7001, 7019, 7057, 7079, 7103, 7129, 7151, 7159, 7193, 7207, 7213, 7219, 7229, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7333, 7349, 7351, 7411, 7417, 7433, 7451, 7457, 7459, 7487, 7489, 7507, 7517, 7529, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7589, 7603, 7607, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7753, 7757, 7817, 7823, 7829, 7841, 7853, 7873, 7879, 7901, 7907, 7919, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8039, 8053, 8059, 8069, 8087, 8093, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8209, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8293, 8297, 8311, 8353, 8363, 8369, 8377, 8387, 8389, 8429, 8431, 8447, 8461, 8467, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8623, 8647, 8663, 8677, 8681, 8689, 8693, 8707, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8803, 8819, 8821, 8831, 8839, 8863, 8951, 8969, 8999] : List ℕ)) (hqa : q ∣ m) : False := by
  have hs' : q ∈ ([7001, 7019, 7057, 7079, 7103, 7129, 7151, 7159, 7193, 7207, 7213, 7219] : List ℕ) ++ ([7229, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7333, 7349, 7351] : List ℕ) ++ ([7411, 7417, 7433, 7451, 7457, 7459, 7487, 7489, 7507, 7517, 7529, 7541] : List ℕ) ++ ([7547, 7549, 7559, 7561, 7573, 7577, 7589, 7603, 7607, 7649, 7669, 7673] : List ℕ) ++ ([7681, 7687, 7691, 7699, 7703, 7717, 7723, 7753, 7757, 7817, 7823, 7829] : List ℕ) ++ ([7841, 7853, 7873, 7879, 7901, 7907, 7919, 7933, 7937, 7949, 7951, 7963] : List ℕ) ++ ([7993, 8009, 8011, 8039, 8053, 8059, 8069, 8087, 8093, 8111, 8117, 8123] : List ℕ) ++ ([8147, 8161, 8167, 8171, 8179, 8209, 8221, 8231, 8233, 8237, 8243, 8263] : List ℕ) ++ ([8269, 8273, 8293, 8297, 8311, 8353, 8363, 8369, 8377, 8387, 8389, 8429] : List ℕ) ++ ([8431, 8447, 8461, 8467, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573] : List ℕ) ++ ([8581, 8597, 8623, 8647, 8663, 8677, 8681, 8689, 8693, 8707, 8719, 8731] : List ℕ) ++ ([8737, 8741, 8747, 8753, 8761, 8779, 8803, 8819, 8821, 8831, 8839, 8863] : List ℕ) ++ ([8951, 8969, 8999] : List ℕ) := hs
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

theorem gb_v0 : (List.range' 7001 400).all (fun k => (List.range' 2 92).any (fun f => k % f == 0) ||
    ([7013, 7027, 7039, 7043, 7069, 7109, 7121, 7127, 7177, 7187, 7211, 7237, 7331, 7369, 7393, 7477, 7481, 7499, 7523, 7537, 7583, 7591, 7621, 7639, 7643, 7727, 7741, 7759, 7789, 7793, 7867, 7877, 7883, 7927, 8017, 8081, 8089, 8101, 8191, 8219, 8287, 8291, 8317, 8329, 8419, 8423, 8443, 8501, 8599, 8609, 8627, 8629, 8641, 8669, 8699, 8713, 8783, 8807, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8971] : List ℕ).elem k || ([7001, 7019, 7057, 7079, 7103, 7129, 7151, 7159, 7193, 7207, 7213, 7219, 7229, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7333, 7349, 7351, 7411, 7417, 7433, 7451, 7457, 7459, 7487, 7489, 7507, 7517, 7529, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7589, 7603, 7607, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7753, 7757, 7817, 7823, 7829, 7841, 7853, 7873, 7879, 7901, 7907, 7919, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8039, 8053, 8059, 8069, 8087, 8093, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8209, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8293, 8297, 8311, 8353, 8363, 8369, 8377, 8387, 8389, 8429, 8431, 8447, 8461, 8467, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8623, 8647, 8663, 8677, 8681, 8689, 8693, 8707, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8803, 8819, 8821, 8831, 8839, 8863, 8951, 8969, 8999] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v1 : (List.range' 7401 400).all (fun k => (List.range' 2 92).any (fun f => k % f == 0) ||
    ([7013, 7027, 7039, 7043, 7069, 7109, 7121, 7127, 7177, 7187, 7211, 7237, 7331, 7369, 7393, 7477, 7481, 7499, 7523, 7537, 7583, 7591, 7621, 7639, 7643, 7727, 7741, 7759, 7789, 7793, 7867, 7877, 7883, 7927, 8017, 8081, 8089, 8101, 8191, 8219, 8287, 8291, 8317, 8329, 8419, 8423, 8443, 8501, 8599, 8609, 8627, 8629, 8641, 8669, 8699, 8713, 8783, 8807, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8971] : List ℕ).elem k || ([7001, 7019, 7057, 7079, 7103, 7129, 7151, 7159, 7193, 7207, 7213, 7219, 7229, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7333, 7349, 7351, 7411, 7417, 7433, 7451, 7457, 7459, 7487, 7489, 7507, 7517, 7529, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7589, 7603, 7607, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7753, 7757, 7817, 7823, 7829, 7841, 7853, 7873, 7879, 7901, 7907, 7919, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8039, 8053, 8059, 8069, 8087, 8093, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8209, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8293, 8297, 8311, 8353, 8363, 8369, 8377, 8387, 8389, 8429, 8431, 8447, 8461, 8467, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8623, 8647, 8663, 8677, 8681, 8689, 8693, 8707, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8803, 8819, 8821, 8831, 8839, 8863, 8951, 8969, 8999] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v2 : (List.range' 7801 400).all (fun k => (List.range' 2 92).any (fun f => k % f == 0) ||
    ([7013, 7027, 7039, 7043, 7069, 7109, 7121, 7127, 7177, 7187, 7211, 7237, 7331, 7369, 7393, 7477, 7481, 7499, 7523, 7537, 7583, 7591, 7621, 7639, 7643, 7727, 7741, 7759, 7789, 7793, 7867, 7877, 7883, 7927, 8017, 8081, 8089, 8101, 8191, 8219, 8287, 8291, 8317, 8329, 8419, 8423, 8443, 8501, 8599, 8609, 8627, 8629, 8641, 8669, 8699, 8713, 8783, 8807, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8971] : List ℕ).elem k || ([7001, 7019, 7057, 7079, 7103, 7129, 7151, 7159, 7193, 7207, 7213, 7219, 7229, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7333, 7349, 7351, 7411, 7417, 7433, 7451, 7457, 7459, 7487, 7489, 7507, 7517, 7529, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7589, 7603, 7607, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7753, 7757, 7817, 7823, 7829, 7841, 7853, 7873, 7879, 7901, 7907, 7919, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8039, 8053, 8059, 8069, 8087, 8093, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8209, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8293, 8297, 8311, 8353, 8363, 8369, 8377, 8387, 8389, 8429, 8431, 8447, 8461, 8467, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8623, 8647, 8663, 8677, 8681, 8689, 8693, 8707, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8803, 8819, 8821, 8831, 8839, 8863, 8951, 8969, 8999] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v3 : (List.range' 8201 400).all (fun k => (List.range' 2 92).any (fun f => k % f == 0) ||
    ([7013, 7027, 7039, 7043, 7069, 7109, 7121, 7127, 7177, 7187, 7211, 7237, 7331, 7369, 7393, 7477, 7481, 7499, 7523, 7537, 7583, 7591, 7621, 7639, 7643, 7727, 7741, 7759, 7789, 7793, 7867, 7877, 7883, 7927, 8017, 8081, 8089, 8101, 8191, 8219, 8287, 8291, 8317, 8329, 8419, 8423, 8443, 8501, 8599, 8609, 8627, 8629, 8641, 8669, 8699, 8713, 8783, 8807, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8971] : List ℕ).elem k || ([7001, 7019, 7057, 7079, 7103, 7129, 7151, 7159, 7193, 7207, 7213, 7219, 7229, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7333, 7349, 7351, 7411, 7417, 7433, 7451, 7457, 7459, 7487, 7489, 7507, 7517, 7529, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7589, 7603, 7607, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7753, 7757, 7817, 7823, 7829, 7841, 7853, 7873, 7879, 7901, 7907, 7919, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8039, 8053, 8059, 8069, 8087, 8093, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8209, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8293, 8297, 8311, 8353, 8363, 8369, 8377, 8387, 8389, 8429, 8431, 8447, 8461, 8467, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8623, 8647, 8663, 8677, 8681, 8689, 8693, 8707, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8803, 8819, 8821, 8831, 8839, 8863, 8951, 8969, 8999] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v4 : (List.range' 8601 400).all (fun k => (List.range' 2 92).any (fun f => k % f == 0) ||
    ([7013, 7027, 7039, 7043, 7069, 7109, 7121, 7127, 7177, 7187, 7211, 7237, 7331, 7369, 7393, 7477, 7481, 7499, 7523, 7537, 7583, 7591, 7621, 7639, 7643, 7727, 7741, 7759, 7789, 7793, 7867, 7877, 7883, 7927, 8017, 8081, 8089, 8101, 8191, 8219, 8287, 8291, 8317, 8329, 8419, 8423, 8443, 8501, 8599, 8609, 8627, 8629, 8641, 8669, 8699, 8713, 8783, 8807, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8971] : List ℕ).elem k || ([7001, 7019, 7057, 7079, 7103, 7129, 7151, 7159, 7193, 7207, 7213, 7219, 7229, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7333, 7349, 7351, 7411, 7417, 7433, 7451, 7457, 7459, 7487, 7489, 7507, 7517, 7529, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7589, 7603, 7607, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7753, 7757, 7817, 7823, 7829, 7841, 7853, 7873, 7879, 7901, 7907, 7919, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8039, 8053, 8059, 8069, 8087, 8093, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8209, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8293, 8297, 8311, 8353, 8363, 8369, 8377, 8387, 8389, 8429, 8431, 8447, 8461, 8467, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8623, 8647, 8663, 8677, 8681, 8689, 8693, 8707, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8803, 8819, 8821, 8831, 8839, 8863, 8951, 8969, 8999] : List ℕ).elem k) = true := by decide +kernel

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨A1 + A2, fun n h hiff he hpar x4 x5 x6 hgt x8 => ?_⟩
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
  have hcov : ∀ q, q.Prime → 7000 < q → q ≤ 9000 → q ∈ ([7013, 7027, 7039, 7043, 7069, 7109, 7121, 7127, 7177, 7187, 7211, 7237, 7331, 7369, 7393, 7477, 7481, 7499, 7523, 7537, 7583, 7591, 7621, 7639, 7643, 7727, 7741, 7759, 7789, 7793, 7867, 7877, 7883, 7927, 8017, 8081, 8089, 8101, 8191, 8219, 8287, 8291, 8317, 8329, 8419, 8423, 8443, 8501, 8599, 8609, 8627, 8629, 8641, 8669, 8699, 8713, 8783, 8807, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8971] : List ℕ) ∨ q ∈ ([7001, 7019, 7057, 7079, 7103, 7129, 7151, 7159, 7193, 7207, 7213, 7219, 7229, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7333, 7349, 7351, 7411, 7417, 7433, 7451, 7457, 7459, 7487, 7489, 7507, 7517, 7529, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7589, 7603, 7607, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7753, 7757, 7817, 7823, 7829, 7841, 7853, 7873, 7879, 7901, 7907, 7919, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8039, 8053, 8059, 8069, 8087, 8093, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8209, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8293, 8297, 8311, 8353, 8363, 8369, 8377, 8387, 8389, 8429, 8431, 8447, 8461, 8467, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8623, 8647, 8663, 8677, 8681, 8689, 8693, 8707, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8803, 8819, 8821, 8831, 8839, 8863, 8951, 8969, 8999] : List ℕ) := by
    intro q hq hlo hhi
    by_cases b0 : q < 7401
    · exact gb_cov gb_v0 q hq (by omega) (by omega) b0
    by_cases b1 : q < 7801
    · exact gb_cov gb_v1 q hq (by omega) (by omega) b1
    by_cases b2 : q < 8201
    · exact gb_cov gb_v2 q hq (by omega) (by omega) b2
    by_cases b3 : q < 8601
    · exact gb_cov gb_v3 q hq (by omega) (by omega) b3
    exact gb_cov gb_v4 q hq (by omega) (by omega) (by omega)
  have hS' : ∀ q, q.Prime → q ∣ padicValNat 2 n → q ≤ 9000 → q ∈ ([7013, 7027, 7039, 7043, 7069, 7109, 7121, 7127, 7177, 7187, 7211, 7237, 7331, 7369, 7393, 7477, 7481, 7499, 7523, 7537, 7583, 7591, 7621, 7639, 7643, 7727, 7741, 7759, 7789, 7793, 7867, 7877, 7883, 7927, 8017, 8081, 8089, 8101, 8191, 8219, 8287, 8291, 8317, 8329, 8419, 8423, 8443, 8501, 8599, 8609, 8627, 8629, 8641, 8669, 8699, 8713, 8783, 8807, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8971] : List ℕ) := by
    intro q hq hqa  hY
    rcases hcov q hq (hgt q hq hqa ) hY with hr | hk
    · exact hr
    · exact (gb_killS hP hzP E hpar q hk hqa).elim
  by_cases hy : ∃ q, q.Prime ∧ q ∣ padicValNat 2 n ∧ q ≤ 9000
  · have := h1 n h hiff he hpar x4 x5 x6 hgt hS' hy x8
    omega
  · have hgt' : ∀ q, q.Prime → q ∣ padicValNat 2 n → 9000 < q := by
      intro q hq hqa 
      by_contra hc
      exact hy ⟨q, hq, hqa, by omega⟩
    have := h2 n h hiff he hpar x4 x5 x6 hgt' x8
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
