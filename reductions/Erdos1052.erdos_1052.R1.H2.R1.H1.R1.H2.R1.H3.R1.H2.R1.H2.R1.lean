import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1
-- (5 is the only repeated odd prime of n, e = n.factorization 5 > 283 with e = 4 mod 8, e no odd multiple of d for 3 <= d <= 283 (d <> 4), 313, 157 and 79 divide n, and the parent's conditions on a = padicValNat 2 n)
-- by whether e = n.factorization 5 is an odd multiple of 284 (the smallest class d = 4 mod 8 above 283 that
-- is still open), after excluding 199 further classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: e is an ODD MULTIPLE of d when e mod 2d = d; then 5^d + 1 divides 5^e + 1.
-- Balance equation: (2^a + 1)(1 + 5^e) prod (p + 1) = 2^(a+1) 5^e prod p over the simple odd primes p.
-- As e = 4 mod 8, only classes d with v2(d) = 2 carry information.
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   w9_sieve: e is no odd multiple of any of 199 values d = 4 mod 8, 292 <= d <= 10012, none of them
--   an odd multiple of a class d <= 283 excluded upstream. Each case: primes of 5^d + 1 are simple primes of n
--   (they divide 1 + 5^e), odd primes other than 5 of p + 1 for a simple p are simple again, and the chain ends in
--   a prime with two sources (77), a prime dividing both 5^d+1 and some p+1 (3), a square dividing some p+1 (119).
--   Primes above 4.3 * 10^7 carry a Lucas certificate (theorems lp_<p>). The comment on each case names the contradiction.
--
-- H1 (OPEN): the parent conditions, the new classes, and e mod 568 = 284.
-- H2 (OPEN): the parent conditions, the new classes, and e mod 568 <> 284.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1 hiding H1 H2 H3 main

-- H1: e is an odd multiple of 284.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ), padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 8 = 4 →
    313 ∣ n →
    157 ∣ n →
    79 ∣ n →
    padicValNat 2 n % 52 ≠ 26 →
    (∀ d ∈ ([292, 356, 388, 428, 436, 524, 548, 604, 652, 692, 716, 724, 772, 916, 932, 956, 964, 1004, 1076, 1084, 1124, 1132, 1172, 1244, 1268, 1324, 1388, 1396, 1436, 1492, 1588, 1604, 1676, 1724, 1732, 1756, 1796, 1844, 1868, 1916, 1964, 2036, 2084, 2092, 2164, 2228, 2284, 2308, 2396, 2452, 2476, 2524, 2564, 2636, 2644, 2708, 2732, 2804, 2908, 2932, 2956, 2972, 3028, 3044, 3092, 3188, 3236, 3244, 3284, 3292, 3308, 3356, 3412, 3428, 3452, 3508, 3524, 3548, 3644, 3676, 3716, 3748, 3788, 3868, 3908, 3932, 3964, 3988, 4036, 4124, 4156, 4244, 4276, 4364, 4372, 4388, 4412, 4492, 4516, 4604, 4612, 4748, 4852, 4868, 4916, 4924, 4996, 5036, 5108, 5116, 5132, 5156, 5228, 5276, 5308, 5468, 5492, 5636, 5692, 5708, 5716, 5732, 5756, 5804, 5812, 5924, 5948, 5956, 5996, 6044, 6212, 6236, 6316, 6332, 6388, 6436, 6476, 6484, 6508, 6548, 6668, 6772, 6796, 6884, 6892, 6932, 6964, 7012, 7148, 7204, 7292, 7324, 7388, 7444, 7508, 7516, 7652, 7732, 7796, 7804, 7892, 7916, 7972, 7996, 8012, 8108, 8116, 8156, 8212, 8276, 8332, 8452, 8516, 8524, 8548, 8572, 8612, 8828, 8852, 8972, 9148, 9172, 9188, 9236, 9356, 9364, 9388, 9404, 9508, 9524, 9556, 9644, 9668, 9692, 9748, 9788, 9868, 9892, 10012] : List ℕ), n.factorization 5 % (2 * d) ≠ d) →
    n.factorization 5 % 568 = 284 →
    padicValNat 2 n ≤ A

-- H2: e is no odd multiple of 284.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ), padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 8 = 4 →
    313 ∣ n →
    157 ∣ n →
    79 ∣ n →
    padicValNat 2 n % 52 ≠ 26 →
    (∀ d ∈ ([292, 356, 388, 428, 436, 524, 548, 604, 652, 692, 716, 724, 772, 916, 932, 956, 964, 1004, 1076, 1084, 1124, 1132, 1172, 1244, 1268, 1324, 1388, 1396, 1436, 1492, 1588, 1604, 1676, 1724, 1732, 1756, 1796, 1844, 1868, 1916, 1964, 2036, 2084, 2092, 2164, 2228, 2284, 2308, 2396, 2452, 2476, 2524, 2564, 2636, 2644, 2708, 2732, 2804, 2908, 2932, 2956, 2972, 3028, 3044, 3092, 3188, 3236, 3244, 3284, 3292, 3308, 3356, 3412, 3428, 3452, 3508, 3524, 3548, 3644, 3676, 3716, 3748, 3788, 3868, 3908, 3932, 3964, 3988, 4036, 4124, 4156, 4244, 4276, 4364, 4372, 4388, 4412, 4492, 4516, 4604, 4612, 4748, 4852, 4868, 4916, 4924, 4996, 5036, 5108, 5116, 5132, 5156, 5228, 5276, 5308, 5468, 5492, 5636, 5692, 5708, 5716, 5732, 5756, 5804, 5812, 5924, 5948, 5956, 5996, 6044, 6212, 6236, 6316, 6332, 6388, 6436, 6476, 6484, 6508, 6548, 6668, 6772, 6796, 6884, 6892, 6932, 6964, 7012, 7148, 7204, 7292, 7324, 7388, 7444, 7508, 7516, 7652, 7732, 7796, 7804, 7892, 7916, 7972, 7996, 8012, 8108, 8116, 8156, 8212, 8276, 8332, 8452, 8516, 8524, 8548, 8572, 8612, 8828, 8852, 8972, 9148, 9172, 9188, 9236, 9356, 9364, 9388, 9404, 9508, 9524, 9556, 9644, 9668, 9692, 9748, 9788, 9868, 9892, 10012] : List ℕ), n.factorization 5 % (2 * d) ≠ d) →
    n.factorization 5 % 568 ≠ 284 →
    padicValNat 2 n ≤ A

-- Section 1. Primality certificates and the new sieve.

theorem lp_50077273 : Nat.Prime 50077273 := by
  refine lucas_primality 50077273 (10 : ZMod 50077273) ?_ (fun q hq hd => ?_)
  · rw [show 50077273 - 1 = 50077272 from by norm_num]
    reduce_mod_char
  · have e : 50077273 - 1 = [2 ^ 3, 3 ^ 1, 7 ^ 1, 173 ^ 1, 1723 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50077273 - 1) / 2 = 25038636 from by norm_num]
      have h2 : (10 : ZMod 50077273) ^ 25038636 = ((50077272 : ℕ) : ZMod 50077273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50077273 - 1) / 3 = 16692424 from by norm_num]
      have h2 : (10 : ZMod 50077273) ^ 16692424 = ((37857126 : ℕ) : ZMod 50077273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50077273 - 1) / 7 = 7153896 from by norm_num]
      have h2 : (10 : ZMod 50077273) ^ 7153896 = ((31241813 : ℕ) : ZMod 50077273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50077273 - 1) / 173 = 289464 from by norm_num]
      have h2 : (10 : ZMod 50077273) ^ 289464 = ((34891753 : ℕ) : ZMod 50077273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50077273 - 1) / 1723 = 29064 from by norm_num]
      have h2 : (10 : ZMod 50077273) ^ 29064 = ((12028470 : ℕ) : ZMod 50077273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_51230561 : Nat.Prime 51230561 := by
  refine lucas_primality 51230561 (6 : ZMod 51230561) ?_ (fun q hq hd => ?_)
  · rw [show 51230561 - 1 = 51230560 from by norm_num]
    reduce_mod_char
  · have e : 51230561 - 1 = [2 ^ 5, 5 ^ 1, 199 ^ 1, 1609 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (51230561 - 1) / 2 = 25615280 from by norm_num]
      have h2 : (6 : ZMod 51230561) ^ 25615280 = ((51230560 : ℕ) : ZMod 51230561) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (51230561 - 1) / 5 = 10246112 from by norm_num]
      have h2 : (6 : ZMod 51230561) ^ 10246112 = ((3733776 : ℕ) : ZMod 51230561) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (51230561 - 1) / 199 = 257440 from by norm_num]
      have h2 : (6 : ZMod 51230561) ^ 257440 = ((25201993 : ℕ) : ZMod 51230561) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (51230561 - 1) / 1609 = 31840 from by norm_num]
      have h2 : (6 : ZMod 51230561) ^ 31840 = ((39256153 : ℕ) : ZMod 51230561) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_51524953 : Nat.Prime 51524953 := by
  refine lucas_primality 51524953 (10 : ZMod 51524953) ?_ (fun q hq hd => ?_)
  · rw [show 51524953 - 1 = 51524952 from by norm_num]
    reduce_mod_char
  · have e : 51524953 - 1 = [2 ^ 3, 3 ^ 1, 163 ^ 1, 13171 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (51524953 - 1) / 2 = 25762476 from by norm_num]
      have h2 : (10 : ZMod 51524953) ^ 25762476 = ((51524952 : ℕ) : ZMod 51524953) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (51524953 - 1) / 3 = 17174984 from by norm_num]
      have h2 : (10 : ZMod 51524953) ^ 17174984 = ((11975196 : ℕ) : ZMod 51524953) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (51524953 - 1) / 163 = 316104 from by norm_num]
      have h2 : (10 : ZMod 51524953) ^ 316104 = ((4839645 : ℕ) : ZMod 51524953) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (51524953 - 1) / 13171 = 3912 from by norm_num]
      have h2 : (10 : ZMod 51524953) ^ 3912 = ((5390752 : ℕ) : ZMod 51524953) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_56643329 : Nat.Prime 56643329 := by
  refine lucas_primality 56643329 (3 : ZMod 56643329) ?_ (fun q hq hd => ?_)
  · rw [show 56643329 - 1 = 56643328 from by norm_num]
    reduce_mod_char
  · have e : 56643329 - 1 = [2 ^ 8, 7 ^ 1, 73 ^ 1, 433 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (56643329 - 1) / 2 = 28321664 from by norm_num]
      have h2 : (3 : ZMod 56643329) ^ 28321664 = ((56643328 : ℕ) : ZMod 56643329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (56643329 - 1) / 7 = 8091904 from by norm_num]
      have h2 : (3 : ZMod 56643329) ^ 8091904 = ((15694451 : ℕ) : ZMod 56643329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (56643329 - 1) / 73 = 775936 from by norm_num]
      have h2 : (3 : ZMod 56643329) ^ 775936 = ((23130751 : ℕ) : ZMod 56643329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (56643329 - 1) / 433 = 130816 from by norm_num]
      have h2 : (3 : ZMod 56643329) ^ 130816 = ((47999724 : ℕ) : ZMod 56643329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_60957601 : Nat.Prime 60957601 := by
  refine lucas_primality 60957601 (7 : ZMod 60957601) ?_ (fun q hq hd => ?_)
  · rw [show 60957601 - 1 = 60957600 from by norm_num]
    reduce_mod_char
  · have e : 60957601 - 1 = [2 ^ 5, 3 ^ 1, 5 ^ 2, 11 ^ 1, 2309 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (60957601 - 1) / 2 = 30478800 from by norm_num]
      have h2 : (7 : ZMod 60957601) ^ 30478800 = ((60957600 : ℕ) : ZMod 60957601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (60957601 - 1) / 3 = 20319200 from by norm_num]
      have h2 : (7 : ZMod 60957601) ^ 20319200 = ((59471890 : ℕ) : ZMod 60957601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (60957601 - 1) / 5 = 12191520 from by norm_num]
      have h2 : (7 : ZMod 60957601) ^ 12191520 = ((18504699 : ℕ) : ZMod 60957601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (60957601 - 1) / 11 = 5541600 from by norm_num]
      have h2 : (7 : ZMod 60957601) ^ 5541600 = ((16723650 : ℕ) : ZMod 60957601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (60957601 - 1) / 2309 = 26400 from by norm_num]
      have h2 : (7 : ZMod 60957601) ^ 26400 = ((17352359 : ℕ) : ZMod 60957601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_69287993 : Nat.Prime 69287993 := by
  refine lucas_primality 69287993 (3 : ZMod 69287993) ?_ (fun q hq hd => ?_)
  · rw [show 69287993 - 1 = 69287992 from by norm_num]
    reduce_mod_char
  · have e : 69287993 - 1 = [2 ^ 3, 797 ^ 1, 10867 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (69287993 - 1) / 2 = 34643996 from by norm_num]
      have h2 : (3 : ZMod 69287993) ^ 34643996 = ((69287992 : ℕ) : ZMod 69287993) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (69287993 - 1) / 797 = 86936 from by norm_num]
      have h2 : (3 : ZMod 69287993) ^ 86936 = ((54003285 : ℕ) : ZMod 69287993) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (69287993 - 1) / 10867 = 6376 from by norm_num]
      have h2 : (3 : ZMod 69287993) ^ 6376 = ((30228907 : ℕ) : ZMod 69287993) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_72552457 : Nat.Prime 72552457 := by
  refine lucas_primality 72552457 (7 : ZMod 72552457) ?_ (fun q hq hd => ?_)
  · rw [show 72552457 - 1 = 72552456 from by norm_num]
    reduce_mod_char
  · have e : 72552457 - 1 = [2 ^ 3, 3 ^ 3, 383 ^ 1, 877 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (72552457 - 1) / 2 = 36276228 from by norm_num]
      have h2 : (7 : ZMod 72552457) ^ 36276228 = ((72552456 : ℕ) : ZMod 72552457) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (72552457 - 1) / 3 = 24184152 from by norm_num]
      have h2 : (7 : ZMod 72552457) ^ 24184152 = ((38205607 : ℕ) : ZMod 72552457) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (72552457 - 1) / 383 = 189432 from by norm_num]
      have h2 : (7 : ZMod 72552457) ^ 189432 = ((60168858 : ℕ) : ZMod 72552457) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (72552457 - 1) / 877 = 82728 from by norm_num]
      have h2 : (7 : ZMod 72552457) ^ 82728 = ((70604822 : ℕ) : ZMod 72552457) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_85399681 : Nat.Prime 85399681 := by
  refine lucas_primality 85399681 (7 : ZMod 85399681) ?_ (fun q hq hd => ?_)
  · rw [show 85399681 - 1 = 85399680 from by norm_num]
    reduce_mod_char
  · have e : 85399681 - 1 = [2 ^ 7, 3 ^ 1, 5 ^ 1, 19 ^ 1, 2341 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (85399681 - 1) / 2 = 42699840 from by norm_num]
      have h2 : (7 : ZMod 85399681) ^ 42699840 = ((85399680 : ℕ) : ZMod 85399681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (85399681 - 1) / 3 = 28466560 from by norm_num]
      have h2 : (7 : ZMod 85399681) ^ 28466560 = ((18868503 : ℕ) : ZMod 85399681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (85399681 - 1) / 5 = 17079936 from by norm_num]
      have h2 : (7 : ZMod 85399681) ^ 17079936 = ((20008686 : ℕ) : ZMod 85399681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (85399681 - 1) / 19 = 4494720 from by norm_num]
      have h2 : (7 : ZMod 85399681) ^ 4494720 = ((6358192 : ℕ) : ZMod 85399681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (85399681 - 1) / 2341 = 36480 from by norm_num]
      have h2 : (7 : ZMod 85399681) ^ 36480 = ((38904282 : ℕ) : ZMod 85399681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_88157897 : Nat.Prime 88157897 := by
  refine lucas_primality 88157897 (3 : ZMod 88157897) ?_ (fun q hq hd => ?_)
  · rw [show 88157897 - 1 = 88157896 from by norm_num]
    reduce_mod_char
  · have e : 88157897 - 1 = [2 ^ 3, 23 ^ 1, 283 ^ 1, 1693 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (88157897 - 1) / 2 = 44078948 from by norm_num]
      have h2 : (3 : ZMod 88157897) ^ 44078948 = ((88157896 : ℕ) : ZMod 88157897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (88157897 - 1) / 23 = 3832952 from by norm_num]
      have h2 : (3 : ZMod 88157897) ^ 3832952 = ((83117411 : ℕ) : ZMod 88157897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (88157897 - 1) / 283 = 311512 from by norm_num]
      have h2 : (3 : ZMod 88157897) ^ 311512 = ((77528109 : ℕ) : ZMod 88157897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (88157897 - 1) / 1693 = 52072 from by norm_num]
      have h2 : (3 : ZMod 88157897) ^ 52072 = ((27647589 : ℕ) : ZMod 88157897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_93375281 : Nat.Prime 93375281 := by
  refine lucas_primality 93375281 (3 : ZMod 93375281) ?_ (fun q hq hd => ?_)
  · rw [show 93375281 - 1 = 93375280 from by norm_num]
    reduce_mod_char
  · have e : 93375281 - 1 = [2 ^ 4, 5 ^ 1, 269 ^ 1, 4339 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (93375281 - 1) / 2 = 46687640 from by norm_num]
      have h2 : (3 : ZMod 93375281) ^ 46687640 = ((93375280 : ℕ) : ZMod 93375281) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (93375281 - 1) / 5 = 18675056 from by norm_num]
      have h2 : (3 : ZMod 93375281) ^ 18675056 = ((57255716 : ℕ) : ZMod 93375281) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (93375281 - 1) / 269 = 347120 from by norm_num]
      have h2 : (3 : ZMod 93375281) ^ 347120 = ((75537117 : ℕ) : ZMod 93375281) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (93375281 - 1) / 4339 = 21520 from by norm_num]
      have h2 : (3 : ZMod 93375281) ^ 21520 = ((26881167 : ℕ) : ZMod 93375281) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_103862393 : Nat.Prime 103862393 := by
  refine lucas_primality 103862393 (3 : ZMod 103862393) ?_ (fun q hq hd => ?_)
  · rw [show 103862393 - 1 = 103862392 from by norm_num]
    reduce_mod_char
  · have e : 103862393 - 1 = [2 ^ 3, 521 ^ 1, 24919 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (103862393 - 1) / 2 = 51931196 from by norm_num]
      have h2 : (3 : ZMod 103862393) ^ 51931196 = ((103862392 : ℕ) : ZMod 103862393) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (103862393 - 1) / 521 = 199352 from by norm_num]
      have h2 : (3 : ZMod 103862393) ^ 199352 = ((44686749 : ℕ) : ZMod 103862393) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (103862393 - 1) / 24919 = 4168 from by norm_num]
      have h2 : (3 : ZMod 103862393) ^ 4168 = ((22508191 : ℕ) : ZMod 103862393) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_106328153 : Nat.Prime 106328153 := by
  refine lucas_primality 106328153 (3 : ZMod 106328153) ?_ (fun q hq hd => ?_)
  · rw [show 106328153 - 1 = 106328152 from by norm_num]
    reduce_mod_char
  · have e : 106328153 - 1 = [2 ^ 3, 7 ^ 1, 29 ^ 1, 233 ^ 1, 281 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (106328153 - 1) / 2 = 53164076 from by norm_num]
      have h2 : (3 : ZMod 106328153) ^ 53164076 = ((106328152 : ℕ) : ZMod 106328153) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (106328153 - 1) / 7 = 15189736 from by norm_num]
      have h2 : (3 : ZMod 106328153) ^ 15189736 = ((22858431 : ℕ) : ZMod 106328153) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (106328153 - 1) / 29 = 3666488 from by norm_num]
      have h2 : (3 : ZMod 106328153) ^ 3666488 = ((30930008 : ℕ) : ZMod 106328153) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (106328153 - 1) / 233 = 456344 from by norm_num]
      have h2 : (3 : ZMod 106328153) ^ 456344 = ((103812309 : ℕ) : ZMod 106328153) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (106328153 - 1) / 281 = 378392 from by norm_num]
      have h2 : (3 : ZMod 106328153) ^ 378392 = ((66811705 : ℕ) : ZMod 106328153) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_110455897 : Nat.Prime 110455897 := by
  refine lucas_primality 110455897 (7 : ZMod 110455897) ?_ (fun q hq hd => ?_)
  · rw [show 110455897 - 1 = 110455896 from by norm_num]
    reduce_mod_char
  · have e : 110455897 - 1 = [2 ^ 3, 3 ^ 1, 29 ^ 1, 151 ^ 1, 1051 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (110455897 - 1) / 2 = 55227948 from by norm_num]
      have h2 : (7 : ZMod 110455897) ^ 55227948 = ((110455896 : ℕ) : ZMod 110455897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (110455897 - 1) / 3 = 36818632 from by norm_num]
      have h2 : (7 : ZMod 110455897) ^ 36818632 = ((20790480 : ℕ) : ZMod 110455897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (110455897 - 1) / 29 = 3808824 from by norm_num]
      have h2 : (7 : ZMod 110455897) ^ 3808824 = ((49055566 : ℕ) : ZMod 110455897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (110455897 - 1) / 151 = 731496 from by norm_num]
      have h2 : (7 : ZMod 110455897) ^ 731496 = ((59973848 : ℕ) : ZMod 110455897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (110455897 - 1) / 1051 = 105096 from by norm_num]
      have h2 : (7 : ZMod 110455897) ^ 105096 = ((39554090 : ℕ) : ZMod 110455897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_111603913 : Nat.Prime 111603913 := by
  refine lucas_primality 111603913 (13 : ZMod 111603913) ?_ (fun q hq hd => ?_)
  · rw [show 111603913 - 1 = 111603912 from by norm_num]
    reduce_mod_char
  · have e : 111603913 - 1 = [2 ^ 3, 3 ^ 1, 7 ^ 1, 17 ^ 1, 23 ^ 1, 1699 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (111603913 - 1) / 2 = 55801956 from by norm_num]
      have h2 : (13 : ZMod 111603913) ^ 55801956 = ((111603912 : ℕ) : ZMod 111603913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (111603913 - 1) / 3 = 37201304 from by norm_num]
      have h2 : (13 : ZMod 111603913) ^ 37201304 = ((44182258 : ℕ) : ZMod 111603913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (111603913 - 1) / 7 = 15943416 from by norm_num]
      have h2 : (13 : ZMod 111603913) ^ 15943416 = ((47823110 : ℕ) : ZMod 111603913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (111603913 - 1) / 17 = 6564936 from by norm_num]
      have h2 : (13 : ZMod 111603913) ^ 6564936 = ((46551470 : ℕ) : ZMod 111603913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (111603913 - 1) / 23 = 4852344 from by norm_num]
      have h2 : (13 : ZMod 111603913) ^ 4852344 = ((72001259 : ℕ) : ZMod 111603913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (111603913 - 1) / 1699 = 65688 from by norm_num]
      have h2 : (13 : ZMod 111603913) ^ 65688 = ((83929842 : ℕ) : ZMod 111603913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_125151997 : Nat.Prime 125151997 := by
  refine lucas_primality 125151997 (7 : ZMod 125151997) ?_ (fun q hq hd => ?_)
  · rw [show 125151997 - 1 = 125151996 from by norm_num]
    reduce_mod_char
  · have e : 125151997 - 1 = [2 ^ 2, 3 ^ 1, 1319 ^ 1, 7907 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (125151997 - 1) / 2 = 62575998 from by norm_num]
      have h2 : (7 : ZMod 125151997) ^ 62575998 = ((125151996 : ℕ) : ZMod 125151997) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (125151997 - 1) / 3 = 41717332 from by norm_num]
      have h2 : (7 : ZMod 125151997) ^ 41717332 = ((6545946 : ℕ) : ZMod 125151997) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (125151997 - 1) / 1319 = 94884 from by norm_num]
      have h2 : (7 : ZMod 125151997) ^ 94884 = ((37753169 : ℕ) : ZMod 125151997) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (125151997 - 1) / 7907 = 15828 from by norm_num]
      have h2 : (7 : ZMod 125151997) ^ 15828 = ((99665486 : ℕ) : ZMod 125151997) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_131399729 : Nat.Prime 131399729 := by
  refine lucas_primality 131399729 (3 : ZMod 131399729) ?_ (fun q hq hd => ?_)
  · rw [show 131399729 - 1 = 131399728 from by norm_num]
    reduce_mod_char
  · have e : 131399729 - 1 = [2 ^ 4, 37 ^ 1, 173 ^ 1, 1283 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (131399729 - 1) / 2 = 65699864 from by norm_num]
      have h2 : (3 : ZMod 131399729) ^ 65699864 = ((131399728 : ℕ) : ZMod 131399729) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (131399729 - 1) / 37 = 3551344 from by norm_num]
      have h2 : (3 : ZMod 131399729) ^ 3551344 = ((31013400 : ℕ) : ZMod 131399729) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (131399729 - 1) / 173 = 759536 from by norm_num]
      have h2 : (3 : ZMod 131399729) ^ 759536 = ((103818607 : ℕ) : ZMod 131399729) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (131399729 - 1) / 1283 = 102416 from by norm_num]
      have h2 : (3 : ZMod 131399729) ^ 102416 = ((13118741 : ℕ) : ZMod 131399729) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_141746873 : Nat.Prime 141746873 := by
  refine lucas_primality 141746873 (3 : ZMod 141746873) ?_ (fun q hq hd => ?_)
  · rw [show 141746873 - 1 = 141746872 from by norm_num]
    reduce_mod_char
  · have e : 141746873 - 1 = [2 ^ 3, 1949 ^ 1, 9091 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (141746873 - 1) / 2 = 70873436 from by norm_num]
      have h2 : (3 : ZMod 141746873) ^ 70873436 = ((141746872 : ℕ) : ZMod 141746873) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (141746873 - 1) / 1949 = 72728 from by norm_num]
      have h2 : (3 : ZMod 141746873) ^ 72728 = ((138227016 : ℕ) : ZMod 141746873) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (141746873 - 1) / 9091 = 15592 from by norm_num]
      have h2 : (3 : ZMod 141746873) ^ 15592 = ((21546311 : ℕ) : ZMod 141746873) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_171971809 : Nat.Prime 171971809 := by
  refine lucas_primality 171971809 (47 : ZMod 171971809) ?_ (fun q hq hd => ?_)
  · rw [show 171971809 - 1 = 171971808 from by norm_num]
    reduce_mod_char
  · have e : 171971809 - 1 = [2 ^ 5, 3 ^ 1, 743 ^ 1, 2411 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (171971809 - 1) / 2 = 85985904 from by norm_num]
      have h2 : (47 : ZMod 171971809) ^ 85985904 = ((171971808 : ℕ) : ZMod 171971809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (171971809 - 1) / 3 = 57323936 from by norm_num]
      have h2 : (47 : ZMod 171971809) ^ 57323936 = ((149974059 : ℕ) : ZMod 171971809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (171971809 - 1) / 743 = 231456 from by norm_num]
      have h2 : (47 : ZMod 171971809) ^ 231456 = ((110556896 : ℕ) : ZMod 171971809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (171971809 - 1) / 2411 = 71328 from by norm_num]
      have h2 : (47 : ZMod 171971809) ^ 71328 = ((95457425 : ℕ) : ZMod 171971809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_196956233 : Nat.Prime 196956233 := by
  refine lucas_primality 196956233 (3 : ZMod 196956233) ?_ (fun q hq hd => ?_)
  · rw [show 196956233 - 1 = 196956232 from by norm_num]
    reduce_mod_char
  · have e : 196956233 - 1 = [2 ^ 3, 11 ^ 1, 1123 ^ 1, 1993 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (196956233 - 1) / 2 = 98478116 from by norm_num]
      have h2 : (3 : ZMod 196956233) ^ 98478116 = ((196956232 : ℕ) : ZMod 196956233) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (196956233 - 1) / 11 = 17905112 from by norm_num]
      have h2 : (3 : ZMod 196956233) ^ 17905112 = ((6722318 : ℕ) : ZMod 196956233) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (196956233 - 1) / 1123 = 175384 from by norm_num]
      have h2 : (3 : ZMod 196956233) ^ 175384 = ((40161737 : ℕ) : ZMod 196956233) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (196956233 - 1) / 1993 = 98824 from by norm_num]
      have h2 : (3 : ZMod 196956233) ^ 98824 = ((109667887 : ℕ) : ZMod 196956233) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_209834161 : Nat.Prime 209834161 := by
  refine lucas_primality 209834161 (7 : ZMod 209834161) ?_ (fun q hq hd => ?_)
  · rw [show 209834161 - 1 = 209834160 from by norm_num]
    reduce_mod_char
  · have e : 209834161 - 1 = [2 ^ 4, 3 ^ 1, 5 ^ 1, 797 ^ 1, 1097 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (209834161 - 1) / 2 = 104917080 from by norm_num]
      have h2 : (7 : ZMod 209834161) ^ 104917080 = ((209834160 : ℕ) : ZMod 209834161) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (209834161 - 1) / 3 = 69944720 from by norm_num]
      have h2 : (7 : ZMod 209834161) ^ 69944720 = ((29967288 : ℕ) : ZMod 209834161) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (209834161 - 1) / 5 = 41966832 from by norm_num]
      have h2 : (7 : ZMod 209834161) ^ 41966832 = ((84041721 : ℕ) : ZMod 209834161) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (209834161 - 1) / 797 = 263280 from by norm_num]
      have h2 : (7 : ZMod 209834161) ^ 263280 = ((13253752 : ℕ) : ZMod 209834161) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (209834161 - 1) / 1097 = 191280 from by norm_num]
      have h2 : (7 : ZMod 209834161) ^ 191280 = ((148058984 : ℕ) : ZMod 209834161) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_243028609 : Nat.Prime 243028609 := by
  refine lucas_primality 243028609 (7 : ZMod 243028609) ?_ (fun q hq hd => ?_)
  · rw [show 243028609 - 1 = 243028608 from by norm_num]
    reduce_mod_char
  · have e : 243028609 - 1 = [2 ^ 7, 3 ^ 1, 769 ^ 1, 823 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (243028609 - 1) / 2 = 121514304 from by norm_num]
      have h2 : (7 : ZMod 243028609) ^ 121514304 = ((243028608 : ℕ) : ZMod 243028609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (243028609 - 1) / 3 = 81009536 from by norm_num]
      have h2 : (7 : ZMod 243028609) ^ 81009536 = ((136389425 : ℕ) : ZMod 243028609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (243028609 - 1) / 769 = 316032 from by norm_num]
      have h2 : (7 : ZMod 243028609) ^ 316032 = ((227123260 : ℕ) : ZMod 243028609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (243028609 - 1) / 823 = 295296 from by norm_num]
      have h2 : (7 : ZMod 243028609) ^ 295296 = ((219819339 : ℕ) : ZMod 243028609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_246127033 : Nat.Prime 246127033 := by
  refine lucas_primality 246127033 (7 : ZMod 246127033) ?_ (fun q hq hd => ?_)
  · rw [show 246127033 - 1 = 246127032 from by norm_num]
    reduce_mod_char
  · have e : 246127033 - 1 = [2 ^ 3, 3 ^ 3, 293 ^ 1, 3889 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (246127033 - 1) / 2 = 123063516 from by norm_num]
      have h2 : (7 : ZMod 246127033) ^ 123063516 = ((246127032 : ℕ) : ZMod 246127033) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (246127033 - 1) / 3 = 82042344 from by norm_num]
      have h2 : (7 : ZMod 246127033) ^ 82042344 = ((202505480 : ℕ) : ZMod 246127033) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (246127033 - 1) / 293 = 840024 from by norm_num]
      have h2 : (7 : ZMod 246127033) ^ 840024 = ((112086339 : ℕ) : ZMod 246127033) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (246127033 - 1) / 3889 = 63288 from by norm_num]
      have h2 : (7 : ZMod 246127033) ^ 63288 = ((58090915 : ℕ) : ZMod 246127033) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_250303993 : Nat.Prime 250303993 := by
  refine lucas_primality 250303993 (15 : ZMod 250303993) ?_ (fun q hq hd => ?_)
  · rw [show 250303993 - 1 = 250303992 from by norm_num]
    reduce_mod_char
  · have e : 250303993 - 1 = [2 ^ 3, 3 ^ 1, 1319 ^ 1, 7907 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (250303993 - 1) / 2 = 125151996 from by norm_num]
      have h2 : (15 : ZMod 250303993) ^ 125151996 = ((250303992 : ℕ) : ZMod 250303993) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (250303993 - 1) / 3 = 83434664 from by norm_num]
      have h2 : (15 : ZMod 250303993) ^ 83434664 = ((44551861 : ℕ) : ZMod 250303993) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (250303993 - 1) / 1319 = 189768 from by norm_num]
      have h2 : (15 : ZMod 250303993) ^ 189768 = ((220213765 : ℕ) : ZMod 250303993) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (250303993 - 1) / 7907 = 31656 from by norm_num]
      have h2 : (15 : ZMod 250303993) ^ 31656 = ((46762394 : ℕ) : ZMod 250303993) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_256812961 : Nat.Prime 256812961 := by
  refine lucas_primality 256812961 (13 : ZMod 256812961) ?_ (fun q hq hd => ?_)
  · rw [show 256812961 - 1 = 256812960 from by norm_num]
    reduce_mod_char
  · have e : 256812961 - 1 = [2 ^ 5, 3 ^ 1, 5 ^ 1, 571 ^ 1, 937 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (256812961 - 1) / 2 = 128406480 from by norm_num]
      have h2 : (13 : ZMod 256812961) ^ 128406480 = ((256812960 : ℕ) : ZMod 256812961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (256812961 - 1) / 3 = 85604320 from by norm_num]
      have h2 : (13 : ZMod 256812961) ^ 85604320 = ((9504593 : ℕ) : ZMod 256812961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (256812961 - 1) / 5 = 51362592 from by norm_num]
      have h2 : (13 : ZMod 256812961) ^ 51362592 = ((245777215 : ℕ) : ZMod 256812961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (256812961 - 1) / 571 = 449760 from by norm_num]
      have h2 : (13 : ZMod 256812961) ^ 449760 = ((15232223 : ℕ) : ZMod 256812961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (256812961 - 1) / 937 = 274080 from by norm_num]
      have h2 : (13 : ZMod 256812961) ^ 274080 = ((98888220 : ℕ) : ZMod 256812961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_310918537 : Nat.Prime 310918537 := by
  refine lucas_primality 310918537 (7 : ZMod 310918537) ?_ (fun q hq hd => ?_)
  · rw [show 310918537 - 1 = 310918536 from by norm_num]
    reduce_mod_char
  · have e : 310918537 - 1 = [2 ^ 3, 3 ^ 2, 47 ^ 1, 139 ^ 1, 661 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (310918537 - 1) / 2 = 155459268 from by norm_num]
      have h2 : (7 : ZMod 310918537) ^ 155459268 = ((310918536 : ℕ) : ZMod 310918537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (310918537 - 1) / 3 = 103639512 from by norm_num]
      have h2 : (7 : ZMod 310918537) ^ 103639512 = ((123776326 : ℕ) : ZMod 310918537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (310918537 - 1) / 47 = 6615288 from by norm_num]
      have h2 : (7 : ZMod 310918537) ^ 6615288 = ((100943926 : ℕ) : ZMod 310918537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (310918537 - 1) / 139 = 2236824 from by norm_num]
      have h2 : (7 : ZMod 310918537) ^ 2236824 = ((95336644 : ℕ) : ZMod 310918537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (310918537 - 1) / 661 = 470376 from by norm_num]
      have h2 : (7 : ZMod 310918537) ^ 470376 = ((231138172 : ℕ) : ZMod 310918537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_351050873 : Nat.Prime 351050873 := by
  refine lucas_primality 351050873 (3 : ZMod 351050873) ?_ (fun q hq hd => ?_)
  · rw [show 351050873 - 1 = 351050872 from by norm_num]
    reduce_mod_char
  · have e : 351050873 - 1 = [2 ^ 3, 317 ^ 1, 138427 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (351050873 - 1) / 2 = 175525436 from by norm_num]
      have h2 : (3 : ZMod 351050873) ^ 175525436 = ((351050872 : ℕ) : ZMod 351050873) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (351050873 - 1) / 317 = 1107416 from by norm_num]
      have h2 : (3 : ZMod 351050873) ^ 1107416 = ((203466877 : ℕ) : ZMod 351050873) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (351050873 - 1) / 138427 = 2536 from by norm_num]
      have h2 : (3 : ZMod 351050873) ^ 2536 = ((135112258 : ℕ) : ZMod 351050873) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_388230721 : Nat.Prime 388230721 := by
  refine lucas_primality 388230721 (13 : ZMod 388230721) ?_ (fun q hq hd => ?_)
  · rw [show 388230721 - 1 = 388230720 from by norm_num]
    reduce_mod_char
  · have e : 388230721 - 1 = [2 ^ 6, 3 ^ 1, 5 ^ 1, 283 ^ 1, 1429 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (388230721 - 1) / 2 = 194115360 from by norm_num]
      have h2 : (13 : ZMod 388230721) ^ 194115360 = ((388230720 : ℕ) : ZMod 388230721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (388230721 - 1) / 3 = 129410240 from by norm_num]
      have h2 : (13 : ZMod 388230721) ^ 129410240 = ((368177334 : ℕ) : ZMod 388230721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (388230721 - 1) / 5 = 77646144 from by norm_num]
      have h2 : (13 : ZMod 388230721) ^ 77646144 = ((238242915 : ℕ) : ZMod 388230721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (388230721 - 1) / 283 = 1371840 from by norm_num]
      have h2 : (13 : ZMod 388230721) ^ 1371840 = ((4209887 : ℕ) : ZMod 388230721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (388230721 - 1) / 1429 = 271680 from by norm_num]
      have h2 : (13 : ZMod 388230721) ^ 271680 = ((262779596 : ℕ) : ZMod 388230721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_753939521 : Nat.Prime 753939521 := by
  refine lucas_primality 753939521 (3 : ZMod 753939521) ?_ (fun q hq hd => ?_)
  · rw [show 753939521 - 1 = 753939520 from by norm_num]
    reduce_mod_char
  · have e : 753939521 - 1 = [2 ^ 6, 5 ^ 1, 701 ^ 1, 3361 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (753939521 - 1) / 2 = 376969760 from by norm_num]
      have h2 : (3 : ZMod 753939521) ^ 376969760 = ((753939520 : ℕ) : ZMod 753939521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (753939521 - 1) / 5 = 150787904 from by norm_num]
      have h2 : (3 : ZMod 753939521) ^ 150787904 = ((519843405 : ℕ) : ZMod 753939521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (753939521 - 1) / 701 = 1075520 from by norm_num]
      have h2 : (3 : ZMod 753939521) ^ 1075520 = ((52754821 : ℕ) : ZMod 753939521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (753939521 - 1) / 3361 = 224320 from by norm_num]
      have h2 : (3 : ZMod 753939521) ^ 224320 = ((366814233 : ℕ) : ZMod 753939521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_913066937 : Nat.Prime 913066937 := by
  refine lucas_primality 913066937 (3 : ZMod 913066937) ?_ (fun q hq hd => ?_)
  · rw [show 913066937 - 1 = 913066936 from by norm_num]
    reduce_mod_char
  · have e : 913066937 - 1 = [2 ^ 3, 919 ^ 1, 124193 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (913066937 - 1) / 2 = 456533468 from by norm_num]
      have h2 : (3 : ZMod 913066937) ^ 456533468 = ((913066936 : ℕ) : ZMod 913066937) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (913066937 - 1) / 919 = 993544 from by norm_num]
      have h2 : (3 : ZMod 913066937) ^ 993544 = ((212969128 : ℕ) : ZMod 913066937) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (913066937 - 1) / 124193 = 7352 from by norm_num]
      have h2 : (3 : ZMod 913066937) ^ 7352 = ((595059523 : ℕ) : ZMod 913066937) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_960511649 : Nat.Prime 960511649 := by
  refine lucas_primality 960511649 (3 : ZMod 960511649) ?_ (fun q hq hd => ?_)
  · rw [show 960511649 - 1 = 960511648 from by norm_num]
    reduce_mod_char
  · have e : 960511649 - 1 = [2 ^ 5, 23 ^ 3, 2467 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (960511649 - 1) / 2 = 480255824 from by norm_num]
      have h2 : (3 : ZMod 960511649) ^ 480255824 = ((960511648 : ℕ) : ZMod 960511649) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (960511649 - 1) / 23 = 41761376 from by norm_num]
      have h2 : (3 : ZMod 960511649) ^ 41761376 = ((201693071 : ℕ) : ZMod 960511649) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (960511649 - 1) / 2467 = 389344 from by norm_num]
      have h2 : (3 : ZMod 960511649) ^ 389344 = ((182926671 : ℕ) : ZMod 960511649) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem w9_c0 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ([292, 356, 388, 428, 436, 524, 548, 604, 652, 692, 716, 724, 772, 916, 932, 956, 964, 1004, 1076, 1084, 1124, 1132, 1172, 1244, 1268] : List ℕ), e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 292) h  -- d = 292: S3 7 [38907833, 463189]
    rw [show (5:ℕ) ^ 292 = (5 ^ 200) ^ 1 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g38907833 : 38907833 ∈ P := S7 38907833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38907833 (by norm_num))
    have g926377 : 926377 ∈ P := S1 926377 (by norm_num) (by norm_num) (hnz (by norm_num)) 38907833 g38907833 (by norm_num)
    have g463189 : 463189 ∈ P := S1 463189 (by norm_num) (by norm_num) (hnz (by norm_num)) 926377 g926377 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 38907833 g38907833 463189 g463189 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 356) h  -- d = 356: S6 3 [107]
    rw [show (5:ℕ) ^ 356 = (5 ^ 200) ^ 1 * 5 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 156 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2137 : 2137 ∈ P := S7 2137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2137 (by norm_num))
    have g1069 : 1069 ∈ P := S1 1069 (by norm_num) (by norm_num) (hnz (by norm_num)) 2137 g2137 (by norm_num)
    have g107 : 107 ∈ P := S1 107 (by norm_num) (by norm_num) (hnz (by norm_num)) 1069 g1069 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 107 g107 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 388) h  -- d = 388: S6 3 [55619]
    rw [show (5:ℕ) ^ 388 = (5 ^ 200) ^ 1 * 5 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 188 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2558473 : 2558473 ∈ P := S7 2558473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2558473 (by norm_num))
    have g55619 : 55619 ∈ P := S1 55619 (by norm_num) (by norm_num) (hnz (by norm_num)) 2558473 g2558473 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 55619 g55619 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 428) h  -- d = 428: S3 3 [857, 11]
    rw [show (5:ℕ) ^ 428 = (5 ^ 200) ^ 2 * 5 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 28 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g857 : 857 ∈ P := S7 857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 857 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 857 g857 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 857 g857 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 436) h  -- d = 436: S6 3 [464777]
    rw [show (5:ℕ) ^ 436 = (5 ^ 200) ^ 2 * 5 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 36 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g464777 : 464777 ∈ P := S7 464777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 464777 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 464777 g464777 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 524) h  -- d = 524: S6 11 [193357]
    rw [show (5:ℕ) ^ 524 = (5 ^ 200) ^ 2 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g386713 : 386713 ∈ P := S7 386713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 386713 (by norm_num))
    have g193357 : 193357 ∈ P := S1 193357 (by norm_num) (by norm_num) (hnz (by norm_num)) 386713 g386713 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 193357 g193357 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 548) h  -- d = 548: S6 3 [1097]
    rw [show (5:ℕ) ^ 548 = (5 ^ 200) ^ 2 * 5 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 148 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1097 : 1097 ∈ P := S7 1097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1097 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1097 g1097 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 604) h  -- d = 604: S6 7 [110455897]
    rw [show (5:ℕ) ^ 604 = (5 ^ 200) ^ 3 * 5 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 4 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g110455897 : 110455897 ∈ P := S7 110455897 lp_110455897 (by norm_num) (hnz (by norm_num)) (R 110455897 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 110455897 g110455897 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 652) h  -- d = 652: S3 3 [11, 2273]
    rw [show (5:ℕ) ^ 652 = (5 ^ 200) ^ 3 * 5 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 52 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g51524953 : 51524953 ∈ P := S7 51524953 lp_51524953 (by norm_num) (hnz (by norm_num)) (R 51524953 (by norm_num))
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 51524953 g51524953 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 109 g109 (by norm_num)
    have g18181 : 18181 ∈ P := S1 18181 (by norm_num) (by norm_num) (hnz (by norm_num)) 51524953 g51524953 (by norm_num)
    have g9091 : 9091 ∈ P := S1 9091 (by norm_num) (by norm_num) (hnz (by norm_num)) 18181 g18181 (by norm_num)
    have g2273 : 2273 ∈ P := S1 2273 (by norm_num) (by norm_num) (hnz (by norm_num)) 9091 g9091 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 2273 g2273 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 692) h  -- d = 692: S6 3 [13841]
    rw [show (5:ℕ) ^ 692 = (5 ^ 200) ^ 3 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13841 : 13841 ∈ P := S7 13841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13841 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 13841 g13841 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 716) h  -- d = 716: S3 3 [1433, 239]
    rw [show (5:ℕ) ^ 716 = (5 ^ 200) ^ 3 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1433 : 1433 ∈ P := S7 1433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1433 (by norm_num))
    have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 1433 g1433 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1433 g1433 239 g239 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 724) h  -- d = 724: S3 79 [8689, 157]
    rw [show (5:ℕ) ^ 724 = (5 ^ 200) ^ 3 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g8689 : 8689 ∈ P := S7 8689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8689 (by norm_num))
    have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 313 (by norm_num))
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
    exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 8689 g8689 157 g157 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 772) h  -- d = 772: S3 3 [3089, 16956209]
    rw [show (5:ℕ) ^ 772 = (5 ^ 200) ^ 3 * 5 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 172 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3089 : 3089 ∈ P := S7 3089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3089 (by norm_num))
    have g16956209 : 16956209 ∈ P := S7 16956209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16956209 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3089 g3089 16956209 g16956209 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 916) h  -- d = 916: S3 3 [5076473, 11]
    rw [show (5:ℕ) ^ 916 = (5 ^ 200) ^ 4 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5076473 : 5076473 ∈ P := S7 5076473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5076473 (by norm_num))
    have g1759 : 1759 ∈ P := S1 1759 (by norm_num) (by norm_num) (hnz (by norm_num)) 5076473 g5076473 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1759 g1759 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5076473 g5076473 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 932) h  -- d = 932: S3 3 [101, 1559]
    rw [show (5:ℕ) ^ 932 = (5 ^ 200) ^ 4 * 5 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 132 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5983441 : 5983441 ∈ P := S7 5983441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5983441 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 5983441 g5983441 (by norm_num)
    have g1559 : 1559 ∈ P := S1 1559 (by norm_num) (by norm_num) (hnz (by norm_num)) 5983441 g5983441 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 101 g101 1559 g1559 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 956) h  -- d = 956: S3 3 [1913, 11]
    rw [show (5:ℕ) ^ 956 = (5 ^ 200) ^ 4 * 5 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 156 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1913 : 1913 ∈ P := S7 1913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1913 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1913 g1913 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1913 g1913 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 964) h  -- d = 964: S3 79 [157, 631]
    rw [show (5:ℕ) ^ 964 = (5 ^ 200) ^ 4 * 5 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 164 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 313 (by norm_num))
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
    have g17101361 : 17101361 ∈ P := S7 17101361 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17101361 (by norm_num))
    have g631 : 631 ∈ P := S1 631 (by norm_num) (by norm_num) (hnz (by norm_num)) 17101361 g17101361 (by norm_num)
    exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 631 g631 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1004) h  -- d = 1004: S6 3 [14057]
    rw [show (5:ℕ) ^ 1004 = (5 ^ 200) ^ 5 * 5 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 5 * 5 ^ 4 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g14057 : 14057 ∈ P := S7 14057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14057 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 14057 g14057 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1076) h  -- d = 1076: S3 3 [2153, 93375281]
    rw [show (5:ℕ) ^ 1076 = (5 ^ 200) ^ 5 * 5 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 5 * 5 ^ 76 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2153 : 2153 ∈ P := S7 2153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2153 (by norm_num))
    have g93375281 : 93375281 ∈ P := S7 93375281 lp_93375281 (by norm_num) (hnz (by norm_num)) (R 93375281 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2153 g2153 93375281 g93375281 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1084) h  -- d = 1084: S6 3 [431]
    rw [show (5:ℕ) ^ 1084 = (5 ^ 200) ^ 5 * 5 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 5 * 5 ^ 84 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5677993 : 5677993 ∈ P := S7 5677993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5677993 (by norm_num))
    have g431 : 431 ∈ P := S1 431 (by norm_num) (by norm_num) (hnz (by norm_num)) 5677993 g5677993 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 431 g431 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1124) h  -- d = 1124: S3 79 [106328153, 157]
    rw [show (5:ℕ) ^ 1124 = (5 ^ 200) ^ 5 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 5 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g106328153 : 106328153 ∈ P := S7 106328153 lp_106328153 (by norm_num) (hnz (by norm_num)) (R 106328153 (by norm_num))
    have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 313 (by norm_num))
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
    exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 106328153 g106328153 157 g157 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1132) h  -- d = 1132: S6 3 [520721]
    rw [show (5:ℕ) ^ 1132 = (5 ^ 200) ^ 5 * 5 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 5 * 5 ^ 132 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g520721 : 520721 ∈ P := S7 520721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 520721 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 520721 g520721 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1172) h  -- d = 1172: S6 37 [246127033]
    rw [show (5:ℕ) ^ 1172 = (5 ^ 200) ^ 5 * 5 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 5 * 5 ^ 172 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g246127033 : 246127033 ∈ P := S7 246127033 lp_246127033 (by norm_num) (hnz (by norm_num)) (R 246127033 (by norm_num))
    exact S6 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 246127033 g246127033 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1244) h  -- d = 1244: S6 3 [6682769]
    rw [show (5:ℕ) ^ 1244 = (5 ^ 200) ^ 6 * 5 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 44 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g6682769 : 6682769 ∈ P := S7 6682769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6682769 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6682769 g6682769 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1268) h  -- d = 1268: S3 3 [351050873, 4127]
    rw [show (5:ℕ) ^ 1268 = (5 ^ 200) ^ 6 * 5 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 68 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g351050873 : 351050873 ∈ P := S7 351050873 lp_351050873 (by norm_num) (hnz (by norm_num)) (R 351050873 (by norm_num))
    have g4127 : 4127 ∈ P := S1 4127 (by norm_num) (by norm_num) (hnz (by norm_num)) 351050873 g351050873 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 351050873 g351050873 4127 g4127 (by norm_num) (by norm_num)) (by norm_num)

theorem w9_c1 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ([1324, 1388, 1396, 1436, 1492, 1588, 1604, 1676, 1724, 1732, 1756, 1796, 1844, 1868, 1916, 1964, 2036, 2084, 2092, 2164, 2228, 2284, 2308, 2396, 2452] : List ℕ), e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1324) h  -- d = 1324: S3 7 [8727809, 13]
    rw [show (5:ℕ) ^ 1324 = (5 ^ 200) ^ 6 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g8727809 : 8727809 ∈ P := S7 8727809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8727809 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 8727809 g8727809 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 8727809 g8727809 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1388) h  -- d = 1388: S3 3 [2777, 19433]
    rw [show (5:ℕ) ^ 1388 = (5 ^ 200) ^ 6 * 5 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 188 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2777 : 2777 ∈ P := S7 2777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2777 (by norm_num))
    have g19433 : 19433 ∈ P := S7 19433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19433 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2777 g2777 19433 g19433 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1396) h  -- d = 1396: S3 3 [39089, 457889]
    rw [show (5:ℕ) ^ 1396 = (5 ^ 200) ^ 6 * 5 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 196 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g39089 : 39089 ∈ P := S7 39089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39089 (by norm_num))
    have g457889 : 457889 ∈ P := S7 457889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 457889 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 39089 g39089 457889 g457889 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1436) h  -- d = 1436: S6 3 [17]
    rw [show (5:ℕ) ^ 1436 = (5 ^ 200) ^ 7 * 5 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 7 * 5 ^ 36 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g347513 : 347513 ∈ P := S7 347513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 347513 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 347513 g347513 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1492) h  -- d = 1492: S6 3 [53]
    rw [show (5:ℕ) ^ 1492 = (5 ^ 200) ^ 7 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 7 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g98473 : 98473 ∈ P := S7 98473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 98473 (by norm_num))
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 98473 g98473 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1588) h  -- d = 1588: S6 3 [63521]
    rw [show (5:ℕ) ^ 1588 = (5 ^ 200) ^ 7 * 5 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 7 * 5 ^ 188 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g63521 : 63521 ∈ P := S7 63521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 63521 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 63521 g63521 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1604) h  -- d = 1604: S3 3 [51329, 29]
    rw [show (5:ℕ) ^ 1604 = (5 ^ 200) ^ 8 * 5 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 4 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g51329 : 51329 ∈ P := S7 51329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 51329 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 51329 g51329 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 51329 g51329 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1676) h  -- d = 1676: S6 3 [17]
    rw [show (5:ℕ) ^ 1676 = (5 ^ 200) ^ 8 * 5 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 76 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g301681 : 301681 ∈ P := S7 301681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 301681 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 301681 g301681 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1724) h  -- d = 1724: S3 3 [59, 263]
    rw [show (5:ℕ) ^ 1724 = (5 ^ 200) ^ 8 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g31033 : 31033 ∈ P := S7 31033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31033 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 31033 g31033 (by norm_num)
    have g263 : 263 ∈ P := S1 263 (by norm_num) (by norm_num) (hnz (by norm_num)) 31033 g31033 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 263 g263 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1732) h  -- d = 1732: S3 3 [20344073, 56643329]
    rw [show (5:ℕ) ^ 1732 = (5 ^ 200) ^ 8 * 5 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 132 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g20344073 : 20344073 ∈ P := S7 20344073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20344073 (by norm_num))
    have g56643329 : 56643329 ∈ P := S7 56643329 lp_56643329 (by norm_num) (hnz (by norm_num)) (R 56643329 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 20344073 g20344073 56643329 g56643329 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1756) h  -- d = 1756: S6 3 [17]
    rw [show (5:ℕ) ^ 1756 = (5 ^ 200) ^ 8 * 5 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 156 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g11378881 : 11378881 ∈ P := S7 11378881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11378881 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 11378881 g11378881 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1796) h  -- d = 1796: S3 3 [3593, 14369]
    rw [show (5:ℕ) ^ 1796 = (5 ^ 200) ^ 8 * 5 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 196 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3593 : 3593 ∈ P := S7 3593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3593 (by norm_num))
    have g14369 : 14369 ∈ P := S7 14369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14369 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3593 g3593 14369 g14369 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1844) h  -- d = 1844: S3 3 [5557817, 132329]
    rw [show (5:ℕ) ^ 1844 = (5 ^ 200) ^ 9 * 5 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 9 * 5 ^ 44 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5557817 : 5557817 ∈ P := S7 5557817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5557817 (by norm_num))
    have g132329 : 132329 ∈ P := S1 132329 (by norm_num) (by norm_num) (hnz (by norm_num)) 5557817 g5557817 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5557817 g5557817 132329 g132329 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1868) h  -- d = 1868: S3 3 [2234129, 74471]
    rw [show (5:ℕ) ^ 1868 = (5 ^ 200) ^ 9 * 5 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 9 * 5 ^ 68 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2234129 : 2234129 ∈ P := S7 2234129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2234129 (by norm_num))
    have g74471 : 74471 ∈ P := S1 74471 (by norm_num) (by norm_num) (hnz (by norm_num)) 2234129 g2234129 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2234129 g2234129 74471 g74471 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1916) h  -- d = 1916: S6 3 [3833]
    rw [show (5:ℕ) ^ 1916 = (5 ^ 200) ^ 9 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 9 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3833 : 3833 ∈ P := S7 3833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3833 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3833 g3833 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1964) h  -- d = 1964: S3 3 [310313, 51719]
    rw [show (5:ℕ) ^ 1964 = (5 ^ 200) ^ 9 * 5 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 9 * 5 ^ 164 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g310313 : 310313 ∈ P := S7 310313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 310313 (by norm_num))
    have g51719 : 51719 ∈ P := S1 51719 (by norm_num) (by norm_num) (hnz (by norm_num)) 310313 g310313 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 310313 g310313 51719 g51719 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2036) h  -- d = 2036: S3 3 [4073, 297257]
    rw [show (5:ℕ) ^ 2036 = (5 ^ 200) ^ 10 * 5 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 36 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4073 : 4073 ∈ P := S7 4073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4073 (by norm_num))
    have g297257 : 297257 ∈ P := S7 297257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 297257 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4073 g4073 297257 g297257 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2084) h  -- d = 2084: S6 3 [103862393]
    rw [show (5:ℕ) ^ 2084 = (5 ^ 200) ^ 10 * 5 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 84 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g103862393 : 103862393 ∈ P := S7 103862393 lp_103862393 (by norm_num) (hnz (by norm_num)) (R 103862393 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 103862393 g103862393 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2092) h  -- d = 2092: S6 3 [8369]
    rw [show (5:ℕ) ^ 2092 = (5 ^ 200) ^ 10 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g8369 : 8369 ∈ P := S7 8369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8369 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 8369 g8369 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2164) h  -- d = 2164: S6 7 [25969]
    rw [show (5:ℕ) ^ 2164 = (5 ^ 200) ^ 10 * 5 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 164 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g25969 : 25969 ∈ P := S7 25969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25969 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 25969 g25969 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2228) h  -- d = 2228: S3 3 [4457, 743]
    rw [show (5:ℕ) ^ 2228 = (5 ^ 200) ^ 11 * 5 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 11 * 5 ^ 28 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4457 : 4457 ∈ P := S7 4457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4457 (by norm_num))
    have g743 : 743 ∈ P := S1 743 (by norm_num) (by norm_num) (hnz (by norm_num)) 4457 g4457 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4457 g4457 743 g743 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2284) h  -- d = 2284: S6 3 [4787]
    rw [show (5:ℕ) ^ 2284 = (5 ^ 200) ^ 11 * 5 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 11 * 5 ^ 84 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g256812961 : 256812961 ∈ P := S7 256812961 lp_256812961 (by norm_num) (hnz (by norm_num)) (R 256812961 (by norm_num))
    have g18343783 : 18343783 ∈ P := S1 18343783 (by norm_num) (by norm_num) (hnz (by norm_num)) 256812961 g256812961 (by norm_num)
    have g4787 : 4787 ∈ P := S1 4787 (by norm_num) (by norm_num) (hnz (by norm_num)) 18343783 g18343783 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4787 g4787 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2308) h  -- d = 2308: S6 3 [50777]
    rw [show (5:ℕ) ^ 2308 = (5 ^ 200) ^ 11 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 11 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g50777 : 50777 ∈ P := S7 50777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 50777 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 50777 g50777 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2396) h  -- d = 2396: S6 3 [17]
    rw [show (5:ℕ) ^ 2396 = (5 ^ 200) ^ 11 * 5 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 11 * 5 ^ 196 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4793 : 4793 ∈ P := S7 4793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4793 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 4793 g4793 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2452) h  -- d = 2452: S6 3 [9410777]
    rw [show (5:ℕ) ^ 2452 = (5 ^ 200) ^ 12 * 5 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 12 * 5 ^ 52 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g9410777 : 9410777 ∈ P := S7 9410777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9410777 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9410777 g9410777 (by norm_num)

theorem w9_c2 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ([2476, 2524, 2564, 2636, 2644, 2708, 2732, 2804, 2908, 2932, 2956, 2972, 3028, 3044, 3092, 3188, 3236, 3244, 3284, 3292, 3308, 3356, 3412, 3428, 3452] : List ℕ), e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2476) h  -- d = 2476: S6 3 [809]
    rw [show (5:ℕ) ^ 2476 = (5 ^ 200) ^ 12 * 5 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 12 * 5 ^ 76 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g163417 : 163417 ∈ P := S7 163417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 163417 (by norm_num))
    have g809 : 809 ∈ P := S1 809 (by norm_num) (by norm_num) (hnz (by norm_num)) 163417 g163417 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 809 g809 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2524) h  -- d = 2524: S3 3 [11, 88799]
    rw [show (5:ℕ) ^ 2524 = (5 ^ 200) ^ 12 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 12 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1953577 : 1953577 ∈ P := S7 1953577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1953577 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1953577 g1953577 (by norm_num)
    have g88799 : 88799 ∈ P := S1 88799 (by norm_num) (by norm_num) (hnz (by norm_num)) 1953577 g1953577 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 88799 g88799 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2564) h  -- d = 2564: S6 7 [97]
    rw [show (5:ℕ) ^ 2564 = (5 ^ 200) ^ 12 * 5 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 12 * 5 ^ 164 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g35897 : 35897 ∈ P := S7 35897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35897 (by norm_num))
    have g193 : 193 ∈ P := S1 193 (by norm_num) (by norm_num) (hnz (by norm_num)) 35897 g35897 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 193 g193 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2636) h  -- d = 2636: S6 3 [5273]
    rw [show (5:ℕ) ^ 2636 = (5 ^ 200) ^ 13 * 5 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 13 * 5 ^ 36 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5273 : 5273 ∈ P := S7 5273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5273 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5273 g5273 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2644) h  -- d = 2644: S3 3 [11, 47]
    rw [show (5:ℕ) ^ 2644 = (5 ^ 200) ^ 13 * 5 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 13 * 5 ^ 44 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g310918537 : 310918537 ∈ P := S7 310918537 lp_310918537 (by norm_num) (hnz (by norm_num)) (R 310918537 (by norm_num))
    have g1033 : 1033 ∈ P := S1 1033 (by norm_num) (by norm_num) (hnz (by norm_num)) 310918537 g310918537 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1033 g1033 (by norm_num)
    have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 1033 g1033 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 47 g47 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2708) h  -- d = 2708: S6 3 [5417]
    rw [show (5:ℕ) ^ 2708 = (5 ^ 200) ^ 13 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 13 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5417 : 5417 ∈ P := S7 5417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5417 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5417 g5417 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2732) h  -- d = 2732: S6 3 [22069097]
    rw [show (5:ℕ) ^ 2732 = (5 ^ 200) ^ 13 * 5 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 13 * 5 ^ 132 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g22069097 : 22069097 ∈ P := S7 22069097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22069097 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 22069097 g22069097 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2804) h  -- d = 2804: S6 3 [753939521]
    rw [show (5:ℕ) ^ 2804 = (5 ^ 200) ^ 14 * 5 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 4 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g753939521 : 753939521 ∈ P := S7 753939521 lp_753939521 (by norm_num) (hnz (by norm_num)) (R 753939521 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 753939521 g753939521 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2908) h  -- d = 2908: S6 11 [174481]
    rw [show (5:ℕ) ^ 2908 = (5 ^ 200) ^ 14 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g174481 : 174481 ∈ P := S7 174481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 174481 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 174481 g174481 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2932) h  -- d = 2932: S6 3 [4049]
    rw [show (5:ℕ) ^ 2932 = (5 ^ 200) ^ 14 * 5 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 132 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g170057 : 170057 ∈ P := S7 170057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 170057 (by norm_num))
    have g4049 : 4049 ∈ P := S1 4049 (by norm_num) (by norm_num) (hnz (by norm_num)) 170057 g170057 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4049 g4049 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2956) h  -- d = 2956: S6 7 [17737]
    rw [show (5:ℕ) ^ 2956 = (5 ^ 200) ^ 14 * 5 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 156 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g17737 : 17737 ∈ P := S7 17737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17737 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 17737 g17737 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2972) h  -- d = 2972: S3 31 [61, 619]
    rw [show (5:ℕ) ^ 2972 = (5 ^ 200) ^ 14 * 5 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 172 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g171971809 : 171971809 ∈ P := S7 171971809 lp_171971809 (by norm_num) (hnz (by norm_num)) (R 171971809 (by norm_num))
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 171971809 g171971809 (by norm_num)
    have g281921 : 281921 ∈ P := S1 281921 (by norm_num) (by norm_num) (hnz (by norm_num)) 171971809 g171971809 (by norm_num)
    have g2473 : 2473 ∈ P := S1 2473 (by norm_num) (by norm_num) (hnz (by norm_num)) 281921 g281921 (by norm_num)
    have g1237 : 1237 ∈ P := S1 1237 (by norm_num) (by norm_num) (hnz (by norm_num)) 2473 g2473 (by norm_num)
    have g619 : 619 ∈ P := S1 619 (by norm_num) (by norm_num) (hnz (by norm_num)) 1237 g1237 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 61 g61 619 g619 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3028) h  -- d = 3028: S3 3 [11, 101]
    rw [show (5:ℕ) ^ 3028 = (5 ^ 200) ^ 15 * 5 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 28 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g308857 : 308857 ∈ P := S7 308857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 308857 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 308857 g308857 (by norm_num)
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 308857 g308857 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3044) h  -- d = 3044: S6 3 [243521]
    rw [show (5:ℕ) ^ 3044 = (5 ^ 200) ^ 15 * 5 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 44 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g243521 : 243521 ∈ P := S7 243521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 243521 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 243521 g243521 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3092) h  -- d = 3092: S6 3 [3048713]
    rw [show (5:ℕ) ^ 3092 = (5 ^ 200) ^ 15 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3048713 : 3048713 ∈ P := S7 3048713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3048713 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3048713 g3048713 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3188) h  -- d = 3188: S6 3 [69287993]
    rw [show (5:ℕ) ^ 3188 = (5 ^ 200) ^ 15 * 5 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 188 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g69287993 : 69287993 ∈ P := S7 69287993 lp_69287993 (by norm_num) (hnz (by norm_num)) (R 69287993 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 69287993 g69287993 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3236) h  -- d = 3236: S3 79 [5455897, 157]
    rw [show (5:ℕ) ^ 3236 = (5 ^ 200) ^ 16 * 5 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 36 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5455897 : 5455897 ∈ P := S7 5455897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5455897 (by norm_num))
    have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 313 (by norm_num))
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
    exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 5455897 g5455897 157 g157 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3244) h  -- d = 3244: S6 3 [304937]
    rw [show (5:ℕ) ^ 3244 = (5 ^ 200) ^ 16 * 5 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 44 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g304937 : 304937 ∈ P := S7 304937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 304937 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 304937 g304937 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3284) h  -- d = 3284: S3 3 [11, 2687]
    rw [show (5:ℕ) ^ 3284 = (5 ^ 200) ^ 16 * 5 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 84 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g59113 : 59113 ∈ P := S7 59113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 59113 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 59113 g59113 (by norm_num)
    have g2687 : 2687 ∈ P := S1 2687 (by norm_num) (by norm_num) (hnz (by norm_num)) 59113 g59113 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 2687 g2687 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3292) h  -- d = 3292: S3 3 [11, 947]
    rw [show (5:ℕ) ^ 3292 = (5 ^ 200) ^ 16 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g243028609 : 243028609 ∈ P := S7 243028609 lp_243028609 (by norm_num) (hnz (by norm_num)) (R 243028609 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 243028609 g243028609 (by norm_num)
    have g947 : 947 ∈ P := S1 947 (by norm_num) (by norm_num) (hnz (by norm_num)) 243028609 g243028609 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 947 g947 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3308) h  -- d = 3308: S3 3 [66161, 11027]
    rw [show (5:ℕ) ^ 3308 = (5 ^ 200) ^ 16 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g66161 : 66161 ∈ P := S7 66161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 66161 (by norm_num))
    have g11027 : 11027 ∈ P := S1 11027 (by norm_num) (by norm_num) (hnz (by norm_num)) 66161 g66161 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 66161 g66161 11027 g11027 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3356) h  -- d = 3356: S6 3 [179]
    rw [show (5:ℕ) ^ 3356 = (5 ^ 200) ^ 16 * 5 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 156 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g26849 : 26849 ∈ P := S7 26849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26849 (by norm_num))
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 26849 g26849 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 179 g179 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3412) h  -- d = 3412: S6 3 [1835657]
    rw [show (5:ℕ) ^ 3412 = (5 ^ 200) ^ 17 * 5 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 17 * 5 ^ 12 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1835657 : 1835657 ∈ P := S7 1835657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1835657 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1835657 g1835657 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3428) h  -- d = 3428: S6 3 [6857]
    rw [show (5:ℕ) ^ 3428 = (5 ^ 200) ^ 17 * 5 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 17 * 5 ^ 28 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g6857 : 6857 ∈ P := S7 6857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6857 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6857 g6857 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3452) h  -- d = 3452: S3 7 [3457, 13]
    rw [show (5:ℕ) ^ 3452 = (5 ^ 200) ^ 17 * 5 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 17 * 5 ^ 52 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g9548233 : 9548233 ∈ P := S7 9548233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9548233 (by norm_num))
    have g3457 : 3457 ∈ P := S1 3457 (by norm_num) (by norm_num) (hnz (by norm_num)) 9548233 g9548233 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3457 g3457 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3457 g3457 13 g13 (by norm_num) (by norm_num)) (by norm_num)

theorem w9_c3 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ([3508, 3524, 3548, 3644, 3676, 3716, 3748, 3788, 3868, 3908, 3932, 3964, 3988, 4036, 4124, 4156, 4244, 4276, 4364, 4372, 4388, 4412, 4492, 4516, 4604] : List ℕ), e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3508) h  -- d = 3508: S3 3 [11, 83]
    rw [show (5:ℕ) ^ 3508 = (5 ^ 200) ^ 17 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 17 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g72552457 : 72552457 ∈ P := S7 72552457 lp_72552457 (by norm_num) (hnz (by norm_num)) (R 72552457 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 72552457 g72552457 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 72552457 g72552457 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3524) h  -- d = 3524: S3 3 [11, 1373]
    rw [show (5:ℕ) ^ 3524 = (5 ^ 200) ^ 17 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 17 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g211441 : 211441 ∈ P := S7 211441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 211441 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 211441 g211441 (by norm_num)
    have g1373 : 1373 ∈ P := S1 1373 (by norm_num) (by norm_num) (hnz (by norm_num)) 211441 g211441 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 1373 g1373 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3548) h  -- d = 3548: S6 3 [219977]
    rw [show (5:ℕ) ^ 3548 = (5 ^ 200) ^ 17 * 5 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 17 * 5 ^ 148 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g219977 : 219977 ∈ P := S7 219977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 219977 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 219977 g219977 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3644) h  -- d = 3644: S6 3 [925577]
    rw [show (5:ℕ) ^ 3644 = (5 ^ 200) ^ 18 * 5 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 18 * 5 ^ 44 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g925577 : 925577 ∈ P := S7 925577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 925577 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 925577 g925577 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3676) h  -- d = 3676: S6 3 [913066937]
    rw [show (5:ℕ) ^ 3676 = (5 ^ 200) ^ 18 * 5 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 18 * 5 ^ 76 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g913066937 : 913066937 ∈ P := S7 913066937 lp_913066937 (by norm_num) (hnz (by norm_num)) (R 913066937 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 913066937 g913066937 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3716) h  -- d = 3716: S6 3 [7433]
    rw [show (5:ℕ) ^ 3716 = (5 ^ 200) ^ 18 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 18 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g7433 : 7433 ∈ P := S7 7433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7433 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7433 g7433 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3748) h  -- d = 3748: S6 3 [17]
    rw [show (5:ℕ) ^ 3748 = (5 ^ 200) ^ 18 * 5 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 18 * 5 ^ 148 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g652153 : 652153 ∈ P := S7 652153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 652153 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 652153 g652153 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3788) h  -- d = 3788: S6 3 [7577]
    rw [show (5:ℕ) ^ 3788 = (5 ^ 200) ^ 18 * 5 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 18 * 5 ^ 188 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g7577 : 7577 ∈ P := S7 7577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7577 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7577 g7577 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3868) h  -- d = 3868: S3 3 [33504617, 797729]
    rw [show (5:ℕ) ^ 3868 = (5 ^ 200) ^ 19 * 5 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 19 * 5 ^ 68 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g33504617 : 33504617 ∈ P := S7 33504617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33504617 (by norm_num))
    have g797729 : 797729 ∈ P := S1 797729 (by norm_num) (by norm_num) (hnz (by norm_num)) 33504617 g33504617 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 33504617 g33504617 797729 g797729 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3908) h  -- d = 3908: S3 3 [7817, 11]
    rw [show (5:ℕ) ^ 3908 = (5 ^ 200) ^ 19 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 19 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g7817 : 7817 ∈ P := S7 7817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7817 (by norm_num))
    have g140689 : 140689 ∈ P := S7 140689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 140689 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 140689 g140689 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7817 g7817 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3932) h  -- d = 3932: S6 3 [3617441]
    rw [show (5:ℕ) ^ 3932 = (5 ^ 200) ^ 19 * 5 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 19 * 5 ^ 132 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3617441 : 3617441 ∈ P := S7 3617441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3617441 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3617441 g3617441 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3964) h  -- d = 3964: S6 3 [9719729]
    rw [show (5:ℕ) ^ 3964 = (5 ^ 200) ^ 19 * 5 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 19 * 5 ^ 164 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g9719729 : 9719729 ∈ P := S7 9719729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9719729 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9719729 g9719729 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3988) h  -- d = 3988: S6 3 [135593]
    rw [show (5:ℕ) ^ 3988 = (5 ^ 200) ^ 19 * 5 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 19 * 5 ^ 188 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g135593 : 135593 ∈ P := S7 135593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 135593 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 135593 g135593 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4036) h  -- d = 4036: S6 3 [88793]
    rw [show (5:ℕ) ^ 4036 = (5 ^ 200) ^ 20 * 5 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 36 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g88793 : 88793 ∈ P := S7 88793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 88793 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 88793 g88793 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4124) h  -- d = 4124: S3 7 [9229513, 937]
    rw [show (5:ℕ) ^ 4124 = (5 ^ 200) ^ 20 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g9229513 : 9229513 ∈ P := S7 9229513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9229513 (by norm_num))
    have g659251 : 659251 ∈ P := S1 659251 (by norm_num) (by norm_num) (hnz (by norm_num)) 9229513 g9229513 (by norm_num)
    have g14983 : 14983 ∈ P := S1 14983 (by norm_num) (by norm_num) (hnz (by norm_num)) 659251 g659251 (by norm_num)
    have g1873 : 1873 ∈ P := S1 1873 (by norm_num) (by norm_num) (hnz (by norm_num)) 14983 g14983 (by norm_num)
    have g937 : 937 ∈ P := S1 937 (by norm_num) (by norm_num) (hnz (by norm_num)) 1873 g1873 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 9229513 g9229513 937 g937 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4156) h  -- d = 4156: S6 7 [91433]
    rw [show (5:ℕ) ^ 4156 = (5 ^ 200) ^ 20 * 5 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 156 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g91433 : 91433 ∈ P := S7 91433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 91433 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 91433 g91433 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4244) h  -- d = 4244: S6 3 [1709]
    rw [show (5:ℕ) ^ 4244 = (5 ^ 200) ^ 21 * 5 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 21 * 5 ^ 44 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g509281 : 509281 ∈ P := S7 509281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 509281 (by norm_num))
    have g1709 : 1709 ∈ P := S1 1709 (by norm_num) (by norm_num) (hnz (by norm_num)) 509281 g509281 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1709 g1709 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4276) h  -- d = 4276: S3 3 [59, 761]
    rw [show (5:ℕ) ^ 4276 = (5 ^ 200) ^ 21 * 5 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 21 * 5 ^ 76 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g179593 : 179593 ∈ P := S7 179593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 179593 (by norm_num))
    have g89797 : 89797 ∈ P := S1 89797 (by norm_num) (by norm_num) (hnz (by norm_num)) 179593 g179593 (by norm_num)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 89797 g89797 (by norm_num)
    have g761 : 761 ∈ P := S1 761 (by norm_num) (by norm_num) (hnz (by norm_num)) 89797 g89797 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 761 g761 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4364) h  -- d = 4364: S6 3 [87281]
    rw [show (5:ℕ) ^ 4364 = (5 ^ 200) ^ 21 * 5 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 21 * 5 ^ 164 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g87281 : 87281 ∈ P := S7 87281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 87281 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 87281 g87281 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4372) h  -- d = 4372: S3 3 [17489, 29895737]
    rw [show (5:ℕ) ^ 4372 = (5 ^ 200) ^ 21 * 5 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 21 * 5 ^ 172 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g17489 : 17489 ∈ P := S7 17489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17489 (by norm_num))
    have g29895737 : 29895737 ∈ P := S7 29895737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29895737 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17489 g17489 29895737 g29895737 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4388) h  -- d = 4388: S6 3 [17]
    rw [show (5:ℕ) ^ 4388 = (5 ^ 200) ^ 21 * 5 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 21 * 5 ^ 188 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g209834161 : 209834161 ∈ P := S7 209834161 lp_209834161 (by norm_num) (hnz (by norm_num)) (R 209834161 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 209834161 g209834161 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4412) h  -- d = 4412: S3 3 [88241, 11]
    rw [show (5:ℕ) ^ 4412 = (5 ^ 200) ^ 22 * 5 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 12 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g88241 : 88241 ∈ P := S7 88241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 88241 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 88241 g88241 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 88241 g88241 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4492) h  -- d = 4492: S6 3 [2416697]
    rw [show (5:ℕ) ^ 4492 = (5 ^ 200) ^ 22 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2416697 : 2416697 ∈ P := S7 2416697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2416697 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2416697 g2416697 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4516) h  -- d = 4516: S6 3 [3703121]
    rw [show (5:ℕ) ^ 4516 = (5 ^ 200) ^ 22 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3703121 : 3703121 ∈ P := S7 3703121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3703121 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3703121 g3703121 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4604) h  -- d = 4604: S6 3 [17]
    rw [show (5:ℕ) ^ 4604 = (5 ^ 200) ^ 23 * 5 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 23 * 5 ^ 4 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g55249 : 55249 ∈ P := S7 55249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55249 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 55249 g55249 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)

theorem w9_c4 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ([4612, 4748, 4852, 4868, 4916, 4924, 4996, 5036, 5108, 5116, 5132, 5156, 5228, 5276, 5308, 5468, 5492, 5636, 5692, 5708, 5716, 5732, 5756, 5804, 5812] : List ℕ), e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4612) h  -- d = 4612: S6 3 [267497]
    rw [show (5:ℕ) ^ 4612 = (5 ^ 200) ^ 23 * 5 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 23 * 5 ^ 12 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g267497 : 267497 ∈ P := S7 267497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 267497 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 267497 g267497 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4748) h  -- d = 4748: S6 3 [1583]
    rw [show (5:ℕ) ^ 4748 = (5 ^ 200) ^ 23 * 5 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 23 * 5 ^ 148 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g9497 : 9497 ∈ P := S7 9497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9497 (by norm_num))
    have g1583 : 1583 ∈ P := S1 1583 (by norm_num) (by norm_num) (hnz (by norm_num)) 9497 g9497 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1583 g1583 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4852) h  -- d = 4852: S3 79 [6783097, 157]
    rw [show (5:ℕ) ^ 4852 = (5 ^ 200) ^ 24 * 5 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 24 * 5 ^ 52 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g6783097 : 6783097 ∈ P := S7 6783097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6783097 (by norm_num))
    have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 313 (by norm_num))
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
    exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 6783097 g6783097 157 g157 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4868) h  -- d = 4868: S6 3 [885977]
    rw [show (5:ℕ) ^ 4868 = (5 ^ 200) ^ 24 * 5 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 24 * 5 ^ 68 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g885977 : 885977 ∈ P := S7 885977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 885977 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 885977 g885977 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4916) h  -- d = 4916: S3 3 [9833, 11]
    rw [show (5:ℕ) ^ 4916 = (5 ^ 200) ^ 24 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 24 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g9833 : 9833 ∈ P := S7 9833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9833 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 9833 g9833 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9833 g9833 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4924) h  -- d = 4924: S6 3 [449]
    rw [show (5:ℕ) ^ 4924 = (5 ^ 200) ^ 24 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 24 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g295441 : 295441 ∈ P := S7 295441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 295441 (by norm_num))
    have g449 : 449 ∈ P := S1 449 (by norm_num) (by norm_num) (hnz (by norm_num)) 295441 g295441 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 449 g449 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4996) h  -- d = 4996: S6 3 [4396481]
    rw [show (5:ℕ) ^ 4996 = (5 ^ 200) ^ 24 * 5 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 24 * 5 ^ 196 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4396481 : 4396481 ∈ P := S7 4396481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4396481 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4396481 g4396481 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5036) h  -- d = 5036: S3 79 [40289, 157]
    rw [show (5:ℕ) ^ 5036 = (5 ^ 200) ^ 25 * 5 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 25 * 5 ^ 36 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g40289 : 40289 ∈ P := S7 40289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40289 (by norm_num))
    have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 313 (by norm_num))
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
    exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 40289 g40289 157 g157 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5108) h  -- d = 5108: S6 3 [990953]
    rw [show (5:ℕ) ^ 5108 = (5 ^ 200) ^ 25 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 25 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g990953 : 990953 ∈ P := S7 990953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 990953 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 990953 g990953 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5116) h  -- d = 5116: S6 3 [17]
    rw [show (5:ℕ) ^ 5116 = (5 ^ 200) ^ 25 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 25 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1749673 : 1749673 ∈ P := S7 1749673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1749673 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1749673 g1749673 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5132) h  -- d = 5132: S6 3 [131399729]
    rw [show (5:ℕ) ^ 5132 = (5 ^ 200) ^ 25 * 5 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 25 * 5 ^ 132 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g131399729 : 131399729 ∈ P := S7 131399729 lp_131399729 (by norm_num) (hnz (by norm_num)) (R 131399729 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 131399729 g131399729 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5156) h  -- d = 5156: S6 3 [10313]
    rw [show (5:ℕ) ^ 5156 = (5 ^ 200) ^ 25 * 5 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 25 * 5 ^ 156 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g10313 : 10313 ∈ P := S7 10313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10313 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 10313 g10313 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5228) h  -- d = 5228: S6 3 [10457]
    rw [show (5:ℕ) ^ 5228 = (5 ^ 200) ^ 26 * 5 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 26 * 5 ^ 28 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g10457 : 10457 ∈ P := S7 10457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10457 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 10457 g10457 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5276) h  -- d = 5276: S3 3 [311, 201209]
    rw [show (5:ℕ) ^ 5276 = (5 ^ 200) ^ 26 * 5 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 26 * 5 ^ 76 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g250303993 : 250303993 ∈ P := S7 250303993 lp_250303993 (by norm_num) (hnz (by norm_num)) (R 250303993 (by norm_num))
    have g125151997 : 125151997 ∈ P := S1 125151997 lp_125151997 (by norm_num) (hnz (by norm_num)) 250303993 g250303993 (by norm_num)
    have g311 : 311 ∈ P := S1 311 (by norm_num) (by norm_num) (hnz (by norm_num)) 125151997 g125151997 (by norm_num)
    have g201209 : 201209 ∈ P := S1 201209 (by norm_num) (by norm_num) (hnz (by norm_num)) 125151997 g125151997 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 311 g311 201209 g201209 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5308) h  -- d = 5308: S6 3 [14862401]
    rw [show (5:ℕ) ^ 5308 = (5 ^ 200) ^ 26 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 26 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g14862401 : 14862401 ∈ P := S7 14862401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14862401 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 14862401 g14862401 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5468) h  -- d = 5468: S6 3 [4899329]
    rw [show (5:ℕ) ^ 5468 = (5 ^ 200) ^ 27 * 5 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 27 * 5 ^ 68 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4899329 : 4899329 ∈ P := S7 4899329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4899329 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4899329 g4899329 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5492) h  -- d = 5492: S3 3 [11, 107201]
    rw [show (5:ℕ) ^ 5492 = (5 ^ 200) ^ 27 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 27 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g16508953 : 16508953 ∈ P := S7 16508953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16508953 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 16508953 g16508953 (by norm_num)
    have g107201 : 107201 ∈ P := S1 107201 (by norm_num) (by norm_num) (hnz (by norm_num)) 16508953 g16508953 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 107201 g107201 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5636) h  -- d = 5636: S3 3 [11273, 47]
    rw [show (5:ℕ) ^ 5636 = (5 ^ 200) ^ 28 * 5 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 28 * 5 ^ 36 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g11273 : 11273 ∈ P := S7 11273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11273 (by norm_num))
    have g1879 : 1879 ∈ P := S1 1879 (by norm_num) (by norm_num) (hnz (by norm_num)) 11273 g11273 (by norm_num)
    have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 1879 g1879 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11273 g11273 47 g47 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5692) h  -- d = 5692: S3 7 [83, 1399]
    rw [show (5:ℕ) ^ 5692 = (5 ^ 200) ^ 28 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 28 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1161169 : 1161169 ∈ P := S7 1161169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1161169 (by norm_num))
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 1161169 g1161169 (by norm_num)
    have g1399 : 1399 ∈ P := S1 1399 (by norm_num) (by norm_num) (hnz (by norm_num)) 1161169 g1161169 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 1399 g1399 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5708) h  -- d = 5708: S6 3 [53]
    rw [show (5:ℕ) ^ 5708 = (5 ^ 200) ^ 28 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 28 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g114161 : 114161 ∈ P := S7 114161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 114161 (by norm_num))
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 114161 g114161 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5716) h  -- d = 5716: S3 3 [11, 41]
    rw [show (5:ℕ) ^ 5716 = (5 ^ 200) ^ 28 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 28 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g388230721 : 388230721 ∈ P := S7 388230721 lp_388230721 (by norm_num) (hnz (by norm_num)) (R 388230721 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 388230721 g388230721 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 388230721 g388230721 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5732) h  -- d = 5732: S3 3 [23, 2243]
    rw [show (5:ℕ) ^ 5732 = (5 ^ 200) ^ 28 * 5 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 28 * 5 ^ 132 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g103177 : 103177 ∈ P := S7 103177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 103177 (by norm_num))
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 103177 g103177 (by norm_num)
    have g2243 : 2243 ∈ P := S1 2243 (by norm_num) (by norm_num) (hnz (by norm_num)) 103177 g103177 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23 g23 2243 g2243 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5756) h  -- d = 5756: S3 3 [46049, 11]
    rw [show (5:ℕ) ^ 5756 = (5 ^ 200) ^ 28 * 5 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 28 * 5 ^ 156 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g46049 : 46049 ∈ P := S7 46049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 46049 (by norm_num))
    have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 46049 g46049 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 307 g307 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 46049 g46049 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5804) h  -- d = 5804: S6 3 [429497]
    rw [show (5:ℕ) ^ 5804 = (5 ^ 200) ^ 29 * 5 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 29 * 5 ^ 4 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g429497 : 429497 ∈ P := S7 429497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 429497 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 429497 g429497 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5812) h  -- d = 5812: S6 3 [113957]
    rw [show (5:ℕ) ^ 5812 = (5 ^ 200) ^ 29 * 5 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 29 * 5 ^ 12 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g6381577 : 6381577 ∈ P := S7 6381577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6381577 (by norm_num))
    have g455827 : 455827 ∈ P := S1 455827 (by norm_num) (by norm_num) (hnz (by norm_num)) 6381577 g6381577 (by norm_num)
    have g113957 : 113957 ∈ P := S1 113957 (by norm_num) (by norm_num) (hnz (by norm_num)) 455827 g455827 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 113957 g113957 (by norm_num)

theorem w9_c5 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ([5924, 5948, 5956, 5996, 6044, 6212, 6236, 6316, 6332, 6388, 6436, 6476, 6484, 6508, 6548, 6668, 6772, 6796, 6884, 6892, 6932, 6964, 7012, 7148, 7204] : List ℕ), e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5924) h  -- d = 5924: S6 3 [7109]
    rw [show (5:ℕ) ^ 5924 = (5 ^ 200) ^ 29 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 29 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g71089 : 71089 ∈ P := S7 71089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 71089 (by norm_num))
    have g7109 : 7109 ∈ P := S1 7109 (by norm_num) (by norm_num) (hnz (by norm_num)) 71089 g71089 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7109 g7109 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5948) h  -- d = 5948: S6 3 [11897]
    rw [show (5:ℕ) ^ 5948 = (5 ^ 200) ^ 29 * 5 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 29 * 5 ^ 148 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g11897 : 11897 ∈ P := S7 11897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11897 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11897 g11897 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5956) h  -- d = 5956: S3 3 [29, 227]
    rw [show (5:ℕ) ^ 5956 = (5 ^ 200) ^ 29 * 5 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 29 * 5 ^ 156 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g250153 : 250153 ∈ P := S7 250153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 250153 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 250153 g250153 (by norm_num)
    have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 250153 g250153 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 227 g227 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5996) h  -- d = 5996: S3 3 [257, 11]
    rw [show (5:ℕ) ^ 5996 = (5 ^ 200) ^ 29 * 5 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 29 * 5 ^ 196 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g35977 : 35977 ∈ P := S7 35977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35977 (by norm_num))
    have g17989 : 17989 ∈ P := S1 17989 (by norm_num) (by norm_num) (hnz (by norm_num)) 35977 g35977 (by norm_num)
    have g257 : 257 ∈ P := S1 257 (by norm_num) (by norm_num) (hnz (by norm_num)) 17989 g17989 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6044) h  -- d = 6044: S4 313 [12384157]
    rw [show (5:ℕ) ^ 6044 = (5 ^ 200) ^ 30 * 5 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 30 * 5 ^ 44 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g24768313 : 24768313 ∈ P := S7 24768313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24768313 (by norm_num))
    have g12384157 : 12384157 ∈ P := S1 12384157 (by norm_num) (by norm_num) (hnz (by norm_num)) 24768313 g24768313 (by norm_num)
    exact S8 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 313 (by norm_num)) 12384157 g12384157 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6212) h  -- d = 6212: S3 3 [12833993, 2138999]
    rw [show (5:ℕ) ^ 6212 = (5 ^ 200) ^ 31 * 5 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 31 * 5 ^ 12 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g12833993 : 12833993 ∈ P := S7 12833993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12833993 (by norm_num))
    have g2138999 : 2138999 ∈ P := S1 2138999 (by norm_num) (by norm_num) (hnz (by norm_num)) 12833993 g12833993 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12833993 g12833993 2138999 g2138999 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6236) h  -- d = 6236: S6 3 [12473]
    rw [show (5:ℕ) ^ 6236 = (5 ^ 200) ^ 31 * 5 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 31 * 5 ^ 36 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g12473 : 12473 ∈ P := S7 12473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12473 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12473 g12473 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6316) h  -- d = 6316: S3 3 [839, 11]
    rw [show (5:ℕ) ^ 6316 = (5 ^ 200) ^ 31 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 31 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g9019249 : 9019249 ∈ P := S7 9019249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9019249 (by norm_num))
    have g839 : 839 ∈ P := S1 839 (by norm_num) (by norm_num) (hnz (by norm_num)) 9019249 g9019249 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 9019249 g9019249 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 839 g839 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6332) h  -- d = 6332: S6 11 [37993]
    rw [show (5:ℕ) ^ 6332 = (5 ^ 200) ^ 31 * 5 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 31 * 5 ^ 132 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g37993 : 37993 ∈ P := S7 37993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37993 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 37993 g37993 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6388) h  -- d = 6388: S6 3 [17771417]
    rw [show (5:ℕ) ^ 6388 = (5 ^ 200) ^ 31 * 5 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 31 * 5 ^ 188 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g17771417 : 17771417 ∈ P := S7 17771417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17771417 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17771417 g17771417 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6436) h  -- d = 6436: S3 3 [29103593, 51230561]
    rw [show (5:ℕ) ^ 6436 = (5 ^ 200) ^ 32 * 5 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 32 * 5 ^ 36 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g29103593 : 29103593 ∈ P := S7 29103593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29103593 (by norm_num))
    have g51230561 : 51230561 ∈ P := S7 51230561 lp_51230561 (by norm_num) (hnz (by norm_num)) (R 51230561 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 29103593 g29103593 51230561 g51230561 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6476) h  -- d = 6476: S6 3 [17]
    rw [show (5:ℕ) ^ 6476 = (5 ^ 200) ^ 32 * 5 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 32 * 5 ^ 76 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g12953 : 12953 ∈ P := S7 12953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12953 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 12953 g12953 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6484) h  -- d = 6484: S3 3 [23, 11]
    rw [show (5:ℕ) ^ 6484 = (5 ^ 200) ^ 32 * 5 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 32 * 5 ^ 84 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5524369 : 5524369 ∈ P := S7 5524369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5524369 (by norm_num))
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 5524369 g5524369 (by norm_num)
    have g24019 : 24019 ∈ P := S1 24019 (by norm_num) (by norm_num) (hnz (by norm_num)) 5524369 g5524369 (by norm_num)
    have g1201 : 1201 ∈ P := S1 1201 (by norm_num) (by norm_num) (hnz (by norm_num)) 24019 g24019 (by norm_num)
    have g601 : 601 ∈ P := S1 601 (by norm_num) (by norm_num) (hnz (by norm_num)) 1201 g1201 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 601 g601 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23 g23 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6508) h  -- d = 6508: S6 3 [11584241]
    rw [show (5:ℕ) ^ 6508 = (5 ^ 200) ^ 32 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 32 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g11584241 : 11584241 ∈ P := S7 11584241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11584241 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11584241 g11584241 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6548) h  -- d = 6548: S6 3 [3617]
    rw [show (5:ℕ) ^ 6548 = (5 ^ 200) ^ 32 * 5 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 32 * 5 ^ 148 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g759569 : 759569 ∈ P := S7 759569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 759569 (by norm_num))
    have g3617 : 3617 ∈ P := S1 3617 (by norm_num) (by norm_num) (hnz (by norm_num)) 759569 g759569 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3617 g3617 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6668) h  -- d = 6668: S6 3 [13337]
    rw [show (5:ℕ) ^ 6668 = (5 ^ 200) ^ 33 * 5 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 33 * 5 ^ 68 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13337 : 13337 ∈ P := S7 13337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13337 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 13337 g13337 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6772) h  -- d = 6772: S6 3 [88157897]
    rw [show (5:ℕ) ^ 6772 = (5 ^ 200) ^ 33 * 5 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 33 * 5 ^ 172 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g88157897 : 88157897 ∈ P := S7 88157897 lp_88157897 (by norm_num) (hnz (by norm_num)) (R 88157897 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 88157897 g88157897 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6796) h  -- d = 6796: S6 3 [3761]
    rw [show (5:ℕ) ^ 6796 = (5 ^ 200) ^ 33 * 5 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 33 * 5 ^ 196 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g111603913 : 111603913 ∈ P := S7 111603913 lp_111603913 (by norm_num) (hnz (by norm_num)) (R 111603913 (by norm_num))
    have g3761 : 3761 ∈ P := S1 3761 (by norm_num) (by norm_num) (hnz (by norm_num)) 111603913 g111603913 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3761 g3761 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6884) h  -- d = 6884: S3 3 [11, 47]
    rw [show (5:ℕ) ^ 6884 = (5 ^ 200) ^ 34 * 5 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 34 * 5 ^ 84 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g82609 : 82609 ∈ P := S7 82609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 82609 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 82609 g82609 (by norm_num)
    have g751 : 751 ∈ P := S1 751 (by norm_num) (by norm_num) (hnz (by norm_num)) 82609 g82609 (by norm_num)
    have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 751 g751 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 47 g47 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6892) h  -- d = 6892: S6 3 [17]
    rw [show (5:ℕ) ^ 6892 = (5 ^ 200) ^ 34 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 34 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g50077273 : 50077273 ∈ P := S7 50077273 lp_50077273 (by norm_num) (hnz (by norm_num)) (R 50077273 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 50077273 g50077273 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6932) h  -- d = 6932: S3 3 [138641, 970481]
    rw [show (5:ℕ) ^ 6932 = (5 ^ 200) ^ 34 * 5 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 34 * 5 ^ 132 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g138641 : 138641 ∈ P := S7 138641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 138641 (by norm_num))
    have g970481 : 970481 ∈ P := S7 970481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 970481 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 138641 g138641 970481 g970481 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6964) h  -- d = 6964: S6 3 [233]
    rw [show (5:ℕ) ^ 6964 = (5 ^ 200) ^ 34 * 5 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 34 * 5 ^ 164 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g125353 : 125353 ∈ P := S7 125353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 125353 (by norm_num))
    have g233 : 233 ∈ P := S1 233 (by norm_num) (by norm_num) (hnz (by norm_num)) 125353 g125353 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 233 g233 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7012) h  -- d = 7012: S6 3 [869489]
    rw [show (5:ℕ) ^ 7012 = (5 ^ 200) ^ 35 * 5 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 35 * 5 ^ 12 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g869489 : 869489 ∈ P := S7 869489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 869489 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 869489 g869489 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7148) h  -- d = 7148: S6 3 [53]
    rw [show (5:ℕ) ^ 7148 = (5 ^ 200) ^ 35 * 5 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 35 * 5 ^ 148 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g24031577 : 24031577 ∈ P := S7 24031577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24031577 (by norm_num))
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 24031577 g24031577 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7204) h  -- d = 7204: S3 3 [34564793, 11]
    rw [show (5:ℕ) ^ 7204 = (5 ^ 200) ^ 36 * 5 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 36 * 5 ^ 4 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g34564793 : 34564793 ∈ P := S7 34564793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34564793 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 34564793 g34564793 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 34564793 g34564793 11 g11 (by norm_num) (by norm_num)) (by norm_num)

theorem w9_c6 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ([7292, 7324, 7388, 7444, 7508, 7516, 7652, 7732, 7796, 7804, 7892, 7916, 7972, 7996, 8012, 8108, 8116, 8156, 8212, 8276, 8332, 8452, 8516, 8524, 8548] : List ℕ), e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7292) h  -- d = 7292: S3 3 [131, 167]
    rw [show (5:ℕ) ^ 7292 = (5 ^ 200) ^ 36 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 36 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g43753 : 43753 ∈ P := S7 43753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43753 (by norm_num))
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 43753 g43753 (by norm_num)
    have g167 : 167 ∈ P := S1 167 (by norm_num) (by norm_num) (hnz (by norm_num)) 43753 g43753 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 167 g167 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7324) h  -- d = 7324: S6 3 [3500873]
    rw [show (5:ℕ) ^ 7324 = (5 ^ 200) ^ 36 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 36 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3500873 : 3500873 ∈ P := S7 3500873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3500873 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3500873 g3500873 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7388) h  -- d = 7388: S3 3 [11096777, 11]
    rw [show (5:ℕ) ^ 7388 = (5 ^ 200) ^ 36 * 5 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 36 * 5 ^ 188 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g11096777 : 11096777 ∈ P := S7 11096777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11096777 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 11096777 g11096777 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11096777 g11096777 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7444) h  -- d = 7444: S6 3 [2530961]
    rw [show (5:ℕ) ^ 7444 = (5 ^ 200) ^ 37 * 5 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 37 * 5 ^ 44 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2530961 : 2530961 ∈ P := S7 2530961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2530961 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2530961 g2530961 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7508) h  -- d = 7508: S4 313 [2503]
    rw [show (5:ℕ) ^ 7508 = (5 ^ 200) ^ 37 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 37 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g15017 : 15017 ∈ P := S7 15017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15017 (by norm_num))
    have g2503 : 2503 ∈ P := S1 2503 (by norm_num) (by norm_num) (hnz (by norm_num)) 15017 g15017 (by norm_num)
    exact S8 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 313 (by norm_num)) 2503 g2503 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7516) h  -- d = 7516: S6 3 [6478793]
    rw [show (5:ℕ) ^ 7516 = (5 ^ 200) ^ 37 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 37 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g6478793 : 6478793 ∈ P := S7 6478793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6478793 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6478793 g6478793 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7652) h  -- d = 7652: S6 3 [17]
    rw [show (5:ℕ) ^ 7652 = (5 ^ 200) ^ 38 * 5 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 38 * 5 ^ 52 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g642769 : 642769 ∈ P := S7 642769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 642769 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 642769 g642769 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7732) h  -- d = 7732: S6 3 [53]
    rw [show (5:ℕ) ^ 7732 = (5 ^ 200) ^ 38 * 5 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 38 * 5 ^ 132 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g139177 : 139177 ∈ P := S7 139177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 139177 (by norm_num))
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 139177 g139177 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7796) h  -- d = 7796: S3 3 [670457, 141746873]
    rw [show (5:ℕ) ^ 7796 = (5 ^ 200) ^ 38 * 5 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 38 * 5 ^ 196 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g670457 : 670457 ∈ P := S7 670457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 670457 (by norm_num))
    have g141746873 : 141746873 ∈ P := S7 141746873 lp_141746873 (by norm_num) (hnz (by norm_num)) (R 141746873 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 670457 g670457 141746873 g141746873 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7804) h  -- d = 7804: S6 3 [17]
    rw [show (5:ℕ) ^ 7804 = (5 ^ 200) ^ 39 * 5 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 39 * 5 ^ 4 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g780401 : 780401 ∈ P := S7 780401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 780401 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 780401 g780401 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7892) h  -- d = 7892: S6 3 [51749]
    rw [show (5:ℕ) ^ 7892 = (5 ^ 200) ^ 39 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 39 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g7244857 : 7244857 ∈ P := S7 7244857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7244857 (by norm_num))
    have g3622429 : 3622429 ∈ P := S1 3622429 (by norm_num) (by norm_num) (hnz (by norm_num)) 7244857 g7244857 (by norm_num)
    have g51749 : 51749 ∈ P := S1 51749 (by norm_num) (by norm_num) (hnz (by norm_num)) 3622429 g3622429 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 51749 g51749 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7916) h  -- d = 7916: S6 3 [17]
    rw [show (5:ℕ) ^ 7916 = (5 ^ 200) ^ 39 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 39 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g205817 : 205817 ∈ P := S7 205817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 205817 (by norm_num))
    have g34303 : 34303 ∈ P := S1 34303 (by norm_num) (by norm_num) (hnz (by norm_num)) 205817 g205817 (by norm_num)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 34303 g34303 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7972) h  -- d = 7972: S6 3 [196956233]
    rw [show (5:ℕ) ^ 7972 = (5 ^ 200) ^ 39 * 5 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 39 * 5 ^ 172 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g196956233 : 196956233 ∈ P := S7 196956233 lp_196956233 (by norm_num) (hnz (by norm_num)) (R 196956233 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 196956233 g196956233 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7996) h  -- d = 7996: S3 3 [23, 149]
    rw [show (5:ℕ) ^ 7996 = (5 ^ 200) ^ 39 * 5 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 39 * 5 ^ 196 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g47977 : 47977 ∈ P := S7 47977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47977 (by norm_num))
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 47977 g47977 (by norm_num)
    have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 47977 g47977 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23 g23 149 g149 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8012) h  -- d = 8012: S6 3 [53]
    rw [show (5:ℕ) ^ 8012 = (5 ^ 200) ^ 40 * 5 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 40 * 5 ^ 12 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1602401 : 1602401 ∈ P := S7 1602401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1602401 (by norm_num))
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 1602401 g1602401 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8108) h  -- d = 8108: S6 3 [16217]
    rw [show (5:ℕ) ^ 8108 = (5 ^ 200) ^ 40 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 40 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g16217 : 16217 ∈ P := S7 16217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16217 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 16217 g16217 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8116) h  -- d = 8116: S6 3 [9430793]
    rw [show (5:ℕ) ^ 8116 = (5 ^ 200) ^ 40 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 40 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g9430793 : 9430793 ∈ P := S7 9430793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9430793 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9430793 g9430793 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8156) h  -- d = 8156: S6 7 [15512713]
    rw [show (5:ℕ) ^ 8156 = (5 ^ 200) ^ 40 * 5 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 40 * 5 ^ 156 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g15512713 : 15512713 ∈ P := S7 15512713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15512713 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 15512713 g15512713 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8212) h  -- d = 8212: S6 19 [3974609]
    rw [show (5:ℕ) ^ 8212 = (5 ^ 200) ^ 41 * 5 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 41 * 5 ^ 12 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3974609 : 3974609 ∈ P := S7 3974609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3974609 (by norm_num))
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 3974609 g3974609 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8276) h  -- d = 8276: S6 3 [89]
    rw [show (5:ℕ) ^ 8276 = (5 ^ 200) ^ 41 * 5 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 41 * 5 ^ 76 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g16553 : 16553 ∈ P := S7 16553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16553 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 16553 g16553 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8332) h  -- d = 8332: S3 3 [33329, 11]
    rw [show (5:ℕ) ^ 8332 = (5 ^ 200) ^ 41 * 5 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 41 * 5 ^ 132 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g33329 : 33329 ∈ P := S7 33329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33329 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 33329 g33329 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 33329 g33329 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8452) h  -- d = 8452: S6 7 [33809]
    rw [show (5:ℕ) ^ 8452 = (5 ^ 200) ^ 42 * 5 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 42 * 5 ^ 52 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g33809 : 33809 ∈ P := S7 33809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33809 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 33809 g33809 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8516) h  -- d = 8516: S6 3 [17]
    rw [show (5:ℕ) ^ 8516 = (5 ^ 200) ^ 42 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 42 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g17033 : 17033 ∈ P := S7 17033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17033 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 17033 g17033 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8524) h  -- d = 8524: S3 3 [11, 29]
    rw [show (5:ℕ) ^ 8524 = (5 ^ 200) ^ 42 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 42 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4705249 : 4705249 ∈ P := S7 4705249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4705249 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 4705249 g4705249 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 4705249 g4705249 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8548) h  -- d = 8548: S3 3 [136769, 47]
    rw [show (5:ℕ) ^ 8548 = (5 ^ 200) ^ 42 * 5 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 42 * 5 ^ 148 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g136769 : 136769 ∈ P := S7 136769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 136769 (by norm_num))
    have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 136769 g136769 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 136769 g136769 47 g47 (by norm_num) (by norm_num)) (by norm_num)

theorem w9_c7 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ([8572, 8612, 8828, 8852, 8972, 9148, 9172, 9188, 9236, 9356, 9364, 9388, 9404, 9508, 9524, 9556, 9644, 9668, 9692, 9748, 9788, 9868, 9892, 10012] : List ℕ), e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8572) h  -- d = 8572: S3 3 [1181, 2417]
    rw [show (5:ℕ) ^ 8572 = (5 ^ 200) ^ 42 * 5 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 42 * 5 ^ 172 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5708953 : 5708953 ∈ P := S7 5708953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5708953 (by norm_num))
    have g1181 : 1181 ∈ P := S1 1181 (by norm_num) (by norm_num) (hnz (by norm_num)) 5708953 g5708953 (by norm_num)
    have g2417 : 2417 ∈ P := S1 2417 (by norm_num) (by norm_num) (hnz (by norm_num)) 5708953 g5708953 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1181 g1181 2417 g2417 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8612) h  -- d = 8612: S3 7 [51673, 181]
    rw [show (5:ℕ) ^ 8612 = (5 ^ 200) ^ 43 * 5 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 43 * 5 ^ 12 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g51673 : 51673 ∈ P := S7 51673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 51673 (by norm_num))
    have g5373889 : 5373889 ∈ P := S7 5373889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5373889 (by norm_num))
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 5373889 g5373889 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 51673 g51673 181 g181 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8828) h  -- d = 8828: S6 3 [17657]
    rw [show (5:ℕ) ^ 8828 = (5 ^ 200) ^ 44 * 5 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 44 * 5 ^ 28 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g17657 : 17657 ∈ P := S7 17657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17657 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17657 g17657 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8852) h  -- d = 8852: S6 3 [1239281]
    rw [show (5:ℕ) ^ 8852 = (5 ^ 200) ^ 44 * 5 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 44 * 5 ^ 52 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1239281 : 1239281 ∈ P := S7 1239281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1239281 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1239281 g1239281 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8972) h  -- d = 8972: S6 3 [179441]
    rw [show (5:ℕ) ^ 8972 = (5 ^ 200) ^ 44 * 5 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 44 * 5 ^ 172 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g179441 : 179441 ∈ P := S7 179441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 179441 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 179441 g179441 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9148) h  -- d = 9148: S3 3 [914801, 3110321]
    rw [show (5:ℕ) ^ 9148 = (5 ^ 200) ^ 45 * 5 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 45 * 5 ^ 148 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g914801 : 914801 ∈ P := S7 914801 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 914801 (by norm_num))
    have g3110321 : 3110321 ∈ P := S7 3110321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3110321 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 914801 g914801 3110321 g3110321 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9172) h  -- d = 9172: S6 3 [17]
    rw [show (5:ℕ) ^ 9172 = (5 ^ 200) ^ 45 * 5 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 45 * 5 ^ 172 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g531977 : 531977 ∈ P := S7 531977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 531977 (by norm_num))
    have g88663 : 88663 ∈ P := S1 88663 (by norm_num) (by norm_num) (hnz (by norm_num)) 531977 g531977 (by norm_num)
    have g11083 : 11083 ∈ P := S1 11083 (by norm_num) (by norm_num) (hnz (by norm_num)) 88663 g88663 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 11083 g11083 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9188) h  -- d = 9188: S6 3 [183761]
    rw [show (5:ℕ) ^ 9188 = (5 ^ 200) ^ 45 * 5 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 45 * 5 ^ 188 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g183761 : 183761 ∈ P := S7 183761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 183761 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 183761 g183761 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9236) h  -- d = 9236: S3 3 [137, 587]
    rw [show (5:ℕ) ^ 9236 = (5 ^ 200) ^ 46 * 5 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 46 * 5 ^ 36 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g60957601 : 60957601 ∈ P := S7 60957601 lp_60957601 (by norm_num) (hnz (by norm_num)) (R 60957601 (by norm_num))
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 60957601 g60957601 (by norm_num)
    have g587 : 587 ∈ P := S1 587 (by norm_num) (by norm_num) (hnz (by norm_num)) 60957601 g60957601 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 587 g587 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9356) h  -- d = 9356: S3 3 [18713, 4116641]
    rw [show (5:ℕ) ^ 9356 = (5 ^ 200) ^ 46 * 5 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 46 * 5 ^ 156 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g18713 : 18713 ∈ P := S7 18713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18713 (by norm_num))
    have g4116641 : 4116641 ∈ P := S7 4116641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4116641 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 18713 g18713 4116641 g4116641 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9364) h  -- d = 9364: S6 3 [1583]
    rw [show (5:ℕ) ^ 9364 = (5 ^ 200) ^ 46 * 5 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 46 * 5 ^ 164 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g85399681 : 85399681 ∈ P := S7 85399681 lp_85399681 (by norm_num) (hnz (by norm_num)) (R 85399681 (by norm_num))
    have g42699841 : 42699841 ∈ P := S1 42699841 (by norm_num) (by norm_num) (hnz (by norm_num)) 85399681 g85399681 (by norm_num)
    have g1583 : 1583 ∈ P := S1 1583 (by norm_num) (by norm_num) (hnz (by norm_num)) 42699841 g42699841 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1583 g1583 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9388) h  -- d = 9388: S6 3 [150209]
    rw [show (5:ℕ) ^ 9388 = (5 ^ 200) ^ 46 * 5 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 46 * 5 ^ 188 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g150209 : 150209 ∈ P := S7 150209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 150209 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 150209 g150209 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9404) h  -- d = 9404: S6 3 [12544937]
    rw [show (5:ℕ) ^ 9404 = (5 ^ 200) ^ 47 * 5 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 47 * 5 ^ 4 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g12544937 : 12544937 ∈ P := S7 12544937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12544937 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12544937 g12544937 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9508) h  -- d = 9508: S6 3 [7226081]
    rw [show (5:ℕ) ^ 9508 = (5 ^ 200) ^ 47 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 47 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g7226081 : 7226081 ∈ P := S7 7226081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7226081 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7226081 g7226081 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9524) h  -- d = 9524: S3 3 [24133817, 4022303]
    rw [show (5:ℕ) ^ 9524 = (5 ^ 200) ^ 47 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 47 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g24133817 : 24133817 ∈ P := S7 24133817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24133817 (by norm_num))
    have g4022303 : 4022303 ∈ P := S1 4022303 (by norm_num) (by norm_num) (hnz (by norm_num)) 24133817 g24133817 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 24133817 g24133817 4022303 g4022303 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9556) h  -- d = 9556: S6 3 [267569]
    rw [show (5:ℕ) ^ 9556 = (5 ^ 200) ^ 47 * 5 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 47 * 5 ^ 156 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g267569 : 267569 ∈ P := S7 267569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 267569 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 267569 g267569 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9644) h  -- d = 9644: S6 3 [4822001]
    rw [show (5:ℕ) ^ 9644 = (5 ^ 200) ^ 48 * 5 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 48 * 5 ^ 44 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4822001 : 4822001 ∈ P := S7 4822001 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4822001 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4822001 g4822001 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9668) h  -- d = 9668: S6 3 [11040857]
    rw [show (5:ℕ) ^ 9668 = (5 ^ 200) ^ 48 * 5 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 48 * 5 ^ 68 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g11040857 : 11040857 ∈ P := S7 11040857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11040857 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11040857 g11040857 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9692) h  -- d = 9692: S6 3 [71]
    rw [show (5:ℕ) ^ 9692 = (5 ^ 200) ^ 48 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 48 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g34367833 : 34367833 ∈ P := S7 34367833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34367833 (by norm_num))
    have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 34367833 g34367833 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9748) h  -- d = 9748: S6 17 [577]
    rw [show (5:ℕ) ^ 9748 = (5 ^ 200) ^ 48 * 5 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 48 * 5 ^ 148 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g214457 : 214457 ∈ P := S7 214457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 214457 (by norm_num))
    have g1153 : 1153 ∈ P := S1 1153 (by norm_num) (by norm_num) (hnz (by norm_num)) 214457 g214457 (by norm_num)
    have g577 : 577 ∈ P := S1 577 (by norm_num) (by norm_num) (hnz (by norm_num)) 1153 g1153 (by norm_num)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 577 g577 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9788) h  -- d = 9788: S4 313 [1585657]
    rw [show (5:ℕ) ^ 9788 = (5 ^ 200) ^ 48 * 5 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 48 * 5 ^ 188 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1585657 : 1585657 ∈ P := S7 1585657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1585657 (by norm_num))
    exact S8 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 313 (by norm_num)) 1585657 g1585657 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9868) h  -- d = 9868: S3 3 [960511649, 11]
    rw [show (5:ℕ) ^ 9868 = (5 ^ 200) ^ 49 * 5 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 49 * 5 ^ 68 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g960511649 : 960511649 ∈ P := S7 960511649 lp_960511649 (by norm_num) (hnz (by norm_num)) (R 960511649 (by norm_num))
    have g414457 : 414457 ∈ P := S7 414457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 414457 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 414457 g414457 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 960511649 g960511649 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9892) h  -- d = 9892: S3 3 [39569, 1319]
    rw [show (5:ℕ) ^ 9892 = (5 ^ 200) ^ 49 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 49 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g39569 : 39569 ∈ P := S7 39569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39569 (by norm_num))
    have g1319 : 1319 ∈ P := S1 1319 (by norm_num) (by norm_num) (hnz (by norm_num)) 39569 g39569 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 39569 g39569 1319 g1319 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 10012) h  -- d = 10012: S3 3 [659, 12101]
    rw [show (5:ℕ) ^ 10012 = (5 ^ 200) ^ 50 * 5 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 50 * 5 ^ 12 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g31898233 : 31898233 ∈ P := S7 31898233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31898233 (by norm_num))
    have g15949117 : 15949117 ∈ P := S1 15949117 (by norm_num) (by norm_num) (hnz (by norm_num)) 31898233 g31898233 (by norm_num)
    have g659 : 659 ∈ P := S1 659 (by norm_num) (by norm_num) (hnz (by norm_num)) 15949117 g15949117 (by norm_num)
    have g12101 : 12101 ∈ P := S1 12101 (by norm_num) (by norm_num) (hnz (by norm_num)) 15949117 g15949117 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 659 g659 12101 g12101 (by norm_num) (by norm_num)) (by norm_num)

theorem w9_sieve {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ (([292, 356, 388, 428, 436, 524, 548, 604, 652, 692, 716, 724, 772, 916, 932, 956, 964, 1004, 1076, 1084, 1124, 1132, 1172, 1244, 1268] : List ℕ) ++
    ([1324, 1388, 1396, 1436, 1492, 1588, 1604, 1676, 1724, 1732, 1756, 1796, 1844, 1868, 1916, 1964, 2036, 2084, 2092, 2164, 2228, 2284, 2308, 2396, 2452] : List ℕ) ++
    ([2476, 2524, 2564, 2636, 2644, 2708, 2732, 2804, 2908, 2932, 2956, 2972, 3028, 3044, 3092, 3188, 3236, 3244, 3284, 3292, 3308, 3356, 3412, 3428, 3452] : List ℕ) ++
    ([3508, 3524, 3548, 3644, 3676, 3716, 3748, 3788, 3868, 3908, 3932, 3964, 3988, 4036, 4124, 4156, 4244, 4276, 4364, 4372, 4388, 4412, 4492, 4516, 4604] : List ℕ) ++
    ([4612, 4748, 4852, 4868, 4916, 4924, 4996, 5036, 5108, 5116, 5132, 5156, 5228, 5276, 5308, 5468, 5492, 5636, 5692, 5708, 5716, 5732, 5756, 5804, 5812] : List ℕ) ++
    ([5924, 5948, 5956, 5996, 6044, 6212, 6236, 6316, 6332, 6388, 6436, 6476, 6484, 6508, 6548, 6668, 6772, 6796, 6884, 6892, 6932, 6964, 7012, 7148, 7204] : List ℕ) ++
    ([7292, 7324, 7388, 7444, 7508, 7516, 7652, 7732, 7796, 7804, 7892, 7916, 7972, 7996, 8012, 8108, 8116, 8156, 8212, 8276, 8332, 8452, 8516, 8524, 8548] : List ℕ) ++
    ([8572, 8612, 8828, 8852, 8972, 9148, 9172, 9188, 9236, 9356, 9364, 9388, 9404, 9508, 9524, 9556, 9644, 9668, 9692, 9748, 9788, 9868, 9892, 10012] : List ℕ)), e % (2 * d) ≠ d := by
  intro d hd
  simp only [List.mem_append] at hd
  rcases hd with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact w9_c0 hP E d h
  · exact w9_c1 hP E d h
  · exact w9_c2 hP E d h
  · exact w9_c3 hP E d h
  · exact w9_c4 hP E d h
  · exact w9_c5 hP E d h
  · exact w9_c6 hP E d h
  · exact w9_c7 hP E d h

-- Section 2. The step.
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hS hN hev sv hodd a147 hR hp3 hm h313 h157 h79 h52 => ?_⟩
  obtain ⟨hP, _, E⟩ := setup h hS
  have key : ∀ d ∈ ([292, 356, 388, 428, 436, 524, 548, 604, 652, 692, 716, 724, 772, 916, 932, 956, 964, 1004, 1076, 1084, 1124, 1132, 1172, 1244, 1268, 1324, 1388, 1396, 1436, 1492, 1588, 1604, 1676, 1724, 1732, 1756, 1796, 1844, 1868, 1916, 1964, 2036, 2084, 2092, 2164, 2228, 2284, 2308, 2396, 2452, 2476, 2524, 2564, 2636, 2644, 2708, 2732, 2804, 2908, 2932, 2956, 2972, 3028, 3044, 3092, 3188, 3236, 3244, 3284, 3292, 3308, 3356, 3412, 3428, 3452, 3508, 3524, 3548, 3644, 3676, 3716, 3748, 3788, 3868, 3908, 3932, 3964, 3988, 4036, 4124, 4156, 4244, 4276, 4364, 4372, 4388, 4412, 4492, 4516, 4604, 4612, 4748, 4852, 4868, 4916, 4924, 4996, 5036, 5108, 5116, 5132, 5156, 5228, 5276, 5308, 5468, 5492, 5636, 5692, 5708, 5716, 5732, 5756, 5804, 5812, 5924, 5948, 5956, 5996, 6044, 6212, 6236, 6316, 6332, 6388, 6436, 6476, 6484, 6508, 6548, 6668, 6772, 6796, 6884, 6892, 6932, 6964, 7012, 7148, 7204, 7292, 7324, 7388, 7444, 7508, 7516, 7652, 7732, 7796, 7804, 7892, 7916, 7972, 7996, 8012, 8108, 8116, 8156, 8212, 8276, 8332, 8452, 8516, 8524, 8548, 8572, 8612, 8828, 8852, 8972, 9148, 9172, 9188, 9236, 9356, 9364, 9388, 9404, 9508, 9524, 9556, 9644, 9668, 9692, 9748, 9788, 9868, 9892, 10012] : List ℕ), d ∈ (([292, 356, 388, 428, 436, 524, 548, 604, 652, 692, 716, 724, 772, 916, 932, 956, 964, 1004, 1076, 1084, 1124, 1132, 1172, 1244, 1268] : List ℕ) ++
    ([1324, 1388, 1396, 1436, 1492, 1588, 1604, 1676, 1724, 1732, 1756, 1796, 1844, 1868, 1916, 1964, 2036, 2084, 2092, 2164, 2228, 2284, 2308, 2396, 2452] : List ℕ) ++
    ([2476, 2524, 2564, 2636, 2644, 2708, 2732, 2804, 2908, 2932, 2956, 2972, 3028, 3044, 3092, 3188, 3236, 3244, 3284, 3292, 3308, 3356, 3412, 3428, 3452] : List ℕ) ++
    ([3508, 3524, 3548, 3644, 3676, 3716, 3748, 3788, 3868, 3908, 3932, 3964, 3988, 4036, 4124, 4156, 4244, 4276, 4364, 4372, 4388, 4412, 4492, 4516, 4604] : List ℕ) ++
    ([4612, 4748, 4852, 4868, 4916, 4924, 4996, 5036, 5108, 5116, 5132, 5156, 5228, 5276, 5308, 5468, 5492, 5636, 5692, 5708, 5716, 5732, 5756, 5804, 5812] : List ℕ) ++
    ([5924, 5948, 5956, 5996, 6044, 6212, 6236, 6316, 6332, 6388, 6436, 6476, 6484, 6508, 6548, 6668, 6772, 6796, 6884, 6892, 6932, 6964, 7012, 7148, 7204] : List ℕ) ++
    ([7292, 7324, 7388, 7444, 7508, 7516, 7652, 7732, 7796, 7804, 7892, 7916, 7972, 7996, 8012, 8108, 8116, 8156, 8212, 8276, 8332, 8452, 8516, 8524, 8548] : List ℕ) ++
    ([8572, 8612, 8828, 8852, 8972, 9148, 9172, 9188, 9236, 9356, 9364, 9388, 9404, 9508, 9524, 9556, 9644, 9668, 9692, 9748, 9788, 9868, 9892, 10012] : List ℕ)) := by decide +kernel
  have t1 : ∀ d ∈ ([292, 356, 388, 428, 436, 524, 548, 604, 652, 692, 716, 724, 772, 916, 932, 956, 964, 1004, 1076, 1084, 1124, 1132, 1172, 1244, 1268, 1324, 1388, 1396, 1436, 1492, 1588, 1604, 1676, 1724, 1732, 1756, 1796, 1844, 1868, 1916, 1964, 2036, 2084, 2092, 2164, 2228, 2284, 2308, 2396, 2452, 2476, 2524, 2564, 2636, 2644, 2708, 2732, 2804, 2908, 2932, 2956, 2972, 3028, 3044, 3092, 3188, 3236, 3244, 3284, 3292, 3308, 3356, 3412, 3428, 3452, 3508, 3524, 3548, 3644, 3676, 3716, 3748, 3788, 3868, 3908, 3932, 3964, 3988, 4036, 4124, 4156, 4244, 4276, 4364, 4372, 4388, 4412, 4492, 4516, 4604, 4612, 4748, 4852, 4868, 4916, 4924, 4996, 5036, 5108, 5116, 5132, 5156, 5228, 5276, 5308, 5468, 5492, 5636, 5692, 5708, 5716, 5732, 5756, 5804, 5812, 5924, 5948, 5956, 5996, 6044, 6212, 6236, 6316, 6332, 6388, 6436, 6476, 6484, 6508, 6548, 6668, 6772, 6796, 6884, 6892, 6932, 6964, 7012, 7148, 7204, 7292, 7324, 7388, 7444, 7508, 7516, 7652, 7732, 7796, 7804, 7892, 7916, 7972, 7996, 8012, 8108, 8116, 8156, 8212, 8276, 8332, 8452, 8516, 8524, 8548, 8572, 8612, 8828, 8852, 8972, 9148, 9172, 9188, 9236, 9356, 9364, 9388, 9404, 9508, 9524, 9556, 9644, 9668, 9692, 9748, 9788, 9868, 9892, 10012] : List ℕ), n.factorization 5 % (2 * d) ≠ d := fun d hd => w9_sieve hP E d (key d hd)
  by_cases hc : n.factorization 5 % 568 = 284
  · exact (h1 n h hS hN hev sv hodd a147 hR hp3 hm h313 h157 h79 h52 t1 hc).trans (le_max_left _ _)
  · exact (h2 n h hS hN hev sv hodd a147 hR hp3 hm h313 h157 h79 h52 t1 hc).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
