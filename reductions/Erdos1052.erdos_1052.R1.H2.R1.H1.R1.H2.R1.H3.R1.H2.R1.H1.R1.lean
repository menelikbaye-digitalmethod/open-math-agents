import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1
-- Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1
-- (5 is the only repeated odd prime of n, e = n.factorization 5 > 283 with e = 2 mod 4, e no odd multiple of d for 3 <= d <= 283 (d <> 4), 13 and 7 divide n, and the parent's conditions on a = padicValNat 2 n)
-- by whether e = n.factorization 5 is an odd multiple of 334 (the smallest class d = 2 mod 4 above 283 that
-- is still open), after excluding 207 further classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: e is an ODD MULTIPLE of d when e mod 2d = d; then 5^d + 1 divides 5^e + 1.
-- Balance equation: (2^a + 1)(1 + 5^e) prod (p + 1) = 2^(a+1) 5^e prod p over the simple odd primes p.
-- As e = 2 mod 4, only classes d with v2(d) = 1 carry information.
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   w9_sieve: e is no odd multiple of any of 207 values d = 2 mod 4, 298 <= d <= 5378, none of them
--   an odd multiple of a class d <= 283 excluded upstream. Each case: primes of 5^d + 1 are simple primes of n
--   (they divide 1 + 5^e), odd primes other than 5 of p + 1 for a simple p are simple again, and the chain ends in
--   a prime with two sources (84), a prime dividing both 5^d+1 and some p+1 (15), a square dividing some p+1 (108).
--   Primes above 4.3 * 10^7 carry a Lucas certificate (theorems lp_<p>). The comment on each case names the contradiction.
--
-- H1 (OPEN): the parent conditions, the new classes, and e mod 668 = 334.
-- H2 (OPEN): the parent conditions, the new classes, and e mod 668 <> 334.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1 hiding H1 H2 H3 main

-- H1: e is an odd multiple of 334.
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
    n.factorization 5 % 4 = 2 →
    13 ∣ n →
    7 ∣ n →
    padicValNat 2 n % 12 ≠ 6 →
    (∀ d ∈ ([298, 302, 314, 326, 346, 362, 382, 386, 394, 398, 454, 482, 502, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 694, 734, 746, 758, 766, 778, 794, 802, 818, 838, 866, 878, 886, 898, 914, 922, 926, 934, 958, 974, 982, 998, 1006, 1094, 1138, 1154, 1198, 1238, 1262, 1286, 1306, 1318, 1322, 1346, 1354, 1382, 1418, 1438, 1478, 1486, 1514, 1522, 1574, 1618, 1658, 1706, 1714, 1718, 1726, 1754, 1774, 1822, 1838, 1966, 1994, 2018, 2026, 2038, 2042, 2062, 2066, 2078, 2122, 2126, 2174, 2182, 2186, 2194, 2206, 2246, 2258, 2302, 2306, 2326, 2362, 2434, 2458, 2474, 2554, 2566, 2578, 2606, 2614, 2638, 2642, 2746, 2762, 2846, 2858, 2866, 2894, 2902, 2906, 2918, 2942, 2962, 2974, 2978, 2998, 3022, 3062, 3086, 3098, 3106, 3118, 3142, 3158, 3194, 3202, 3214, 3254, 3274, 3326, 3338, 3386, 3394, 3482, 3494, 3506, 3518, 3566, 3574, 3734, 3742, 3746, 3754, 3758, 3778, 3814, 3866, 3898, 3974, 3998, 4006, 4022, 4034, 4054, 4058, 4162, 4166, 4174, 4178, 4198, 4222, 4274, 4282, 4286, 4322, 4406, 4426, 4474, 4478, 4502, 4534, 4546, 4562, 4586, 4594, 4618, 4678, 4682, 4702, 4714, 4754, 4762, 4766, 4778, 4822, 4874, 4882, 4894, 4934, 5042, 5062, 5086, 5114, 5182, 5234, 5266, 5314, 5366, 5374, 5378] : List ℕ), n.factorization 5 % (2 * d) ≠ d) →
    n.factorization 5 % 668 = 334 →
    padicValNat 2 n ≤ A

-- H2: e is no odd multiple of 334.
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
    n.factorization 5 % 4 = 2 →
    13 ∣ n →
    7 ∣ n →
    padicValNat 2 n % 12 ≠ 6 →
    (∀ d ∈ ([298, 302, 314, 326, 346, 362, 382, 386, 394, 398, 454, 482, 502, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 694, 734, 746, 758, 766, 778, 794, 802, 818, 838, 866, 878, 886, 898, 914, 922, 926, 934, 958, 974, 982, 998, 1006, 1094, 1138, 1154, 1198, 1238, 1262, 1286, 1306, 1318, 1322, 1346, 1354, 1382, 1418, 1438, 1478, 1486, 1514, 1522, 1574, 1618, 1658, 1706, 1714, 1718, 1726, 1754, 1774, 1822, 1838, 1966, 1994, 2018, 2026, 2038, 2042, 2062, 2066, 2078, 2122, 2126, 2174, 2182, 2186, 2194, 2206, 2246, 2258, 2302, 2306, 2326, 2362, 2434, 2458, 2474, 2554, 2566, 2578, 2606, 2614, 2638, 2642, 2746, 2762, 2846, 2858, 2866, 2894, 2902, 2906, 2918, 2942, 2962, 2974, 2978, 2998, 3022, 3062, 3086, 3098, 3106, 3118, 3142, 3158, 3194, 3202, 3214, 3254, 3274, 3326, 3338, 3386, 3394, 3482, 3494, 3506, 3518, 3566, 3574, 3734, 3742, 3746, 3754, 3758, 3778, 3814, 3866, 3898, 3974, 3998, 4006, 4022, 4034, 4054, 4058, 4162, 4166, 4174, 4178, 4198, 4222, 4274, 4282, 4286, 4322, 4406, 4426, 4474, 4478, 4502, 4534, 4546, 4562, 4586, 4594, 4618, 4678, 4682, 4702, 4714, 4754, 4762, 4766, 4778, 4822, 4874, 4882, 4894, 4934, 5042, 5062, 5086, 5114, 5182, 5234, 5266, 5314, 5366, 5374, 5378] : List ℕ), n.factorization 5 % (2 * d) ≠ d) →
    n.factorization 5 % 668 ≠ 334 →
    padicValNat 2 n ≤ A

-- Section 1. Primality certificates and the new sieve.

theorem lp_46089809 : Nat.Prime 46089809 := by
  refine lucas_primality 46089809 (3 : ZMod 46089809) ?_ (fun q hq hd => ?_)
  · rw [show 46089809 - 1 = 46089808 from by norm_num]
    reduce_mod_char
  · have e : 46089809 - 1 = [2 ^ 4, 31 ^ 1, 43 ^ 1, 2161 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46089809 - 1) / 2 = 23044904 from by norm_num]
      have h2 : (3 : ZMod 46089809) ^ 23044904 = ((46089808 : ℕ) : ZMod 46089809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46089809 - 1) / 31 = 1486768 from by norm_num]
      have h2 : (3 : ZMod 46089809) ^ 1486768 = ((25718870 : ℕ) : ZMod 46089809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46089809 - 1) / 43 = 1071856 from by norm_num]
      have h2 : (3 : ZMod 46089809) ^ 1071856 = ((14784392 : ℕ) : ZMod 46089809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46089809 - 1) / 2161 = 21328 from by norm_num]
      have h2 : (3 : ZMod 46089809) ^ 21328 = ((9322525 : ℕ) : ZMod 46089809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_46935853 : Nat.Prime 46935853 := by
  refine lucas_primality 46935853 (2 : ZMod 46935853) ?_ (fun q hq hd => ?_)
  · rw [show 46935853 - 1 = 46935852 from by norm_num]
    reduce_mod_char
  · have e : 46935853 - 1 = [2 ^ 2, 3 ^ 1, 19 ^ 1, 139 ^ 1, 1481 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46935853 - 1) / 2 = 23467926 from by norm_num]
      have h2 : (2 : ZMod 46935853) ^ 23467926 = ((46935852 : ℕ) : ZMod 46935853) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46935853 - 1) / 3 = 15645284 from by norm_num]
      have h2 : (2 : ZMod 46935853) ^ 15645284 = ((46787485 : ℕ) : ZMod 46935853) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46935853 - 1) / 19 = 2470308 from by norm_num]
      have h2 : (2 : ZMod 46935853) ^ 2470308 = ((18196243 : ℕ) : ZMod 46935853) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46935853 - 1) / 139 = 337668 from by norm_num]
      have h2 : (2 : ZMod 46935853) ^ 337668 = ((22934120 : ℕ) : ZMod 46935853) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46935853 - 1) / 1481 = 31692 from by norm_num]
      have h2 : (2 : ZMod 46935853) ^ 31692 = ((34679071 : ℕ) : ZMod 46935853) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_51379093 : Nat.Prime 51379093 := by
  refine lucas_primality 51379093 (2 : ZMod 51379093) ?_ (fun q hq hd => ?_)
  · rw [show 51379093 - 1 = 51379092 from by norm_num]
    reduce_mod_char
  · have e : 51379093 - 1 = [2 ^ 2, 3 ^ 2, 1097 ^ 1, 1301 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (51379093 - 1) / 2 = 25689546 from by norm_num]
      have h2 : (2 : ZMod 51379093) ^ 25689546 = ((51379092 : ℕ) : ZMod 51379093) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (51379093 - 1) / 3 = 17126364 from by norm_num]
      have h2 : (2 : ZMod 51379093) ^ 17126364 = ((26130810 : ℕ) : ZMod 51379093) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (51379093 - 1) / 1097 = 46836 from by norm_num]
      have h2 : (2 : ZMod 51379093) ^ 46836 = ((2046823 : ℕ) : ZMod 51379093) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (51379093 - 1) / 1301 = 39492 from by norm_num]
      have h2 : (2 : ZMod 51379093) ^ 39492 = ((848142 : ℕ) : ZMod 51379093) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_57052769 : Nat.Prime 57052769 := by
  refine lucas_primality 57052769 (3 : ZMod 57052769) ?_ (fun q hq hd => ?_)
  · rw [show 57052769 - 1 = 57052768 from by norm_num]
    reduce_mod_char
  · have e : 57052769 - 1 = [2 ^ 5, 1151 ^ 1, 1549 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (57052769 - 1) / 2 = 28526384 from by norm_num]
      have h2 : (3 : ZMod 57052769) ^ 28526384 = ((57052768 : ℕ) : ZMod 57052769) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (57052769 - 1) / 1151 = 49568 from by norm_num]
      have h2 : (3 : ZMod 57052769) ^ 49568 = ((42960561 : ℕ) : ZMod 57052769) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (57052769 - 1) / 1549 = 36832 from by norm_num]
      have h2 : (3 : ZMod 57052769) ^ 36832 = ((478903 : ℕ) : ZMod 57052769) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_61939609 : Nat.Prime 61939609 := by
  refine lucas_primality 61939609 (11 : ZMod 61939609) ?_ (fun q hq hd => ?_)
  · rw [show 61939609 - 1 = 61939608 from by norm_num]
    reduce_mod_char
  · have e : 61939609 - 1 = [2 ^ 3, 3 ^ 1, 43 ^ 1, 47 ^ 1, 1277 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (61939609 - 1) / 2 = 30969804 from by norm_num]
      have h2 : (11 : ZMod 61939609) ^ 30969804 = ((61939608 : ℕ) : ZMod 61939609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (61939609 - 1) / 3 = 20646536 from by norm_num]
      have h2 : (11 : ZMod 61939609) ^ 20646536 = ((1754942 : ℕ) : ZMod 61939609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (61939609 - 1) / 43 = 1440456 from by norm_num]
      have h2 : (11 : ZMod 61939609) ^ 1440456 = ((19076065 : ℕ) : ZMod 61939609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (61939609 - 1) / 47 = 1317864 from by norm_num]
      have h2 : (11 : ZMod 61939609) ^ 1317864 = ((11157725 : ℕ) : ZMod 61939609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (61939609 - 1) / 1277 = 48504 from by norm_num]
      have h2 : (11 : ZMod 61939609) ^ 48504 = ((20275546 : ℕ) : ZMod 61939609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_63161489 : Nat.Prime 63161489 := by
  refine lucas_primality 63161489 (3 : ZMod 63161489) ?_ (fun q hq hd => ?_)
  · rw [show 63161489 - 1 = 63161488 from by norm_num]
    reduce_mod_char
  · have e : 63161489 - 1 = [2 ^ 4, 13 ^ 1, 151 ^ 1, 2011 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (63161489 - 1) / 2 = 31580744 from by norm_num]
      have h2 : (3 : ZMod 63161489) ^ 31580744 = ((63161488 : ℕ) : ZMod 63161489) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (63161489 - 1) / 13 = 4858576 from by norm_num]
      have h2 : (3 : ZMod 63161489) ^ 4858576 = ((24548191 : ℕ) : ZMod 63161489) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (63161489 - 1) / 151 = 418288 from by norm_num]
      have h2 : (3 : ZMod 63161489) ^ 418288 = ((25416521 : ℕ) : ZMod 63161489) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (63161489 - 1) / 2011 = 31408 from by norm_num]
      have h2 : (3 : ZMod 63161489) ^ 31408 = ((13694819 : ℕ) : ZMod 63161489) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_64513013 : Nat.Prime 64513013 := by
  refine lucas_primality 64513013 (2 : ZMod 64513013) ?_ (fun q hq hd => ?_)
  · rw [show 64513013 - 1 = 64513012 from by norm_num]
    reduce_mod_char
  · have e : 64513013 - 1 = [2 ^ 2, 1091 ^ 1, 14783 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (64513013 - 1) / 2 = 32256506 from by norm_num]
      have h2 : (2 : ZMod 64513013) ^ 32256506 = ((64513012 : ℕ) : ZMod 64513013) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (64513013 - 1) / 1091 = 59132 from by norm_num]
      have h2 : (2 : ZMod 64513013) ^ 59132 = ((26500769 : ℕ) : ZMod 64513013) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (64513013 - 1) / 14783 = 4364 from by norm_num]
      have h2 : (2 : ZMod 64513013) ^ 4364 = ((32948757 : ℕ) : ZMod 64513013) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_65628809 : Nat.Prime 65628809 := by
  refine lucas_primality 65628809 (17 : ZMod 65628809) ?_ (fun q hq hd => ?_)
  · rw [show 65628809 - 1 = 65628808 from by norm_num]
    reduce_mod_char
  · have e : 65628809 - 1 = [2 ^ 3, 7 ^ 1, 419 ^ 1, 2797 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (65628809 - 1) / 2 = 32814404 from by norm_num]
      have h2 : (17 : ZMod 65628809) ^ 32814404 = ((65628808 : ℕ) : ZMod 65628809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (65628809 - 1) / 7 = 9375544 from by norm_num]
      have h2 : (17 : ZMod 65628809) ^ 9375544 = ((25096694 : ℕ) : ZMod 65628809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (65628809 - 1) / 419 = 156632 from by norm_num]
      have h2 : (17 : ZMod 65628809) ^ 156632 = ((43292003 : ℕ) : ZMod 65628809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (65628809 - 1) / 2797 = 23464 from by norm_num]
      have h2 : (17 : ZMod 65628809) ^ 23464 = ((21493477 : ℕ) : ZMod 65628809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_66694637 : Nat.Prime 66694637 := by
  refine lucas_primality 66694637 (2 : ZMod 66694637) ?_ (fun q hq hd => ?_)
  · rw [show 66694637 - 1 = 66694636 from by norm_num]
    reduce_mod_char
  · have e : 66694637 - 1 = [2 ^ 2, 19 ^ 1, 439 ^ 1, 1999 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (66694637 - 1) / 2 = 33347318 from by norm_num]
      have h2 : (2 : ZMod 66694637) ^ 33347318 = ((66694636 : ℕ) : ZMod 66694637) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (66694637 - 1) / 19 = 3510244 from by norm_num]
      have h2 : (2 : ZMod 66694637) ^ 3510244 = ((18586276 : ℕ) : ZMod 66694637) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (66694637 - 1) / 439 = 151924 from by norm_num]
      have h2 : (2 : ZMod 66694637) ^ 151924 = ((23998006 : ℕ) : ZMod 66694637) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (66694637 - 1) / 1999 = 33364 from by norm_num]
      have h2 : (2 : ZMod 66694637) ^ 33364 = ((39147804 : ℕ) : ZMod 66694637) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_74455261 : Nat.Prime 74455261 := by
  refine lucas_primality 74455261 (7 : ZMod 74455261) ?_ (fun q hq hd => ?_)
  · rw [show 74455261 - 1 = 74455260 from by norm_num]
    reduce_mod_char
  · have e : 74455261 - 1 = [2 ^ 2, 3 ^ 1, 5 ^ 1, 11 ^ 1, 97 ^ 1, 1163 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74455261 - 1) / 2 = 37227630 from by norm_num]
      have h2 : (7 : ZMod 74455261) ^ 37227630 = ((74455260 : ℕ) : ZMod 74455261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74455261 - 1) / 3 = 24818420 from by norm_num]
      have h2 : (7 : ZMod 74455261) ^ 24818420 = ((68832078 : ℕ) : ZMod 74455261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74455261 - 1) / 5 = 14891052 from by norm_num]
      have h2 : (7 : ZMod 74455261) ^ 14891052 = ((61085621 : ℕ) : ZMod 74455261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74455261 - 1) / 11 = 6768660 from by norm_num]
      have h2 : (7 : ZMod 74455261) ^ 6768660 = ((46902954 : ℕ) : ZMod 74455261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74455261 - 1) / 97 = 767580 from by norm_num]
      have h2 : (7 : ZMod 74455261) ^ 767580 = ((29539629 : ℕ) : ZMod 74455261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74455261 - 1) / 1163 = 64020 from by norm_num]
      have h2 : (7 : ZMod 74455261) ^ 64020 = ((43904720 : ℕ) : ZMod 74455261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_75382921 : Nat.Prime 75382921 := by
  refine lucas_primality 75382921 (14 : ZMod 75382921) ?_ (fun q hq hd => ?_)
  · rw [show 75382921 - 1 = 75382920 from by norm_num]
    reduce_mod_char
  · have e : 75382921 - 1 = [2 ^ 3, 3 ^ 3, 5 ^ 1, 223 ^ 1, 313 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (75382921 - 1) / 2 = 37691460 from by norm_num]
      have h2 : (14 : ZMod 75382921) ^ 37691460 = ((75382920 : ℕ) : ZMod 75382921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (75382921 - 1) / 3 = 25127640 from by norm_num]
      have h2 : (14 : ZMod 75382921) ^ 25127640 = ((50454806 : ℕ) : ZMod 75382921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (75382921 - 1) / 5 = 15076584 from by norm_num]
      have h2 : (14 : ZMod 75382921) ^ 15076584 = ((4857723 : ℕ) : ZMod 75382921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (75382921 - 1) / 223 = 338040 from by norm_num]
      have h2 : (14 : ZMod 75382921) ^ 338040 = ((25484341 : ℕ) : ZMod 75382921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (75382921 - 1) / 313 = 240840 from by norm_num]
      have h2 : (14 : ZMod 75382921) ^ 240840 = ((59449843 : ℕ) : ZMod 75382921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_77780693 : Nat.Prime 77780693 := by
  refine lucas_primality 77780693 (2 : ZMod 77780693) ?_ (fun q hq hd => ?_)
  · rw [show 77780693 - 1 = 77780692 from by norm_num]
    reduce_mod_char
  · have e : 77780693 - 1 = [2 ^ 2, 11 ^ 1, 907 ^ 1, 1949 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (77780693 - 1) / 2 = 38890346 from by norm_num]
      have h2 : (2 : ZMod 77780693) ^ 38890346 = ((77780692 : ℕ) : ZMod 77780693) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (77780693 - 1) / 11 = 7070972 from by norm_num]
      have h2 : (2 : ZMod 77780693) ^ 7070972 = ((76566582 : ℕ) : ZMod 77780693) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (77780693 - 1) / 907 = 85756 from by norm_num]
      have h2 : (2 : ZMod 77780693) ^ 85756 = ((59200199 : ℕ) : ZMod 77780693) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (77780693 - 1) / 1949 = 39908 from by norm_num]
      have h2 : (2 : ZMod 77780693) ^ 39908 = ((4990780 : ℕ) : ZMod 77780693) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_82729877 : Nat.Prime 82729877 := by
  refine lucas_primality 82729877 (2 : ZMod 82729877) ?_ (fun q hq hd => ?_)
  · rw [show 82729877 - 1 = 82729876 from by norm_num]
    reduce_mod_char
  · have e : 82729877 - 1 = [2 ^ 2, 19 ^ 1, 653 ^ 1, 1667 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (82729877 - 1) / 2 = 41364938 from by norm_num]
      have h2 : (2 : ZMod 82729877) ^ 41364938 = ((82729876 : ℕ) : ZMod 82729877) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (82729877 - 1) / 19 = 4354204 from by norm_num]
      have h2 : (2 : ZMod 82729877) ^ 4354204 = ((42156419 : ℕ) : ZMod 82729877) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (82729877 - 1) / 653 = 126692 from by norm_num]
      have h2 : (2 : ZMod 82729877) ^ 126692 = ((80560622 : ℕ) : ZMod 82729877) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (82729877 - 1) / 1667 = 49628 from by norm_num]
      have h2 : (2 : ZMod 82729877) ^ 49628 = ((73175770 : ℕ) : ZMod 82729877) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_92462329 : Nat.Prime 92462329 := by
  refine lucas_primality 92462329 (13 : ZMod 92462329) ?_ (fun q hq hd => ?_)
  · rw [show 92462329 - 1 = 92462328 from by norm_num]
    reduce_mod_char
  · have e : 92462329 - 1 = [2 ^ 3, 3 ^ 2, 7 ^ 1, 383 ^ 1, 479 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (92462329 - 1) / 2 = 46231164 from by norm_num]
      have h2 : (13 : ZMod 92462329) ^ 46231164 = ((92462328 : ℕ) : ZMod 92462329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (92462329 - 1) / 3 = 30820776 from by norm_num]
      have h2 : (13 : ZMod 92462329) ^ 30820776 = ((72370215 : ℕ) : ZMod 92462329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (92462329 - 1) / 7 = 13208904 from by norm_num]
      have h2 : (13 : ZMod 92462329) ^ 13208904 = ((48247517 : ℕ) : ZMod 92462329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (92462329 - 1) / 383 = 241416 from by norm_num]
      have h2 : (13 : ZMod 92462329) ^ 241416 = ((48079975 : ℕ) : ZMod 92462329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (92462329 - 1) / 479 = 193032 from by norm_num]
      have h2 : (13 : ZMod 92462329) ^ 193032 = ((31421671 : ℕ) : ZMod 92462329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_95230477 : Nat.Prime 95230477 := by
  refine lucas_primality 95230477 (2 : ZMod 95230477) ?_ (fun q hq hd => ?_)
  · rw [show 95230477 - 1 = 95230476 from by norm_num]
    reduce_mod_char
  · have e : 95230477 - 1 = [2 ^ 2, 3 ^ 2, 11 ^ 1, 101 ^ 1, 2381 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (95230477 - 1) / 2 = 47615238 from by norm_num]
      have h2 : (2 : ZMod 95230477) ^ 47615238 = ((95230476 : ℕ) : ZMod 95230477) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (95230477 - 1) / 3 = 31743492 from by norm_num]
      have h2 : (2 : ZMod 95230477) ^ 31743492 = ((23319487 : ℕ) : ZMod 95230477) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (95230477 - 1) / 11 = 8657316 from by norm_num]
      have h2 : (2 : ZMod 95230477) ^ 8657316 = ((84812325 : ℕ) : ZMod 95230477) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (95230477 - 1) / 101 = 942876 from by norm_num]
      have h2 : (2 : ZMod 95230477) ^ 942876 = ((11759518 : ℕ) : ZMod 95230477) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (95230477 - 1) / 2381 = 39996 from by norm_num]
      have h2 : (2 : ZMod 95230477) ^ 39996 = ((88250718 : ℕ) : ZMod 95230477) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_96682921 : Nat.Prime 96682921 := by
  refine lucas_primality 96682921 (7 : ZMod 96682921) ?_ (fun q hq hd => ?_)
  · rw [show 96682921 - 1 = 96682920 from by norm_num]
    reduce_mod_char
  · have e : 96682921 - 1 = [2 ^ 3, 3 ^ 1, 5 ^ 1, 41 ^ 1, 43 ^ 1, 457 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (96682921 - 1) / 2 = 48341460 from by norm_num]
      have h2 : (7 : ZMod 96682921) ^ 48341460 = ((96682920 : ℕ) : ZMod 96682921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (96682921 - 1) / 3 = 32227640 from by norm_num]
      have h2 : (7 : ZMod 96682921) ^ 32227640 = ((14049344 : ℕ) : ZMod 96682921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (96682921 - 1) / 5 = 19336584 from by norm_num]
      have h2 : (7 : ZMod 96682921) ^ 19336584 = ((24513150 : ℕ) : ZMod 96682921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (96682921 - 1) / 41 = 2358120 from by norm_num]
      have h2 : (7 : ZMod 96682921) ^ 2358120 = ((47726664 : ℕ) : ZMod 96682921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (96682921 - 1) / 43 = 2248440 from by norm_num]
      have h2 : (7 : ZMod 96682921) ^ 2248440 = ((9345477 : ℕ) : ZMod 96682921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (96682921 - 1) / 457 = 211560 from by norm_num]
      have h2 : (7 : ZMod 96682921) ^ 211560 = ((31802109 : ℕ) : ZMod 96682921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_98930081 : Nat.Prime 98930081 := by
  refine lucas_primality 98930081 (6 : ZMod 98930081) ?_ (fun q hq hd => ?_)
  · rw [show 98930081 - 1 = 98930080 from by norm_num]
    reduce_mod_char
  · have e : 98930081 - 1 = [2 ^ 5, 5 ^ 1, 263 ^ 1, 2351 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (98930081 - 1) / 2 = 49465040 from by norm_num]
      have h2 : (6 : ZMod 98930081) ^ 49465040 = ((98930080 : ℕ) : ZMod 98930081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (98930081 - 1) / 5 = 19786016 from by norm_num]
      have h2 : (6 : ZMod 98930081) ^ 19786016 = ((3928439 : ℕ) : ZMod 98930081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (98930081 - 1) / 263 = 376160 from by norm_num]
      have h2 : (6 : ZMod 98930081) ^ 376160 = ((49375755 : ℕ) : ZMod 98930081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (98930081 - 1) / 2351 = 42080 from by norm_num]
      have h2 : (6 : ZMod 98930081) ^ 42080 = ((39688818 : ℕ) : ZMod 98930081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_107542081 : Nat.Prime 107542081 := by
  refine lucas_primality 107542081 (14 : ZMod 107542081) ?_ (fun q hq hd => ?_)
  · rw [show 107542081 - 1 = 107542080 from by norm_num]
    reduce_mod_char
  · have e : 107542081 - 1 = [2 ^ 6, 3 ^ 6, 5 ^ 1, 461 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (107542081 - 1) / 2 = 53771040 from by norm_num]
      have h2 : (14 : ZMod 107542081) ^ 53771040 = ((107542080 : ℕ) : ZMod 107542081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (107542081 - 1) / 3 = 35847360 from by norm_num]
      have h2 : (14 : ZMod 107542081) ^ 35847360 = ((7187645 : ℕ) : ZMod 107542081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (107542081 - 1) / 5 = 21508416 from by norm_num]
      have h2 : (14 : ZMod 107542081) ^ 21508416 = ((55020867 : ℕ) : ZMod 107542081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (107542081 - 1) / 461 = 233280 from by norm_num]
      have h2 : (14 : ZMod 107542081) ^ 233280 = ((73391496 : ℕ) : ZMod 107542081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_125288773 : Nat.Prime 125288773 := by
  refine lucas_primality 125288773 (2 : ZMod 125288773) ?_ (fun q hq hd => ?_)
  · rw [show 125288773 - 1 = 125288772 from by norm_num]
    reduce_mod_char
  · have e : 125288773 - 1 = [2 ^ 2, 3 ^ 1, 7 ^ 1, 881 ^ 1, 1693 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (125288773 - 1) / 2 = 62644386 from by norm_num]
      have h2 : (2 : ZMod 125288773) ^ 62644386 = ((125288772 : ℕ) : ZMod 125288773) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (125288773 - 1) / 3 = 41762924 from by norm_num]
      have h2 : (2 : ZMod 125288773) ^ 41762924 = ((20060312 : ℕ) : ZMod 125288773) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (125288773 - 1) / 7 = 17898396 from by norm_num]
      have h2 : (2 : ZMod 125288773) ^ 17898396 = ((8980719 : ℕ) : ZMod 125288773) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (125288773 - 1) / 881 = 142212 from by norm_num]
      have h2 : (2 : ZMod 125288773) ^ 142212 = ((48708964 : ℕ) : ZMod 125288773) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (125288773 - 1) / 1693 = 74004 from by norm_num]
      have h2 : (2 : ZMod 125288773) ^ 74004 = ((62644162 : ℕ) : ZMod 125288773) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_143286413 : Nat.Prime 143286413 := by
  refine lucas_primality 143286413 (2 : ZMod 143286413) ?_ (fun q hq hd => ?_)
  · rw [show 143286413 - 1 = 143286412 from by norm_num]
    reduce_mod_char
  · have e : 143286413 - 1 = [2 ^ 2, 23 ^ 1, 1039 ^ 1, 1499 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (143286413 - 1) / 2 = 71643206 from by norm_num]
      have h2 : (2 : ZMod 143286413) ^ 71643206 = ((143286412 : ℕ) : ZMod 143286413) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (143286413 - 1) / 23 = 6229844 from by norm_num]
      have h2 : (2 : ZMod 143286413) ^ 6229844 = ((127916112 : ℕ) : ZMod 143286413) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (143286413 - 1) / 1039 = 137908 from by norm_num]
      have h2 : (2 : ZMod 143286413) ^ 137908 = ((818901 : ℕ) : ZMod 143286413) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (143286413 - 1) / 1499 = 95588 from by norm_num]
      have h2 : (2 : ZMod 143286413) ^ 95588 = ((37312777 : ℕ) : ZMod 143286413) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_148910521 : Nat.Prime 148910521 := by
  refine lucas_primality 148910521 (13 : ZMod 148910521) ?_ (fun q hq hd => ?_)
  · rw [show 148910521 - 1 = 148910520 from by norm_num]
    reduce_mod_char
  · have e : 148910521 - 1 = [2 ^ 3, 3 ^ 1, 5 ^ 1, 11 ^ 1, 97 ^ 1, 1163 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (148910521 - 1) / 2 = 74455260 from by norm_num]
      have h2 : (13 : ZMod 148910521) ^ 74455260 = ((148910520 : ℕ) : ZMod 148910521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (148910521 - 1) / 3 = 49636840 from by norm_num]
      have h2 : (13 : ZMod 148910521) ^ 49636840 = ((97308897 : ℕ) : ZMod 148910521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (148910521 - 1) / 5 = 29782104 from by norm_num]
      have h2 : (13 : ZMod 148910521) ^ 29782104 = ((47373989 : ℕ) : ZMod 148910521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (148910521 - 1) / 11 = 13537320 from by norm_num]
      have h2 : (13 : ZMod 148910521) ^ 13537320 = ((95899611 : ℕ) : ZMod 148910521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (148910521 - 1) / 97 = 1535160 from by norm_num]
      have h2 : (13 : ZMod 148910521) ^ 1535160 = ((135243759 : ℕ) : ZMod 148910521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (148910521 - 1) / 1163 = 128040 from by norm_num]
      have h2 : (13 : ZMod 148910521) ^ 128040 = ((125404110 : ℕ) : ZMod 148910521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_232503319 : Nat.Prime 232503319 := by
  refine lucas_primality 232503319 (11 : ZMod 232503319) ?_ (fun q hq hd => ?_)
  · rw [show 232503319 - 1 = 232503318 from by norm_num]
    reduce_mod_char
  · have e : 232503319 - 1 = [2 ^ 1, 3 ^ 3, 1471 ^ 1, 2927 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (232503319 - 1) / 2 = 116251659 from by norm_num]
      have h2 : (11 : ZMod 232503319) ^ 116251659 = ((232503318 : ℕ) : ZMod 232503319) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (232503319 - 1) / 3 = 77501106 from by norm_num]
      have h2 : (11 : ZMod 232503319) ^ 77501106 = ((105775973 : ℕ) : ZMod 232503319) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (232503319 - 1) / 1471 = 158058 from by norm_num]
      have h2 : (11 : ZMod 232503319) ^ 158058 = ((69850059 : ℕ) : ZMod 232503319) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (232503319 - 1) / 2927 = 79434 from by norm_num]
      have h2 : (11 : ZMod 232503319) ^ 79434 = ((596649 : ℕ) : ZMod 232503319) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_273559613 : Nat.Prime 273559613 := by
  refine lucas_primality 273559613 (2 : ZMod 273559613) ?_ (fun q hq hd => ?_)
  · rw [show 273559613 - 1 = 273559612 from by norm_num]
    reduce_mod_char
  · have e : 273559613 - 1 = [2 ^ 2, 2389 ^ 1, 28627 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (273559613 - 1) / 2 = 136779806 from by norm_num]
      have h2 : (2 : ZMod 273559613) ^ 136779806 = ((273559612 : ℕ) : ZMod 273559613) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (273559613 - 1) / 2389 = 114508 from by norm_num]
      have h2 : (2 : ZMod 273559613) ^ 114508 = ((87188686 : ℕ) : ZMod 273559613) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (273559613 - 1) / 28627 = 9556 from by norm_num]
      have h2 : (2 : ZMod 273559613) ^ 9556 = ((143650064 : ℕ) : ZMod 273559613) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_313368961 : Nat.Prime 313368961 := by
  refine lucas_primality 313368961 (14 : ZMod 313368961) ?_ (fun q hq hd => ?_)
  · rw [show 313368961 - 1 = 313368960 from by norm_num]
    reduce_mod_char
  · have e : 313368961 - 1 = [2 ^ 7, 3 ^ 1, 5 ^ 1, 227 ^ 1, 719 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (313368961 - 1) / 2 = 156684480 from by norm_num]
      have h2 : (14 : ZMod 313368961) ^ 156684480 = ((313368960 : ℕ) : ZMod 313368961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (313368961 - 1) / 3 = 104456320 from by norm_num]
      have h2 : (14 : ZMod 313368961) ^ 104456320 = ((79433308 : ℕ) : ZMod 313368961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (313368961 - 1) / 5 = 62673792 from by norm_num]
      have h2 : (14 : ZMod 313368961) ^ 62673792 = ((273869419 : ℕ) : ZMod 313368961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (313368961 - 1) / 227 = 1380480 from by norm_num]
      have h2 : (14 : ZMod 313368961) ^ 1380480 = ((245535425 : ℕ) : ZMod 313368961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (313368961 - 1) / 719 = 435840 from by norm_num]
      have h2 : (14 : ZMod 313368961) ^ 435840 = ((175053606 : ℕ) : ZMod 313368961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_316638409 : Nat.Prime 316638409 := by
  refine lucas_primality 316638409 (11 : ZMod 316638409) ?_ (fun q hq hd => ?_)
  · rw [show 316638409 - 1 = 316638408 from by norm_num]
    reduce_mod_char
  · have e : 316638409 - 1 = [2 ^ 3, 3 ^ 1, 41 ^ 1, 439 ^ 1, 733 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (316638409 - 1) / 2 = 158319204 from by norm_num]
      have h2 : (11 : ZMod 316638409) ^ 158319204 = ((316638408 : ℕ) : ZMod 316638409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (316638409 - 1) / 3 = 105546136 from by norm_num]
      have h2 : (11 : ZMod 316638409) ^ 105546136 = ((154563682 : ℕ) : ZMod 316638409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (316638409 - 1) / 41 = 7722888 from by norm_num]
      have h2 : (11 : ZMod 316638409) ^ 7722888 = ((128082727 : ℕ) : ZMod 316638409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (316638409 - 1) / 439 = 721272 from by norm_num]
      have h2 : (11 : ZMod 316638409) ^ 721272 = ((236942185 : ℕ) : ZMod 316638409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (316638409 - 1) / 733 = 431976 from by norm_num]
      have h2 : (11 : ZMod 316638409) ^ 431976 = ((301826650 : ℕ) : ZMod 316638409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_323801347 : Nat.Prime 323801347 := by
  refine lucas_primality 323801347 (2 : ZMod 323801347) ?_ (fun q hq hd => ?_)
  · rw [show 323801347 - 1 = 323801346 from by norm_num]
    reduce_mod_char
  · have e : 323801347 - 1 = [2 ^ 1, 3 ^ 1, 11 ^ 1, 17 ^ 1, 131 ^ 1, 2203 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (323801347 - 1) / 2 = 161900673 from by norm_num]
      have h2 : (2 : ZMod 323801347) ^ 161900673 = ((323801346 : ℕ) : ZMod 323801347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (323801347 - 1) / 3 = 107933782 from by norm_num]
      have h2 : (2 : ZMod 323801347) ^ 107933782 = ((119270554 : ℕ) : ZMod 323801347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (323801347 - 1) / 11 = 29436486 from by norm_num]
      have h2 : (2 : ZMod 323801347) ^ 29436486 = ((313475123 : ℕ) : ZMod 323801347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (323801347 - 1) / 17 = 19047138 from by norm_num]
      have h2 : (2 : ZMod 323801347) ^ 19047138 = ((153147416 : ℕ) : ZMod 323801347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (323801347 - 1) / 131 = 2471766 from by norm_num]
      have h2 : (2 : ZMod 323801347) ^ 2471766 = ((255826473 : ℕ) : ZMod 323801347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (323801347 - 1) / 2203 = 146982 from by norm_num]
      have h2 : (2 : ZMod 323801347) ^ 146982 = ((128873312 : ℕ) : ZMod 323801347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_354265157 : Nat.Prime 354265157 := by
  refine lucas_primality 354265157 (2 : ZMod 354265157) ?_ (fun q hq hd => ?_)
  · rw [show 354265157 - 1 = 354265156 from by norm_num]
    reduce_mod_char
  · have e : 354265157 - 1 = [2 ^ 2, 7 ^ 1, 1091 ^ 1, 11597 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (354265157 - 1) / 2 = 177132578 from by norm_num]
      have h2 : (2 : ZMod 354265157) ^ 177132578 = ((354265156 : ℕ) : ZMod 354265157) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (354265157 - 1) / 7 = 50609308 from by norm_num]
      have h2 : (2 : ZMod 354265157) ^ 50609308 = ((199099039 : ℕ) : ZMod 354265157) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (354265157 - 1) / 1091 = 324716 from by norm_num]
      have h2 : (2 : ZMod 354265157) ^ 324716 = ((76594730 : ℕ) : ZMod 354265157) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (354265157 - 1) / 11597 = 30548 from by norm_num]
      have h2 : (2 : ZMod 354265157) ^ 30548 = ((166612905 : ℕ) : ZMod 354265157) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_377021929 : Nat.Prime 377021929 := by
  refine lucas_primality 377021929 (13 : ZMod 377021929) ?_ (fun q hq hd => ?_)
  · rw [show 377021929 - 1 = 377021928 from by norm_num]
    reduce_mod_char
  · have e : 377021929 - 1 = [2 ^ 3, 3 ^ 1, 71 ^ 1, 97 ^ 1, 2281 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (377021929 - 1) / 2 = 188510964 from by norm_num]
      have h2 : (13 : ZMod 377021929) ^ 188510964 = ((377021928 : ℕ) : ZMod 377021929) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (377021929 - 1) / 3 = 125673976 from by norm_num]
      have h2 : (13 : ZMod 377021929) ^ 125673976 = ((204271437 : ℕ) : ZMod 377021929) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (377021929 - 1) / 71 = 5310168 from by norm_num]
      have h2 : (13 : ZMod 377021929) ^ 5310168 = ((320666982 : ℕ) : ZMod 377021929) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (377021929 - 1) / 97 = 3886824 from by norm_num]
      have h2 : (13 : ZMod 377021929) ^ 3886824 = ((245646111 : ℕ) : ZMod 377021929) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (377021929 - 1) / 2281 = 165288 from by norm_num]
      have h2 : (13 : ZMod 377021929) ^ 165288 = ((315469807 : ℕ) : ZMod 377021929) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_418912289 : Nat.Prime 418912289 := by
  refine lucas_primality 418912289 (3 : ZMod 418912289) ?_ (fun q hq hd => ?_)
  · rw [show 418912289 - 1 = 418912288 from by norm_num]
    reduce_mod_char
  · have e : 418912289 - 1 = [2 ^ 5, 83 ^ 1, 109 ^ 1, 1447 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (418912289 - 1) / 2 = 209456144 from by norm_num]
      have h2 : (3 : ZMod 418912289) ^ 209456144 = ((418912288 : ℕ) : ZMod 418912289) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (418912289 - 1) / 83 = 5047136 from by norm_num]
      have h2 : (3 : ZMod 418912289) ^ 5047136 = ((324191340 : ℕ) : ZMod 418912289) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (418912289 - 1) / 109 = 3843232 from by norm_num]
      have h2 : (3 : ZMod 418912289) ^ 3843232 = ((271389905 : ℕ) : ZMod 418912289) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (418912289 - 1) / 1447 = 289504 from by norm_num]
      have h2 : (3 : ZMod 418912289) ^ 289504 = ((159949740 : ℕ) : ZMod 418912289) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_423995329 : Nat.Prime 423995329 := by
  refine lucas_primality 423995329 (11 : ZMod 423995329) ?_ (fun q hq hd => ?_)
  · rw [show 423995329 - 1 = 423995328 from by norm_num]
    reduce_mod_char
  · have e : 423995329 - 1 = [2 ^ 6, 3 ^ 2, 659 ^ 1, 1117 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (423995329 - 1) / 2 = 211997664 from by norm_num]
      have h2 : (11 : ZMod 423995329) ^ 211997664 = ((423995328 : ℕ) : ZMod 423995329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (423995329 - 1) / 3 = 141331776 from by norm_num]
      have h2 : (11 : ZMod 423995329) ^ 141331776 = ((331937962 : ℕ) : ZMod 423995329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (423995329 - 1) / 659 = 643392 from by norm_num]
      have h2 : (11 : ZMod 423995329) ^ 643392 = ((42887179 : ℕ) : ZMod 423995329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (423995329 - 1) / 1117 = 379584 from by norm_num]
      have h2 : (11 : ZMod 423995329) ^ 379584 = ((3150256 : ℕ) : ZMod 423995329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_430335317 : Nat.Prime 430335317 := by
  refine lucas_primality 430335317 (2 : ZMod 430335317) ?_ (fun q hq hd => ?_)
  · rw [show 430335317 - 1 = 430335316 from by norm_num]
    reduce_mod_char
  · have e : 430335317 - 1 = [2 ^ 2, 1607 ^ 1, 66947 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (430335317 - 1) / 2 = 215167658 from by norm_num]
      have h2 : (2 : ZMod 430335317) ^ 215167658 = ((430335316 : ℕ) : ZMod 430335317) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (430335317 - 1) / 1607 = 267788 from by norm_num]
      have h2 : (2 : ZMod 430335317) ^ 267788 = ((160523881 : ℕ) : ZMod 430335317) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (430335317 - 1) / 66947 = 6428 from by norm_num]
      have h2 : (2 : ZMod 430335317) ^ 6428 = ((201825568 : ℕ) : ZMod 430335317) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_465006637 : Nat.Prime 465006637 := by
  refine lucas_primality 465006637 (2 : ZMod 465006637) ?_ (fun q hq hd => ?_)
  · rw [show 465006637 - 1 = 465006636 from by norm_num]
    reduce_mod_char
  · have e : 465006637 - 1 = [2 ^ 2, 3 ^ 3, 1471 ^ 1, 2927 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (465006637 - 1) / 2 = 232503318 from by norm_num]
      have h2 : (2 : ZMod 465006637) ^ 232503318 = ((465006636 : ℕ) : ZMod 465006637) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (465006637 - 1) / 3 = 155002212 from by norm_num]
      have h2 : (2 : ZMod 465006637) ^ 155002212 = ((243075838 : ℕ) : ZMod 465006637) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (465006637 - 1) / 1471 = 316116 from by norm_num]
      have h2 : (2 : ZMod 465006637) ^ 316116 = ((422334356 : ℕ) : ZMod 465006637) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (465006637 - 1) / 2927 = 158868 from by norm_num]
      have h2 : (2 : ZMod 465006637) ^ 158868 = ((18429172 : ℕ) : ZMod 465006637) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_495760241 : Nat.Prime 495760241 := by
  refine lucas_primality 495760241 (3 : ZMod 495760241) ?_ (fun q hq hd => ?_)
  · rw [show 495760241 - 1 = 495760240 from by norm_num]
    reduce_mod_char
  · have e : 495760241 - 1 = [2 ^ 4, 5 ^ 1, 2251 ^ 1, 2753 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (495760241 - 1) / 2 = 247880120 from by norm_num]
      have h2 : (3 : ZMod 495760241) ^ 247880120 = ((495760240 : ℕ) : ZMod 495760241) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (495760241 - 1) / 5 = 99152048 from by norm_num]
      have h2 : (3 : ZMod 495760241) ^ 99152048 = ((447319851 : ℕ) : ZMod 495760241) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (495760241 - 1) / 2251 = 220240 from by norm_num]
      have h2 : (3 : ZMod 495760241) ^ 220240 = ((339189596 : ℕ) : ZMod 495760241) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (495760241 - 1) / 2753 = 180080 from by norm_num]
      have h2 : (3 : ZMod 495760241) ^ 180080 = ((358000644 : ℕ) : ZMod 495760241) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_563717333 : Nat.Prime 563717333 := by
  refine lucas_primality 563717333 (2 : ZMod 563717333) ?_ (fun q hq hd => ?_)
  · rw [show 563717333 - 1 = 563717332 from by norm_num]
    reduce_mod_char
  · have e : 563717333 - 1 = [2 ^ 2, 1871 ^ 1, 75323 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (563717333 - 1) / 2 = 281858666 from by norm_num]
      have h2 : (2 : ZMod 563717333) ^ 281858666 = ((563717332 : ℕ) : ZMod 563717333) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (563717333 - 1) / 1871 = 301292 from by norm_num]
      have h2 : (2 : ZMod 563717333) ^ 301292 = ((558230543 : ℕ) : ZMod 563717333) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (563717333 - 1) / 75323 = 7484 from by norm_num]
      have h2 : (2 : ZMod 563717333) ^ 7484 = ((217604191 : ℕ) : ZMod 563717333) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_647602693 : Nat.Prime 647602693 := by
  refine lucas_primality 647602693 (2 : ZMod 647602693) ?_ (fun q hq hd => ?_)
  · rw [show 647602693 - 1 = 647602692 from by norm_num]
    reduce_mod_char
  · have e : 647602693 - 1 = [2 ^ 2, 3 ^ 1, 11 ^ 1, 17 ^ 1, 131 ^ 1, 2203 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (647602693 - 1) / 2 = 323801346 from by norm_num]
      have h2 : (2 : ZMod 647602693) ^ 323801346 = ((647602692 : ℕ) : ZMod 647602693) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (647602693 - 1) / 3 = 215867564 from by norm_num]
      have h2 : (2 : ZMod 647602693) ^ 215867564 = ((244924256 : ℕ) : ZMod 647602693) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (647602693 - 1) / 11 = 58872972 from by norm_num]
      have h2 : (2 : ZMod 647602693) ^ 58872972 = ((319696577 : ℕ) : ZMod 647602693) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (647602693 - 1) / 17 = 38094276 from by norm_num]
      have h2 : (2 : ZMod 647602693) ^ 38094276 = ((632565071 : ℕ) : ZMod 647602693) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (647602693 - 1) / 131 = 4943532 from by norm_num]
      have h2 : (2 : ZMod 647602693) ^ 4943532 = ((556864602 : ℕ) : ZMod 647602693) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (647602693 - 1) / 2203 = 293964 from by norm_num]
      have h2 : (2 : ZMod 647602693) ^ 293964 = ((295835360 : ℕ) : ZMod 647602693) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_687838213 : Nat.Prime 687838213 := by
  refine lucas_primality 687838213 (11 : ZMod 687838213) ?_ (fun q hq hd => ?_)
  · rw [show 687838213 - 1 = 687838212 from by norm_num]
    reduce_mod_char
  · have e : 687838213 - 1 = [2 ^ 2, 3 ^ 2, 2003 ^ 1, 9539 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (687838213 - 1) / 2 = 343919106 from by norm_num]
      have h2 : (11 : ZMod 687838213) ^ 343919106 = ((687838212 : ℕ) : ZMod 687838213) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (687838213 - 1) / 3 = 229279404 from by norm_num]
      have h2 : (11 : ZMod 687838213) ^ 229279404 = ((631043991 : ℕ) : ZMod 687838213) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (687838213 - 1) / 2003 = 343404 from by norm_num]
      have h2 : (11 : ZMod 687838213) ^ 343404 = ((113712526 : ℕ) : ZMod 687838213) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (687838213 - 1) / 9539 = 72108 from by norm_num]
      have h2 : (11 : ZMod 687838213) ^ 72108 = ((620738571 : ℕ) : ZMod 687838213) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_816139453 : Nat.Prime 816139453 := by
  refine lucas_primality 816139453 (7 : ZMod 816139453) ?_ (fun q hq hd => ?_)
  · rw [show 816139453 - 1 = 816139452 from by norm_num]
    reduce_mod_char
  · have e : 816139453 - 1 = [2 ^ 2, 3 ^ 1, 19 ^ 1, 23 ^ 1, 103 ^ 1, 1511 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (816139453 - 1) / 2 = 408069726 from by norm_num]
      have h2 : (7 : ZMod 816139453) ^ 408069726 = ((816139452 : ℕ) : ZMod 816139453) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (816139453 - 1) / 3 = 272046484 from by norm_num]
      have h2 : (7 : ZMod 816139453) ^ 272046484 = ((627570032 : ℕ) : ZMod 816139453) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (816139453 - 1) / 19 = 42954708 from by norm_num]
      have h2 : (7 : ZMod 816139453) ^ 42954708 = ((411576764 : ℕ) : ZMod 816139453) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (816139453 - 1) / 23 = 35484324 from by norm_num]
      have h2 : (7 : ZMod 816139453) ^ 35484324 = ((260947079 : ℕ) : ZMod 816139453) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (816139453 - 1) / 103 = 7923684 from by norm_num]
      have h2 : (7 : ZMod 816139453) ^ 7923684 = ((530304877 : ℕ) : ZMod 816139453) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (816139453 - 1) / 1511 = 540132 from by norm_num]
      have h2 : (7 : ZMod 816139453) ^ 540132 = ((588847483 : ℕ) : ZMod 816139453) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem lp_910352969 : Nat.Prime 910352969 := by
  refine lucas_primality 910352969 (3 : ZMod 910352969) ?_ (fun q hq hd => ?_)
  · rw [show 910352969 - 1 = 910352968 from by norm_num]
    reduce_mod_char
  · have e : 910352969 - 1 = [2 ^ 3, 7 ^ 2, 977 ^ 1, 2377 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (910352969 - 1) / 2 = 455176484 from by norm_num]
      have h2 : (3 : ZMod 910352969) ^ 455176484 = ((910352968 : ℕ) : ZMod 910352969) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (910352969 - 1) / 7 = 130050424 from by norm_num]
      have h2 : (3 : ZMod 910352969) ^ 130050424 = ((1714760 : ℕ) : ZMod 910352969) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (910352969 - 1) / 977 = 931784 from by norm_num]
      have h2 : (3 : ZMod 910352969) ^ 931784 = ((678491210 : ℕ) : ZMod 910352969) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (910352969 - 1) / 2377 = 382984 from by norm_num]
      have h2 : (3 : ZMod 910352969) ^ 382984 = ((142665786 : ℕ) : ZMod 910352969) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem w9_c0 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ([298, 302, 314, 326, 346, 362, 382, 386, 394, 398, 454, 482, 502, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 694] : List ℕ), e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 298) h  -- d = 298: S3 7 [13, 244957]
    rw [show (5:ℕ) ^ 298 = (5 ^ 200) ^ 1 * 5 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 98 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g244957 : 244957 ∈ P := S7 244957 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 244957 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 244957 g244957 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 302) h  -- d = 302: S3 7 [13, 7853]
    rw [show (5:ℕ) ^ 302 = (5 ^ 200) ^ 1 * 5 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 102 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g7853 : 7853 ∈ P := S7 7853 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7853 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 7853 g7853 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 314) h  -- d = 314: S3 7 [13, 15980089]
    rw [show (5:ℕ) ^ 314 = (5 ^ 200) ^ 1 * 5 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 114 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g15980089 : 15980089 ∈ P := S7 15980089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15980089 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 15980089 g15980089 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 326) h  -- d = 326: S6 3 [2609]
    rw [show (5:ℕ) ^ 326 = (5 ^ 200) ^ 1 * 5 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 126 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2609 : 2609 ∈ P := S7 2609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2609 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2609 g2609 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 346) h  -- d = 346: S4 13 [3379037]
    rw [show (5:ℕ) ^ 346 = (5 ^ 200) ^ 1 * 5 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 146 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3379037 : 3379037 ∈ P := S7 3379037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3379037 (by norm_num))
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 3379037 g3379037 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 362) h  -- d = 362: S3 3 [2533277, 83]
    rw [show (5:ℕ) ^ 362 = (5 ^ 200) ^ 1 * 5 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 162 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2533277 : 2533277 ∈ P := S7 2533277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2533277 (by norm_num))
    have g154213 : 154213 ∈ P := S7 154213 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 154213 (by norm_num))
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 154213 g154213 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2533277 g2533277 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 382) h  -- d = 382: S6 3 [1053557]
    rw [show (5:ℕ) ^ 382 = (5 ^ 200) ^ 1 * 5 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 182 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1053557 : 1053557 ∈ P := S7 1053557 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1053557 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1053557 g1053557 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 386) h  -- d = 386: S6 3 [773]
    rw [show (5:ℕ) ^ 386 = (5 ^ 200) ^ 1 * 5 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 186 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g773 : 773 ∈ P := S7 773 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 773 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 773 g773 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 394) h  -- d = 394: S3 7 [13, 52009]
    rw [show (5:ℕ) ^ 394 = (5 ^ 200) ^ 1 * 5 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 194 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g52009 : 52009 ∈ P := S7 52009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 52009 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 52009 g52009 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 398) h  -- d = 398: S3 7 [13, 797]
    rw [show (5:ℕ) ^ 398 = (5 ^ 200) ^ 1 * 5 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 198 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g797 : 797 ∈ P := S7 797 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 797 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 797 g797 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 454) h  -- d = 454: S6 3 [53]
    rw [show (5:ℕ) ^ 454 = (5 ^ 200) ^ 2 * 5 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 54 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g27241 : 27241 ∈ P := S7 27241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27241 (by norm_num))
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 27241 g27241 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 482) h  -- d = 482: S3 7 [13, 14461]
    rw [show (5:ℕ) ^ 482 = (5 ^ 200) ^ 2 * 5 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 82 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g28921 : 28921 ∈ P := S7 28921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28921 (by norm_num))
    have g14461 : 14461 ∈ P := S1 14461 (by norm_num) (by norm_num) (hnz (by norm_num)) 28921 g28921 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 14461 g14461 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 502) h  -- d = 502: S4 13 [2448757]
    rw [show (5:ℕ) ^ 502 = (5 ^ 200) ^ 2 * 5 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 102 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2448757 : 2448757 ∈ P := S7 2448757 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2448757 (by norm_num))
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 2448757 g2448757 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 526) h  -- d = 526: S6 3 [24978689]
    rw [show (5:ℕ) ^ 526 = (5 ^ 200) ^ 2 * 5 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 126 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g24978689 : 24978689 ∈ P := S7 24978689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24978689 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 24978689 g24978689 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 538) h  -- d = 538: S6 3 [721997]
    rw [show (5:ℕ) ^ 538 = (5 ^ 200) ^ 2 * 5 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 138 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g721997 : 721997 ∈ P := S7 721997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 721997 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 721997 g721997 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 542) h  -- d = 542: S6 3 [2411]
    rw [show (5:ℕ) ^ 542 = (5 ^ 200) ^ 2 * 5 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 142 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g139837 : 139837 ∈ P := S7 139837 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 139837 (by norm_num))
    have g2411 : 2411 ∈ P := S1 2411 (by norm_num) (by norm_num) (hnz (by norm_num)) 139837 g139837 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2411 g2411 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 554) h  -- d = 554: S3 3 [39443693, 23]
    rw [show (5:ℕ) ^ 554 = (5 ^ 200) ^ 2 * 5 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 154 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g39443693 : 39443693 ∈ P := S7 39443693 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39443693 (by norm_num))
    have g27662329 : 27662329 ∈ P := S7 27662329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27662329 (by norm_num))
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 27662329 g27662329 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 39443693 g39443693 23 g23 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 562) h  -- d = 562: S3 7 [13, 3001081]
    rw [show (5:ℕ) ^ 562 = (5 ^ 200) ^ 2 * 5 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 162 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g3001081 : 3001081 ∈ P := S7 3001081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3001081 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 3001081 g3001081 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 586) h  -- d = 586: S3 3 [599, 23981]
    rw [show (5:ℕ) ^ 586 = (5 ^ 200) ^ 2 * 5 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 186 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g28729237 : 28729237 ∈ P := S7 28729237 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28729237 (by norm_num))
    have g599 : 599 ∈ P := S1 599 (by norm_num) (by norm_num) (hnz (by norm_num)) 28729237 g28729237 (by norm_num)
    have g23981 : 23981 ∈ P := S1 23981 (by norm_num) (by norm_num) (hnz (by norm_num)) 28729237 g28729237 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 599 g599 23981 g23981 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 614) h  -- d = 614: S3 3 [21817877, 83]
    rw [show (5:ℕ) ^ 614 = (5 ^ 200) ^ 3 * 5 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 14 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g21817877 : 21817877 ∈ P := S7 21817877 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21817877 (by norm_num))
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 21817877 g21817877 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 21817877 g21817877 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 622) h  -- d = 622: S6 3 [446597]
    rw [show (5:ℕ) ^ 622 = (5 ^ 200) ^ 3 * 5 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 22 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g446597 : 446597 ∈ P := S7 446597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 446597 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 446597 g446597 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 626) h  -- d = 626: S6 3 [17]
    rw [show (5:ℕ) ^ 626 = (5 ^ 200) ^ 3 * 5 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 26 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g75382921 : 75382921 ∈ P := S7 75382921 lp_75382921 (by norm_num) (hnz (by norm_num)) (R 75382921 (by norm_num))
    have g240073 : 240073 ∈ P := S1 240073 (by norm_num) (by norm_num) (hnz (by norm_num)) 75382921 g75382921 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 240073 g240073 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 634) h  -- d = 634: S3 7 [13, 307]
    rw [show (5:ℕ) ^ 634 = (5 ^ 200) ^ 3 * 5 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 34 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g147089 : 147089 ∈ P := S7 147089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 147089 (by norm_num))
    have g4903 : 4903 ∈ P := S1 4903 (by norm_num) (by norm_num) (hnz (by norm_num)) 147089 g147089 (by norm_num)
    have g613 : 613 ∈ P := S1 613 (by norm_num) (by norm_num) (hnz (by norm_num)) 4903 g4903 (by norm_num)
    have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 613 g613 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 307 g307 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 662) h  -- d = 662: S3 3 [13241, 29129]
    rw [show (5:ℕ) ^ 662 = (5 ^ 200) ^ 3 * 5 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 62 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13241 : 13241 ∈ P := S7 13241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13241 (by norm_num))
    have g29129 : 29129 ∈ P := S7 29129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29129 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 13241 g13241 29129 g29129 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 694) h  -- d = 694: S6 3 [27843281]
    rw [show (5:ℕ) ^ 694 = (5 ^ 200) ^ 3 * 5 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 94 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g27843281 : 27843281 ∈ P := S7 27843281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27843281 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 27843281 g27843281 (by norm_num)

theorem w9_c1 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ([734, 746, 758, 766, 778, 794, 802, 818, 838, 866, 878, 886, 898, 914, 922, 926, 934, 958, 974, 982, 998, 1006, 1094, 1138, 1154] : List ℕ), e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 734) h  -- d = 734: S6 19 [44041]
    rw [show (5:ℕ) ^ 734 = (5 ^ 200) ^ 3 * 5 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 134 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g44041 : 44041 ∈ P := S7 44041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44041 (by norm_num))
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 44041 g44041 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 746) h  -- d = 746: S6 3 [1493]
    rw [show (5:ℕ) ^ 746 = (5 ^ 200) ^ 3 * 5 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 146 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1493 : 1493 ∈ P := S7 1493 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1493 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1493 g1493 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 758) h  -- d = 758: S6 17 [577]
    rw [show (5:ℕ) ^ 758 = (5 ^ 200) ^ 3 * 5 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 158 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g77317 : 77317 ∈ P := S7 77317 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 77317 (by norm_num))
    have g577 : 577 ∈ P := S1 577 (by norm_num) (by norm_num) (hnz (by norm_num)) 77317 g77317 (by norm_num)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 577 g577 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 766) h  -- d = 766: S6 7 [97]
    rw [show (5:ℕ) ^ 766 = (5 ^ 200) ^ 3 * 5 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 166 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g92462329 : 92462329 ∈ P := S7 92462329 lp_92462329 (by norm_num) (hnz (by norm_num)) (R 92462329 (by norm_num))
    have g9246233 : 9246233 ∈ P := S1 9246233 (by norm_num) (by norm_num) (hnz (by norm_num)) 92462329 g92462329 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 9246233 g9246233 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 778) h  -- d = 778: S3 7 [13, 42013]
    rw [show (5:ℕ) ^ 778 = (5 ^ 200) ^ 3 * 5 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 178 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g42013 : 42013 ∈ P := S7 42013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42013 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 42013 g42013 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 794) h  -- d = 794: S6 3 [1151]
    rw [show (5:ℕ) ^ 794 = (5 ^ 200) ^ 3 * 5 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 194 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4111333 : 4111333 ∈ P := S7 4111333 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4111333 (by norm_num))
    have g108193 : 108193 ∈ P := S1 108193 (by norm_num) (by norm_num) (hnz (by norm_num)) 4111333 g4111333 (by norm_num)
    have g1151 : 1151 ∈ P := S1 1151 (by norm_num) (by norm_num) (hnz (by norm_num)) 108193 g108193 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1151 g1151 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 802) h  -- d = 802: S6 3 [388169]
    rw [show (5:ℕ) ^ 802 = (5 ^ 200) ^ 4 * 5 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 2 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g388169 : 388169 ∈ P := S7 388169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 388169 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 388169 g388169 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 818) h  -- d = 818: S6 3 [1637]
    rw [show (5:ℕ) ^ 818 = (5 ^ 200) ^ 4 * 5 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 18 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1637 : 1637 ∈ P := S7 1637 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1637 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1637 g1637 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 838) h  -- d = 838: S6 3 [65628809]
    rw [show (5:ℕ) ^ 838 = (5 ^ 200) ^ 4 * 5 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 38 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g65628809 : 65628809 ∈ P := S7 65628809 lp_65628809 (by norm_num) (hnz (by norm_num)) (R 65628809 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 65628809 g65628809 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 866) h  -- d = 866: S6 17 [1733]
    rw [show (5:ℕ) ^ 866 = (5 ^ 200) ^ 4 * 5 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 66 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1733 : 1733 ∈ P := S7 1733 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1733 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1733 g1733 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 878) h  -- d = 878: S3 3 [11, 149]
    rw [show (5:ℕ) ^ 878 = (5 ^ 200) ^ 4 * 5 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 78 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g316638409 : 316638409 ∈ P := S7 316638409 lp_316638409 (by norm_num) (hnz (by norm_num)) (R 316638409 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 316638409 g316638409 (by norm_num)
    have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 316638409 g316638409 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 149 g149 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 886) h  -- d = 886: S6 3 [827]
    rw [show (5:ℕ) ^ 886 = (5 ^ 200) ^ 4 * 5 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 86 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g24809 : 24809 ∈ P := S7 24809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24809 (by norm_num))
    have g827 : 827 ∈ P := S1 827 (by norm_num) (by norm_num) (hnz (by norm_num)) 24809 g24809 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 827 g827 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 898) h  -- d = 898: S6 3 [269]
    rw [show (5:ℕ) ^ 898 = (5 ^ 200) ^ 4 * 5 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 98 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g844121 : 844121 ∈ P := S7 844121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 844121 (by norm_num))
    have g269 : 269 ∈ P := S1 269 (by norm_num) (by norm_num) (hnz (by norm_num)) 844121 g844121 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 269 g269 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 914) h  -- d = 914: S3 7 [13, 96682921]
    rw [show (5:ℕ) ^ 914 = (5 ^ 200) ^ 4 * 5 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 114 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g96682921 : 96682921 ∈ P := S7 96682921 lp_96682921 (by norm_num) (hnz (by norm_num)) (R 96682921 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 96682921 g96682921 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 922) h  -- d = 922: S6 3 [89]
    rw [show (5:ℕ) ^ 922 = (5 ^ 200) ^ 4 * 5 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 122 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g107542081 : 107542081 ∈ P := S7 107542081 lp_107542081 (by norm_num) (hnz (by norm_num)) (R 107542081 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 107542081 g107542081 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 926) h  -- d = 926: S6 13 [337]
    rw [show (5:ℕ) ^ 926 = (5 ^ 200) ^ 4 * 5 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 126 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g246317 : 246317 ∈ P := S7 246317 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 246317 (by norm_num))
    have g673 : 673 ∈ P := S1 673 (by norm_num) (by norm_num) (hnz (by norm_num)) 246317 g246317 (by norm_num)
    have g337 : 337 ∈ P := S1 337 (by norm_num) (by norm_num) (hnz (by norm_num)) 673 g673 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 337 g337 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 934) h  -- d = 934: S6 3 [765881]
    rw [show (5:ℕ) ^ 934 = (5 ^ 200) ^ 4 * 5 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 134 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g765881 : 765881 ∈ P := S7 765881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 765881 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 765881 g765881 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 958) h  -- d = 958: S3 3 [5705849, 38039]
    rw [show (5:ℕ) ^ 958 = (5 ^ 200) ^ 4 * 5 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 158 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5705849 : 5705849 ∈ P := S7 5705849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5705849 (by norm_num))
    have g38039 : 38039 ∈ P := S1 38039 (by norm_num) (by norm_num) (hnz (by norm_num)) 5705849 g5705849 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5705849 g5705849 38039 g38039 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 974) h  -- d = 974: S3 3 [37013, 29]
    rw [show (5:ℕ) ^ 974 = (5 ^ 200) ^ 4 * 5 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 174 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g37013 : 37013 ∈ P := S7 37013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37013 (by norm_num))
    have g1162957 : 1162957 ∈ P := S7 1162957 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1162957 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 1162957 g1162957 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 37013 g37013 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 982) h  -- d = 982: S3 3 [3929, 131]
    rw [show (5:ℕ) ^ 982 = (5 ^ 200) ^ 4 * 5 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 182 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3929 : 3929 ∈ P := S7 3929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3929 (by norm_num))
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 3929 g3929 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3929 g3929 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 998) h  -- d = 998: S6 3 [1997]
    rw [show (5:ℕ) ^ 998 = (5 ^ 200) ^ 4 * 5 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 198 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1997 : 1997 ∈ P := S7 1997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1997 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1997 g1997 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1006) h  -- d = 1006: S6 7 [162973]
    rw [show (5:ℕ) ^ 1006 = (5 ^ 200) ^ 5 * 5 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 5 * 5 ^ 6 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g162973 : 162973 ∈ P := S7 162973 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 162973 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 162973 g162973 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1094) h  -- d = 1094: S3 7 [13, 894893]
    rw [show (5:ℕ) ^ 1094 = (5 ^ 200) ^ 5 * 5 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 5 * 5 ^ 94 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g894893 : 894893 ∈ P := S7 894893 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 894893 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 894893 g894893 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1138) h  -- d = 1138: S4 13 [2362489]
    rw [show (5:ℕ) ^ 1138 = (5 ^ 200) ^ 5 * 5 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 5 * 5 ^ 138 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2362489 : 2362489 ∈ P := S7 2362489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2362489 (by norm_num))
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 2362489 g2362489 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1154) h  -- d = 1154: S6 3 [17]
    rw [show (5:ℕ) ^ 1154 = (5 ^ 200) ^ 5 * 5 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 5 * 5 ^ 154 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g43853 : 43853 ∈ P := S7 43853 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43853 (by norm_num))
    have g7309 : 7309 ∈ P := S1 7309 (by norm_num) (by norm_num) (hnz (by norm_num)) 43853 g43853 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 7309 g7309 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)

theorem w9_c2 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ([1198, 1238, 1262, 1286, 1306, 1318, 1322, 1346, 1354, 1382, 1418, 1438, 1478, 1486, 1514, 1522, 1574, 1618, 1658, 1706, 1714, 1718, 1726, 1754, 1774] : List ℕ), e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1198) h  -- d = 1198: S6 3 [71]
    rw [show (5:ℕ) ^ 1198 = (5 ^ 200) ^ 5 * 5 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 5 * 5 ^ 198 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g20943437 : 20943437 ∈ P := S7 20943437 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20943437 (by norm_num))
    have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 20943437 g20943437 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1238) h  -- d = 1238: S3 7 [13, 2477]
    rw [show (5:ℕ) ^ 1238 = (5 ^ 200) ^ 6 * 5 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 38 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g2477 : 2477 ∈ P := S7 2477 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2477 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 2477 g2477 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1262) h  -- d = 1262: S6 3 [8301437]
    rw [show (5:ℕ) ^ 1262 = (5 ^ 200) ^ 6 * 5 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 62 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g8301437 : 8301437 ∈ P := S7 8301437 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8301437 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 8301437 g8301437 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1286) h  -- d = 1286: S6 7 [2656877]
    rw [show (5:ℕ) ^ 1286 = (5 ^ 200) ^ 6 * 5 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 86 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2656877 : 2656877 ∈ P := S7 2656877 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2656877 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2656877 g2656877 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1306) h  -- d = 1306: S3 3 [1705637, 82729877]
    rw [show (5:ℕ) ^ 1306 = (5 ^ 200) ^ 6 * 5 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 106 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1705637 : 1705637 ∈ P := S7 1705637 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1705637 (by norm_num))
    have g82729877 : 82729877 ∈ P := S7 82729877 lp_82729877 (by norm_num) (hnz (by norm_num)) (R 82729877 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1705637 g1705637 82729877 g82729877 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1318) h  -- d = 1318: S3 3 [11, 1091]
    rw [show (5:ℕ) ^ 1318 = (5 ^ 200) ^ 6 * 5 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 118 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g423995329 : 423995329 ∈ P := S7 423995329 lp_423995329 (by norm_num) (hnz (by norm_num)) (R 423995329 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 423995329 g423995329 (by norm_num)
    have g1091 : 1091 ∈ P := S1 1091 (by norm_num) (by norm_num) (hnz (by norm_num)) 423995329 g423995329 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 1091 g1091 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1322) h  -- d = 1322: S6 3 [17]
    rw [show (5:ℕ) ^ 1322 = (5 ^ 200) ^ 6 * 5 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 122 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g12035489 : 12035489 ∈ P := S7 12035489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12035489 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 12035489 g12035489 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1346) h  -- d = 1346: S6 3 [449]
    rw [show (5:ℕ) ^ 1346 = (5 ^ 200) ^ 6 * 5 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 146 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2693 : 2693 ∈ P := S7 2693 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2693 (by norm_num))
    have g449 : 449 ∈ P := S1 449 (by norm_num) (by norm_num) (hnz (by norm_num)) 2693 g2693 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 449 g449 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1354) h  -- d = 1354: S3 7 [13, 24373]
    rw [show (5:ℕ) ^ 1354 = (5 ^ 200) ^ 6 * 5 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 154 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g24373 : 24373 ∈ P := S7 24373 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24373 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 24373 g24373 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1382) h  -- d = 1382: S4 13 [8293]
    rw [show (5:ℕ) ^ 1382 = (5 ^ 200) ^ 6 * 5 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 182 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g8293 : 8293 ∈ P := S7 8293 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8293 (by norm_num))
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 8293 g8293 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1418) h  -- d = 1418: S3 3 [2837, 11]
    rw [show (5:ℕ) ^ 1418 = (5 ^ 200) ^ 7 * 5 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 7 * 5 ^ 18 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2837 : 2837 ∈ P := S7 2837 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2837 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2837 g2837 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2837 g2837 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1438) h  -- d = 1438: S6 3 [61469]
    rw [show (5:ℕ) ^ 1438 = (5 ^ 200) ^ 7 * 5 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 7 * 5 ^ 38 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g313368961 : 313368961 ∈ P := S7 313368961 lp_313368961 (by norm_num) (hnz (by norm_num)) (R 313368961 (by norm_num))
    have g61469 : 61469 ∈ P := S1 61469 (by norm_num) (by norm_num) (hnz (by norm_num)) 313368961 g313368961 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 61469 g61469 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1478) h  -- d = 1478: S6 3 [17]
    rw [show (5:ℕ) ^ 1478 = (5 ^ 200) ^ 7 * 5 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 7 * 5 ^ 78 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2957 : 2957 ∈ P := S7 2957 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2957 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2957 g2957 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1486) h  -- d = 1486: S6 3 [89]
    rw [show (5:ℕ) ^ 1486 = (5 ^ 200) ^ 7 * 5 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 7 * 5 ^ 86 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g891601 : 891601 ∈ P := S7 891601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 891601 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 891601 g891601 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1514) h  -- d = 1514: S3 3 [23, 26003]
    rw [show (5:ℕ) ^ 1514 = (5 ^ 200) ^ 7 * 5 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 7 * 5 ^ 114 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g18169 : 18169 ∈ P := S7 18169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18169 (by norm_num))
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 18169 g18169 (by norm_num)
    have g2080237 : 2080237 ∈ P := S7 2080237 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2080237 (by norm_num))
    have g1040119 : 1040119 ∈ P := S1 1040119 (by norm_num) (by norm_num) (hnz (by norm_num)) 2080237 g2080237 (by norm_num)
    have g26003 : 26003 ∈ P := S1 26003 (by norm_num) (by norm_num) (hnz (by norm_num)) 1040119 g1040119 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23 g23 26003 g26003 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1522) h  -- d = 1522: S4 13 [571]
    rw [show (5:ℕ) ^ 1522 = (5 ^ 200) ^ 7 * 5 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 7 * 5 ^ 122 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g9133 : 9133 ∈ P := S7 9133 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9133 (by norm_num))
    have g4567 : 4567 ∈ P := S1 4567 (by norm_num) (by norm_num) (hnz (by norm_num)) 9133 g9133 (by norm_num)
    have g571 : 571 ∈ P := S1 571 (by norm_num) (by norm_num) (hnz (by norm_num)) 4567 g4567 (by norm_num)
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 571 g571 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1574) h  -- d = 1574: S3 3 [22037, 11]
    rw [show (5:ℕ) ^ 1574 = (5 ^ 200) ^ 7 * 5 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 7 * 5 ^ 174 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g22037 : 22037 ∈ P := S7 22037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22037 (by norm_num))
    have g3673 : 3673 ∈ P := S1 3673 (by norm_num) (by norm_num) (hnz (by norm_num)) 22037 g22037 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3673 g3673 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 22037 g22037 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1618) h  -- d = 1618: S6 3 [863]
    rw [show (5:ℕ) ^ 1618 = (5 ^ 200) ^ 8 * 5 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 18 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g25889 : 25889 ∈ P := S7 25889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25889 (by norm_num))
    have g863 : 863 ∈ P := S1 863 (by norm_num) (by norm_num) (hnz (by norm_num)) 25889 g25889 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 863 g863 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1658) h  -- d = 1658: S6 3 [17]
    rw [show (5:ℕ) ^ 1658 = (5 ^ 200) ^ 8 * 5 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 58 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g32563121 : 32563121 ∈ P := S7 32563121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32563121 (by norm_num))
    have g8941 : 8941 ∈ P := S1 8941 (by norm_num) (by norm_num) (hnz (by norm_num)) 32563121 g32563121 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 8941 g8941 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1706) h  -- d = 1706: S3 3 [3413, 569]
    rw [show (5:ℕ) ^ 1706 = (5 ^ 200) ^ 8 * 5 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 106 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3413 : 3413 ∈ P := S7 3413 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3413 (by norm_num))
    have g569 : 569 ∈ P := S1 569 (by norm_num) (by norm_num) (hnz (by norm_num)) 3413 g3413 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3413 g3413 569 g569 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1714) h  -- d = 1714: S6 3 [3246317]
    rw [show (5:ℕ) ^ 1714 = (5 ^ 200) ^ 8 * 5 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 114 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3246317 : 3246317 ∈ P := S7 3246317 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3246317 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3246317 g3246317 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1718) h  -- d = 1718: S3 7 [13, 769]
    rw [show (5:ℕ) ^ 1718 = (5 ^ 200) ^ 8 * 5 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 118 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g5123077 : 5123077 ∈ P := S7 5123077 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5123077 (by norm_num))
    have g769 : 769 ∈ P := S1 769 (by norm_num) (by norm_num) (hnz (by norm_num)) 5123077 g5123077 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 769 g769 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1726) h  -- d = 1726: S6 3 [53]
    rw [show (5:ℕ) ^ 1726 = (5 ^ 200) ^ 8 * 5 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 126 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g103561 : 103561 ∈ P := S7 103561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 103561 (by norm_num))
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 103561 g103561 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1754) h  -- d = 1754: S3 3 [29, 191]
    rw [show (5:ℕ) ^ 1754 = (5 ^ 200) ^ 8 * 5 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 154 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g210481 : 210481 ∈ P := S7 210481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 210481 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 210481 g210481 (by norm_num)
    have g191 : 191 ∈ P := S1 191 (by norm_num) (by norm_num) (hnz (by norm_num)) 210481 g210481 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 191 g191 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1774) h  -- d = 1774: S6 3 [60317]
    rw [show (5:ℕ) ^ 1774 = (5 ^ 200) ^ 8 * 5 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 174 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g60317 : 60317 ∈ P := S7 60317 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 60317 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 60317 g60317 (by norm_num)

theorem w9_c3 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ([1822, 1838, 1966, 1994, 2018, 2026, 2038, 2042, 2062, 2066, 2078, 2122, 2126, 2174, 2182, 2186, 2194, 2206, 2246, 2258, 2302, 2306, 2326, 2362, 2434] : List ℕ), e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1822) h  -- d = 1822: S6 3 [2234501]
    rw [show (5:ℕ) ^ 1822 = (5 ^ 200) ^ 9 * 5 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 9 * 5 ^ 22 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g22345009 : 22345009 ∈ P := S7 22345009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22345009 (by norm_num))
    have g2234501 : 2234501 ∈ P := S1 2234501 (by norm_num) (by norm_num) (hnz (by norm_num)) 22345009 g22345009 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2234501 g2234501 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1838) h  -- d = 1838: S3 7 [13, 738877]
    rw [show (5:ℕ) ^ 1838 = (5 ^ 200) ^ 9 * 5 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 9 * 5 ^ 38 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g738877 : 738877 ∈ P := S7 738877 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 738877 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 738877 g738877 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1966) h  -- d = 1966: S3 3 [11, 2423]
    rw [show (5:ℕ) ^ 1966 = (5 ^ 200) ^ 9 * 5 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 9 * 5 ^ 166 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4211173 : 4211173 ∈ P := S7 4211173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4211173 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 4211173 g4211173 (by norm_num)
    have g2423 : 2423 ∈ P := S1 2423 (by norm_num) (by norm_num) (hnz (by norm_num)) 4211173 g4211173 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 2423 g2423 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1994) h  -- d = 1994: S6 3 [27917]
    rw [show (5:ℕ) ^ 1994 = (5 ^ 200) ^ 9 * 5 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 9 * 5 ^ 194 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g27917 : 27917 ∈ P := S7 27917 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27917 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 27917 g27917 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2018) h  -- d = 2018: S3 7 [13, 605401]
    rw [show (5:ℕ) ^ 2018 = (5 ^ 200) ^ 10 * 5 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 18 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g605401 : 605401 ∈ P := S7 605401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 605401 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 605401 g605401 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2026) h  -- d = 2026: S6 3 [7216613]
    rw [show (5:ℕ) ^ 2026 = (5 ^ 200) ^ 10 * 5 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 26 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g7216613 : 7216613 ∈ P := S7 7216613 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7216613 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7216613 g7216613 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2038) h  -- d = 2038: S6 11 [207877]
    rw [show (5:ℕ) ^ 2038 = (5 ^ 200) ^ 10 * 5 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 38 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g207877 : 207877 ∈ P := S7 207877 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 207877 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 207877 g207877 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2042) h  -- d = 2042: S3 7 [13, 11937533]
    rw [show (5:ℕ) ^ 2042 = (5 ^ 200) ^ 10 * 5 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 42 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g11937533 : 11937533 ∈ P := S7 11937533 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11937533 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 11937533 g11937533 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2062) h  -- d = 2062: S6 3 [269]
    rw [show (5:ℕ) ^ 2062 = (5 ^ 200) ^ 10 * 5 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 62 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g12373 : 12373 ∈ P := S7 12373 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12373 (by norm_num))
    have g269 : 269 ∈ P := S1 269 (by norm_num) (by norm_num) (hnz (by norm_num)) 12373 g12373 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 269 g269 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2066) h  -- d = 2066: S4 13 [4133]
    rw [show (5:ℕ) ^ 2066 = (5 ^ 200) ^ 10 * 5 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 66 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4133 : 4133 ∈ P := S7 4133 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4133 (by norm_num))
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 4133 g4133 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2078) h  -- d = 2078: S6 3 [4157]
    rw [show (5:ℕ) ^ 2078 = (5 ^ 200) ^ 10 * 5 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 78 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4157 : 4157 ∈ P := S7 4157 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4157 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4157 g4157 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2122) h  -- d = 2122: S6 3 [71]
    rw [show (5:ℕ) ^ 2122 = (5 ^ 200) ^ 10 * 5 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 122 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g38197 : 38197 ∈ P := S7 38197 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38197 (by norm_num))
    have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 38197 g38197 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2126) h  -- d = 2126: S6 3 [71]
    rw [show (5:ℕ) ^ 2126 = (5 ^ 200) ^ 10 * 5 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 126 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4253 : 4253 ∈ P := S7 4253 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4253 (by norm_num))
    have g709 : 709 ∈ P := S1 709 (by norm_num) (by norm_num) (hnz (by norm_num)) 4253 g4253 (by norm_num)
    have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 709 g709 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2174) h  -- d = 2174: S6 3 [19403]
    rw [show (5:ℕ) ^ 2174 = (5 ^ 200) ^ 10 * 5 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 174 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1552237 : 1552237 ∈ P := S7 1552237 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1552237 (by norm_num))
    have g776119 : 776119 ∈ P := S1 776119 (by norm_num) (by norm_num) (hnz (by norm_num)) 1552237 g1552237 (by norm_num)
    have g19403 : 19403 ∈ P := S1 19403 (by norm_num) (by norm_num) (hnz (by norm_num)) 776119 g776119 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 19403 g19403 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2182) h  -- d = 2182: S3 3 [64513013, 354265157]
    rw [show (5:ℕ) ^ 2182 = (5 ^ 200) ^ 10 * 5 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 182 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g64513013 : 64513013 ∈ P := S7 64513013 lp_64513013 (by norm_num) (hnz (by norm_num)) (R 64513013 (by norm_num))
    have g354265157 : 354265157 ∈ P := S7 354265157 lp_354265157 (by norm_num) (hnz (by norm_num)) (R 354265157 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 64513013 g64513013 354265157 g354265157 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2186) h  -- d = 2186: S6 3 [4373]
    rw [show (5:ℕ) ^ 2186 = (5 ^ 200) ^ 10 * 5 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 186 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4373 : 4373 ∈ P := S7 4373 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4373 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4373 g4373 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2194) h  -- d = 2194: S4 13 [51379093]
    rw [show (5:ℕ) ^ 2194 = (5 ^ 200) ^ 10 * 5 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 194 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g51379093 : 51379093 ∈ P := S7 51379093 lp_51379093 (by norm_num) (hnz (by norm_num)) (R 51379093 (by norm_num))
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 51379093 g51379093 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2206) h  -- d = 2206: S6 3 [251]
    rw [show (5:ℕ) ^ 2206 = (5 ^ 200) ^ 11 * 5 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 11 * 5 ^ 6 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4826729 : 4826729 ∈ P := S7 4826729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4826729 (by norm_num))
    have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 4826729 g4826729 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 251 g251 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2246) h  -- d = 2246: S3 7 [13, 4493]
    rw [show (5:ℕ) ^ 2246 = (5 ^ 200) ^ 11 * 5 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 11 * 5 ^ 46 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g4493 : 4493 ∈ P := S7 4493 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4493 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 4493 g4493 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2258) h  -- d = 2258: S6 3 [4517]
    rw [show (5:ℕ) ^ 2258 = (5 ^ 200) ^ 11 * 5 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 11 * 5 ^ 58 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4517 : 4517 ∈ P := S7 4517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4517 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4517 g4517 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2302) h  -- d = 2302: S3 3 [57052769, 1901759]
    rw [show (5:ℕ) ^ 2302 = (5 ^ 200) ^ 11 * 5 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 11 * 5 ^ 102 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g57052769 : 57052769 ∈ P := S7 57052769 lp_57052769 (by norm_num) (hnz (by norm_num)) (R 57052769 (by norm_num))
    have g1901759 : 1901759 ∈ P := S1 1901759 (by norm_num) (by norm_num) (hnz (by norm_num)) 57052769 g57052769 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 57052769 g57052769 1901759 g1901759 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2306) h  -- d = 2306: S6 3 [142973]
    rw [show (5:ℕ) ^ 2306 = (5 ^ 200) ^ 11 * 5 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 11 * 5 ^ 106 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g142973 : 142973 ∈ P := S7 142973 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 142973 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 142973 g142973 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2326) h  -- d = 2326: S3 7 [13, 74455261]
    rw [show (5:ℕ) ^ 2326 = (5 ^ 200) ^ 11 * 5 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 11 * 5 ^ 126 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g148910521 : 148910521 ∈ P := S7 148910521 lp_148910521 (by norm_num) (hnz (by norm_num)) (R 148910521 (by norm_num))
    have g74455261 : 74455261 ∈ P := S1 74455261 lp_74455261 (by norm_num) (hnz (by norm_num)) 148910521 g148910521 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 74455261 g74455261 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2362) h  -- d = 2362: S6 3 [17]
    rw [show (5:ℕ) ^ 2362 = (5 ^ 200) ^ 11 * 5 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 11 * 5 ^ 162 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g14173 : 14173 ∈ P := S7 14173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14173 (by norm_num))
    have g373 : 373 ∈ P := S1 373 (by norm_num) (by norm_num) (hnz (by norm_num)) 14173 g14173 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 373 g373 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2434) h  -- d = 2434: S6 3 [17]
    rw [show (5:ℕ) ^ 2434 = (5 ^ 200) ^ 12 * 5 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 12 * 5 ^ 34 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3694813 : 3694813 ∈ P := S7 3694813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3694813 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 3694813 g3694813 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)

theorem w9_c4 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ([2458, 2474, 2554, 2566, 2578, 2606, 2614, 2638, 2642, 2746, 2762, 2846, 2858, 2866, 2894, 2902, 2906, 2918, 2942, 2962, 2974, 2978, 2998, 3022, 3062] : List ℕ), e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2458) h  -- d = 2458: S3 7 [13, 98321]
    rw [show (5:ℕ) ^ 2458 = (5 ^ 200) ^ 12 * 5 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 12 * 5 ^ 58 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g98321 : 98321 ∈ P := S7 98321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 98321 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 98321 g98321 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2474) h  -- d = 2474: S6 3 [49481]
    rw [show (5:ℕ) ^ 2474 = (5 ^ 200) ^ 12 * 5 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 12 * 5 ^ 74 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g49481 : 49481 ∈ P := S7 49481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 49481 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 49481 g49481 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2554) h  -- d = 2554: S6 3 [6193961]
    rw [show (5:ℕ) ^ 2554 = (5 ^ 200) ^ 12 * 5 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 12 * 5 ^ 154 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g61939609 : 61939609 ∈ P := S7 61939609 lp_61939609 (by norm_num) (hnz (by norm_num)) (R 61939609 (by norm_num))
    have g6193961 : 6193961 ∈ P := S1 6193961 (by norm_num) (by norm_num) (hnz (by norm_num)) 61939609 g61939609 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6193961 g6193961 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2566) h  -- d = 2566: S4 13 [103]
    rw [show (5:ℕ) ^ 2566 = (5 ^ 200) ^ 12 * 5 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 12 * 5 ^ 166 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g118037 : 118037 ∈ P := S7 118037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 118037 (by norm_num))
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 118037 g118037 (by norm_num)
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 103 g103 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2578) h  -- d = 2578: S6 3 [706373]
    rw [show (5:ℕ) ^ 2578 = (5 ^ 200) ^ 12 * 5 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 12 * 5 ^ 178 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g706373 : 706373 ∈ P := S7 706373 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 706373 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 706373 g706373 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2606) h  -- d = 2606: S3 7 [13, 139]
    rw [show (5:ℕ) ^ 2606 = (5 ^ 200) ^ 13 * 5 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 13 * 5 ^ 6 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g20849 : 20849 ∈ P := S7 20849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20849 (by norm_num))
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 20849 g20849 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 139 g139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2614) h  -- d = 2614: S3 3 [34766201, 23]
    rw [show (5:ℕ) ^ 2614 = (5 ^ 200) ^ 13 * 5 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 13 * 5 ^ 14 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g34766201 : 34766201 ∈ P := S7 34766201 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34766201 (by norm_num))
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 34766201 g34766201 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 34766201 g34766201 23 g23 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2638) h  -- d = 2638: S6 3 [42209]
    rw [show (5:ℕ) ^ 2638 = (5 ^ 200) ^ 13 * 5 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 13 * 5 ^ 38 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g42209 : 42209 ∈ P := S7 42209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42209 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 42209 g42209 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2642) h  -- d = 2642: S6 3 [17]
    rw [show (5:ℕ) ^ 2642 = (5 ^ 200) ^ 13 * 5 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 13 * 5 ^ 42 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g63409 : 63409 ∈ P := S7 63409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 63409 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 63409 g63409 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2746) h  -- d = 2746: S3 7 [13, 16477]
    rw [show (5:ℕ) ^ 2746 = (5 ^ 200) ^ 13 * 5 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 13 * 5 ^ 146 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g16477 : 16477 ∈ P := S7 16477 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16477 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 16477 g16477 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2762) h  -- d = 2762: S6 3 [7512641]
    rw [show (5:ℕ) ^ 2762 = (5 ^ 200) ^ 13 * 5 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 13 * 5 ^ 162 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g7512641 : 7512641 ∈ P := S7 7512641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7512641 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7512641 g7512641 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2846) h  -- d = 2846: S4 13 [5693]
    rw [show (5:ℕ) ^ 2846 = (5 ^ 200) ^ 14 * 5 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 46 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5693 : 5693 ∈ P := S7 5693 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5693 (by norm_num))
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 5693 g5693 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2858) h  -- d = 2858: S6 3 [40013]
    rw [show (5:ℕ) ^ 2858 = (5 ^ 200) ^ 14 * 5 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 58 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g40013 : 40013 ∈ P := S7 40013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40013 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 40013 g40013 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2866) h  -- d = 2866: S6 3 [114641]
    rw [show (5:ℕ) ^ 2866 = (5 ^ 200) ^ 14 * 5 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 66 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g114641 : 114641 ∈ P := S7 114641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 114641 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 114641 g114641 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2894) h  -- d = 2894: S6 3 [418912289]
    rw [show (5:ℕ) ^ 2894 = (5 ^ 200) ^ 14 * 5 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 94 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g418912289 : 418912289 ∈ P := S7 418912289 lp_418912289 (by norm_num) (hnz (by norm_num)) (R 418912289 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 418912289 g418912289 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2902) h  -- d = 2902: S3 3 [11, 10289]
    rw [show (5:ℕ) ^ 2902 = (5 ^ 200) ^ 14 * 5 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 102 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g226357 : 226357 ∈ P := S7 226357 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 226357 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 226357 g226357 (by norm_num)
    have g10289 : 10289 ∈ P := S1 10289 (by norm_num) (by norm_num) (hnz (by norm_num)) 226357 g226357 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 10289 g10289 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2906) h  -- d = 2906: S6 3 [5813]
    rw [show (5:ℕ) ^ 2906 = (5 ^ 200) ^ 14 * 5 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 106 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5813 : 5813 ∈ P := S7 5813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5813 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5813 g5813 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2918) h  -- d = 2918: S4 13 [103]
    rw [show (5:ℕ) ^ 2918 = (5 ^ 200) ^ 14 * 5 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 118 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3624157 : 3624157 ∈ P := S7 3624157 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3624157 (by norm_num))
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 3624157 g3624157 (by norm_num)
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 103 g103 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2942) h  -- d = 2942: S3 7 [13, 232503319]
    rw [show (5:ℕ) ^ 2942 = (5 ^ 200) ^ 14 * 5 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 142 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g465006637 : 465006637 ∈ P := S7 465006637 lp_465006637 (by norm_num) (hnz (by norm_num)) (R 465006637 (by norm_num))
    have g232503319 : 232503319 ∈ P := S1 232503319 lp_232503319 (by norm_num) (hnz (by norm_num)) 465006637 g465006637 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 232503319 g232503319 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2962) h  -- d = 2962: S3 7 [13, 46935853]
    rw [show (5:ℕ) ^ 2962 = (5 ^ 200) ^ 14 * 5 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 162 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g46935853 : 46935853 ∈ P := S7 46935853 lp_46935853 (by norm_num) (hnz (by norm_num)) (R 46935853 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 46935853 g46935853 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2974) h  -- d = 2974: S6 3 [413981]
    rw [show (5:ℕ) ^ 2974 = (5 ^ 200) ^ 14 * 5 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 174 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4139809 : 4139809 ∈ P := S7 4139809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4139809 (by norm_num))
    have g413981 : 413981 ∈ P := S1 413981 (by norm_num) (by norm_num) (hnz (by norm_num)) 4139809 g4139809 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 413981 g413981 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2978) h  -- d = 2978: S6 3 [59561]
    rw [show (5:ℕ) ^ 2978 = (5 ^ 200) ^ 14 * 5 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 178 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g59561 : 59561 ∈ P := S7 59561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 59561 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 59561 g59561 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2998) h  -- d = 2998: S3 7 [13, 223]
    rw [show (5:ℕ) ^ 2998 = (5 ^ 200) ^ 14 * 5 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 198 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g143286413 : 143286413 ∈ P := S7 143286413 lp_143286413 (by norm_num) (hnz (by norm_num)) (R 143286413 (by norm_num))
    have g23881069 : 23881069 ∈ P := S1 23881069 (by norm_num) (by norm_num) (hnz (by norm_num)) 143286413 g143286413 (by norm_num)
    have g223 : 223 ∈ P := S1 223 (by norm_num) (by norm_num) (hnz (by norm_num)) 23881069 g23881069 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 223 g223 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3022) h  -- d = 3022: S4 13 [816139453]
    rw [show (5:ℕ) ^ 3022 = (5 ^ 200) ^ 15 * 5 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 22 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g816139453 : 816139453 ∈ P := S7 816139453 lp_816139453 (by norm_num) (hnz (by norm_num)) (R 816139453 (by norm_num))
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 816139453 g816139453 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3062) h  -- d = 3062: S3 3 [2265881, 31367129]
    rw [show (5:ℕ) ^ 3062 = (5 ^ 200) ^ 15 * 5 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 62 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2265881 : 2265881 ∈ P := S7 2265881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2265881 (by norm_num))
    have g31367129 : 31367129 ∈ P := S7 31367129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31367129 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2265881 g2265881 31367129 g31367129 (by norm_num) (by norm_num)) (by norm_num)

theorem w9_c5 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ([3086, 3098, 3106, 3118, 3142, 3158, 3194, 3202, 3214, 3254, 3274, 3326, 3338, 3386, 3394, 3482, 3494, 3506, 3518, 3566, 3574, 3734, 3742, 3746, 3754] : List ℕ), e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3086) h  -- d = 3086: S6 3 [6173]
    rw [show (5:ℕ) ^ 3086 = (5 ^ 200) ^ 15 * 5 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 86 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g6173 : 6173 ∈ P := S7 6173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6173 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6173 g6173 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3098) h  -- d = 3098: S3 3 [6197, 17293037]
    rw [show (5:ℕ) ^ 3098 = (5 ^ 200) ^ 15 * 5 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 98 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g6197 : 6197 ∈ P := S7 6197 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6197 (by norm_num))
    have g17293037 : 17293037 ∈ P := S7 17293037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17293037 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6197 g6197 17293037 g17293037 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3106) h  -- d = 3106: S3 3 [1018769, 29]
    rw [show (5:ℕ) ^ 3106 = (5 ^ 200) ^ 15 * 5 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 106 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1018769 : 1018769 ∈ P := S7 1018769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1018769 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 1018769 g1018769 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1018769 g1018769 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3118) h  -- d = 3118: S3 3 [106013, 17669]
    rw [show (5:ℕ) ^ 3118 = (5 ^ 200) ^ 15 * 5 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 118 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g106013 : 106013 ∈ P := S7 106013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 106013 (by norm_num))
    have g17669 : 17669 ∈ P := S1 17669 (by norm_num) (by norm_num) (hnz (by norm_num)) 106013 g106013 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 106013 g106013 17669 g17669 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3142) h  -- d = 3142: S6 3 [1464173]
    rw [show (5:ℕ) ^ 3142 = (5 ^ 200) ^ 15 * 5 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 142 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1464173 : 1464173 ∈ P := S7 1464173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1464173 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1464173 g1464173 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3158) h  -- d = 3158: S6 3 [6317]
    rw [show (5:ℕ) ^ 3158 = (5 ^ 200) ^ 15 * 5 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 158 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g6317 : 6317 ∈ P := S7 6317 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6317 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6317 g6317 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3194) h  -- d = 3194: S6 11 [170851]
    rw [show (5:ℕ) ^ 3194 = (5 ^ 200) ^ 15 * 5 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 194 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g19477013 : 19477013 ∈ P := S7 19477013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19477013 (by norm_num))
    have g170851 : 170851 ∈ P := S1 170851 (by norm_num) (by norm_num) (hnz (by norm_num)) 19477013 g19477013 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 170851 g170851 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3202) h  -- d = 3202: S3 7 [13, 57637]
    rw [show (5:ℕ) ^ 3202 = (5 ^ 200) ^ 16 * 5 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 2 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g57637 : 57637 ∈ P := S7 57637 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 57637 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 57637 g57637 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3214) h  -- d = 3214: S3 3 [1131329, 430335317]
    rw [show (5:ℕ) ^ 3214 = (5 ^ 200) ^ 16 * 5 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 14 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1131329 : 1131329 ∈ P := S7 1131329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1131329 (by norm_num))
    have g430335317 : 430335317 ∈ P := S7 430335317 lp_430335317 (by norm_num) (hnz (by norm_num)) (R 430335317 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1131329 g1131329 430335317 g430335317 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3254) h  -- d = 3254: S6 3 [45557]
    rw [show (5:ℕ) ^ 3254 = (5 ^ 200) ^ 16 * 5 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 54 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g45557 : 45557 ∈ P := S7 45557 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 45557 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 45557 g45557 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3274) h  -- d = 3274: S6 3 [386333]
    rw [show (5:ℕ) ^ 3274 = (5 ^ 200) ^ 16 * 5 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 74 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g386333 : 386333 ∈ P := S7 386333 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 386333 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 386333 g386333 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3326) h  -- d = 3326: S6 3 [226169]
    rw [show (5:ℕ) ^ 3326 = (5 ^ 200) ^ 16 * 5 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 126 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g226169 : 226169 ∈ P := S7 226169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 226169 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 226169 g226169 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3338) h  -- d = 3338: S6 3 [847853]
    rw [show (5:ℕ) ^ 3338 = (5 ^ 200) ^ 16 * 5 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 138 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g847853 : 847853 ∈ P := S7 847853 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 847853 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 847853 g847853 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3386) h  -- d = 3386: S4 13 [125288773]
    rw [show (5:ℕ) ^ 3386 = (5 ^ 200) ^ 16 * 5 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 186 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g125288773 : 125288773 ∈ P := S7 125288773 lp_125288773 (by norm_num) (hnz (by norm_num)) (R 125288773 (by norm_num))
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 125288773 g125288773 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3394) h  -- d = 3394: S3 7 [13, 196853]
    rw [show (5:ℕ) ^ 3394 = (5 ^ 200) ^ 16 * 5 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 194 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g196853 : 196853 ∈ P := S7 196853 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 196853 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 196853 g196853 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3482) h  -- d = 3482: S3 7 [13, 2659]
    rw [show (5:ℕ) ^ 3482 = (5 ^ 200) ^ 17 * 5 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 17 * 5 ^ 82 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g292489 : 292489 ∈ P := S7 292489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 292489 (by norm_num))
    have g2659 : 2659 ∈ P := S1 2659 (by norm_num) (by norm_num) (hnz (by norm_num)) 292489 g292489 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 2659 g2659 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3494) h  -- d = 3494: S6 3 [322613]
    rw [show (5:ℕ) ^ 3494 = (5 ^ 200) ^ 17 * 5 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 17 * 5 ^ 94 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1935677 : 1935677 ∈ P := S7 1935677 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1935677 (by norm_num))
    have g322613 : 322613 ∈ P := S1 322613 (by norm_num) (by norm_num) (hnz (by norm_num)) 1935677 g1935677 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 322613 g322613 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3506) h  -- d = 3506: S3 7 [13, 7013]
    rw [show (5:ℕ) ^ 3506 = (5 ^ 200) ^ 17 * 5 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 17 * 5 ^ 106 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g7013 : 7013 ∈ P := S7 7013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7013 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 7013 g7013 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3518) h  -- d = 3518: S3 3 [49253, 821]
    rw [show (5:ℕ) ^ 3518 = (5 ^ 200) ^ 17 * 5 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 17 * 5 ^ 118 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g49253 : 49253 ∈ P := S7 49253 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 49253 (by norm_num))
    have g8209 : 8209 ∈ P := S1 8209 (by norm_num) (by norm_num) (hnz (by norm_num)) 49253 g49253 (by norm_num)
    have g821 : 821 ∈ P := S1 821 (by norm_num) (by norm_num) (hnz (by norm_num)) 8209 g8209 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 49253 g49253 821 g821 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3566) h  -- d = 3566: S6 3 [7731089]
    rw [show (5:ℕ) ^ 3566 = (5 ^ 200) ^ 17 * 5 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 17 * 5 ^ 166 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g7731089 : 7731089 ∈ P := S7 7731089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7731089 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7731089 g7731089 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3574) h  -- d = 3574: S6 3 [185849]
    rw [show (5:ℕ) ^ 3574 = (5 ^ 200) ^ 17 * 5 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 17 * 5 ^ 174 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g185849 : 185849 ∈ P := S7 185849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 185849 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 185849 g185849 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3734) h  -- d = 3734: S3 7 [13, 67213]
    rw [show (5:ℕ) ^ 3734 = (5 ^ 200) ^ 18 * 5 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 18 * 5 ^ 134 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g67213 : 67213 ∈ P := S7 67213 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 67213 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 67213 g67213 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3742) h  -- d = 3742: S3 3 [14969, 563717333]
    rw [show (5:ℕ) ^ 3742 = (5 ^ 200) ^ 18 * 5 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 18 * 5 ^ 142 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g14969 : 14969 ∈ P := S7 14969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14969 (by norm_num))
    have g563717333 : 563717333 ∈ P := S7 563717333 lp_563717333 (by norm_num) (hnz (by norm_num)) (R 563717333 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 14969 g14969 563717333 g563717333 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3746) h  -- d = 3746: S6 3 [97397]
    rw [show (5:ℕ) ^ 3746 = (5 ^ 200) ^ 18 * 5 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 18 * 5 ^ 146 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g97397 : 97397 ∈ P := S7 97397 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 97397 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 97397 g97397 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3754) h  -- d = 3754: S3 3 [9880529, 11]
    rw [show (5:ℕ) ^ 3754 = (5 ^ 200) ^ 18 * 5 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 18 * 5 ^ 154 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g9880529 : 9880529 ∈ P := S7 9880529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9880529 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 9880529 g9880529 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9880529 g9880529 11 g11 (by norm_num) (by norm_num)) (by norm_num)

theorem w9_c6 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ([3758, 3778, 3814, 3866, 3898, 3974, 3998, 4006, 4022, 4034, 4054, 4058, 4162, 4166, 4174, 4178, 4198, 4222, 4274, 4282, 4286, 4322, 4406, 4426, 4474] : List ℕ), e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3758) h  -- d = 3758: S3 7 [13, 7517]
    rw [show (5:ℕ) ^ 3758 = (5 ^ 200) ^ 18 * 5 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 18 * 5 ^ 158 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g7517 : 7517 ∈ P := S7 7517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7517 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 7517 g7517 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3778) h  -- d = 3778: S4 13 [60449]
    rw [show (5:ℕ) ^ 3778 = (5 ^ 200) ^ 18 * 5 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 18 * 5 ^ 178 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g60449 : 60449 ∈ P := S7 60449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 60449 (by norm_num))
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 60449 g60449 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3814) h  -- d = 3814: S6 3 [17]
    rw [show (5:ℕ) ^ 3814 = (5 ^ 200) ^ 19 * 5 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 19 * 5 ^ 14 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g21808453 : 21808453 ∈ P := S7 21808453 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21808453 (by norm_num))
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 21808453 g21808453 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 271 g271 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3866) h  -- d = 3866: S3 3 [100517, 11]
    rw [show (5:ℕ) ^ 3866 = (5 ^ 200) ^ 19 * 5 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 19 * 5 ^ 66 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g100517 : 100517 ∈ P := S7 100517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 100517 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 100517 g100517 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 100517 g100517 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3898) h  -- d = 3898: S3 3 [296249, 77780693]
    rw [show (5:ℕ) ^ 3898 = (5 ^ 200) ^ 19 * 5 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 19 * 5 ^ 98 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g296249 : 296249 ∈ P := S7 296249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 296249 (by norm_num))
    have g77780693 : 77780693 ∈ P := S7 77780693 lp_77780693 (by norm_num) (hnz (by norm_num)) (R 77780693 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 296249 g296249 77780693 g77780693 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3974) h  -- d = 3974: S6 3 [3703769]
    rw [show (5:ℕ) ^ 3974 = (5 ^ 200) ^ 19 * 5 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 19 * 5 ^ 174 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3703769 : 3703769 ∈ P := S7 3703769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3703769 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3703769 g3703769 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3998) h  -- d = 3998: S6 3 [17]
    rw [show (5:ℕ) ^ 3998 = (5 ^ 200) ^ 19 * 5 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 19 * 5 ^ 198 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g66694637 : 66694637 ∈ P := S7 66694637 lp_66694637 (by norm_num) (hnz (by norm_num)) (R 66694637 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 66694637 g66694637 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4006) h  -- d = 4006: S3 7 [13, 687838213]
    rw [show (5:ℕ) ^ 4006 = (5 ^ 200) ^ 20 * 5 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 6 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g687838213 : 687838213 ∈ P := S7 687838213 lp_687838213 (by norm_num) (hnz (by norm_num)) (R 687838213 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 687838213 g687838213 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4022) h  -- d = 4022: S3 3 [418289, 63161489]
    rw [show (5:ℕ) ^ 4022 = (5 ^ 200) ^ 20 * 5 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 22 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g418289 : 418289 ∈ P := S7 418289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 418289 (by norm_num))
    have g63161489 : 63161489 ∈ P := S7 63161489 lp_63161489 (by norm_num) (hnz (by norm_num)) (R 63161489 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 418289 g418289 63161489 g63161489 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4034) h  -- d = 4034: S6 3 [9413]
    rw [show (5:ℕ) ^ 4034 = (5 ^ 200) ^ 20 * 5 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 34 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g56477 : 56477 ∈ P := S7 56477 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 56477 (by norm_num))
    have g9413 : 9413 ∈ P := S1 9413 (by norm_num) (by norm_num) (hnz (by norm_num)) 56477 g56477 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9413 g9413 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4054) h  -- d = 4054: S3 3 [227, 23]
    rw [show (5:ℕ) ^ 4054 = (5 ^ 200) ^ 20 * 5 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 54 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g12891721 : 12891721 ∈ P := S7 12891721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12891721 (by norm_num))
    have g207931 : 207931 ∈ P := S1 207931 (by norm_num) (by norm_num) (hnz (by norm_num)) 12891721 g12891721 (by norm_num)
    have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 207931 g207931 (by norm_num)
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 207931 g207931 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 229 g229 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 227 g227 23 g23 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4058) h  -- d = 4058: S6 3 [8117]
    rw [show (5:ℕ) ^ 4058 = (5 ^ 200) ^ 20 * 5 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 58 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g8117 : 8117 ∈ P := S7 8117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8117 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 8117 g8117 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4162) h  -- d = 4162: S6 3 [16649]
    rw [show (5:ℕ) ^ 4162 = (5 ^ 200) ^ 20 * 5 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 162 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g16649 : 16649 ∈ P := S7 16649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16649 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 16649 g16649 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4166) h  -- d = 4166: S3 3 [5082521, 101]
    rw [show (5:ℕ) ^ 4166 = (5 ^ 200) ^ 20 * 5 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 166 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5082521 : 5082521 ∈ P := S7 5082521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5082521 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 5082521 g5082521 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5082521 g5082521 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4174) h  -- d = 4174: S3 7 [13, 1076893]
    rw [show (5:ℕ) ^ 4174 = (5 ^ 200) ^ 20 * 5 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 174 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g1076893 : 1076893 ∈ P := S7 1076893 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1076893 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 1076893 g1076893 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4178) h  -- d = 4178: S3 7 [13, 36097921]
    rw [show (5:ℕ) ^ 4178 = (5 ^ 200) ^ 20 * 5 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 178 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g36097921 : 36097921 ∈ P := S7 36097921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36097921 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 36097921 g36097921 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4198) h  -- d = 4198: S3 3 [596117, 1361]
    rw [show (5:ℕ) ^ 4198 = (5 ^ 200) ^ 20 * 5 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 198 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g596117 : 596117 ∈ P := S7 596117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 596117 (by norm_num))
    have g1361 : 1361 ∈ P := S1 1361 (by norm_num) (by norm_num) (hnz (by norm_num)) 596117 g596117 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 596117 g596117 1361 g1361 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4222) h  -- d = 4222: S6 3 [17]
    rw [show (5:ℕ) ^ 4222 = (5 ^ 200) ^ 21 * 5 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 21 * 5 ^ 22 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g35718121 : 35718121 ∈ P := S7 35718121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35718121 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 35718121 g35718121 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4274) h  -- d = 4274: S6 3 [162413]
    rw [show (5:ℕ) ^ 4274 = (5 ^ 200) ^ 21 * 5 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 21 * 5 ^ 74 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g162413 : 162413 ∈ P := S7 162413 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 162413 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 162413 g162413 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4282) h  -- d = 4282: S3 3 [248357, 29]
    rw [show (5:ℕ) ^ 4282 = (5 ^ 200) ^ 21 * 5 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 21 * 5 ^ 82 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g248357 : 248357 ∈ P := S7 248357 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 248357 (by norm_num))
    have g25693 : 25693 ∈ P := S7 25693 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25693 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 25693 g25693 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 248357 g248357 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4286) h  -- d = 4286: S3 3 [8573, 368597]
    rw [show (5:ℕ) ^ 4286 = (5 ^ 200) ^ 21 * 5 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 21 * 5 ^ 86 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g8573 : 8573 ∈ P := S7 8573 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8573 (by norm_num))
    have g368597 : 368597 ∈ P := S7 368597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 368597 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 8573 g8573 368597 g368597 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4322) h  -- d = 4322: S6 3 [46089809]
    rw [show (5:ℕ) ^ 4322 = (5 ^ 200) ^ 21 * 5 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 21 * 5 ^ 122 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g46089809 : 46089809 ∈ P := S7 46089809 lp_46089809 (by norm_num) (hnz (by norm_num)) (R 46089809 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 46089809 g46089809 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4406) h  -- d = 4406: S4 13 [323801347]
    rw [show (5:ℕ) ^ 4406 = (5 ^ 200) ^ 22 * 5 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 6 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g647602693 : 647602693 ∈ P := S7 647602693 lp_647602693 (by norm_num) (hnz (by norm_num)) (R 647602693 (by norm_num))
    have g323801347 : 323801347 ∈ P := S1 323801347 lp_323801347 (by norm_num) (hnz (by norm_num)) 647602693 g647602693 (by norm_num)
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 323801347 g323801347 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4426) h  -- d = 4426: S3 3 [97373, 16229]
    rw [show (5:ℕ) ^ 4426 = (5 ^ 200) ^ 22 * 5 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 26 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g97373 : 97373 ∈ P := S7 97373 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 97373 (by norm_num))
    have g16229 : 16229 ∈ P := S1 16229 (by norm_num) (by norm_num) (hnz (by norm_num)) 97373 g97373 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 97373 g97373 16229 g16229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4474) h  -- d = 4474: S6 3 [16703]
    rw [show (5:ℕ) ^ 4474 = (5 ^ 200) ^ 22 * 5 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 74 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g501089 : 501089 ∈ P := S7 501089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 501089 (by norm_num))
    have g16703 : 16703 ∈ P := S1 16703 (by norm_num) (by norm_num) (hnz (by norm_num)) 501089 g501089 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 16703 g16703 (by norm_num)

theorem w9_c7 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ([4478, 4502, 4534, 4546, 4562, 4586, 4594, 4618, 4678, 4682, 4702, 4714, 4754, 4762, 4766, 4778, 4822, 4874, 4882, 4894, 4934, 5042, 5062, 5086, 5114] : List ℕ), e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4478) h  -- d = 4478: S6 3 [3206249]
    rw [show (5:ℕ) ^ 4478 = (5 ^ 200) ^ 22 * 5 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 78 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3206249 : 3206249 ∈ P := S7 3206249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3206249 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3206249 g3206249 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4502) h  -- d = 4502: S3 3 [495760241, 587]
    rw [show (5:ℕ) ^ 4502 = (5 ^ 200) ^ 22 * 5 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 102 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g495760241 : 495760241 ∈ P := S7 495760241 lp_495760241 (by norm_num) (hnz (by norm_num)) (R 495760241 (by norm_num))
    have g587 : 587 ∈ P := S1 587 (by norm_num) (by norm_num) (hnz (by norm_num)) 495760241 g495760241 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 495760241 g495760241 587 g587 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4534) h  -- d = 4534: S6 7 [24728437]
    rw [show (5:ℕ) ^ 4534 = (5 ^ 200) ^ 22 * 5 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 134 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g24728437 : 24728437 ∈ P := S7 24728437 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24728437 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 24728437 g24728437 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4546) h  -- d = 4546: S6 3 [593]
    rw [show (5:ℕ) ^ 4546 = (5 ^ 200) ^ 22 * 5 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 146 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g27277 : 27277 ∈ P := S7 27277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27277 (by norm_num))
    have g593 : 593 ∈ P := S1 593 (by norm_num) (by norm_num) (hnz (by norm_num)) 27277 g27277 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 593 g593 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4562) h  -- d = 4562: S4 13 [1039]
    rw [show (5:ℕ) ^ 4562 = (5 ^ 200) ^ 22 * 5 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 162 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g377021929 : 377021929 ∈ P := S7 377021929 lp_377021929 (by norm_num) (hnz (by norm_num)) (R 377021929 (by norm_num))
    have g1039 : 1039 ∈ P := S1 1039 (by norm_num) (by norm_num) (hnz (by norm_num)) 377021929 g377021929 (by norm_num)
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 1039 g1039 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4586) h  -- d = 4586: S3 3 [9173, 40567757]
    rw [show (5:ℕ) ^ 4586 = (5 ^ 200) ^ 22 * 5 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 186 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g9173 : 9173 ∈ P := S7 9173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9173 (by norm_num))
    have g40567757 : 40567757 ∈ P := S7 40567757 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40567757 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9173 g9173 40567757 g40567757 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4594) h  -- d = 4594: S6 3 [17]
    rw [show (5:ℕ) ^ 4594 = (5 ^ 200) ^ 22 * 5 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 194 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g8627533 : 8627533 ∈ P := S7 8627533 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8627533 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 8627533 g8627533 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4618) h  -- d = 4618: S6 3 [53]
    rw [show (5:ℕ) ^ 4618 = (5 ^ 200) ^ 23 * 5 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 23 * 5 ^ 18 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g628049 : 628049 ∈ P := S7 628049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 628049 (by norm_num))
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 628049 g628049 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4678) h  -- d = 4678: S6 3 [720413]
    rw [show (5:ℕ) ^ 4678 = (5 ^ 200) ^ 23 * 5 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 23 * 5 ^ 78 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g720413 : 720413 ∈ P := S7 720413 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 720413 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 720413 g720413 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4682) h  -- d = 4682: S6 3 [19758041]
    rw [show (5:ℕ) ^ 4682 = (5 ^ 200) ^ 23 * 5 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 23 * 5 ^ 82 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g19758041 : 19758041 ∈ P := S7 19758041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19758041 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 19758041 g19758041 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4702) h  -- d = 4702: S3 3 [98930081, 445631]
    rw [show (5:ℕ) ^ 4702 = (5 ^ 200) ^ 23 * 5 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 23 * 5 ^ 102 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g98930081 : 98930081 ∈ P := S7 98930081 lp_98930081 (by norm_num) (hnz (by norm_num)) (R 98930081 (by norm_num))
    have g445631 : 445631 ∈ P := S1 445631 (by norm_num) (by norm_num) (hnz (by norm_num)) 98930081 g98930081 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 98930081 g98930081 445631 g445631 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4714) h  -- d = 4714: S6 3 [17]
    rw [show (5:ℕ) ^ 4714 = (5 ^ 200) ^ 23 * 5 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 23 * 5 ^ 114 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g254557 : 254557 ∈ P := S7 254557 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 254557 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 254557 g254557 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4754) h  -- d = 4754: S6 3 [910352969]
    rw [show (5:ℕ) ^ 4754 = (5 ^ 200) ^ 23 * 5 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 23 * 5 ^ 154 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g910352969 : 910352969 ∈ P := S7 910352969 lp_910352969 (by norm_num) (hnz (by norm_num)) (R 910352969 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 910352969 g910352969 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4762) h  -- d = 4762: S3 7 [13, 95230477]
    rw [show (5:ℕ) ^ 4762 = (5 ^ 200) ^ 23 * 5 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 23 * 5 ^ 162 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g95230477 : 95230477 ∈ P := S7 95230477 lp_95230477 (by norm_num) (hnz (by norm_num)) (R 95230477 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 95230477 g95230477 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4766) h  -- d = 4766: S3 7 [13, 9533]
    rw [show (5:ℕ) ^ 4766 = (5 ^ 200) ^ 23 * 5 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 23 * 5 ^ 166 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g9533 : 9533 ∈ P := S7 9533 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9533 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 9533 g9533 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4778) h  -- d = 4778: S6 3 [17]
    rw [show (5:ℕ) ^ 4778 = (5 ^ 200) ^ 23 * 5 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 23 * 5 ^ 178 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g273559613 : 273559613 ∈ P := S7 273559613 lp_273559613 (by norm_num) (hnz (by norm_num)) (R 273559613 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 273559613 g273559613 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4822) h  -- d = 4822: S6 3 [17]
    rw [show (5:ℕ) ^ 4822 = (5 ^ 200) ^ 24 * 5 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 24 * 5 ^ 22 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g28933 : 28933 ∈ P := S7 28933 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28933 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 28933 g28933 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4874) h  -- d = 4874: S3 3 [740849, 26417081]
    rw [show (5:ℕ) ^ 4874 = (5 ^ 200) ^ 24 * 5 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 24 * 5 ^ 74 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g740849 : 740849 ∈ P := S7 740849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 740849 (by norm_num))
    have g26417081 : 26417081 ∈ P := S7 26417081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26417081 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 740849 g740849 26417081 g26417081 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4882) h  -- d = 4882: S6 3 [17]
    rw [show (5:ℕ) ^ 4882 = (5 ^ 200) ^ 24 * 5 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 24 * 5 ^ 82 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g605369 : 605369 ∈ P := S7 605369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 605369 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 605369 g605369 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4894) h  -- d = 4894: S6 3 [505061]
    rw [show (5:ℕ) ^ 4894 = (5 ^ 200) ^ 24 * 5 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 24 * 5 ^ 94 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5050609 : 5050609 ∈ P := S7 5050609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5050609 (by norm_num))
    have g505061 : 505061 ∈ P := S1 505061 (by norm_num) (by norm_num) (hnz (by norm_num)) 5050609 g5050609 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 505061 g505061 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4934) h  -- d = 4934: S3 3 [4894529, 191]
    rw [show (5:ℕ) ^ 4934 = (5 ^ 200) ^ 24 * 5 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 24 * 5 ^ 134 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4894529 : 4894529 ∈ P := S7 4894529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4894529 (by norm_num))
    have g59209 : 59209 ∈ P := S7 59209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 59209 (by norm_num))
    have g191 : 191 ∈ P := S1 191 (by norm_num) (by norm_num) (hnz (by norm_num)) 59209 g59209 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4894529 g4894529 191 g191 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5042) h  -- d = 5042: S3 7 [13, 30253]
    rw [show (5:ℕ) ^ 5042 = (5 ^ 200) ^ 25 * 5 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 25 * 5 ^ 42 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g30253 : 30253 ∈ P := S7 30253 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30253 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 30253 g30253 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5062) h  -- d = 5062: S6 3 [20249]
    rw [show (5:ℕ) ^ 5062 = (5 ^ 200) ^ 25 * 5 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 25 * 5 ^ 62 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g20249 : 20249 ∈ P := S7 20249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20249 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 20249 g20249 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5086) h  -- d = 5086: S3 7 [13, 15259]
    rw [show (5:ℕ) ^ 5086 = (5 ^ 200) ^ 25 * 5 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 25 * 5 ^ 86 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g30517 : 30517 ∈ P := S7 30517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30517 (by norm_num))
    have g15259 : 15259 ∈ P := S1 15259 (by norm_num) (by norm_num) (hnz (by norm_num)) 30517 g30517 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 15259 g15259 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5114) h  -- d = 5114: S3 7 [13, 3344557]
    rw [show (5:ℕ) ^ 5114 = (5 ^ 200) ^ 25 * 5 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 25 * 5 ^ 114 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g3344557 : 3344557 ∈ P := S7 3344557 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3344557 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 3344557 g3344557 (by norm_num) (by norm_num)) (by norm_num)

theorem w9_c8 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ([5182, 5234, 5266, 5314, 5366, 5374, 5378] : List ℕ), e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5182) h  -- d = 5182: S6 17 [1733]
    rw [show (5:ℕ) ^ 5182 = (5 ^ 200) ^ 25 * 5 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 25 * 5 ^ 182 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1057129 : 1057129 ∈ P := S7 1057129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1057129 (by norm_num))
    have g1733 : 1733 ∈ P := S1 1733 (by norm_num) (by norm_num) (hnz (by norm_num)) 1057129 g1057129 (by norm_num)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1733 g1733 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5234) h  -- d = 5234: S3 3 [104681, 239]
    rw [show (5:ℕ) ^ 5234 = (5 ^ 200) ^ 26 * 5 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 26 * 5 ^ 34 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g104681 : 104681 ∈ P := S7 104681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 104681 (by norm_num))
    have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 104681 g104681 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 104681 g104681 239 g239 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5266) h  -- d = 5266: S3 3 [5897921, 113]
    rw [show (5:ℕ) ^ 5266 = (5 ^ 200) ^ 26 * 5 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 26 * 5 ^ 66 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5897921 : 5897921 ∈ P := S7 5897921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5897921 (by norm_num))
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 5897921 g5897921 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5897921 g5897921 113 g113 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5314) h  -- d = 5314: S6 3 [17]
    rw [show (5:ℕ) ^ 5314 = (5 ^ 200) ^ 26 * 5 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 26 * 5 ^ 114 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g318841 : 318841 ∈ P := S7 318841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 318841 (by norm_num))
    have g159421 : 159421 ∈ P := S1 159421 (by norm_num) (by norm_num) (hnz (by norm_num)) 318841 g318841 (by norm_num)
    have g1009 : 1009 ∈ P := S1 1009 (by norm_num) (by norm_num) (hnz (by norm_num)) 159421 g159421 (by norm_num)
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 1009 g1009 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 101 g101 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5366) h  -- d = 5366: S6 3 [179]
    rw [show (5:ℕ) ^ 5366 = (5 ^ 200) ^ 26 * 5 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 26 * 5 ^ 166 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g10733 : 10733 ∈ P := S7 10733 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10733 (by norm_num))
    have g1789 : 1789 ∈ P := S1 1789 (by norm_num) (by norm_num) (hnz (by norm_num)) 10733 g10733 (by norm_num)
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 1789 g1789 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 179 g179 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5374) h  -- d = 5374: S6 3 [1923893]
    rw [show (5:ℕ) ^ 5374 = (5 ^ 200) ^ 26 * 5 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 26 * 5 ^ 174 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1923893 : 1923893 ∈ P := S7 1923893 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1923893 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1923893 g1923893 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5378) h  -- d = 5378: S6 13 [1013]
    rw [show (5:ℕ) ^ 5378 = (5 ^ 200) ^ 26 * 5 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 26 * 5 ^ 178 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g12810397 : 12810397 ∈ P := S7 12810397 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12810397 (by norm_num))
    have g1013 : 1013 ∈ P := S1 1013 (by norm_num) (by norm_num) (hnz (by norm_num)) 12810397 g12810397 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1013 g1013 (by norm_num)

theorem w9_sieve {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ (([298, 302, 314, 326, 346, 362, 382, 386, 394, 398, 454, 482, 502, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 694] : List ℕ) ++
    ([734, 746, 758, 766, 778, 794, 802, 818, 838, 866, 878, 886, 898, 914, 922, 926, 934, 958, 974, 982, 998, 1006, 1094, 1138, 1154] : List ℕ) ++
    ([1198, 1238, 1262, 1286, 1306, 1318, 1322, 1346, 1354, 1382, 1418, 1438, 1478, 1486, 1514, 1522, 1574, 1618, 1658, 1706, 1714, 1718, 1726, 1754, 1774] : List ℕ) ++
    ([1822, 1838, 1966, 1994, 2018, 2026, 2038, 2042, 2062, 2066, 2078, 2122, 2126, 2174, 2182, 2186, 2194, 2206, 2246, 2258, 2302, 2306, 2326, 2362, 2434] : List ℕ) ++
    ([2458, 2474, 2554, 2566, 2578, 2606, 2614, 2638, 2642, 2746, 2762, 2846, 2858, 2866, 2894, 2902, 2906, 2918, 2942, 2962, 2974, 2978, 2998, 3022, 3062] : List ℕ) ++
    ([3086, 3098, 3106, 3118, 3142, 3158, 3194, 3202, 3214, 3254, 3274, 3326, 3338, 3386, 3394, 3482, 3494, 3506, 3518, 3566, 3574, 3734, 3742, 3746, 3754] : List ℕ) ++
    ([3758, 3778, 3814, 3866, 3898, 3974, 3998, 4006, 4022, 4034, 4054, 4058, 4162, 4166, 4174, 4178, 4198, 4222, 4274, 4282, 4286, 4322, 4406, 4426, 4474] : List ℕ) ++
    ([4478, 4502, 4534, 4546, 4562, 4586, 4594, 4618, 4678, 4682, 4702, 4714, 4754, 4762, 4766, 4778, 4822, 4874, 4882, 4894, 4934, 5042, 5062, 5086, 5114] : List ℕ) ++
    ([5182, 5234, 5266, 5314, 5366, 5374, 5378] : List ℕ)), e % (2 * d) ≠ d := by
  intro d hd
  simp only [List.mem_append] at hd
  rcases hd with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · exact w9_c0 hP E d h
  · exact w9_c1 hP E d h
  · exact w9_c2 hP E d h
  · exact w9_c3 hP E d h
  · exact w9_c4 hP E d h
  · exact w9_c5 hP E d h
  · exact w9_c6 hP E d h
  · exact w9_c7 hP E d h
  · exact w9_c8 hP E d h

-- Section 2. The step.
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hS hN hev sv hodd a147 hR hp3 hm h13 h7 h12 => ?_⟩
  obtain ⟨hP, _, E⟩ := setup h hS
  have key : ∀ d ∈ ([298, 302, 314, 326, 346, 362, 382, 386, 394, 398, 454, 482, 502, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 694, 734, 746, 758, 766, 778, 794, 802, 818, 838, 866, 878, 886, 898, 914, 922, 926, 934, 958, 974, 982, 998, 1006, 1094, 1138, 1154, 1198, 1238, 1262, 1286, 1306, 1318, 1322, 1346, 1354, 1382, 1418, 1438, 1478, 1486, 1514, 1522, 1574, 1618, 1658, 1706, 1714, 1718, 1726, 1754, 1774, 1822, 1838, 1966, 1994, 2018, 2026, 2038, 2042, 2062, 2066, 2078, 2122, 2126, 2174, 2182, 2186, 2194, 2206, 2246, 2258, 2302, 2306, 2326, 2362, 2434, 2458, 2474, 2554, 2566, 2578, 2606, 2614, 2638, 2642, 2746, 2762, 2846, 2858, 2866, 2894, 2902, 2906, 2918, 2942, 2962, 2974, 2978, 2998, 3022, 3062, 3086, 3098, 3106, 3118, 3142, 3158, 3194, 3202, 3214, 3254, 3274, 3326, 3338, 3386, 3394, 3482, 3494, 3506, 3518, 3566, 3574, 3734, 3742, 3746, 3754, 3758, 3778, 3814, 3866, 3898, 3974, 3998, 4006, 4022, 4034, 4054, 4058, 4162, 4166, 4174, 4178, 4198, 4222, 4274, 4282, 4286, 4322, 4406, 4426, 4474, 4478, 4502, 4534, 4546, 4562, 4586, 4594, 4618, 4678, 4682, 4702, 4714, 4754, 4762, 4766, 4778, 4822, 4874, 4882, 4894, 4934, 5042, 5062, 5086, 5114, 5182, 5234, 5266, 5314, 5366, 5374, 5378] : List ℕ), d ∈ (([298, 302, 314, 326, 346, 362, 382, 386, 394, 398, 454, 482, 502, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 694] : List ℕ) ++
    ([734, 746, 758, 766, 778, 794, 802, 818, 838, 866, 878, 886, 898, 914, 922, 926, 934, 958, 974, 982, 998, 1006, 1094, 1138, 1154] : List ℕ) ++
    ([1198, 1238, 1262, 1286, 1306, 1318, 1322, 1346, 1354, 1382, 1418, 1438, 1478, 1486, 1514, 1522, 1574, 1618, 1658, 1706, 1714, 1718, 1726, 1754, 1774] : List ℕ) ++
    ([1822, 1838, 1966, 1994, 2018, 2026, 2038, 2042, 2062, 2066, 2078, 2122, 2126, 2174, 2182, 2186, 2194, 2206, 2246, 2258, 2302, 2306, 2326, 2362, 2434] : List ℕ) ++
    ([2458, 2474, 2554, 2566, 2578, 2606, 2614, 2638, 2642, 2746, 2762, 2846, 2858, 2866, 2894, 2902, 2906, 2918, 2942, 2962, 2974, 2978, 2998, 3022, 3062] : List ℕ) ++
    ([3086, 3098, 3106, 3118, 3142, 3158, 3194, 3202, 3214, 3254, 3274, 3326, 3338, 3386, 3394, 3482, 3494, 3506, 3518, 3566, 3574, 3734, 3742, 3746, 3754] : List ℕ) ++
    ([3758, 3778, 3814, 3866, 3898, 3974, 3998, 4006, 4022, 4034, 4054, 4058, 4162, 4166, 4174, 4178, 4198, 4222, 4274, 4282, 4286, 4322, 4406, 4426, 4474] : List ℕ) ++
    ([4478, 4502, 4534, 4546, 4562, 4586, 4594, 4618, 4678, 4682, 4702, 4714, 4754, 4762, 4766, 4778, 4822, 4874, 4882, 4894, 4934, 5042, 5062, 5086, 5114] : List ℕ) ++
    ([5182, 5234, 5266, 5314, 5366, 5374, 5378] : List ℕ)) := by decide +kernel
  have t1 : ∀ d ∈ ([298, 302, 314, 326, 346, 362, 382, 386, 394, 398, 454, 482, 502, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 694, 734, 746, 758, 766, 778, 794, 802, 818, 838, 866, 878, 886, 898, 914, 922, 926, 934, 958, 974, 982, 998, 1006, 1094, 1138, 1154, 1198, 1238, 1262, 1286, 1306, 1318, 1322, 1346, 1354, 1382, 1418, 1438, 1478, 1486, 1514, 1522, 1574, 1618, 1658, 1706, 1714, 1718, 1726, 1754, 1774, 1822, 1838, 1966, 1994, 2018, 2026, 2038, 2042, 2062, 2066, 2078, 2122, 2126, 2174, 2182, 2186, 2194, 2206, 2246, 2258, 2302, 2306, 2326, 2362, 2434, 2458, 2474, 2554, 2566, 2578, 2606, 2614, 2638, 2642, 2746, 2762, 2846, 2858, 2866, 2894, 2902, 2906, 2918, 2942, 2962, 2974, 2978, 2998, 3022, 3062, 3086, 3098, 3106, 3118, 3142, 3158, 3194, 3202, 3214, 3254, 3274, 3326, 3338, 3386, 3394, 3482, 3494, 3506, 3518, 3566, 3574, 3734, 3742, 3746, 3754, 3758, 3778, 3814, 3866, 3898, 3974, 3998, 4006, 4022, 4034, 4054, 4058, 4162, 4166, 4174, 4178, 4198, 4222, 4274, 4282, 4286, 4322, 4406, 4426, 4474, 4478, 4502, 4534, 4546, 4562, 4586, 4594, 4618, 4678, 4682, 4702, 4714, 4754, 4762, 4766, 4778, 4822, 4874, 4882, 4894, 4934, 5042, 5062, 5086, 5114, 5182, 5234, 5266, 5314, 5366, 5374, 5378] : List ℕ), n.factorization 5 % (2 * d) ≠ d := fun d hd => w9_sieve hP E d (key d hd)
  by_cases hc : n.factorization 5 % 668 = 334
  · exact (h1 n h hS hN hev sv hodd a147 hR hp3 hm h13 h7 h12 t1 hc).trans (le_max_left _ _)
  · exact (h2 n h hS hN hev sv hodd a147 hR hp3 hm h13 h7 h12 t1 hc).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
