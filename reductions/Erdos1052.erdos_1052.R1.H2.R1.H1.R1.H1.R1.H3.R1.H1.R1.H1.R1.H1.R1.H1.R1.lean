import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-!
Reduction of step `H1` for kernel-3 unitary perfect numbers with `e = v_3(n) > 800`
and `e ≡ 2 (mod 4)`, targeting the power-of-two part of the binary exponent
`a = padicValNat 2 n`.

Main results proved below:
- Theorem A (Fermat-factor kills and sharp 2-adic gap): Using 46 Lucas primality
  certificates and the 5-exclusion and unique-parent rules from the kernel-3 balance
  equation, 27 exact 2-adic valuation classes `v_2(a) = t` are eliminated for
  `t ∈ {8..19, 21..23, 25..32, 36..39}`. Combined with the inherited exclusions
  `t ∈ {5, 6, 7}`, this yields the sharp gap `2^5 ∣ a → 2^20 ∣ a` (`v2_gap`).
- Theorem B (Gauss quartic reciprocity sieve): For every prime `r = x^2 + 16*y^2`
  with `y` odd and `r ≡ 4 (mod 5)`, Gauss's quartic reciprocity criterion gives
  `r ∣ 2^((r-1)/4) + 1` (`quartic_two_neg_one`), yielding an infinite family of
  excluded congruences `a % ((r-1)/2) ≠ (r-1)/4` hitting exponents with `v_2(a) ≥ 2`
  (`quartic_sieve`).
- Theorem C (Lucas congruence and LTE smooth-leaf obstruction): Whenever `2^t ∣ a`
  (`t ≥ 2`), every prime `q ∣ 2^a + 1` satisfies `2^(t+2) ∣ q - 1`
  (`lucas_seed_congruence`), giving `2^22 ∣ q - 1` once `2^20 ∣ a`. Moreover, for
  `8 ∣ a`, no prime `q ∣ 2^a + 1` can be a `{2, 3}`-smooth leaf `q + 1 = 2^j * 3^k`
  (`no_smooth_seed`, via order-of-3 and 2-adic Lifting the Exponent).
- Theorem D (Infinite prime-Fermat exponent sieve): When `2^s ∥ a` (`s ≥ 2`) and
  the Fermat number `F_s = 2^(2^s) + 1` is prime, `F_s` is forced into the simple
  primes of `n` and `F_s + 1 = 2 * (1 + 2^(2^s - 1))` excludes `2^s % (r / 2) = 1`
  for every prime `r ≡ 19 (mod 40)`, as well as `8 ∣ s` and `10 ∣ s`
  (`prime_fermat_sieve`).
- Theorem E (Composite binary-seed splitting and 3-way reduction): Any composite
  binary seed `2^a + 1` with even `a > 0` has at least two distinct prime divisors
  by squarefreeness outside `{2, 3}` (`two_distinct_factors_of_composite_fermat`).
  Together with the gap `2^5 ∣ a → 2^20 ∣ a`, bounding `2^t ∣ a` reduces to three
  mutually exclusive structural cases:
  - `H1`: `2^20 ∣ a` with prime exact Fermat factor `2^(2^s) + 1`, equipped with
    all new sieves and the prime-Fermat exponent exclusions.
  - `H2`: `a = 2^s` (`s ≥ 20`) pure power of two whose Fermat seed `2^a + 1` is
    composite and splits into at least two distinct primes `q₁ < q₂`.
  - `H3`: `2^20 ∣ a` mixed binary exponent (having an odd prime divisor) with
    composite exact Fermat factor `2^(2^s) + 1`.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @joffewilliam

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1 hiding H1 H2 main

-- 8d prime (t=18)
theorem prime_13631489 : Nat.Prime 13631489 := by
  refine lucas_primality 13631489 (15 : ZMod 13631489) ?_ (fun q hq hd => ?_)
  · rw [show 13631489 - 1 = 13631488 from by norm_num]
    reduce_mod_char
  · have e : 13631489 - 1 = [2 ^ 20, 13 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13631489 - 1) / 2 = 6815744 from by norm_num]
      have h2 : (15 : ZMod 13631489) ^ 6815744 = ((13631488 : ℕ) : ZMod 13631489) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13631489 - 1) / 13 = 1048576 from by norm_num]
      have h2 : (15 : ZMod 13631489) ^ 1048576 = ((5216385 : ℕ) : ZMod 13631489) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 8d prime (factor of 27962027-1)
theorem prime_13981013 : Nat.Prime 13981013 := by
  refine lucas_primality 13981013 (2 : ZMod 13981013) ?_ (fun q hq hd => ?_)
  · rw [show 13981013 - 1 = 13981012 from by norm_num]
    reduce_mod_char
  · have e : 13981013 - 1 = [2 ^ 2, 3495253 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13981013 - 1) / 2 = 6990506 from by norm_num]
      have h2 : (2 : ZMod 13981013) ^ 6990506 = ((13981012 : ℕ) : ZMod 13981013) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13981013 - 1) / 3495253 = 4 from by norm_num]
      have h2 : (2 : ZMod 13981013) ^ 4 = ((16 : ℕ) : ZMod 13981013) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 8d prime (factor of 12810187352747-1)
theorem prime_27536591 : Nat.Prime 27536591 := by
  refine lucas_primality 27536591 (11 : ZMod 27536591) ?_ (fun q hq hd => ?_)
  · rw [show 27536591 - 1 = 27536590 from by norm_num]
    reduce_mod_char
  · have e : 27536591 - 1 = [2 ^ 1, 5 ^ 1, 431 ^ 1, 6389 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (27536591 - 1) / 2 = 13768295 from by norm_num]
      have h2 : (11 : ZMod 27536591) ^ 13768295 = ((27536590 : ℕ) : ZMod 27536591) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (27536591 - 1) / 5 = 5507318 from by norm_num]
      have h2 : (11 : ZMod 27536591) ^ 5507318 = ((17695909 : ℕ) : ZMod 27536591) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (27536591 - 1) / 431 = 63890 from by norm_num]
      have h2 : (11 : ZMod 27536591) ^ 63890 = ((18907095 : ℕ) : ZMod 27536591) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (27536591 - 1) / 6389 = 4310 from by norm_num]
      have h2 : (11 : ZMod 27536591) ^ 4310 = ((25461874 : ℕ) : ZMod 27536591) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 8d prime (t=23)
theorem prime_27962027 : Nat.Prime 27962027 := by
  refine lucas_primality 27962027 (2 : ZMod 27962027) ?_ (fun q hq hd => ?_)
  · rw [show 27962027 - 1 = 27962026 from by norm_num]
    reduce_mod_char
  · have e : 27962027 - 1 = [2 ^ 1, 13981013 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (27962027 - 1) / 2 = 13981013 from by norm_num]
      have h2 : (2 : ZMod 27962027) ^ 13981013 = ((27962026 : ℕ) : ZMod 27962027) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_13981013).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (27962027 - 1) / 13981013 = 2 from by norm_num]
      have h2 : (2 : ZMod 27962027) ^ 2 = ((4 : ℕ) : ZMod 27962027) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 8d prime (t=10)
theorem prime_45592577 : Nat.Prime 45592577 := by
  refine lucas_primality 45592577 (3 : ZMod 45592577) ?_ (fun q hq hd => ?_)
  · rw [show 45592577 - 1 = 45592576 from by norm_num]
    reduce_mod_char
  · have e : 45592577 - 1 = [2 ^ 12, 11131 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (45592577 - 1) / 2 = 22796288 from by norm_num]
      have h2 : (3 : ZMod 45592577) ^ 22796288 = ((45592576 : ℕ) : ZMod 45592577) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (45592577 - 1) / 11131 = 4096 from by norm_num]
      have h2 : (3 : ZMod 45592577) ^ 4096 = ((6181419 : ℕ) : ZMod 45592577) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 9d prime (t=23)
theorem prime_167772161 : Nat.Prime 167772161 := by
  refine lucas_primality 167772161 (3 : ZMod 167772161) ?_ (fun q hq hd => ?_)
  · rw [show 167772161 - 1 = 167772160 from by norm_num]
    reduce_mod_char
  · have e : 167772161 - 1 = [2 ^ 25, 5 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (167772161 - 1) / 2 = 83886080 from by norm_num]
      have h2 : (3 : ZMod 167772161) ^ 83886080 = ((167772160 : ℕ) : ZMod 167772161) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (167772161 - 1) / 5 = 33554432 from by norm_num]
      have h2 : (3 : ZMod 167772161) ^ 33554432 = ((124765 : ℕ) : ZMod 167772161) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 9d prime (t=14)
theorem prime_603867617 : Nat.Prime 603867617 := by
  refine lucas_primality 603867617 (3 : ZMod 603867617) ?_ (fun q hq hd => ?_)
  · rw [show 603867617 - 1 = 603867616 from by norm_num]
    reduce_mod_char
  · have e : 603867617 - 1 = [2 ^ 5, 11 ^ 1, 1715533 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (603867617 - 1) / 2 = 301933808 from by norm_num]
      have h2 : (3 : ZMod 603867617) ^ 301933808 = ((603867616 : ℕ) : ZMod 603867617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (603867617 - 1) / 11 = 54897056 from by norm_num]
      have h2 : (3 : ZMod 603867617) ^ 54897056 = ((218029995 : ℕ) : ZMod 603867617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (603867617 - 1) / 1715533 = 352 from by norm_num]
      have h2 : (3 : ZMod 603867617) ^ 352 = ((321754386 : ℕ) : ZMod 603867617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 9d prime (factor of 206487726925483-1)
theorem prime_611065913 : Nat.Prime 611065913 := by
  refine lucas_primality 611065913 (3 : ZMod 611065913) ?_ (fun q hq hd => ?_)
  · rw [show 611065913 - 1 = 611065912 from by norm_num]
    reduce_mod_char
  · have e : 611065913 - 1 = [2 ^ 3, 1013 ^ 1, 75403 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (611065913 - 1) / 2 = 305532956 from by norm_num]
      have h2 : (3 : ZMod 611065913) ^ 305532956 = ((611065912 : ℕ) : ZMod 611065913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (611065913 - 1) / 1013 = 603224 from by norm_num]
      have h2 : (3 : ZMod 611065913) ^ 603224 = ((340408484 : ℕ) : ZMod 611065913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (611065913 - 1) / 75403 = 8104 from by norm_num]
      have h2 : (3 : ZMod 611065913) ^ 8104 = ((306963438 : ℕ) : ZMod 611065913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 9d prime (t=16)
theorem prime_825753601 : Nat.Prime 825753601 := by
  refine lucas_primality 825753601 (23 : ZMod 825753601) ?_ (fun q hq hd => ?_)
  · rw [show 825753601 - 1 = 825753600 from by norm_num]
    reduce_mod_char
  · have e : 825753601 - 1 = [2 ^ 19, 3 ^ 2, 5 ^ 2, 7 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (825753601 - 1) / 2 = 412876800 from by norm_num]
      have h2 : (23 : ZMod 825753601) ^ 412876800 = ((825753600 : ℕ) : ZMod 825753601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (825753601 - 1) / 3 = 275251200 from by norm_num]
      have h2 : (23 : ZMod 825753601) ^ 275251200 = ((769286199 : ℕ) : ZMod 825753601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (825753601 - 1) / 5 = 165150720 from by norm_num]
      have h2 : (23 : ZMod 825753601) ^ 165150720 = ((50952529 : ℕ) : ZMod 825753601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (825753601 - 1) / 7 = 117964800 from by norm_num]
      have h2 : (23 : ZMod 825753601) ^ 117964800 = ((709772069 : ℕ) : ZMod 825753601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 10d prime (factor of 3352259691276003929527-1)
theorem prime_1009632977 : Nat.Prime 1009632977 := by
  refine lucas_primality 1009632977 (3 : ZMod 1009632977) ?_ (fun q hq hd => ?_)
  · rw [show 1009632977 - 1 = 1009632976 from by norm_num]
    reduce_mod_char
  · have e : 1009632977 - 1 = [2 ^ 4, 11 ^ 1, 5736551 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1009632977 - 1) / 2 = 504816488 from by norm_num]
      have h2 : (3 : ZMod 1009632977) ^ 504816488 = ((1009632976 : ℕ) : ZMod 1009632977) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1009632977 - 1) / 11 = 91784816 from by norm_num]
      have h2 : (3 : ZMod 1009632977) ^ 91784816 = ((207116376 : ℕ) : ZMod 1009632977) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1009632977 - 1) / 5736551 = 176 from by norm_num]
      have h2 : (3 : ZMod 1009632977) ^ 176 = ((241987775 : ℕ) : ZMod 1009632977) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 10d prime (factor of 64658705994591851009055774868504577-1)
theorem prime_1045429261 : Nat.Prime 1045429261 := by
  refine lucas_primality 1045429261 (6 : ZMod 1045429261) ?_ (fun q hq hd => ?_)
  · rw [show 1045429261 - 1 = 1045429260 from by norm_num]
    reduce_mod_char
  · have e : 1045429261 - 1 = [2 ^ 2, 3 ^ 1, 5 ^ 1, 59 ^ 1, 295319 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1045429261 - 1) / 2 = 522714630 from by norm_num]
      have h2 : (6 : ZMod 1045429261) ^ 522714630 = ((1045429260 : ℕ) : ZMod 1045429261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1045429261 - 1) / 3 = 348476420 from by norm_num]
      have h2 : (6 : ZMod 1045429261) ^ 348476420 = ((978632389 : ℕ) : ZMod 1045429261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1045429261 - 1) / 5 = 209085852 from by norm_num]
      have h2 : (6 : ZMod 1045429261) ^ 209085852 = ((1017840621 : ℕ) : ZMod 1045429261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1045429261 - 1) / 59 = 17719140 from by norm_num]
      have h2 : (6 : ZMod 1045429261) ^ 17719140 = ((503612104 : ℕ) : ZMod 1045429261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1045429261 - 1) / 295319 = 3540 from by norm_num]
      have h2 : (6 : ZMod 1045429261) ^ 3540 = ((32043463 : ℕ) : ZMod 1045429261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 10d prime (t=15)
theorem prime_1214251009 : Nat.Prime 1214251009 := by
  refine lucas_primality 1214251009 (7 : ZMod 1214251009) ?_ (fun q hq hd => ?_)
  · rw [show 1214251009 - 1 = 1214251008 from by norm_num]
    reduce_mod_char
  · have e : 1214251009 - 1 = [2 ^ 21, 3 ^ 1, 193 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1214251009 - 1) / 2 = 607125504 from by norm_num]
      have h2 : (7 : ZMod 1214251009) ^ 607125504 = ((1214251008 : ℕ) : ZMod 1214251009) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1214251009 - 1) / 3 = 404750336 from by norm_num]
      have h2 : (7 : ZMod 1214251009) ^ 404750336 = ((1178454085 : ℕ) : ZMod 1214251009) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1214251009 - 1) / 193 = 6291456 from by norm_num]
      have h2 : (7 : ZMod 1214251009) ^ 6291456 = ((566651089 : ℕ) : ZMod 1214251009) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 10d prime (factor of 761145015334071629-1)
theorem prime_2937316727 : Nat.Prime 2937316727 := by
  refine lucas_primality 2937316727 (5 : ZMod 2937316727) ?_ (fun q hq hd => ?_)
  · rw [show 2937316727 - 1 = 2937316726 from by norm_num]
    reduce_mod_char
  · have e : 2937316727 - 1 = [2 ^ 1, 2833 ^ 1, 518411 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2937316727 - 1) / 2 = 1468658363 from by norm_num]
      have h2 : (5 : ZMod 2937316727) ^ 1468658363 = ((2937316726 : ℕ) : ZMod 2937316727) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2937316727 - 1) / 2833 = 1036822 from by norm_num]
      have h2 : (5 : ZMod 2937316727) ^ 1036822 = ((559649464 : ℕ) : ZMod 2937316727) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2937316727 - 1) / 518411 = 5666 from by norm_num]
      have h2 : (5 : ZMod 2937316727) ^ 5666 = ((1096917264 : ℕ) : ZMod 2937316727) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 10d prime (factor of 1238926361552897-1)
theorem prime_3853149761 : Nat.Prime 3853149761 := by
  refine lucas_primality 3853149761 (6 : ZMod 3853149761) ?_ (fun q hq hd => ?_)
  · rw [show 3853149761 - 1 = 3853149760 from by norm_num]
    reduce_mod_char
  · have e : 3853149761 - 1 = [2 ^ 6, 5 ^ 1, 719 ^ 1, 16747 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 2 = 1926574880 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 1926574880 = ((3853149760 : ℕ) : ZMod 3853149761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 5 = 770629952 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 770629952 = ((2694843562 : ℕ) : ZMod 3853149761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 719 = 5359040 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 5359040 = ((803003822 : ℕ) : ZMod 3853149761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 16747 = 230080 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 230080 = ((3140195378 : ℕ) : ZMod 3853149761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 10d prime (t=14)
theorem prime_9661881871 : Nat.Prime 9661881871 := by
  refine lucas_primality 9661881871 (11 : ZMod 9661881871) ?_ (fun q hq hd => ?_)
  · rw [show 9661881871 - 1 = 9661881870 from by norm_num]
    reduce_mod_char
  · have e : 9661881871 - 1 = [2 ^ 1, 3 ^ 2, 5 ^ 1, 127 ^ 1, 845309 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9661881871 - 1) / 2 = 4830940935 from by norm_num]
      have h2 : (11 : ZMod 9661881871) ^ 4830940935 = ((9661881870 : ℕ) : ZMod 9661881871) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9661881871 - 1) / 3 = 3220627290 from by norm_num]
      have h2 : (11 : ZMod 9661881871) ^ 3220627290 = ((3357650980 : ℕ) : ZMod 9661881871) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9661881871 - 1) / 5 = 1932376374 from by norm_num]
      have h2 : (11 : ZMod 9661881871) ^ 1932376374 = ((4559789779 : ℕ) : ZMod 9661881871) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9661881871 - 1) / 127 = 76077810 from by norm_num]
      have h2 : (11 : ZMod 9661881871) ^ 76077810 = ((3475361764 : ℕ) : ZMod 9661881871) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9661881871 - 1) / 845309 = 11430 from by norm_num]
      have h2 : (11 : ZMod 9661881871) ^ 11430 = ((41311167 : ℕ) : ZMod 9661881871) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 11d prime (factor of 133627050692153-1)
theorem prime_38222840587 : Nat.Prime 38222840587 := by
  refine lucas_primality 38222840587 (3 : ZMod 38222840587) ?_ (fun q hq hd => ?_)
  · rw [show 38222840587 - 1 = 38222840586 from by norm_num]
    reduce_mod_char
  · have e : 38222840587 - 1 = [2 ^ 1, 3 ^ 1, 7 ^ 1, 67 ^ 1, 439 ^ 1, 30941 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (38222840587 - 1) / 2 = 19111420293 from by norm_num]
      have h2 : (3 : ZMod 38222840587) ^ 19111420293 = ((38222840586 : ℕ) : ZMod 38222840587) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (38222840587 - 1) / 3 = 12740946862 from by norm_num]
      have h2 : (3 : ZMod 38222840587) ^ 12740946862 = ((37992920057 : ℕ) : ZMod 38222840587) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (38222840587 - 1) / 7 = 5460405798 from by norm_num]
      have h2 : (3 : ZMod 38222840587) ^ 5460405798 = ((27495879404 : ℕ) : ZMod 38222840587) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (38222840587 - 1) / 67 = 570490158 from by norm_num]
      have h2 : (3 : ZMod 38222840587) ^ 570490158 = ((5261433763 : ℕ) : ZMod 38222840587) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (38222840587 - 1) / 439 = 87067974 from by norm_num]
      have h2 : (3 : ZMod 38222840587) ^ 87067974 = ((23809751133 : ℕ) : ZMod 38222840587) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (38222840587 - 1) / 30941 = 1235346 from by norm_num]
      have h2 : (3 : ZMod 38222840587) ^ 1235346 = ((9326614050 : ℕ) : ZMod 38222840587) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 11d prime (factor of 64658705994591851009055774868504577-1)
theorem prime_52795084261 : Nat.Prime 52795084261 := by
  refine lucas_primality 52795084261 (11 : ZMod 52795084261) ?_ (fun q hq hd => ?_)
  · rw [show 52795084261 - 1 = 52795084260 from by norm_num]
    reduce_mod_char
  · have e : 52795084261 - 1 = [2 ^ 2, 3 ^ 1, 5 ^ 1, 15377 ^ 1, 57223 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (52795084261 - 1) / 2 = 26397542130 from by norm_num]
      have h2 : (11 : ZMod 52795084261) ^ 26397542130 = ((52795084260 : ℕ) : ZMod 52795084261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (52795084261 - 1) / 3 = 17598361420 from by norm_num]
      have h2 : (11 : ZMod 52795084261) ^ 17598361420 = ((22050576295 : ℕ) : ZMod 52795084261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (52795084261 - 1) / 5 = 10559016852 from by norm_num]
      have h2 : (11 : ZMod 52795084261) ^ 10559016852 = ((35652917991 : ℕ) : ZMod 52795084261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (52795084261 - 1) / 15377 = 3433380 from by norm_num]
      have h2 : (11 : ZMod 52795084261) ^ 3433380 = ((3949758560 : ℕ) : ZMod 52795084261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (52795084261 - 1) / 57223 = 922620 from by norm_num]
      have h2 : (11 : ZMod 52795084261) ^ 922620 = ((3087658517 : ℕ) : ZMod 52795084261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 11d prime (t=19)
theorem prime_70525124609 : Nat.Prime 70525124609 := by
  refine lucas_primality 70525124609 (3 : ZMod 70525124609) ?_ (fun q hq hd => ?_)
  · rw [show 70525124609 - 1 = 70525124608 from by norm_num]
    reduce_mod_char
  · have e : 70525124609 - 1 = [2 ^ 21, 33629 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (70525124609 - 1) / 2 = 35262562304 from by norm_num]
      have h2 : (3 : ZMod 70525124609) ^ 35262562304 = ((70525124608 : ℕ) : ZMod 70525124609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (70525124609 - 1) / 33629 = 2097152 from by norm_num]
      have h2 : (3 : ZMod 70525124609) ^ 2097152 = ((41758406289 : ℕ) : ZMod 70525124609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 12d prime (factor of 46931635677864055013377-1)
theorem prime_140091319777 : Nat.Prime 140091319777 := by
  refine lucas_primality 140091319777 (10 : ZMod 140091319777) ?_ (fun q hq hd => ?_)
  · rw [show 140091319777 - 1 = 140091319776 from by norm_num]
    reduce_mod_char
  · have e : 140091319777 - 1 = [2 ^ 5, 3 ^ 1, 2719 ^ 1, 536699 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (140091319777 - 1) / 2 = 70045659888 from by norm_num]
      have h2 : (10 : ZMod 140091319777) ^ 70045659888 = ((140091319776 : ℕ) : ZMod 140091319777) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (140091319777 - 1) / 3 = 46697106592 from by norm_num]
      have h2 : (10 : ZMod 140091319777) ^ 46697106592 = ((32107702873 : ℕ) : ZMod 140091319777) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (140091319777 - 1) / 2719 = 51523104 from by norm_num]
      have h2 : (10 : ZMod 140091319777) ^ 51523104 = ((18282743147 : ℕ) : ZMod 140091319777) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (140091319777 - 1) / 536699 = 261024 from by norm_num]
      have h2 : (10 : ZMod 140091319777) ^ 261024 = ((108569525472 : ℕ) : ZMod 140091319777) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 12d prime (t=17)
theorem prime_231828638827 : Nat.Prime 231828638827 := by
  refine lucas_primality 231828638827 (3 : ZMod 231828638827) ?_ (fun q hq hd => ?_)
  · rw [show 231828638827 - 1 = 231828638826 from by norm_num]
    reduce_mod_char
  · have e : 231828638827 - 1 = [2 ^ 1, 3 ^ 1, 29 ^ 1, 139 ^ 1, 2273 ^ 1, 4217 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (231828638827 - 1) / 2 = 115914319413 from by norm_num]
      have h2 : (3 : ZMod 231828638827) ^ 115914319413 = ((231828638826 : ℕ) : ZMod 231828638827) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (231828638827 - 1) / 3 = 77276212942 from by norm_num]
      have h2 : (3 : ZMod 231828638827) ^ 77276212942 = ((220596364139 : ℕ) : ZMod 231828638827) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (231828638827 - 1) / 29 = 7994090994 from by norm_num]
      have h2 : (3 : ZMod 231828638827) ^ 7994090994 = ((105702497580 : ℕ) : ZMod 231828638827) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (231828638827 - 1) / 139 = 1667831934 from by norm_num]
      have h2 : (3 : ZMod 231828638827) ^ 1667831934 = ((89981218114 : ℕ) : ZMod 231828638827) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (231828638827 - 1) / 2273 = 101992362 from by norm_num]
      have h2 : (3 : ZMod 231828638827) ^ 101992362 = ((158396879870 : ℕ) : ZMod 231828638827) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (231828638827 - 1) / 4217 = 54974778 from by norm_num]
      have h2 : (3 : ZMod 231828638827) ^ 54974778 = ((67309039783 : ℕ) : ZMod 231828638827) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 13d prime (t=13)
theorem prime_2710954639361 : Nat.Prime 2710954639361 := by
  refine lucas_primality 2710954639361 (3 : ZMod 2710954639361) ?_ (fun q hq hd => ?_)
  · rw [show 2710954639361 - 1 = 2710954639360 from by norm_num]
    reduce_mod_char
  · have e : 2710954639361 - 1 = [2 ^ 16, 5 ^ 1, 11 ^ 1, 752107 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2710954639361 - 1) / 2 = 1355477319680 from by norm_num]
      have h2 : (3 : ZMod 2710954639361) ^ 1355477319680 = ((2710954639360 : ℕ) : ZMod 2710954639361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2710954639361 - 1) / 5 = 542190927872 from by norm_num]
      have h2 : (3 : ZMod 2710954639361) ^ 542190927872 = ((578004030706 : ℕ) : ZMod 2710954639361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2710954639361 - 1) / 11 = 246450421760 from by norm_num]
      have h2 : (3 : ZMod 2710954639361) ^ 246450421760 = ((1306675758872 : ℕ) : ZMod 2710954639361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2710954639361 - 1) / 752107 = 3604480 from by norm_num]
      have h2 : (3 : ZMod 2710954639361) ^ 3604480 = ((213065350207 : ℕ) : ZMod 2710954639361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 13d prime (t=36)
theorem prime_2748779069441 : Nat.Prime 2748779069441 := by
  refine lucas_primality 2748779069441 (3 : ZMod 2748779069441) ?_ (fun q hq hd => ?_)
  · rw [show 2748779069441 - 1 = 2748779069440 from by norm_num]
    reduce_mod_char
  · have e : 2748779069441 - 1 = [2 ^ 39, 5 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2748779069441 - 1) / 2 = 1374389534720 from by norm_num]
      have h2 : (3 : ZMod 2748779069441) ^ 1374389534720 = ((2748779069440 : ℕ) : ZMod 2748779069441) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2748779069441 - 1) / 5 = 549755813888 from by norm_num]
      have h2 : (3 : ZMod 2748779069441) ^ 549755813888 = ((319891390327 : ℕ) : ZMod 2748779069441) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 13d prime (t=21)
theorem prime_4485296422913 : Nat.Prime 4485296422913 := by
  refine lucas_primality 4485296422913 (3 : ZMod 4485296422913) ?_ (fun q hq hd => ?_)
  · rw [show 4485296422913 - 1 = 4485296422912 from by norm_num]
    reduce_mod_char
  · have e : 4485296422913 - 1 = [2 ^ 23, 503 ^ 1, 1063 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4485296422913 - 1) / 2 = 2242648211456 from by norm_num]
      have h2 : (3 : ZMod 4485296422913) ^ 2242648211456 = ((4485296422912 : ℕ) : ZMod 4485296422913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4485296422913 - 1) / 503 = 8917090304 from by norm_num]
      have h2 : (3 : ZMod 4485296422913) ^ 8917090304 = ((632022860276 : ℕ) : ZMod 4485296422913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4485296422913 - 1) / 1063 = 4219469824 from by norm_num]
      have h2 : (3 : ZMod 4485296422913) ^ 4219469824 = ((668862236023 : ℕ) : ZMod 4485296422913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 14d prime (t=32)
theorem prime_12704513261569 : Nat.Prime 12704513261569 := by
  refine lucas_primality 12704513261569 (11 : ZMod 12704513261569) ?_ (fun q hq hd => ?_)
  · rw [show 12704513261569 - 1 = 12704513261568 from by norm_num]
    reduce_mod_char
  · have e : 12704513261569 - 1 = [2 ^ 33, 3 ^ 1, 17 ^ 1, 29 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (12704513261569 - 1) / 2 = 6352256630784 from by norm_num]
      have h2 : (11 : ZMod 12704513261569) ^ 6352256630784 = ((12704513261568 : ℕ) : ZMod 12704513261569) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (12704513261569 - 1) / 3 = 4234837753856 from by norm_num]
      have h2 : (11 : ZMod 12704513261569) ^ 4234837753856 = ((12374367498982 : ℕ) : ZMod 12704513261569) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (12704513261569 - 1) / 17 = 747324309504 from by norm_num]
      have h2 : (11 : ZMod 12704513261569) ^ 747324309504 = ((52898938205 : ℕ) : ZMod 12704513261569) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (12704513261569 - 1) / 29 = 438086664192 from by norm_num]
      have h2 : (11 : ZMod 12704513261569) ^ 438086664192 = ((11634122167594 : ℕ) : ZMod 12704513261569) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 14d prime (t=26)
theorem prime_12810187352747 : Nat.Prime 12810187352747 := by
  refine lucas_primality 12810187352747 (2 : ZMod 12810187352747) ?_ (fun q hq hd => ?_)
  · rw [show 12810187352747 - 1 = 12810187352746 from by norm_num]
    reduce_mod_char
  · have e : 12810187352747 - 1 = [2 ^ 1, 7 ^ 2, 47 ^ 1, 101 ^ 1, 27536591 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (12810187352747 - 1) / 2 = 6405093676373 from by norm_num]
      have h2 : (2 : ZMod 12810187352747) ^ 6405093676373 = ((12810187352746 : ℕ) : ZMod 12810187352747) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (12810187352747 - 1) / 7 = 1830026764678 from by norm_num]
      have h2 : (2 : ZMod 12810187352747) ^ 1830026764678 = ((8277357376929 : ℕ) : ZMod 12810187352747) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (12810187352747 - 1) / 47 = 272557177718 from by norm_num]
      have h2 : (2 : ZMod 12810187352747) ^ 272557177718 = ((3745599354904 : ℕ) : ZMod 12810187352747) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (12810187352747 - 1) / 101 = 126833538146 from by norm_num]
      have h2 : (2 : ZMod 12810187352747) ^ 126833538146 = ((11745341365340 : ℕ) : ZMod 12810187352747) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_27536591).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (12810187352747 - 1) / 27536591 = 465206 from by norm_num]
      have h2 : (2 : ZMod 12810187352747) ^ 465206 = ((90982695622 : ℕ) : ZMod 12810187352747) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 14d prime (t=32)
theorem prime_25409026523137 : Nat.Prime 25409026523137 := by
  refine lucas_primality 25409026523137 (5 : ZMod 25409026523137) ?_ (fun q hq hd => ?_)
  · rw [show 25409026523137 - 1 = 25409026523136 from by norm_num]
    reduce_mod_char
  · have e : 25409026523137 - 1 = [2 ^ 34, 3 ^ 1, 17 ^ 1, 29 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25409026523137 - 1) / 2 = 12704513261568 from by norm_num]
      have h2 : (5 : ZMod 25409026523137) ^ 12704513261568 = ((25409026523136 : ℕ) : ZMod 25409026523137) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25409026523137 - 1) / 3 = 8469675507712 from by norm_num]
      have h2 : (5 : ZMod 25409026523137) ^ 8469675507712 = ((21491292258933 : ℕ) : ZMod 25409026523137) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25409026523137 - 1) / 17 = 1494648619008 from by norm_num]
      have h2 : (5 : ZMod 25409026523137) ^ 1494648619008 = ((9336019829233 : ℕ) : ZMod 25409026523137) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25409026523137 - 1) / 29 = 876173328384 from by norm_num]
      have h2 : (5 : ZMod 25409026523137) ^ 876173328384 = ((6002999543950 : ℕ) : ZMod 25409026523137) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 14d prime (t=25)
theorem prime_25991531462657 : Nat.Prime 25991531462657 := by
  refine lucas_primality 25991531462657 (3 : ZMod 25991531462657) ?_ (fun q hq hd => ?_)
  · rw [show 25991531462657 - 1 = 25991531462656 from by norm_num]
    reduce_mod_char
  · have e : 25991531462657 - 1 = [2 ^ 29, 48413 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25991531462657 - 1) / 2 = 12995765731328 from by norm_num]
      have h2 : (3 : ZMod 25991531462657) ^ 12995765731328 = ((25991531462656 : ℕ) : ZMod 25991531462657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25991531462657 - 1) / 48413 = 536870912 from by norm_num]
      have h2 : (3 : ZMod 25991531462657) ^ 536870912 = ((23187224625299 : ℕ) : ZMod 25991531462657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 14d prime (t=17)
theorem prime_31065037602817 : Nat.Prime 31065037602817 := by
  refine lucas_primality 31065037602817 (5 : ZMod 31065037602817) ?_ (fun q hq hd => ?_)
  · rw [show 31065037602817 - 1 = 31065037602816 from by norm_num]
    reduce_mod_char
  · have e : 31065037602817 - 1 = [2 ^ 19, 3 ^ 1, 7 ^ 1, 2821517 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31065037602817 - 1) / 2 = 15532518801408 from by norm_num]
      have h2 : (5 : ZMod 31065037602817) ^ 15532518801408 = ((31065037602816 : ℕ) : ZMod 31065037602817) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31065037602817 - 1) / 3 = 10355012534272 from by norm_num]
      have h2 : (5 : ZMod 31065037602817) ^ 10355012534272 = ((8563864821674 : ℕ) : ZMod 31065037602817) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31065037602817 - 1) / 7 = 4437862514688 from by norm_num]
      have h2 : (5 : ZMod 31065037602817) ^ 4437862514688 = ((8857347445025 : ℕ) : ZMod 31065037602817) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31065037602817 - 1) / 2821517 = 11010048 from by norm_num]
      have h2 : (5 : ZMod 31065037602817) ^ 11010048 = ((23804604093954 : ℕ) : ZMod 31065037602817) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 14d prime (t=39)
theorem prime_46179488366593 : Nat.Prime 46179488366593 := by
  refine lucas_primality 46179488366593 (11 : ZMod 46179488366593) ?_ (fun q hq hd => ?_)
  · rw [show 46179488366593 - 1 = 46179488366592 from by norm_num]
    reduce_mod_char
  · have e : 46179488366593 - 1 = [2 ^ 41, 3 ^ 1, 7 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46179488366593 - 1) / 2 = 23089744183296 from by norm_num]
      have h2 : (11 : ZMod 46179488366593) ^ 23089744183296 = ((46179488366592 : ℕ) : ZMod 46179488366593) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46179488366593 - 1) / 3 = 15393162788864 from by norm_num]
      have h2 : (11 : ZMod 46179488366593) ^ 15393162788864 = ((14020222384135 : ℕ) : ZMod 46179488366593) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46179488366593 - 1) / 7 = 6597069766656 from by norm_num]
      have h2 : (11 : ZMod 46179488366593) ^ 6597069766656 = ((31432408609832 : ℕ) : ZMod 46179488366593) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 14d prime (t=26)
theorem prime_76861124116481 : Nat.Prime 76861124116481 := by
  refine lucas_primality 76861124116481 (7 : ZMod 76861124116481) ?_ (fun q hq hd => ?_)
  · rw [show 76861124116481 - 1 = 76861124116480 from by norm_num]
    reduce_mod_char
  · have e : 76861124116481 - 1 = [2 ^ 29, 5 ^ 1, 11 ^ 1, 19 ^ 1, 137 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (76861124116481 - 1) / 2 = 38430562058240 from by norm_num]
      have h2 : (7 : ZMod 76861124116481) ^ 38430562058240 = ((76861124116480 : ℕ) : ZMod 76861124116481) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (76861124116481 - 1) / 5 = 15372224823296 from by norm_num]
      have h2 : (7 : ZMod 76861124116481) ^ 15372224823296 = ((47448897746057 : ℕ) : ZMod 76861124116481) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (76861124116481 - 1) / 11 = 6987374919680 from by norm_num]
      have h2 : (7 : ZMod 76861124116481) ^ 6987374919680 = ((71820532247742 : ℕ) : ZMod 76861124116481) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (76861124116481 - 1) / 19 = 4045322321920 from by norm_num]
      have h2 : (7 : ZMod 76861124116481) ^ 4045322321920 = ((10224199824825 : ℕ) : ZMod 76861124116481) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (76861124116481 - 1) / 137 = 561030103040 from by norm_num]
      have h2 : (7 : ZMod 76861124116481) ^ 561030103040 = ((7802281065447 : ℕ) : ZMod 76861124116481) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 15d prime (t=29)
theorem prime_133627050692153 : Nat.Prime 133627050692153 := by
  refine lucas_primality 133627050692153 (3 : ZMod 133627050692153) ?_ (fun q hq hd => ?_)
  · rw [show 133627050692153 - 1 = 133627050692152 from by norm_num]
    reduce_mod_char
  · have e : 133627050692153 - 1 = [2 ^ 3, 19 ^ 1, 23 ^ 1, 38222840587 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (133627050692153 - 1) / 2 = 66813525346076 from by norm_num]
      have h2 : (3 : ZMod 133627050692153) ^ 66813525346076 = ((133627050692152 : ℕ) : ZMod 133627050692153) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (133627050692153 - 1) / 19 = 7033002668008 from by norm_num]
      have h2 : (3 : ZMod 133627050692153) ^ 7033002668008 = ((133113435492595 : ℕ) : ZMod 133627050692153) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (133627050692153 - 1) / 23 = 5809871769224 from by norm_num]
      have h2 : (3 : ZMod 133627050692153) ^ 5809871769224 = ((50127744365346 : ℕ) : ZMod 133627050692153) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_38222840587).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (133627050692153 - 1) / 38222840587 = 3496 from by norm_num]
      have h2 : (3 : ZMod 133627050692153) ^ 3496 = ((121489651625876 : ℕ) : ZMod 133627050692153) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 15d prime (t=27)
theorem prime_151413703311361 : Nat.Prime 151413703311361 := by
  refine lucas_primality 151413703311361 (33 : ZMod 151413703311361) ?_ (fun q hq hd => ?_)
  · rw [show 151413703311361 - 1 = 151413703311360 from by norm_num]
    reduce_mod_char
  · have e : 151413703311361 - 1 = [2 ^ 30, 3 ^ 1, 5 ^ 1, 7 ^ 1, 17 ^ 1, 79 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (151413703311361 - 1) / 2 = 75706851655680 from by norm_num]
      have h2 : (33 : ZMod 151413703311361) ^ 75706851655680 = ((151413703311360 : ℕ) : ZMod 151413703311361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (151413703311361 - 1) / 3 = 50471234437120 from by norm_num]
      have h2 : (33 : ZMod 151413703311361) ^ 50471234437120 = ((131986062678402 : ℕ) : ZMod 151413703311361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (151413703311361 - 1) / 5 = 30282740662272 from by norm_num]
      have h2 : (33 : ZMod 151413703311361) ^ 30282740662272 = ((22352082704716 : ℕ) : ZMod 151413703311361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (151413703311361 - 1) / 7 = 21630529044480 from by norm_num]
      have h2 : (33 : ZMod 151413703311361) ^ 21630529044480 = ((70369557975742 : ℕ) : ZMod 151413703311361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (151413703311361 - 1) / 17 = 8906688430080 from by norm_num]
      have h2 : (33 : ZMod 151413703311361) ^ 8906688430080 = ((137253377574387 : ℕ) : ZMod 151413703311361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (151413703311361 - 1) / 79 = 1916629155840 from by norm_num]
      have h2 : (33 : ZMod 151413703311361) ^ 1916629155840 = ((146333068850969 : ℕ) : ZMod 151413703311361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 15d prime (t=8)
theorem prime_206487726925483 : Nat.Prime 206487726925483 := by
  refine lucas_primality 206487726925483 (2 : ZMod 206487726925483) ?_ (fun q hq hd => ?_)
  · rw [show 206487726925483 - 1 = 206487726925482 from by norm_num]
    reduce_mod_char
  · have e : 206487726925483 - 1 = [2 ^ 1, 3 ^ 2, 18773 ^ 1, 611065913 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (206487726925483 - 1) / 2 = 103243863462741 from by norm_num]
      have h2 : (2 : ZMod 206487726925483) ^ 103243863462741 = ((206487726925482 : ℕ) : ZMod 206487726925483) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (206487726925483 - 1) / 3 = 68829242308494 from by norm_num]
      have h2 : (2 : ZMod 206487726925483) ^ 68829242308494 = ((2152959480421 : ℕ) : ZMod 206487726925483) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (206487726925483 - 1) / 18773 = 10999186434 from by norm_num]
      have h2 : (2 : ZMod 206487726925483) ^ 10999186434 = ((204828111120102 : ℕ) : ZMod 206487726925483) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_611065913).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (206487726925483 - 1) / 611065913 = 337914 from by norm_num]
      have h2 : (2 : ZMod 206487726925483) ^ 337914 = ((51630314293860 : ℕ) : ZMod 206487726925483) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 15d prime (factor of 8717008205877092841673-1)
theorem prime_643620696810643 : Nat.Prime 643620696810643 := by
  refine lucas_primality 643620696810643 (2 : ZMod 643620696810643) ?_ (fun q hq hd => ?_)
  · rw [show 643620696810643 - 1 = 643620696810642 from by norm_num]
    reduce_mod_char
  · have e : 643620696810643 - 1 = [2 ^ 1, 3 ^ 2, 127 ^ 1, 50153 ^ 1, 5613799 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (643620696810643 - 1) / 2 = 321810348405321 from by norm_num]
      have h2 : (2 : ZMod 643620696810643) ^ 321810348405321 = ((643620696810642 : ℕ) : ZMod 643620696810643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (643620696810643 - 1) / 3 = 214540232270214 from by norm_num]
      have h2 : (2 : ZMod 643620696810643) ^ 214540232270214 = ((11262356464105 : ℕ) : ZMod 643620696810643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (643620696810643 - 1) / 127 = 5067879502446 from by norm_num]
      have h2 : (2 : ZMod 643620696810643) ^ 5067879502446 = ((371599021910739 : ℕ) : ZMod 643620696810643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (643620696810643 - 1) / 50153 = 12833144514 from by norm_num]
      have h2 : (2 : ZMod 643620696810643) ^ 12833144514 = ((250277297141578 : ℕ) : ZMod 643620696810643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (643620696810643 - 1) / 5613799 = 114649758 from by norm_num]
      have h2 : (2 : ZMod 643620696810643) ^ 114649758 = ((497809978569278 : ℕ) : ZMod 643620696810643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 16d prime (t=30)
theorem prime_1095981164658689 : Nat.Prime 1095981164658689 := by
  refine lucas_primality 1095981164658689 (3 : ZMod 1095981164658689) ?_ (fun q hq hd => ?_)
  · rw [show 1095981164658689 - 1 = 1095981164658688 from by norm_num]
    reduce_mod_char
  · have e : 1095981164658689 - 1 = [2 ^ 33, 7 ^ 1, 11 ^ 1, 1657 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1095981164658689 - 1) / 2 = 547990582329344 from by norm_num]
      have h2 : (3 : ZMod 1095981164658689) ^ 547990582329344 = ((1095981164658688 : ℕ) : ZMod 1095981164658689) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1095981164658689 - 1) / 7 = 156568737808384 from by norm_num]
      have h2 : (3 : ZMod 1095981164658689) ^ 156568737808384 = ((752621836606710 : ℕ) : ZMod 1095981164658689) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1095981164658689 - 1) / 11 = 99634651332608 from by norm_num]
      have h2 : (3 : ZMod 1095981164658689) ^ 99634651332608 = ((113738801662609 : ℕ) : ZMod 1095981164658689) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1095981164658689 - 1) / 1657 = 661424963584 from by norm_num]
      have h2 : (3 : ZMod 1095981164658689) ^ 661424963584 = ((891046064145297 : ℕ) : ZMod 1095981164658689) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 16d prime (t=8)
theorem prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  refine lucas_primality 1238926361552897 (3 : ZMod 1238926361552897) ?_ (fun q hq hd => ?_)
  · rw [show 1238926361552897 - 1 = 1238926361552896 from by norm_num]
    reduce_mod_char
  · have e : 1238926361552897 - 1 = [2 ^ 11, 157 ^ 1, 3853149761 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1238926361552897 - 1) / 2 = 619463180776448 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 619463180776448 = ((1238926361552896 : ℕ) : ZMod 1238926361552897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1238926361552897 - 1) / 157 = 7891250710528 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 7891250710528 = ((196133765836405 : ℕ) : ZMod 1238926361552897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_3853149761).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1238926361552897 - 1) / 3853149761 = 321536 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 321536 = ((437771075092802 : ℕ) : ZMod 1238926361552897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 16d prime (t=29)
theorem prime_2405286912458753 : Nat.Prime 2405286912458753 := by
  refine lucas_primality 2405286912458753 (3 : ZMod 2405286912458753) ?_ (fun q hq hd => ?_)
  · rw [show 2405286912458753 - 1 = 2405286912458752 from by norm_num]
    reduce_mod_char
  · have e : 2405286912458753 - 1 = [2 ^ 31, 7 ^ 1, 53 ^ 1, 3019 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2405286912458753 - 1) / 2 = 1202643456229376 from by norm_num]
      have h2 : (3 : ZMod 2405286912458753) ^ 1202643456229376 = ((2405286912458752 : ℕ) : ZMod 2405286912458753) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2405286912458753 - 1) / 7 = 343612416065536 from by norm_num]
      have h2 : (3 : ZMod 2405286912458753) ^ 343612416065536 = ((1913725497003471 : ℕ) : ZMod 2405286912458753) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2405286912458753 - 1) / 53 = 45382771933184 from by norm_num]
      have h2 : (3 : ZMod 2405286912458753) ^ 45382771933184 = ((1997065257430779 : ℕ) : ZMod 2405286912458753) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2405286912458753 - 1) / 3019 = 796716433408 from by norm_num]
      have h2 : (3 : ZMod 2405286912458753) ^ 796716433408 = ((513594600330589 : ℕ) : ZMod 2405286912458753) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 16d prime (t=38)
theorem prime_2917004348489729 : Nat.Prime 2917004348489729 := by
  refine lucas_primality 2917004348489729 (3 : ZMod 2917004348489729) ?_ (fun q hq hd => ?_)
  · rw [show 2917004348489729 - 1 = 2917004348489728 from by norm_num]
    reduce_mod_char
  · have e : 2917004348489729 - 1 = [2 ^ 40, 7 ^ 1, 379 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2917004348489729 - 1) / 2 = 1458502174244864 from by norm_num]
      have h2 : (3 : ZMod 2917004348489729) ^ 1458502174244864 = ((2917004348489728 : ℕ) : ZMod 2917004348489729) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2917004348489729 - 1) / 7 = 416714906927104 from by norm_num]
      have h2 : (3 : ZMod 2917004348489729) ^ 416714906927104 = ((501066036155222 : ℕ) : ZMod 2917004348489729) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2917004348489729 - 1) / 379 = 7696581394432 from by norm_num]
      have h2 : (3 : ZMod 2917004348489729) ^ 7696581394432 = ((1475854226887431 : ℕ) : ZMod 2917004348489729) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 18d prime (factor of 116928085873074369829035993834596371340386703423373313-1)
theorem prime_761145015334071629 : Nat.Prime 761145015334071629 := by
  refine lucas_primality 761145015334071629 (2 : ZMod 761145015334071629) ?_ (fun q hq hd => ?_)
  · rw [show 761145015334071629 - 1 = 761145015334071628 from by norm_num]
    reduce_mod_char
  · have e : 761145015334071629 - 1 = [2 ^ 2, 13 ^ 1, 1439 ^ 1, 3463 ^ 1, 2937316727 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (761145015334071629 - 1) / 2 = 380572507667035814 from by norm_num]
      have h2 : (2 : ZMod 761145015334071629) ^ 380572507667035814 = ((761145015334071628 : ℕ) : ZMod 761145015334071629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (761145015334071629 - 1) / 13 = 58549616564159356 from by norm_num]
      have h2 : (2 : ZMod 761145015334071629) ^ 58549616564159356 = ((338322455532595746 : ℕ) : ZMod 761145015334071629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (761145015334071629 - 1) / 1439 = 528940246931252 from by norm_num]
      have h2 : (2 : ZMod 761145015334071629) ^ 528940246931252 = ((329189789386551514 : ℕ) : ZMod 761145015334071629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (761145015334071629 - 1) / 3463 = 219793536047956 from by norm_num]
      have h2 : (2 : ZMod 761145015334071629) ^ 219793536047956 = ((294223303145502828 : ℕ) : ZMod 761145015334071629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_2937316727).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (761145015334071629 - 1) / 2937316727 = 259129364 from by norm_num]
      have h2 : (2 : ZMod 761145015334071629) ^ 259129364 = ((48063209786497848 : ℕ) : ZMod 761145015334071629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 21d prime (t=37)
theorem prime_701179711390136401921 : Nat.Prime 701179711390136401921 := by
  refine lucas_primality 701179711390136401921 (37 : ZMod 701179711390136401921) ?_ (fun q hq hd => ?_)
  · rw [show 701179711390136401921 - 1 = 701179711390136401920 from by norm_num]
    reduce_mod_char
  · have e : 701179711390136401921 - 1 = [2 ^ 39, 3 ^ 2, 5 ^ 1, 7 ^ 1, 67 ^ 1, 223 ^ 1, 271 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (701179711390136401921 - 1) / 2 = 350589855695068200960 from by norm_num]
      have h2 : (37 : ZMod 701179711390136401921) ^ 350589855695068200960 = ((701179711390136401920 : ℕ) : ZMod 701179711390136401921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (701179711390136401921 - 1) / 3 = 233726570463378800640 from by norm_num]
      have h2 : (37 : ZMod 701179711390136401921) ^ 233726570463378800640 = ((200500914508516700030 : ℕ) : ZMod 701179711390136401921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (701179711390136401921 - 1) / 5 = 140235942278027280384 from by norm_num]
      have h2 : (37 : ZMod 701179711390136401921) ^ 140235942278027280384 = ((4753412749494776899 : ℕ) : ZMod 701179711390136401921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (701179711390136401921 - 1) / 7 = 100168530198590914560 from by norm_num]
      have h2 : (37 : ZMod 701179711390136401921) ^ 100168530198590914560 = ((569851794046179248588 : ℕ) : ZMod 701179711390136401921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (701179711390136401921 - 1) / 67 = 10465368826718453760 from by norm_num]
      have h2 : (37 : ZMod 701179711390136401921) ^ 10465368826718453760 = ((329653817192780855444 : ℕ) : ZMod 701179711390136401921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (701179711390136401921 - 1) / 223 = 3144303638520791040 from by norm_num]
      have h2 : (37 : ZMod 701179711390136401921) ^ 3144303638520791040 = ((554322163265827784325 : ℕ) : ZMod 701179711390136401921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (701179711390136401921 - 1) / 271 = 2587379008819691520 from by norm_num]
      have h2 : (37 : ZMod 701179711390136401921) ^ 2587379008819691520 = ((565213432032801177579 : ℕ) : ZMod 701179711390136401921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 22d prime (t=28)
theorem prime_1766730974551267606529 : Nat.Prime 1766730974551267606529 := by
  refine lucas_primality 1766730974551267606529 (11 : ZMod 1766730974551267606529) ?_ (fun q hq hd => ?_)
  · rw [show 1766730974551267606529 - 1 = 1766730974551267606528 from by norm_num]
    reduce_mod_char
  · have e : 1766730974551267606529 - 1 = [2 ^ 36, 31 ^ 1, 89 ^ 1, 9318347 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1766730974551267606529 - 1) / 2 = 883365487275633803264 from by norm_num]
      have h2 : (11 : ZMod 1766730974551267606529) ^ 883365487275633803264 = ((1766730974551267606528 : ℕ) : ZMod 1766730974551267606529) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1766730974551267606529 - 1) / 31 = 56991321759718309888 from by norm_num]
      have h2 : (11 : ZMod 1766730974551267606529) ^ 56991321759718309888 = ((1651749584359224991661 : ℕ) : ZMod 1766730974551267606529) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1766730974551267606529 - 1) / 89 = 19850909826418737152 from by norm_num]
      have h2 : (11 : ZMod 1766730974551267606529) ^ 19850909826418737152 = ((1246222380770990744328 : ℕ) : ZMod 1766730974551267606529) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1766730974551267606529 - 1) / 9318347 = 189597036314624 from by norm_num]
      have h2 : (11 : ZMod 1766730974551267606529) ^ 189597036314624 = ((1072103747022876754016 : ℕ) : ZMod 1766730974551267606529) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 22d prime (t=31)
theorem prime_3352259691276003929527 : Nat.Prime 3352259691276003929527 := by
  refine lucas_primality 3352259691276003929527 (3 : ZMod 3352259691276003929527) ?_ (fun q hq hd => ?_)
  · rw [show 3352259691276003929527 - 1 = 3352259691276003929526 from by norm_num]
    reduce_mod_char
  · have e : 3352259691276003929527 - 1 = [2 ^ 1, 3 ^ 1, 7 ^ 1, 127 ^ 1, 991 ^ 1, 628127 ^ 1, 1009632977 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3352259691276003929527 - 1) / 2 = 1676129845638001964763 from by norm_num]
      have h2 : (3 : ZMod 3352259691276003929527) ^ 1676129845638001964763 = ((3352259691276003929526 : ℕ) : ZMod 3352259691276003929527) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3352259691276003929527 - 1) / 3 = 1117419897092001309842 from by norm_num]
      have h2 : (3 : ZMod 3352259691276003929527) ^ 1117419897092001309842 = ((745938595726502505924 : ℕ) : ZMod 3352259691276003929527) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3352259691276003929527 - 1) / 7 = 478894241610857704218 from by norm_num]
      have h2 : (3 : ZMod 3352259691276003929527) ^ 478894241610857704218 = ((2235534603214076250295 : ℕ) : ZMod 3352259691276003929527) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3352259691276003929527 - 1) / 127 = 26395745600598456138 from by norm_num]
      have h2 : (3 : ZMod 3352259691276003929527) ^ 26395745600598456138 = ((2553278141219971301173 : ℕ) : ZMod 3352259691276003929527) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3352259691276003929527 - 1) / 991 = 3382704027523717386 from by norm_num]
      have h2 : (3 : ZMod 3352259691276003929527) ^ 3382704027523717386 = ((2745960697633881156733 : ℕ) : ZMod 3352259691276003929527) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3352259691276003929527 - 1) / 628127 = 5336913858624138 from by norm_num]
      have h2 : (3 : ZMod 3352259691276003929527) ^ 5336913858624138 = ((2538230462553413146783 : ℕ) : ZMod 3352259691276003929527) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1009632977).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3352259691276003929527 - 1) / 1009632977 = 3320275553238 from by norm_num]
      have h2 : (3 : ZMod 3352259691276003929527) ^ 3320275553238 = ((1638811128758156419201 : ℕ) : ZMod 3352259691276003929527) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 22d prime (factor of 116928085873074369829035993834596371340386703423373313-1)
theorem prime_8717008205877092841673 : Nat.Prime 8717008205877092841673 := by
  refine lucas_primality 8717008205877092841673 (10 : ZMod 8717008205877092841673) ?_ (fun q hq hd => ?_)
  · rw [show 8717008205877092841673 - 1 = 8717008205877092841672 from by norm_num]
    reduce_mod_char
  · have e : 8717008205877092841673 - 1 = [2 ^ 3, 3 ^ 2, 188107 ^ 1, 643620696810643 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8717008205877092841673 - 1) / 2 = 4358504102938546420836 from by norm_num]
      have h2 : (10 : ZMod 8717008205877092841673) ^ 4358504102938546420836 = ((8717008205877092841672 : ℕ) : ZMod 8717008205877092841673) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8717008205877092841673 - 1) / 3 = 2905669401959030947224 from by norm_num]
      have h2 : (10 : ZMod 8717008205877092841673) ^ 2905669401959030947224 = ((7343390186032111538464 : ℕ) : ZMod 8717008205877092841673) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8717008205877092841673 - 1) / 188107 = 46340690170366296 from by norm_num]
      have h2 : (10 : ZMod 8717008205877092841673) ^ 46340690170366296 = ((2202464808706072287353 : ℕ) : ZMod 8717008205877092841673) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_643620696810643).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8717008205877092841673 - 1) / 643620696810643 = 13543704 from by norm_num]
      have h2 : (10 : ZMod 8717008205877092841673) ^ 13543704 = ((7313602266967842624858 : ℕ) : ZMod 8717008205877092841673) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 23d prime (t=31)
theorem prime_46931635677864055013377 : Nat.Prime 46931635677864055013377 := by
  refine lucas_primality 46931635677864055013377 (5 : ZMod 46931635677864055013377) ?_ (fun q hq hd => ?_)
  · rw [show 46931635677864055013377 - 1 = 46931635677864055013376 from by norm_num]
    reduce_mod_char
  · have e : 46931635677864055013377 - 1 = [2 ^ 33, 3 ^ 1, 13 ^ 1, 140091319777 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46931635677864055013377 - 1) / 2 = 23465817838932027506688 from by norm_num]
      have h2 : (5 : ZMod 46931635677864055013377) ^ 23465817838932027506688 = ((46931635677864055013376 : ℕ) : ZMod 46931635677864055013377) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46931635677864055013377 - 1) / 3 = 15643878559288018337792 from by norm_num]
      have h2 : (5 : ZMod 46931635677864055013377) ^ 15643878559288018337792 = ((25025981229523946108435 : ℕ) : ZMod 46931635677864055013377) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46931635677864055013377 - 1) / 13 = 3610125821374158077952 from by norm_num]
      have h2 : (5 : ZMod 46931635677864055013377) ^ 3610125821374158077952 = ((6787248248422011556651 : ℕ) : ZMod 46931635677864055013377) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_140091319777).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46931635677864055013377 - 1) / 140091319777 = 335007449088 from by norm_num]
      have h2 : (5 : ZMod 46931635677864055013377) ^ 335007449088 = ((24553789991219906639167 : ℕ) : ZMod 46931635677864055013377) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 35d prime (t=22)
theorem prime_64658705994591851009055774868504577 : Nat.Prime 64658705994591851009055774868504577 := by
  refine lucas_primality 64658705994591851009055774868504577 (3 : ZMod 64658705994591851009055774868504577) ?_ (fun q hq hd => ?_)
  · rw [show 64658705994591851009055774868504577 - 1 = 64658705994591851009055774868504576 from by norm_num]
    reduce_mod_char
  · have e : 64658705994591851009055774868504577 - 1 = [2 ^ 24, 31 ^ 1, 2252461 ^ 1, 1045429261 ^ 1, 52795084261 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (64658705994591851009055774868504577 - 1) / 2 = 32329352997295925504527887434252288 from by norm_num]
      have h2 : (3 : ZMod 64658705994591851009055774868504577) ^ 32329352997295925504527887434252288 = ((64658705994591851009055774868504576 : ℕ) : ZMod 64658705994591851009055774868504577) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (64658705994591851009055774868504577 - 1) / 31 = 2085764709502962935775992737693696 from by norm_num]
      have h2 : (3 : ZMod 64658705994591851009055774868504577) ^ 2085764709502962935775992737693696 = ((27148169837432786940997808126186547 : ℕ) : ZMod 64658705994591851009055774868504577) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (64658705994591851009055774868504577 - 1) / 2252461 = 28705804892778099602637193216 from by norm_num]
      have h2 : (3 : ZMod 64658705994591851009055774868504577) ^ 28705804892778099602637193216 = ((48778662124118120029412524795660816 : ℕ) : ZMod 64658705994591851009055774868504577) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1045429261).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (64658705994591851009055774868504577 - 1) / 1045429261 = 61848953732883750810812416 from by norm_num]
      have h2 : (3 : ZMod 64658705994591851009055774868504577) ^ 61848953732883750810812416 = ((5579996185421350680871962834478292 : ℕ) : ZMod 64658705994591851009055774868504577) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_52795084261).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (64658705994591851009055774868504577 - 1) / 52795084261 = 1224710726380174931132416 from by norm_num]
      have h2 : (3 : ZMod 64658705994591851009055774868504577) ^ 1224710726380174931132416 = ((53743358277992979144433879976849567 : ℕ) : ZMod 64658705994591851009055774868504577) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- 54d prime (t=14)
theorem prime_116928085873074369829035993834596371340386703423373313 : Nat.Prime 116928085873074369829035993834596371340386703423373313 := by
  refine lucas_primality 116928085873074369829035993834596371340386703423373313 (5 : ZMod 116928085873074369829035993834596371340386703423373313) ?_ (fun q hq hd => ?_)
  · rw [show 116928085873074369829035993834596371340386703423373313 - 1 = 116928085873074369829035993834596371340386703423373312 from by norm_num]
    reduce_mod_char
  · have e : 116928085873074369829035993834596371340386703423373313 - 1 = [2 ^ 16, 3 ^ 3, 9959563 ^ 1, 761145015334071629 ^ 1, 8717008205877092841673 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116928085873074369829035993834596371340386703423373313 - 1) / 2 = 58464042936537184914517996917298185670193351711686656 from by norm_num]
      have h2 : (5 : ZMod 116928085873074369829035993834596371340386703423373313) ^ 58464042936537184914517996917298185670193351711686656 = ((116928085873074369829035993834596371340386703423373312 : ℕ) : ZMod 116928085873074369829035993834596371340386703423373313) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116928085873074369829035993834596371340386703423373313 - 1) / 3 = 38976028624358123276345331278198790446795567807791104 from by norm_num]
      have h2 : (5 : ZMod 116928085873074369829035993834596371340386703423373313) ^ 38976028624358123276345331278198790446795567807791104 = ((49067573676489472842253551286141007228252506114172807 : ℕ) : ZMod 116928085873074369829035993834596371340386703423373313) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116928085873074369829035993834596371340386703423373313 - 1) / 9959563 = 11740282768739388447970658334567126222343962624 from by norm_num]
      have h2 : (5 : ZMod 116928085873074369829035993834596371340386703423373313) ^ 11740282768739388447970658334567126222343962624 = ((42667818912291893027423909550891575419819132189033998 : ℕ) : ZMod 116928085873074369829035993834596371340386703423373313) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_761145015334071629).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116928085873074369829035993834596371340386703423373313 - 1) / 761145015334071629 = 153621298855585163717133222561251328 from by norm_num]
      have h2 : (5 : ZMod 116928085873074369829035993834596371340386703423373313) ^ 153621298855585163717133222561251328 = ((113675781698961535315298001192578299458232658608361774 : ℕ) : ZMod 116928085873074369829035993834596371340386703423373313) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_8717008205877092841673).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116928085873074369829035993834596371340386703423373313 - 1) / 8717008205877092841673 = 13413786371594821026416520658944 from by norm_num]
      have h2 : (5 : ZMod 116928085873074369829035993834596371340386703423373313) ^ 13413786371594821026416520658944 = ((88896328563985109771361010271091762988159944350705466 : ℕ) : ZMod 116928085873074369829035993834596371340386703423373313) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- Kernel-3 unitary-perfect balance extractor for Fermat-factor kills.
theorem kill_balance_of_only_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (2 ^ padicValNat 2 n + 1) * (1 + 3 ^ n.factorization 3) * ∏ p ∈ P, (p + 1) =
        2 ^ (padicValNat 2 n + 1) * 3 ^ n.factorization 3 * ∏ p ∈ P, p := by
  have h3n := (dvd_pow_self 3 two_ne_zero).trans ((hS 3).mpr rfl).2.2
  have h3mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn.2.ne'⟩
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hm h2 h3
    have hp := Nat.prime_of_mem_primeFactors hm
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)
    by_contra hne
    exact h3 ((hS r).mp ⟨hp, h2, (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3mem (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact ⟨_, hP, E⟩

-- t = 8 (2^8 = 256): FIVE chain 1238926361552897 -> 206487726925483 -> 11621 -> 149
theorem kill_t8 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (8 + 1)) ≠ 2 ^ 8 := by
  intro hm
  have h1 : 2 ^ (2 ^ 8) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 1238926361552897 ∣ 2 ^ (2 ^ 8) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 8 = 256 from by norm_num]
    reduce_mod_char
  obtain ⟨P, hP, E⟩ := kill_balance_of_only_three hn hS
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, _, _, _, _, _, S8⟩ := facts hP hK E
  have g1238926361552897 : 1238926361552897 ∈ P :=
    S2 1238926361552897 prime_1238926361552897 (by norm_num) (hnz (by norm_num)) (hdvd.trans h1)
  have g206487726925483 : 206487726925483 ∈ P :=
    S1 206487726925483 prime_206487726925483 (by norm_num) (hnz (by norm_num)) 1238926361552897 g1238926361552897 (by norm_num)
  have g11621 : 11621 ∈ P :=
    S1 11621 (by norm_num) (by norm_num) (hnz (by norm_num)) 206487726925483 g206487726925483 (by norm_num)
  have g149 : 149 ∈ P :=
    S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 11621 g11621 (by norm_num)
  have hd5 : 5 ∣ 1 + 3 ^ n.factorization 3 :=
    (show 5 ∣ 1 + 3 ^ 2 from by decide).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) he)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) hd5 149 g149 (by norm_num)

-- t = 9 (2^9 = 512): FIVE chain 2424833 -> 1259
theorem kill_t9 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (9 + 1)) ≠ 2 ^ 9 := by
  intro hm
  have h1 : 2 ^ (2 ^ 9) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 2424833 ∣ 2 ^ (2 ^ 9) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 9 = 512 from by norm_num]
    reduce_mod_char
  obtain ⟨P, hP, E⟩ := kill_balance_of_only_three hn hS
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, _, _, _, _, _, S8⟩ := facts hP hK E
  have g2424833 : 2424833 ∈ P :=
    S2 2424833 (by norm_num) (by norm_num) (hnz (by norm_num)) (hdvd.trans h1)
  have g1259 : 1259 ∈ P :=
    S1 1259 (by norm_num) (by norm_num) (hnz (by norm_num)) 2424833 g2424833 (by norm_num)
  have hd5 : 5 ∣ 1 + 3 ^ n.factorization 3 :=
    (show 5 ∣ 1 + 3 ^ 2 from by decide).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) he)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) hd5 1259 g1259 (by norm_num)

-- t = 10 (2^10 = 1024): FIVE chain 45592577 -> 36709
theorem kill_t10 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (10 + 1)) ≠ 2 ^ 10 := by
  intro hm
  have h1 : 2 ^ (2 ^ 10) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 45592577 ∣ 2 ^ (2 ^ 10) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 10 = 1024 from by norm_num]
    reduce_mod_char
  obtain ⟨P, hP, E⟩ := kill_balance_of_only_three hn hS
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, _, _, _, _, _, S8⟩ := facts hP hK E
  have g45592577 : 45592577 ∈ P :=
    S2 45592577 prime_45592577 (by norm_num) (hnz (by norm_num)) (hdvd.trans h1)
  have g36709 : 36709 ∈ P :=
    S1 36709 (by norm_num) (by norm_num) (hnz (by norm_num)) 45592577 g45592577 (by norm_num)
  have hd5 : 5 ∣ 1 + 3 ^ n.factorization 3 :=
    (show 5 ∣ 1 + 3 ^ 2 from by decide).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) he)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) hd5 36709 g36709 (by norm_num)

-- t = 11 (2^11 = 2048): FIVE chain 319489
theorem kill_t11 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (11 + 1)) ≠ 2 ^ 11 := by
  intro hm
  have h1 : 2 ^ (2 ^ 11) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 319489 ∣ 2 ^ (2 ^ 11) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 11 = 2048 from by norm_num]
    reduce_mod_char
  have h2 : 319489 ∣ 1 + 2 ^ padicValNat 2 n := by
    rw [add_comm]
    exact hdvd.trans h1
  exact (avoid_four hn hS he (by norm_num) (by norm_num)).2 h2

-- t = 12 (2^12 = 4096): FIVE chain 114689
theorem kill_t12 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (12 + 1)) ≠ 2 ^ 12 := by
  intro hm
  have h1 : 2 ^ (2 ^ 12) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 114689 ∣ 2 ^ (2 ^ 12) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 12 = 4096 from by norm_num]
    reduce_mod_char
  have h2 : 114689 ∣ 1 + 2 ^ padicValNat 2 n := by
    rw [add_comm]
    exact hdvd.trans h1
  exact (avoid_four hn hS he (by norm_num) (by norm_num)).2 h2

-- t = 13 (2^13 = 8192): FIVE chain 2710954639361 -> 59
theorem kill_t13 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (13 + 1)) ≠ 2 ^ 13 := by
  intro hm
  have h1 : 2 ^ (2 ^ 13) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 2710954639361 ∣ 2 ^ (2 ^ 13) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 13 = 8192 from by norm_num]
    reduce_mod_char
  obtain ⟨P, hP, E⟩ := kill_balance_of_only_three hn hS
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, _, _, _, _, _, S8⟩ := facts hP hK E
  have g2710954639361 : 2710954639361 ∈ P :=
    S2 2710954639361 prime_2710954639361 (by norm_num) (hnz (by norm_num)) (hdvd.trans h1)
  have g59 : 59 ∈ P :=
    S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 2710954639361 g2710954639361 (by norm_num)
  have hd5 : 5 ∣ 1 + 3 ^ n.factorization 3 :=
    (show 5 ∣ 1 + 3 ^ 2 from by decide).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) he)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) hd5 59 g59 (by norm_num)

-- t = 14 (2^14 = 16384): FIVE chain 116928085873074369829035993834596371340386703423373313 -> 9661881871 -> 603867617 -> 2551 -> 29
theorem kill_t14 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (14 + 1)) ≠ 2 ^ 14 := by
  intro hm
  have h1 : 2 ^ (2 ^ 14) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 116928085873074369829035993834596371340386703423373313 ∣ 2 ^ (2 ^ 14) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 14 = 16384 from by norm_num]
    reduce_mod_char
  obtain ⟨P, hP, E⟩ := kill_balance_of_only_three hn hS
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, _, _, _, _, _, S8⟩ := facts hP hK E
  have g116928085873074369829035993834596371340386703423373313 : 116928085873074369829035993834596371340386703423373313 ∈ P :=
    S2 116928085873074369829035993834596371340386703423373313 prime_116928085873074369829035993834596371340386703423373313 (by norm_num) (hnz (by norm_num)) (hdvd.trans h1)
  have g9661881871 : 9661881871 ∈ P :=
    S1 9661881871 prime_9661881871 (by norm_num) (hnz (by norm_num)) 116928085873074369829035993834596371340386703423373313 g116928085873074369829035993834596371340386703423373313 (by norm_num)
  have g603867617 : 603867617 ∈ P :=
    S1 603867617 prime_603867617 (by norm_num) (hnz (by norm_num)) 9661881871 g9661881871 (by norm_num)
  have g2551 : 2551 ∈ P :=
    S1 2551 (by norm_num) (by norm_num) (hnz (by norm_num)) 603867617 g603867617 (by norm_num)
  have g29 : 29 ∈ P :=
    S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 2551 g2551 (by norm_num)
  have hd5 : 5 ∣ 1 + 3 ^ n.factorization 3 :=
    (show 5 ∣ 1 + 3 ^ 2 from by decide).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) he)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) hd5 29 g29 (by norm_num)

-- t = 15 (2^15 = 32768): FIVE chain 1214251009
theorem kill_t15 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (15 + 1)) ≠ 2 ^ 15 := by
  intro hm
  have h1 : 2 ^ (2 ^ 15) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 1214251009 ∣ 2 ^ (2 ^ 15) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 15 = 32768 from by norm_num]
    reduce_mod_char
  have h2 : 1214251009 ∣ 1 + 2 ^ padicValNat 2 n := by
    rw [add_comm]
    exact hdvd.trans h1
  exact (avoid_four hn hS he prime_1214251009 (by norm_num)).2 h2

-- t = 16 (2^16 = 65536): FIVE chain 825753601 -> 113 -> 19
theorem kill_t16 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (16 + 1)) ≠ 2 ^ 16 := by
  intro hm
  have h1 : 2 ^ (2 ^ 16) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 825753601 ∣ 2 ^ (2 ^ 16) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 16 = 65536 from by norm_num]
    reduce_mod_char
  obtain ⟨P, hP, E⟩ := kill_balance_of_only_three hn hS
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, _, _, _, _, _, S8⟩ := facts hP hK E
  have g825753601 : 825753601 ∈ P :=
    S2 825753601 prime_825753601 (by norm_num) (hnz (by norm_num)) (hdvd.trans h1)
  have g113 : 113 ∈ P :=
    S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 825753601 g825753601 (by norm_num)
  have g19 : 19 ∈ P :=
    S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 (by norm_num)
  have hd5 : 5 ∣ 1 + 3 ^ n.factorization 3 :=
    (show 5 ∣ 1 + 3 ^ 2 from by decide).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) he)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) hd5 19 g19 (by norm_num)

-- t = 17 (2^17 = 131072): FIVE chain 31065037602817 -> 231828638827 -> 79
theorem kill_t17 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (17 + 1)) ≠ 2 ^ 17 := by
  intro hm
  have h1 : 2 ^ (2 ^ 17) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 31065037602817 ∣ 2 ^ (2 ^ 17) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 17 = 131072 from by norm_num]
    reduce_mod_char
  obtain ⟨P, hP, E⟩ := kill_balance_of_only_three hn hS
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, _, _, _, _, _, S8⟩ := facts hP hK E
  have g31065037602817 : 31065037602817 ∈ P :=
    S2 31065037602817 prime_31065037602817 (by norm_num) (hnz (by norm_num)) (hdvd.trans h1)
  have g231828638827 : 231828638827 ∈ P :=
    S1 231828638827 prime_231828638827 (by norm_num) (hnz (by norm_num)) 31065037602817 g31065037602817 (by norm_num)
  have g79 : 79 ∈ P :=
    S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 231828638827 g231828638827 (by norm_num)
  have hd5 : 5 ∣ 1 + 3 ^ n.factorization 3 :=
    (show 5 ∣ 1 + 3 ^ 2 from by decide).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) he)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) hd5 79 g79 (by norm_num)

-- t = 18 (2^18 = 262144): FIVE chain 13631489
theorem kill_t18 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (18 + 1)) ≠ 2 ^ 18 := by
  intro hm
  have h1 : 2 ^ (2 ^ 18) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 13631489 ∣ 2 ^ (2 ^ 18) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 18 = 262144 from by norm_num]
    reduce_mod_char
  have h2 : 13631489 ∣ 1 + 2 ^ padicValNat 2 n := by
    rw [add_comm]
    exact hdvd.trans h1
  exact (avoid_four hn hS he prime_13631489 (by norm_num)).2 h2

-- t = 19 (2^19 = 524288): FIVE chain 70525124609
theorem kill_t19 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (19 + 1)) ≠ 2 ^ 19 := by
  intro hm
  have h1 : 2 ^ (2 ^ 19) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 70525124609 ∣ 2 ^ (2 ^ 19) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 19 = 524288 from by norm_num]
    reduce_mod_char
  have h2 : 70525124609 ∣ 1 + 2 ^ padicValNat 2 n := by
    rw [add_comm]
    exact hdvd.trans h1
  exact (avoid_four hn hS he prime_70525124609 (by norm_num)).2 h2

-- t = 21 (2^21 = 2097152): FIVE chain 4485296422913 -> 877 -> 439
theorem kill_t21 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (21 + 1)) ≠ 2 ^ 21 := by
  intro hm
  have h1 : 2 ^ (2 ^ 21) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 4485296422913 ∣ 2 ^ (2 ^ 21) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 21 = 2097152 from by norm_num]
    reduce_mod_char
  obtain ⟨P, hP, E⟩ := kill_balance_of_only_three hn hS
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, _, _, _, _, _, S8⟩ := facts hP hK E
  have g4485296422913 : 4485296422913 ∈ P :=
    S2 4485296422913 prime_4485296422913 (by norm_num) (hnz (by norm_num)) (hdvd.trans h1)
  have g877 : 877 ∈ P :=
    S1 877 (by norm_num) (by norm_num) (hnz (by norm_num)) 4485296422913 g4485296422913 (by norm_num)
  have g439 : 439 ∈ P :=
    S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 877 g877 (by norm_num)
  have hd5 : 5 ∣ 1 + 3 ^ n.factorization 3 :=
    (show 5 ∣ 1 + 3 ^ 2 from by decide).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) he)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) hd5 439 g439 (by norm_num)

-- t = 22 (2^22 = 4194304): FIVE chain 64658705994591851009055774868504577 -> 227 -> 19
theorem kill_t22 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (22 + 1)) ≠ 2 ^ 22 := by
  intro hm
  have h1 : 2 ^ (2 ^ 22) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 64658705994591851009055774868504577 ∣ 2 ^ (2 ^ 22) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 22 = 4194304 from by norm_num]
    reduce_mod_char
  obtain ⟨P, hP, E⟩ := kill_balance_of_only_three hn hS
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, _, _, _, _, _, S8⟩ := facts hP hK E
  have g64658705994591851009055774868504577 : 64658705994591851009055774868504577 ∈ P :=
    S2 64658705994591851009055774868504577 prime_64658705994591851009055774868504577 (by norm_num) (hnz (by norm_num)) (hdvd.trans h1)
  have g227 : 227 ∈ P :=
    S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 64658705994591851009055774868504577 g64658705994591851009055774868504577 (by norm_num)
  have g19 : 19 ∈ P :=
    S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 227 g227 (by norm_num)
  have hd5 : 5 ∣ 1 + 3 ^ n.factorization 3 :=
    (show 5 ∣ 1 + 3 ^ 2 from by decide).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) he)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) hd5 19 g19 (by norm_num)

-- t = 23 (2^23 = 8388608): FIVE chain 167772161 -> 27962027 -> 7541 -> 419
theorem kill_t23 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (23 + 1)) ≠ 2 ^ 23 := by
  intro hm
  have h1 : 2 ^ (2 ^ 23) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 167772161 ∣ 2 ^ (2 ^ 23) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 23 = 8388608 from by norm_num]
    reduce_mod_char
  obtain ⟨P, hP, E⟩ := kill_balance_of_only_three hn hS
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, _, _, _, _, _, S8⟩ := facts hP hK E
  have g167772161 : 167772161 ∈ P :=
    S2 167772161 prime_167772161 (by norm_num) (hnz (by norm_num)) (hdvd.trans h1)
  have g27962027 : 27962027 ∈ P :=
    S1 27962027 prime_27962027 (by norm_num) (hnz (by norm_num)) 167772161 g167772161 (by norm_num)
  have g7541 : 7541 ∈ P :=
    S1 7541 (by norm_num) (by norm_num) (hnz (by norm_num)) 27962027 g27962027 (by norm_num)
  have g419 : 419 ∈ P :=
    S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 7541 g7541 (by norm_num)
  have hd5 : 5 ∣ 1 + 3 ^ n.factorization 3 :=
    (show 5 ∣ 1 + 3 ^ 2 from by decide).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) he)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) hd5 419 g419 (by norm_num)

-- t = 25 (2^25 = 33554432): FIVE chain 25991531462657 -> 165883 -> 113 -> 19
theorem kill_t25 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (25 + 1)) ≠ 2 ^ 25 := by
  intro hm
  have h1 : 2 ^ (2 ^ 25) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 25991531462657 ∣ 2 ^ (2 ^ 25) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 25 = 33554432 from by norm_num]
    reduce_mod_char
  obtain ⟨P, hP, E⟩ := kill_balance_of_only_three hn hS
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, _, _, _, _, _, S8⟩ := facts hP hK E
  have g25991531462657 : 25991531462657 ∈ P :=
    S2 25991531462657 prime_25991531462657 (by norm_num) (hnz (by norm_num)) (hdvd.trans h1)
  have g165883 : 165883 ∈ P :=
    S1 165883 (by norm_num) (by norm_num) (hnz (by norm_num)) 25991531462657 g25991531462657 (by norm_num)
  have g113 : 113 ∈ P :=
    S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 165883 g165883 (by norm_num)
  have g19 : 19 ∈ P :=
    S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 (by norm_num)
  have hd5 : 5 ∣ 1 + 3 ^ n.factorization 3 :=
    (show 5 ∣ 1 + 3 ^ 2 from by decide).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) he)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) hd5 19 g19 (by norm_num)

-- t = 26 (2^26 = 67108864): FIVE chain 76861124116481 -> 12810187352747 -> 37 -> 19
theorem kill_t26 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (26 + 1)) ≠ 2 ^ 26 := by
  intro hm
  have h1 : 2 ^ (2 ^ 26) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 76861124116481 ∣ 2 ^ (2 ^ 26) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 26 = 67108864 from by norm_num]
    reduce_mod_char
  obtain ⟨P, hP, E⟩ := kill_balance_of_only_three hn hS
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, _, _, _, _, _, S8⟩ := facts hP hK E
  have g76861124116481 : 76861124116481 ∈ P :=
    S2 76861124116481 prime_76861124116481 (by norm_num) (hnz (by norm_num)) (hdvd.trans h1)
  have g12810187352747 : 12810187352747 ∈ P :=
    S1 12810187352747 prime_12810187352747 (by norm_num) (hnz (by norm_num)) 76861124116481 g76861124116481 (by norm_num)
  have g37 : 37 ∈ P :=
    S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 12810187352747 g12810187352747 (by norm_num)
  have g19 : 19 ∈ P :=
    S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
  have hd5 : 5 ∣ 1 + 3 ^ n.factorization 3 :=
    (show 5 ∣ 1 + 3 ^ 2 from by decide).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) he)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) hd5 19 g19 (by norm_num)

-- t = 27 (2^27 = 134217728): FIVE chain 151413703311361 -> 179
theorem kill_t27 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (27 + 1)) ≠ 2 ^ 27 := by
  intro hm
  have h1 : 2 ^ (2 ^ 27) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 151413703311361 ∣ 2 ^ (2 ^ 27) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 27 = 134217728 from by norm_num]
    reduce_mod_char
  obtain ⟨P, hP, E⟩ := kill_balance_of_only_three hn hS
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, _, _, _, _, _, S8⟩ := facts hP hK E
  have g151413703311361 : 151413703311361 ∈ P :=
    S2 151413703311361 prime_151413703311361 (by norm_num) (hnz (by norm_num)) (hdvd.trans h1)
  have g179 : 179 ∈ P :=
    S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 151413703311361 g151413703311361 (by norm_num)
  have hd5 : 5 ∣ 1 + 3 ^ n.factorization 3 :=
    (show 5 ∣ 1 + 3 ^ 2 from by decide).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) he)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) hd5 179 g179 (by norm_num)

-- t = 28 (2^28 = 268435456): FIVE chain 1766730974551267606529
theorem kill_t28 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (28 + 1)) ≠ 2 ^ 28 := by
  intro hm
  have h1 : 2 ^ (2 ^ 28) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 1766730974551267606529 ∣ 2 ^ (2 ^ 28) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 28 = 268435456 from by norm_num]
    reduce_mod_char
  have h2 : 1766730974551267606529 ∣ 1 + 2 ^ padicValNat 2 n := by
    rw [add_comm]
    exact hdvd.trans h1
  exact (avoid_four hn hS he prime_1766730974551267606529 (by norm_num)).2 h2

-- t = 29 (2^29 = 536870912): FIVE chain 2405286912458753 -> 133627050692153 -> 199
theorem kill_t29 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (29 + 1)) ≠ 2 ^ 29 := by
  intro hm
  have h1 : 2 ^ (2 ^ 29) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 2405286912458753 ∣ 2 ^ (2 ^ 29) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 29 = 536870912 from by norm_num]
    reduce_mod_char
  obtain ⟨P, hP, E⟩ := kill_balance_of_only_three hn hS
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, _, _, _, _, _, S8⟩ := facts hP hK E
  have g2405286912458753 : 2405286912458753 ∈ P :=
    S2 2405286912458753 prime_2405286912458753 (by norm_num) (hnz (by norm_num)) (hdvd.trans h1)
  have g133627050692153 : 133627050692153 ∈ P :=
    S1 133627050692153 prime_133627050692153 (by norm_num) (hnz (by norm_num)) 2405286912458753 g2405286912458753 (by norm_num)
  have g199 : 199 ∈ P :=
    S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 133627050692153 g133627050692153 (by norm_num)
  have hd5 : 5 ∣ 1 + 3 ^ n.factorization 3 :=
    (show 5 ∣ 1 + 3 ^ 2 from by decide).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) he)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) hd5 199 g199 (by norm_num)

-- t = 30 (2^30 = 1073741824): FIVE chain 1095981164658689
theorem kill_t30 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (30 + 1)) ≠ 2 ^ 30 := by
  intro hm
  have h1 : 2 ^ (2 ^ 30) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 1095981164658689 ∣ 2 ^ (2 ^ 30) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 30 = 1073741824 from by norm_num]
    reduce_mod_char
  have h2 : 1095981164658689 ∣ 1 + 2 ^ padicValNat 2 n := by
    rw [add_comm]
    exact hdvd.trans h1
  exact (avoid_four hn hS he prime_1095981164658689 (by norm_num)).2 h2

-- t = 31 (2^31 = 2147483648): DOUBLE collision at 7 (46931635677864055013377 -> 3352259691276003929527 -> 41 -> 7 ; 46931635677864055013377 -> 7)
theorem kill_t31 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (31 + 1)) ≠ 2 ^ 31 := by
  intro hm
  have h1 : 2 ^ (2 ^ 31) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 46931635677864055013377 ∣ 2 ^ (2 ^ 31) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 31 = 2147483648 from by norm_num]
    reduce_mod_char
  obtain ⟨P, hP, E⟩ := kill_balance_of_only_three hn hS
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have _ := he
  obtain ⟨S1, S2, S3, _, _, _, _, _⟩ := facts hP hK E
  have g46931635677864055013377 : 46931635677864055013377 ∈ P :=
    S2 46931635677864055013377 prime_46931635677864055013377 (by norm_num) (hnz (by norm_num)) (hdvd.trans h1)
  have g3352259691276003929527 : 3352259691276003929527 ∈ P :=
    S1 3352259691276003929527 prime_3352259691276003929527 (by norm_num) (hnz (by norm_num)) 46931635677864055013377 g46931635677864055013377 (by norm_num)
  have g41 : 41 ∈ P :=
    S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 3352259691276003929527 g3352259691276003929527 (by norm_num)
  have hcol : 41 = 46931635677864055013377 :=
    S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 46931635677864055013377 g46931635677864055013377 (by norm_num) (by norm_num)
  norm_num at hcol

-- t = 32 (2^32 = 4294967296): FIVE chain 25409026523137 -> 12704513261569
theorem kill_t32 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (32 + 1)) ≠ 2 ^ 32 := by
  intro hm
  have h1 : 2 ^ (2 ^ 32) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 25409026523137 ∣ 2 ^ (2 ^ 32) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 32 = 4294967296 from by norm_num]
    reduce_mod_char
  obtain ⟨P, hP, E⟩ := kill_balance_of_only_three hn hS
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, _, _, _, _, _, S8⟩ := facts hP hK E
  have g25409026523137 : 25409026523137 ∈ P :=
    S2 25409026523137 prime_25409026523137 (by norm_num) (hnz (by norm_num)) (hdvd.trans h1)
  have g12704513261569 : 12704513261569 ∈ P :=
    S1 12704513261569 prime_12704513261569 (by norm_num) (hnz (by norm_num)) 25409026523137 g25409026523137 (by norm_num)
  have hd5 : 5 ∣ 1 + 3 ^ n.factorization 3 :=
    (show 5 ∣ 1 + 3 ^ 2 from by decide).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) he)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) hd5 12704513261569 g12704513261569 (by norm_num)

-- t = 36 (2^36 = 68719476736): DOUBLE collision at 7 (2748779069441 -> 1847 -> 7 ; 2748779069441 -> 7)
theorem kill_t36 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (36 + 1)) ≠ 2 ^ 36 := by
  intro hm
  have h1 : 2 ^ (2 ^ 36) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 2748779069441 ∣ 2 ^ (2 ^ 36) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 36 = 68719476736 from by norm_num]
    reduce_mod_char
  obtain ⟨P, hP, E⟩ := kill_balance_of_only_three hn hS
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have _ := he
  obtain ⟨S1, S2, S3, _, _, _, _, _⟩ := facts hP hK E
  have g2748779069441 : 2748779069441 ∈ P :=
    S2 2748779069441 prime_2748779069441 (by norm_num) (hnz (by norm_num)) (hdvd.trans h1)
  have g1847 : 1847 ∈ P :=
    S1 1847 (by norm_num) (by norm_num) (hnz (by norm_num)) 2748779069441 g2748779069441 (by norm_num)
  have hcol : 1847 = 2748779069441 :=
    S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1847 g1847 2748779069441 g2748779069441 (by norm_num) (by norm_num)
  norm_num at hcol

-- t = 37 (2^37 = 137438953472): FIVE chain 701179711390136401921 -> 96097 -> 48049
theorem kill_t37 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (37 + 1)) ≠ 2 ^ 37 := by
  intro hm
  have h1 : 2 ^ (2 ^ 37) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 701179711390136401921 ∣ 2 ^ (2 ^ 37) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 37 = 137438953472 from by norm_num]
    reduce_mod_char
  obtain ⟨P, hP, E⟩ := kill_balance_of_only_three hn hS
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, _, _, _, _, _, S8⟩ := facts hP hK E
  have g701179711390136401921 : 701179711390136401921 ∈ P :=
    S2 701179711390136401921 prime_701179711390136401921 (by norm_num) (hnz (by norm_num)) (hdvd.trans h1)
  have g96097 : 96097 ∈ P :=
    S1 96097 (by norm_num) (by norm_num) (hnz (by norm_num)) 701179711390136401921 g701179711390136401921 (by norm_num)
  have g48049 : 48049 ∈ P :=
    S1 48049 (by norm_num) (by norm_num) (hnz (by norm_num)) 96097 g96097 (by norm_num)
  have hd5 : 5 ∣ 1 + 3 ^ n.factorization 3 :=
    (show 5 ∣ 1 + 3 ^ 2 from by decide).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) he)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) hd5 48049 g48049 (by norm_num)

-- t = 38 (2^38 = 274877906944): FIVE chain 2917004348489729
theorem kill_t38 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (38 + 1)) ≠ 2 ^ 38 := by
  intro hm
  have h1 : 2 ^ (2 ^ 38) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 2917004348489729 ∣ 2 ^ (2 ^ 38) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 38 = 274877906944 from by norm_num]
    reduce_mod_char
  have h2 : 2917004348489729 ∣ 1 + 2 ^ padicValNat 2 n := by
    rw [add_comm]
    exact hdvd.trans h1
  exact (avoid_four hn hS he prime_2917004348489729 (by norm_num)).2 h2

-- t = 39 (2^39 = 549755813888): DOUBLE collision at 11 (46179488366593 -> 263 -> 11 ; 46179488366593 -> 11)
theorem kill_t39 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % (2 ^ (39 + 1)) ≠ 2 ^ 39 := by
  intro hm
  have h1 : 2 ^ (2 ^ 39) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hm)
  have hdvd : 46179488366593 ∣ 2 ^ (2 ^ 39) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 ^ 39 = 549755813888 from by norm_num]
    reduce_mod_char
  obtain ⟨P, hP, E⟩ := kill_balance_of_only_three hn hS
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have _ := he
  obtain ⟨S1, S2, S3, _, _, _, _, _⟩ := facts hP hK E
  have g46179488366593 : 46179488366593 ∈ P :=
    S2 46179488366593 prime_46179488366593 (by norm_num) (hnz (by norm_num)) (hdvd.trans h1)
  have g263 : 263 ∈ P :=
    S1 263 (by norm_num) (by norm_num) (hnz (by norm_num)) 46179488366593 g46179488366593 (by norm_num)
  have hcol : 263 = 46179488366593 :=
    S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 263 g263 46179488366593 g46179488366593 (by norm_num) (by norm_num)
  norm_num at hcol

/-- Extract the kernel-3 unitary-perfect balance equation with `padicValNat 2 n`. -/
theorem balance_of_only_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (2 ^ padicValNat 2 n + 1) * (1 + 3 ^ n.factorization 3) * ∏ p ∈ P, (p + 1) =
        2 ^ (padicValNat 2 n + 1) * 3 ^ n.factorization 3 * ∏ p ∈ P, p := by
  have h3n := (dvd_pow_self 3 two_ne_zero).trans ((hS 3).mpr rfl).2.2
  have h3mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn.2.ne'⟩
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hm h2 h3
    have hp := Nat.prime_of_mem_primeFactors hm
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)
    by_contra hne
    exact h3 ((hS r).mp ⟨hp, h2, (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3mem (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact ⟨_, hP, E⟩

/-- General binary-exponent order sieve from a prime `r ≡ 4 (mod 5)` dividing `2^k + 1`. -/
theorem general_order_sieve {n r k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2)
    (hr : r.Prime) (hr5 : r % 5 = 4) (hpow : r ∣ 2 ^ k + 1) :
    padicValNat 2 n % (2 * k) ≠ k := by
  intro hm
  have h1 : 2 ^ k + 1 ∣ 2 ^ padicValNat 2 n + 1 := two_pow_add_one_dvd_of_odd_mul hm
  have h2 : r ∣ 1 + 2 ^ padicValNat 2 n := by
    rw [add_comm]
    exact hpow.trans h1
  exact (avoid_four hn hS he hr hr5).2 h2

/-- Gauss (1828) quartic reciprocity criterion for 2:
if `r` is prime, `y` is odd, and `r = x^2 + 16*y^2`, then `r ∣ 2^((r-1)/4) + 1`. -/
theorem quartic_two_neg_one {r x y : ℕ} (hr : r.Prime) (hy : Odd y)
    (hxy : r = x ^ 2 + 16 * y ^ 2) :
    r ∣ 2 ^ ((r - 1) / 4) + 1 := by
  have hy_mod : y % 2 = 1 := Nat.odd_iff.mp hy
  have hy_pos : 1 ≤ y := by omega
  have hr16 : 16 ≤ r := by nlinarith
  have hr_ne2 : r ≠ 2 := by omega
  have hr_odd : Odd r := hr.odd_of_ne_two hr_ne2
  have hr_mod2 : r % 2 = 1 := Nat.odd_iff.mp hr_odd
  have hx_mod2 : x % 2 = 1 := by
    by_contra h
    have hx0 : x % 2 = 0 := by omega
    have hx20 : x ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, hx0]
    omega
  have hx_odd : Odd x := Nat.odd_iff.mpr hx_mod2
  have hx_pos : 1 ≤ x := by omega
  have hx2_mod8 : x ^ 2 % 8 = 1 := by
    obtain ⟨q, rfl⟩ := hx_odd
    have : (2 * q + 1) ^ 2 = 4 * (q * (q + 1)) + 1 := by ring
    have hev : 2 ∣ q * (q + 1) := Nat.even_mul_succ_self q |>.two_dvd
    obtain ⟨t, ht⟩ := hev
    omega
  have hr_mod8 : r % 8 = 1 := by omega
  have hr_mod4 : r % 4 = 1 := by omega
  set b : ℕ := 4 * y with hb_def
  have hrb : r = x ^ 2 + b ^ 2 := by rw [hb_def, hxy]; ring
  have hb_pos : 0 < b := by omega
  have hb_lt : b < r := by nlinarith
  have hcop_xy : Nat.Coprime x y := by
    refine Nat.coprime_of_dvd fun p hp hpx hpy => ?_
    have hpr2 : p ^ 2 ∣ r := by
      rw [hxy]
      exact dvd_add (pow_dvd_pow_of_dvd hpx 2) ((pow_dvd_pow_of_dvd hpy 2).mul_left 16)
    have hpr : p ∣ r := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hpr2
    have hpeq : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp hpr
    subst hpeq
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hr.pos hpr2
    have hp2 : 2 ≤ p := hr.two_le
    nlinarith
  have hcop_xb : Nat.Coprime x b := by
    rw [hb_def]
    have hcop4 : Nat.Coprime x 4 := by
      have h2 : Nat.Coprime x 2 := Nat.coprime_two_right.mpr hx_odd
      simpa using h2.pow_right 2
    exact hcop4.mul_right hcop_xy
  have hxb_odd : Odd (x + b) := by
    rw [Nat.odd_iff]; omega
  have hcop_sub_add : Int.gcd ((x : ℤ) - (b : ℤ)) (x + b) = 1 := by
    rw [Int.gcd_eq_natAbs]
    refine Nat.coprime_of_dvd fun p hp hp1 hp2 => ?_
    have hp1z : (p : ℤ) ∣ (x : ℤ) - (b : ℤ) :=
      Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hp1)
    have hp2z : (p : ℤ) ∣ (x : ℤ) + (b : ℤ) := by
      exact_mod_cast hp2
    have h2x : (p : ℤ) ∣ 2 * (x : ℤ) := by
      have h := dvd_add hp2z hp1z
      simpa [two_mul] using h
    have h2b : (p : ℤ) ∣ 2 * (b : ℤ) := by
      have h := dvd_sub hp2z hp1z
      have heq : (x : ℤ) + (b : ℤ) - ((x : ℤ) - (b : ℤ)) = 2 * (b : ℤ) := by ring
      rwa [heq] at h
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      have : (x + b) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hp2
      omega
    have hcop2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp_ne2
    have hpx : p ∣ x := hcop2.dvd_of_dvd_mul_left (by exact_mod_cast h2x)
    have hpb : p ∣ b := hcop2.dvd_of_dvd_mul_left (by exact_mod_cast h2b)
    exact hp.not_dvd_one (hcop_xb.gcd_eq_one ▸ Nat.dvd_gcd hpx hpb)
  let : Fact r.Prime := ⟨hr⟩
  have hb0 : (b : ZMod r) ≠ 0 := by
    intro h
    have hd : r ∣ b := (ZMod.natCast_eq_zero_iff b r).mp h
    have hle : r ≤ b := Nat.le_of_dvd hb_pos hd
    omega
  set m : ℕ := (r - 1) / 8 with hm_def
  have hrm : r - 1 = 8 * m := by omega
  have h2m : (r - 1) / 4 = 2 * m := by omega
  have h4m : r / 2 = 4 * m := by omega
  set i : ZMod r := (x : ZMod r) * (b : ZMod r)⁻¹ with hi_def
  have hx2b2 : (x : ZMod r) ^ 2 + (b : ZMod r) ^ 2 = 0 := by
    have h : ((x ^ 2 + b ^ 2 : ℕ) : ZMod r) = 0 := by
      rw [← hrb]
      exact ZMod.natCast_self r
    push_cast at h
    exact h
  have hi2 : i ^ 2 = -1 := by
    rw [hi_def, mul_pow, inv_pow]
    have hb2 : (b : ZMod r) ^ 2 ≠ 0 := pow_ne_zero 2 hb0
    apply mul_right_cancel₀ hb2
    calc
      (x : ZMod r) ^ 2 * ((b : ZMod r) ^ 2)⁻¹ * (b : ZMod r) ^ 2
          = (x : ZMod r) ^ 2 := inv_mul_cancel_right₀ hb2 _
      _ = -(b : ZMod r) ^ 2 := eq_neg_of_add_eq_zero_left hx2b2
      _ = -1 * (b : ZMod r) ^ 2 := by ring
  have h2_eq : (1 + i) ^ 2 * (-i) = (2 : ZMod r) := by
    linear_combination -(2 + i) * hi2
  have hpow2 : (2 : ZMod r) ^ (2 * m) = (1 + i) ^ (r / 2) * (-1 : ZMod r) ^ m := by
    rw [← h2_eq, mul_pow, ← pow_mul, show 2 * (2 * m) = r / 2 by omega]
    rw [show (-i) ^ (2 * m) = ((-i) ^ 2) ^ m by rw [pow_mul]]
    rw [show (-i) ^ 2 = -1 by linear_combination hi2]
  have h1i : 1 + i = ((x + b : ℕ) : ZMod r) * (b : ZMod r)⁻¹ := by
    rw [hi_def]
    push_cast
    field_simp [hb0]
    ring
  have hleg_b : legendreSym r (b : ℤ) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, hb_def]
    push_cast
    rw [jacobiSym.mul_left, show (4 : ℤ) = 2 ^ 2 by norm_num, jacobiSym.sq_one' (by
      rw [show (2 : ℤ).gcd r = Nat.gcd 2 r by rfl]
      exact Nat.coprime_two_left.mpr hr_odd), one_mul]
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hy hr_mod4]
    have hrmod : (r : ℤ) % (y : ℤ) = ((x : ℤ) ^ 2) % (y : ℤ) := by
      have hrz : (r : ℤ) = (x : ℤ) ^ 2 + (y : ℤ) * (16 * (y : ℤ)) := by
        have := congrArg (Nat.cast (R := ℤ)) hxy
        push_cast at this
        linarith
      rw [hrz, Int.add_mul_emod_self_left]
    rw [jacobiSym.mod_left (r : ℤ) y, hrmod, ← jacobiSym.mod_left ((x : ℤ) ^ 2) y]
    exact jacobiSym.sq_one' (by exact_mod_cast hcop_xy)
  have hleg_xb : legendreSym r ((x + b : ℕ) : ℤ) = ZMod.χ₈ ((x + b : ℕ) : ZMod 8) := by
    rw [jacobiSym.legendreSym.to_jacobiSym,
      jacobiSym.quadratic_reciprocity_one_mod_four' hxb_odd hr_mod4]
    have h2r : jacobiSym 2 (x + b) * jacobiSym (r : ℤ) (x + b) = 1 := by
      rw [← jacobiSym.mul_left]
      have h2rz : 2 * (r : ℤ) = ((x : ℤ) - (b : ℤ)) ^ 2 + ((x + b : ℕ) : ℤ) * ((x + b : ℕ) : ℤ) := by
        have := congrArg (Nat.cast (R := ℤ)) hrb
        push_cast at this ⊢
        linarith
      have hmod : (2 * (r : ℤ)) % ((x + b : ℕ) : ℤ) = (((x : ℤ) - (b : ℤ)) ^ 2) % ((x + b : ℕ) : ℤ) := by
        rw [h2rz, Int.add_mul_emod_self_left]
      rw [jacobiSym.mod_left (2 * (r : ℤ)) (x + b), hmod,
        ← jacobiSym.mod_left (((x : ℤ) - (b : ℤ)) ^ 2) (x + b)]
      exact jacobiSym.sq_one' hcop_sub_add
    rw [jacobiSym.at_two hxb_odd] at h2r
    have hχsq : ZMod.χ₈ ((x + b : ℕ) : ZMod 8) * ZMod.χ₈ ((x + b : ℕ) : ZMod 8) = 1 := by
      rw [ZMod.χ₈_nat_eq_if_mod_eight]
      have hodd : (x + b) % 2 = 1 := Nat.odd_iff.mp hxb_odd
      have hcases : (x + b) % 8 = 1 ∨ (x + b) % 8 = 3 ∨ (x + b) % 8 = 5 ∨ (x + b) % 8 = 7 := by
        omega
      rcases hcases with h | h | h | h <;> simp [hodd, h]
    calc
      jacobiSym (r : ℤ) (x + b)
          = (ZMod.χ₈ ((x + b : ℕ) : ZMod 8) * ZMod.χ₈ ((x + b : ℕ) : ZMod 8)) *
              jacobiSym (r : ℤ) (x + b) := by
            rw [hχsq, one_mul]
      _ = ZMod.χ₈ ((x + b : ℕ) : ZMod 8) *
            (ZMod.χ₈ ((x + b : ℕ) : ZMod 8) * jacobiSym (r : ℤ) (x + b)) := by ring
      _ = ZMod.χ₈ ((x + b : ℕ) : ZMod 8) := by rw [h2r, mul_one]
  have h1i_pow : (1 + i) ^ (r / 2) = (ZMod.χ₈ ((x + b : ℕ) : ZMod 8) : ZMod r) := by
    rw [h1i, mul_pow, inv_pow]
    have hA : ((x + b : ℕ) : ZMod r) ^ (r / 2) = (legendreSym r ((x + b : ℕ) : ℤ) : ZMod r) := by
      simpa using (legendreSym.eq_pow r ((x + b : ℕ) : ℤ)).symm
    have hB : (b : ZMod r) ^ (r / 2) = (legendreSym r (b : ℤ) : ZMod r) := by
      simpa using (legendreSym.eq_pow r (b : ℤ)).symm
    rw [hA, hB, hleg_xb, hleg_b]
    simp
  have hsign : ZMod.χ₈ ((x + b : ℕ) : ZMod 8) * (-1 : ℤ) ^ m = -1 := by
    have hmod : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
    have hr16_calc : r % 16 = x ^ 2 % 16 := by
      rw [hxy]
      omega
    have hx2_16 : (x % 8 = 1 ∨ x % 8 = 7 → x ^ 2 % 16 = 1) ∧
        (x % 8 = 3 ∨ x % 8 = 5 → x ^ 2 % 16 = 9) := by
      set qx := x / 8 with hqx_def
      have hdiv0 : x = 8 * qx + x % 8 := (Nat.div_add_mod x 8).symm
      constructor
      · intro hx8
        rcases hx8 with h | h
        · have hdiv : x = 8 * qx + 1 := by rw [h] at hdiv0; exact hdiv0
          have : x ^ 2 = 16 * (4 * qx ^ 2 + qx) + 1 := by rw [hdiv]; ring
          omega
        · have hdiv : x = 8 * qx + 7 := by rw [h] at hdiv0; exact hdiv0
          have : x ^ 2 = 16 * (4 * qx ^ 2 + 7 * qx + 3) + 1 := by rw [hdiv]; ring
          omega
      · intro hx8
        rcases hx8 with h | h
        · have hdiv : x = 8 * qx + 3 := by rw [h] at hdiv0; exact hdiv0
          have : x ^ 2 = 16 * (4 * qx ^ 2 + 3 * qx) + 9 := by rw [hdiv]; ring
          omega
        · have hdiv : x = 8 * qx + 5 := by rw [h] at hdiv0; exact hdiv0
          have : x ^ 2 = 16 * (4 * qx ^ 2 + 5 * qx + 1) + 9 := by rw [hdiv]; ring
          omega
    rw [ZMod.χ₈_nat_eq_if_mod_eight]
    have hodd : (x + b) % 2 = 1 := Nat.odd_iff.mp hxb_odd
    rcases hmod with h | h | h | h
    · have hm_ev : Even m := by
        have h1 : x ^ 2 % 16 = 1 := hx2_16.1 (Or.inl h)
        exact Nat.even_iff.mpr (by omega)
      have hxb8 : (x + b) % 8 = 5 := by omega
      simp [hodd, hxb8, hm_ev.neg_one_pow]
    · have hm_od : Odd m := by
        have h1 : x ^ 2 % 16 = 9 := hx2_16.2 (Or.inl h)
        exact Nat.odd_iff.mpr (by omega)
      have hxb8 : (x + b) % 8 = 7 := by omega
      simp [hodd, hxb8, hm_od.neg_one_pow]
    · have hm_od : Odd m := by
        have h1 : x ^ 2 % 16 = 9 := hx2_16.2 (Or.inr h)
        exact Nat.odd_iff.mpr (by omega)
      have hxb8 : (x + b) % 8 = 1 := by omega
      simp [hodd, hxb8, hm_od.neg_one_pow]
    · have hm_ev : Even m := by
        have h1 : x ^ 2 % 16 = 1 := hx2_16.1 (Or.inr h)
        exact Nat.even_iff.mpr (by omega)
      have hxb8 : (x + b) % 8 = 3 := by omega
      simp [hodd, hxb8, hm_ev.neg_one_pow]
  have hfinal : (2 : ZMod r) ^ ((r - 1) / 4) = -1 := by
    rw [h2m, hpow2, h1i_pow]
    have hcast := congrArg (Int.cast (R := ZMod r)) hsign
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using hcast
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [hfinal]
  ring

/-- Infinite Gauss quartic reciprocity sieve for `padicValNat 2 n`. -/
theorem quartic_sieve {n r x y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2)
    (hr : r.Prime) (hr5 : r % 5 = 4) (hy : Odd y) (hxy : r = x ^ 2 + 16 * y ^ 2) :
    padicValNat 2 n % ((r - 1) / 2) ≠ (r - 1) / 4 := by
  have hy_pos : 1 ≤ y := Odd.pos hy
  have hr16 : 16 ≤ r := by nlinarith
  have hr_mod2 : r % 2 = 1 := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  have hx_mod2 : x % 2 = 1 := by
    by_contra h
    have hx0 : x % 2 = 0 := by omega
    have hx20 : x ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, hx0]
    omega
  have hx2_mod4 : x ^ 2 % 4 = 1 := by
    obtain ⟨q, hq⟩ := Nat.odd_iff.mpr hx_mod2
    have : x ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [hq]; ring
    omega
  have hr_mod4 : r % 4 = 1 := by omega
  have h2k : 2 * ((r - 1) / 4) = (r - 1) / 2 := by omega
  rw [← h2k]
  exact general_order_sieve hn hS he hr hr5 (quartic_two_neg_one hr hy hxy)

/-- Helper: if `g ^ m ≠ 1` and `g ^ (2 * m) = 1` with `m = 2 ^ s * u` (`Odd u`),
then `2 ^ (s + 1) ∣ orderOf g`. -/
theorem two_pow_succ_dvd_orderOf {G : Type*} [Group G] {g : G} {m s u : ℕ}
    (hu : Odd u) (hm : m = 2 ^ s * u) (h1 : g ^ m ≠ 1) (h2 : g ^ (2 * m) = 1) :
    2 ^ (s + 1) ∣ orderOf g := by
  have hd_dvd : orderOf g ∣ 2 * m := orderOf_dvd_of_pow_eq_one h2
  have hd_ndvd : ¬ orderOf g ∣ m := fun h => h1 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hm0 : m ≠ 0 := by
    rw [hm]
    exact mul_ne_zero (pow_ne_zero s (by decide)) (Odd.pos hu).ne'
  have hd0 : orderOf g ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hd_dvd
    omega
  obtain ⟨k, v, hv, hdk⟩ := Nat.exists_eq_two_pow_mul_odd hd0
  have h2m : 2 * m = 2 ^ (s + 1) * u := by rw [hm, pow_succ']; ring
  rw [hdk, h2m] at hd_dvd
  have hv_dvd : v ∣ u := by
    have hcop : Nat.Coprime v (2 ^ (s + 1)) :=
      ((Nat.coprime_two_right.mpr hv).pow_right (s + 1))
    exact hcop.dvd_of_dvd_mul_left ((dvd_mul_left v (2 ^ k)).trans hd_dvd)
  have hk_dvd : 2 ^ k ∣ 2 ^ (s + 1) := by
    have hcop : Nat.Coprime (2 ^ k) u :=
      (Nat.coprime_two_left.mpr hu).pow_left k
    exact hcop.dvd_of_dvd_mul_right ((dvd_mul_right (2 ^ k) v).trans hd_dvd)
  have hkle : k ≤ s + 1 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hk_dvd
  have hks : ¬ k ≤ s := by
    intro hle
    apply hd_ndvd
    rw [hdk, hm]
    exact mul_dvd_mul (Nat.pow_dvd_pow 2 hle) hv_dvd
  have hkeq : k = s + 1 := by omega
  rw [hdk, hkeq]
  exact dvd_mul_right (2 ^ (s + 1)) v

/-- Lucas 2-seed congruence: if `2^t ∣ a` (`a ≠ 0`, `2 ≤ t`) and prime `q ∣ 2^a + 1`,
then `2^(t + 2) ∣ q - 1`. -/
theorem lucas_seed_congruence {a t q : ℕ} (ha : a ≠ 0) (ht : 2 ≤ t) (hda : 2 ^ t ∣ a)
    (hq : q.Prime) (hd : q ∣ 2 ^ a + 1) :
    2 ^ (t + 2) ∣ q - 1 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 ha
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2a).mp hd
    omega
  let : Fact q.Prime := ⟨hq⟩
  have h2q : (2 : ZMod q) ≠ 0 := by
    intro h
    have hq_dvd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_dvd2)
  let g : (ZMod q)ˣ := Units.mk0 (2 : ZMod q) h2q
  have hg_a : g ^ a = -1 := by
    apply Units.ext
    change (2 : ZMod q) ^ a = -1
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hg_ne : g ^ a ≠ 1 := by
    intro h
    rw [hg_a] at h
    have hv : (-1 : ZMod q) = 1 := congrArg Units.val h
    have h2z : (2 : ZMod q) = 0 := by
      have : (1 : ZMod q) + 1 = 0 := by linear_combination -hv
      norm_num at this
      exact this
    exact h2q h2z
  have hg_2a : g ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, hg_a]
    norm_num
  obtain ⟨s, u, hu, ha_eq⟩ := Nat.exists_eq_two_pow_mul_odd ha
  have hts : t ≤ s := by
    rw [ha_eq] at hda
    have hcop : Nat.Coprime (2 ^ t) u := (Nat.coprime_two_left.mpr hu).pow_left t
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp (hcop.dvd_of_dvd_mul_right hda)
  have hord_dvd : 2 ^ (s + 1) ∣ orderOf g :=
    two_pow_succ_dvd_orderOf hu ha_eq hg_ne hg_2a
  have hord_t1 : 2 ^ (t + 1) ∣ orderOf g :=
    (Nat.pow_dvd_pow 2 (by omega)).trans hord_dvd
  have hcard : orderOf g ∣ q - 1 := by
    have h := orderOf_dvd_card (x := g)
    rwa [ZMod.card_units q] at h
  have hq_t1 : 2 ^ (t + 1) ∣ q - 1 := hord_t1.trans hcard
  have h8_dvd : 8 ∣ q - 1 := (Nat.pow_dvd_pow 2 (show 3 ≤ t + 1 by omega)).trans hq_t1
  have hq_ge : 2 ≤ q := hq.two_le
  have hq_mod8 : q % 8 = 1 := by omega
  have hleg : legendreSym q 2 = 1 := by
    rw [legendreSym.at_two hq2, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [show q % 2 = 1 by omega, hq_mod8]
  have hg_half : g ^ (q / 2) = 1 := by
    apply Units.ext
    change (2 : ZMod q) ^ (q / 2) = 1
    have hp := legendreSym.eq_pow q (2 : ℤ)
    rw [hleg] at hp
    simpa using hp.symm
  have hord_half : orderOf g ∣ q / 2 := orderOf_dvd_of_pow_eq_one hg_half
  have ht1_half : 2 ^ (t + 1) ∣ q / 2 := hord_t1.trans hord_half
  have hq_sub : q - 1 = 2 * (q / 2) := by omega
  rw [hq_sub, pow_succ']
  exact mul_dvd_mul_left 2 ht1_half

/-- No `{2, 3}`-smooth leaf `q + 1 = 2^j * 3^k` divides `2^a + 1` whenever `8 ∣ a` (`a ≠ 0`). -/
theorem no_smooth_seed {a q j k : ℕ} (ha : a ≠ 0) (h8 : 8 ∣ a)
    (hq : q.Prime) (hd : q ∣ 2 ^ a + 1) (hsm : q + 1 = 2 ^ j * 3 ^ k) : False := by
  have h32 : 2 ^ 5 ∣ q - 1 :=
    lucas_seed_congruence ha (t := 3) (by decide) (by simpa using h8) hq hd
  have hq_ge : 2 ≤ q := hq.two_le
  have hq_mod8 : q % 8 = 1 := by omega
  have hqp1_mod4 : (q + 1) % 4 = 2 := by omega
  have hj1 : j = 1 := by
    by_cases hj0 : j = 0
    · subst hj0
      simp only [pow_zero, one_mul] at hsm
      have hodd : Odd (3 ^ k) := Odd.pow (by decide : Odd 3)
      have : (q + 1) % 2 = 1 := by rw [hsm]; exact Nat.odd_iff.mp hodd
      omega
    · by_cases hj2 : 2 ≤ j
      · have h4 : 4 ∣ q + 1 := by
          rw [hsm]
          exact ((show 4 = 2 ^ 2 by decide) ▸ Nat.pow_dvd_pow 2 hj2).trans (dvd_mul_right _ _)
        omega
      · omega
  rw [hj1, pow_one] at hsm
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hsm
    omega
  have hk_even : Even k := by
    by_contra hne
    have hodd : Odd k := Nat.not_even_iff_odd.mp hne
    obtain ⟨m, rfl⟩ := hodd
    have h3m : 3 ^ (2 * m + 1) % 4 = 3 := by
      rw [pow_succ, pow_mul]
      have h9 : 9 ^ m % 4 = 1 := by
        rw [Nat.pow_mod]; norm_num
      rw [Nat.mul_mod, show 3 ^ 2 = 9 by decide, h9]
    have : (q + 1) % 8 = 6 := by
      rw [hsm, show (8 : ℕ) = 2 * 4 by decide, Nat.mul_mod_mul_left, h3m]
    omega
  have hq2 : q ≠ 2 := by omega
  have hq3 : q ≠ 3 := by omega
  let : Fact q.Prime := ⟨hq⟩
  have h2q : (2 : ZMod q) ≠ 0 := by
    intro h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)))
  have h3q : (3 : ZMod q) ≠ 0 := by
    intro h
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h)))
  let u2 : (ZMod q)ˣ := Units.mk0 (2 : ZMod q) h2q
  let u3 : (ZMod q)ˣ := Units.mk0 (3 : ZMod q) h3q
  have hu23 : u2 * u3 ^ k = 1 := by
    apply Units.ext
    change (2 : ZMod q) * (3 : ZMod q) ^ k = 1
    have h0 : ((2 * 3 ^ k : ℕ) : ZMod q) = ((q + 1 : ℕ) : ZMod q) := by rw [hsm]
    push_cast at h0
    simpa [ZMod.natCast_self] using h0
  have hu2a : u2 ^ a = -1 := by
    apply Units.ext
    change (2 : ZMod q) ^ a = -1
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hu3ka : u3 ^ (k * a) = -1 := by
    have h1 : (u2 * u3 ^ k) ^ a = 1 := by rw [hu23, one_pow]
    rw [mul_pow, hu2a, ← pow_mul] at h1
    have h2 : (-1 : (ZMod q)ˣ) * (-1 : (ZMod q)ˣ) * u3 ^ (k * a) = (-1 : (ZMod q)ˣ) * 1 := by
      rw [mul_assoc, h1]
    simpa using h2
  have hu3_ne : u3 ^ (k * a) ≠ 1 := by
    intro h
    rw [hu3ka] at h
    have hv : (-1 : ZMod q) = 1 := congrArg Units.val h
    have h2z : (2 : ZMod q) = 0 := by
      have : (1 : ZMod q) + 1 = 0 := by linear_combination -hv
      norm_num at this
      exact this
    exact h2q h2z
  have hu3_2 : u3 ^ (2 * (k * a)) = 1 := by
    rw [mul_comm, pow_mul, hu3ka]
    norm_num
  obtain ⟨sk, uk, huk, hk_eq⟩ := Nat.exists_eq_two_pow_mul_odd hk0
  obtain ⟨sa, ua, hua, ha_eq⟩ := Nat.exists_eq_two_pow_mul_odd ha
  have hka_eq : k * a = 2 ^ (sk + sa) * (uk * ua) := by
    rw [hk_eq, ha_eq, pow_add]; ring
  have hord_dvd : 2 ^ (sk + sa + 1) ∣ orderOf u3 :=
    two_pow_succ_dvd_orderOf (huk.mul hua) hka_eq hu3_ne hu3_2
  have hcard : orderOf u3 ∣ q - 1 := by
    have h := orderOf_dvd_card (x := u3)
    rwa [ZMod.card_units q] at h
  have hdvd_q : 2 ^ (sk + sa + 1) ∣ q - 1 := hord_dvd.trans hcard
  have hsa3 : 3 ≤ sa := by
    rw [ha_eq] at h8
    have hcop : Nat.Coprime (2 ^ 3) ua := (Nat.coprime_two_left.mpr hua).pow_left 3
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (hcop.dvd_of_dvd_mul_right (by simpa using h8))
  have hq1_ne0 : q - 1 ≠ 0 := by omega
  have hle_v2 : sk + sa + 1 ≤ padicValNat 2 (q - 1) :=
    (padicValNat_dvd_iff_le hq1_ne0).mp hdvd_q
  have h3k_gt : 1 < 3 ^ k := one_lt_pow₀ (by decide : 1 < 3) hk0
  have hq1_eq : q - 1 = 2 * (3 ^ k - 1) := by omega
  have hv2_q1 : padicValNat 2 (q - 1) = 1 + padicValNat 2 (3 ^ k - 1) := by
    rw [hq1_eq, padicValNat.mul (by decide : 2 ≠ 0) (by omega),
      padicValNat.self (by decide : 1 < 2)]
  have hlte : padicValNat 2 (3 ^ k - 1) + 1 =
      padicValNat 2 (3 + 1) + padicValNat 2 (3 - 1) + padicValNat 2 k :=
    padicValNat.pow_two_sub_one (by decide : 1 < 3) (by decide : ¬ 2 ∣ 3) hk0 hk_even
  have hv2_4 : padicValNat 2 (3 + 1) = 2 := by
    rw [show 3 + 1 = 2 ^ 2 by decide, padicValNat.prime_pow]
  have hv2_2 : padicValNat 2 (3 - 1) = 1 := by
    rw [show 3 - 1 = 2 by decide, padicValNat.self (by decide : 1 < 2)]
  have hndvd_uk : ¬ 2 ∣ uk := by
    intro h
    have hmod := Nat.odd_iff.mp huk
    have hmod0 := Nat.dvd_iff_mod_eq_zero.mp h
    omega
  have hv2_k : padicValNat 2 k = sk := by
    rw [hk_eq, padicValNat.mul (pow_ne_zero sk (by decide)) (Odd.pos huk).ne',
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hndvd_uk, add_zero]
  omega

/-- Uniqueness of the 2-adic valuation witness `a % 2^(s+1) = 2^s`. -/
theorem mod_two_pow_unique {a s₀ u : ℕ} (hu : Odd u) (ha : a = 2 ^ s₀ * u) {s : ℕ} :
    a % 2 ^ (s + 1) = 2 ^ s ↔ s = s₀ := by
  constructor
  · intro hm
    have hpos : 0 < 2 ^ s := pow_pos (by decide) s
    have hndvd : ¬ 2 ^ (s + 1) ∣ a := by
      intro hd
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    have hdvd : 2 ^ s ∣ a := by
      set q := a / 2 ^ (s + 1)
      have hdiv : a = 2 ^ (s + 1) * q + a % 2 ^ (s + 1) := (Nat.div_add_mod a (2 ^ (s + 1))).symm
      rw [hm, pow_succ'] at hdiv
      exact ⟨2 * q + 1, by linarith⟩
    have hcop : Nat.Coprime (2 ^ s) u := (Nat.coprime_two_left.mpr hu).pow_left s
    rw [ha] at hdvd
    have hle : s ≤ s₀ :=
      (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp (hcop.dvd_of_dvd_mul_right hdvd)
    by_contra hne
    have hlt : s + 1 ≤ s₀ := by omega
    apply hndvd
    rw [ha]
    exact (Nat.pow_dvd_pow 2 hlt).trans (dvd_mul_right _ _)
  · rintro rfl
    obtain ⟨k, rfl⟩ := hu
    rw [ha, show 2 ^ s * (2 * k + 1) = 2 ^ (s + 1) * k + 2 ^ s by rw [pow_succ']; ring]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt]
    rw [pow_succ']
    have hpos : 0 < 2 ^ s := pow_pos (by decide) s
    omega

/-- Monotonicity of Mersenne divisibility: `d ∣ s → 2^d - 1 ∣ 2^s - 1`. -/
theorem dvd_two_pow_sub_one_of_dvd {d s : ℕ} (h : d ∣ s) :
    2 ^ d - 1 ∣ 2 ^ s - 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [pow_mul]
  simpa using Nat.sub_dvd_pow_sub_pow (2 ^ d) 1 k

/-- If `d ∣ m` and `Odd m`, then `m % (2 * d) = d`. -/
theorem mod_two_mul_eq_of_odd_dvd {d m : ℕ} (hm : Odd m) (hd : d ∣ m) :
    m % (2 * d) = d := by
  obtain ⟨q, rfl⟩ := hd
  have hq : Odd q := (Nat.odd_mul.mp hm).2
  have hd_pos : 0 < d := (Odd.pos (Nat.odd_mul.mp hm).1)
  obtain ⟨k, rfl⟩ := hq
  rw [show d * (2 * k + 1) = (2 * d) * k + d by ring, Nat.mul_add_mod,
    Nat.mod_eq_of_lt (by omega)]

/-- Concrete prime-Fermat sieve divisibility `6529 ∣ 1 + 2^51`. -/
theorem dvd_6529_two_pow_51 : 6529 ∣ 1 + 2 ^ 51 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

/-- Concrete prime-Fermat sieve divisibility `683 ∣ 1 + 2^11`. -/
theorem dvd_683_two_pow_11 : 683 ∣ 1 + 2 ^ 11 := by norm_num

/-- Concrete prime-Fermat sieve divisibility `19 ∣ 683 + 1`. -/
theorem dvd_19_684 : 19 ∣ 683 + 1 := by decide

/-- Infinite prime-Fermat exponent sieve: when `2^s ∥ padicValNat 2 n` (`2 ≤ s`) and
`2^(2^s) + 1` is prime, every prime `r ≡ 19 (mod 40)` satisfies `2^s % (r/2) ≠ 1`,
and `¬ 8 ∣ s`, `¬ 10 ∣ s`. -/
theorem prime_fermat_sieve {n s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2)
    (hs2 : 2 ≤ s) (hmod : padicValNat 2 n % 2 ^ (s + 1) = 2 ^ s)
    (hF : (2 ^ (2 ^ s) + 1).Prime) :
    (∀ r : ℕ, r.Prime → r % 40 = 19 → 2 ^ s % (r / 2) ≠ 1) ∧ ¬ 8 ∣ s ∧ ¬ 10 ∣ s := by
  let F := 2 ^ (2 ^ s) + 1
  have hF_dvd : F ∣ 2 ^ padicValNat 2 n + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hmod)
  have h2s_ge : 4 ≤ 2 ^ s :=
    (show 4 = 2 ^ 2 by decide) ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hs2
  have hF_ge : 17 ≤ F := by
    have hpow : 16 ≤ 2 ^ (2 ^ s) :=
      (show 16 = 2 ^ 4 by decide) ▸ Nat.pow_le_pow_right (by decide : 0 < 2) h2s_ge
    dsimp [F]
    omega
  obtain ⟨P, hP, E⟩ := balance_of_only_three hn hS
  obtain ⟨S1, S2, _, _, _, _, _, S8⟩ :=
    facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 3)) E
  have hF_mem : F ∈ P :=
    S2 F hF (by omega) (by simp only [Finset.mem_singleton]; omega) hF_dvd
  have hd5 : 5 ∣ 1 + 3 ^ n.factorization 3 :=
    (show 5 ∣ 1 + 3 ^ 2 by decide).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) he)
  have hblock := S8 5 (by decide) (by decide) (by decide) hd5
  have h2s_even : 2 ∣ 2 ^ s := dvd_pow_self 2 (by omega)
  have h2s_odd : Odd (2 ^ s - 1) := Nat.odd_iff.mpr (by
    have h0 := Nat.dvd_iff_mod_eq_zero.mp h2s_even
    omega)
  have hFp1 : 1 + 2 ^ (2 ^ s - 1) ∣ F + 1 := by
    refine ⟨2, ?_⟩
    have hsub : 2 ^ s - 1 + 1 = 2 ^ s := by omega
    have hpow : 2 ^ (2 ^ s) = 2 ^ (2 ^ s - 1) * 2 := by rw [← pow_succ, hsub]
    dsimp [F]
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro r hr hr40 h2s_mod
    have hr2 : r ≠ 2 := by omega
    have hr_mod2 : r % 2 = 1 := by omega
    have hr_mod8 : r % 8 = 3 := by omega
    have hd_half : r / 2 ∣ 2 ^ s - 1 := by
      have hdiv := (Nat.div_add_mod (2 ^ s) (r / 2)).symm
      rw [h2s_mod] at hdiv
      exact ⟨2 ^ s / (r / 2), by omega⟩
    have hk : (2 ^ s - 1) % (r - 1) = r / 2 := by
      rw [show r - 1 = 2 * (r / 2) by omega]
      exact mod_two_mul_eq_of_odd_dvd h2s_odd hd_half
    let : Fact r.Prime := ⟨hr⟩
    have hqr : legendreSym r 2 = -1 := by
      rw [legendreSym.at_two hr2, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hr_mod2, hr_mod8]
    have hr_dvd : r ∣ F + 1 := (odd_multiple (b := 2) hr_mod2 hqr hk).trans hFp1
    have hr_mem : r ∈ P :=
      S1 r hr hr2 (by simp only [Finset.mem_singleton]; omega) F hF_mem hr_dvd
    exact hblock r hr_mem (by omega)
  · intro h8
    have h51 : 51 ∣ 2 ^ s - 1 :=
      (by decide : 51 ∣ 2 ^ 8 - 1).trans (dvd_two_pow_sub_one_of_dvd h8)
    have hk : (2 ^ s - 1) % (2 * 51) = 51 := mod_two_mul_eq_of_odd_dvd h2s_odd h51
    have hpow_dvd : 1 + 2 ^ 51 ∣ 1 + 2 ^ (2 ^ s - 1) := one_add_pow_dvd_of_odd_mul hk
    have h6529_dvd : 6529 ∣ F + 1 := (dvd_6529_two_pow_51.trans hpow_dvd).trans hFp1
    have h6529_mem : 6529 ∈ P :=
      S1 6529 (by norm_num) (by decide) (by decide) F hF_mem h6529_dvd
    exact hblock 6529 h6529_mem (by decide)
  · intro h10
    have h11 : 11 ∣ 2 ^ s - 1 :=
      (by decide : 11 ∣ 2 ^ 10 - 1).trans (dvd_two_pow_sub_one_of_dvd h10)
    have hk : (2 ^ s - 1) % (2 * 11) = 11 := mod_two_mul_eq_of_odd_dvd h2s_odd h11
    have hpow_dvd : 1 + 2 ^ 11 ∣ 1 + 2 ^ (2 ^ s - 1) := one_add_pow_dvd_of_odd_mul hk
    have h683_dvd : 683 ∣ F + 1 := (dvd_683_two_pow_11.trans hpow_dvd).trans hFp1
    have h683_mem : 683 ∈ P :=
      S1 683 (by norm_num) (by decide) (by decide) F hF_mem h683_dvd
    have h19_mem : 19 ∈ P :=
      S1 19 (by norm_num) (by decide) (by decide) 683 h683_mem dvd_19_684
    exact hblock 19 h19_mem (by decide)

/-- Any squarefree composite integer `m ≥ 2` has two distinct prime divisors `q₁ < q₂`. -/
theorem two_distinct_primes_of_squarefree_composite {m : ℕ} (hm : 2 ≤ m) (hnp : ¬ m.Prime)
    (hsq : ∀ p : ℕ, p.Prime → ¬ p * p ∣ m) :
    ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ < q₂ ∧ q₁ ∣ m ∧ q₂ ∣ m := by
  have hm1 : m ≠ 1 := by omega
  let q₁ := m.minFac
  have hq₁ : q₁.Prime := Nat.minFac_prime hm1
  have hq₁m : q₁ ∣ m := Nat.minFac_dvd m
  obtain ⟨k, hk⟩ := hq₁m
  have hk1 : k ≠ 1 := by
    rintro rfl
    rw [mul_one] at hk
    exact hnp (hk ▸ hq₁)
  have hk0 : k ≠ 0 := by
    rintro rfl
    omega
  let q₂ := k.minFac
  have hq₂ : q₂.Prime := Nat.minFac_prime hk1
  have hq₂k : q₂ ∣ k := Nat.minFac_dvd k
  have hq₂m : q₂ ∣ m := by
    rw [hk]
    exact hq₂k.mul_left q₁
  have hne : q₁ ≠ q₂ := by
    rintro heq
    apply hsq q₁ hq₁
    rw [hk]
    exact mul_dvd_mul_left q₁ (heq ▸ hq₂k)
  have hle : q₁ ≤ q₂ := Nat.minFac_le_of_dvd hq₂.two_le hq₂m
  exact ⟨q₁, q₂, hq₁, hq₂, by omega, ⟨k, hk⟩, hq₂m⟩

/-- Composite binary seed `2^a + 1` (with even `a ≠ 0`) splits into at least two distinct primes
via `S5` (squarefreeness of the binary seed outside `{2, 3}`). -/
theorem two_distinct_factors_of_composite_fermat {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (h2a : 2 ∣ padicValNat 2 n) (ha0 : padicValNat 2 n ≠ 0)
    (hnp : ¬ (2 ^ padicValNat 2 n + 1).Prime) :
    ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ < q₂ ∧
      q₁ ∣ 2 ^ padicValNat 2 n + 1 ∧ q₂ ∣ 2 ^ padicValNat 2 n + 1 := by
  obtain ⟨P, hP, E⟩ := balance_of_only_three hn hS
  obtain ⟨_, _, _, _, S5, _, _, _⟩ :=
    facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 3)) E
  have hm2 : 2 ≤ 2 ^ padicValNat 2 n + 1 := by
    have : 1 ≤ 2 ^ padicValNat 2 n := Nat.one_le_pow _ _ (by decide)
    omega
  refine two_distinct_primes_of_squarefree_composite hm2 hnp (fun p hp hpp => ?_)
  by_cases hp2 : p = 2
  · subst hp2
    have h2pow : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 ha0
    have h2sum : 2 ∣ 2 ^ padicValNat 2 n + 1 := (dvd_mul_right 2 2).trans hpp
    have : 2 ∣ 1 := (Nat.dvd_add_right h2pow).mp h2sum
    omega
  · by_cases hp3 : p = 3
    · subst hp3
      obtain ⟨k, hk⟩ := h2a
      have hmod3 : (2 ^ padicValNat 2 n + 1) % 3 = 2 := by
        rw [hk, pow_mul, Nat.add_mod, Nat.pow_mod]
        norm_num
      have h3sum : 3 ∣ 2 ^ padicValNat 2 n + 1 := (dvd_mul_right 3 3).trans hpp
      have := Nat.dvd_iff_mod_eq_zero.mp h3sum
      omega
    · exact S5 p hp hp2 (by simp only [Finset.mem_singleton]; exact hp3) hpp

/-- Sharp 2-adic valuation gap theorem: `2^5 ∣ a → 2^20 ∣ a` from parent `d = 32, 64, 128`
and Fermat kills `kill_t8 .. kill_t19`. -/
theorem v2_gap {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2)
    (h32 : padicValNat 2 n % 64 ≠ 32)
    (h64 : padicValNat 2 n % 128 ≠ 64)
    (h128 : padicValNat 2 n % 256 ≠ 128)
    (h5 : 2 ^ 5 ∣ padicValNat 2 n) :
    2 ^ 20 ∣ padicValNat 2 n := by
  have ha0 : padicValNat 2 n ≠ 0 := by
    have hpos : 0 < padicValNat 2 n :=
      one_le_padicValNat_of_dvd hn.2.ne' (two_dvd_of_isUnitaryPerfect hn)
    omega
  obtain ⟨s₀, u, hu, ha_eq⟩ := Nat.exists_eq_two_pow_mul_odd ha0
  have hs5 : 5 ≤ s₀ := by
    rw [ha_eq] at h5
    have hcop : Nat.Coprime (2 ^ 5) u := (Nat.coprime_two_left.mpr hu).pow_left 5
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp (hcop.dvd_of_dvd_mul_right h5)
  have hs20 : 20 ≤ s₀ := by
    by_contra hlt
    have hmod : padicValNat 2 n % 2 ^ (s₀ + 1) = 2 ^ s₀ :=
      (mod_two_pow_unique hu ha_eq).mpr rfl
    have hcases : s₀ = 5 ∨ s₀ = 6 ∨ s₀ = 7 ∨ s₀ = 8 ∨ s₀ = 9 ∨ s₀ = 10 ∨ s₀ = 11 ∨
        s₀ = 12 ∨ s₀ = 13 ∨ s₀ = 14 ∨ s₀ = 15 ∨ s₀ = 16 ∨ s₀ = 17 ∨ s₀ = 18 ∨ s₀ = 19 := by
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h32 (by simpa using hmod)
    · exact h64 (by simpa using hmod)
    · exact h128 (by simpa using hmod)
    · exact kill_t8 hn hS he hmod
    · exact kill_t9 hn hS he hmod
    · exact kill_t10 hn hS he hmod
    · exact kill_t11 hn hS he hmod
    · exact kill_t12 hn hS he hmod
    · exact kill_t13 hn hS he hmod
    · exact kill_t14 hn hS he hmod
    · exact kill_t15 hn hS he hmod
    · exact kill_t16 hn hS he hmod
    · exact kill_t17 hn hS he hmod
    · exact kill_t18 hn hS he hmod
    · exact kill_t19 hn hS he hmod
  rw [ha_eq]
  exact (Nat.pow_dvd_pow 2 hs20).trans (dvd_mul_right _ _)

/-- Bound powers of two dividing a when the exact Fermat factor 2^(2^s) + 1 is prime. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ,
    let e := n.factorization 3
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < e →
    e % 4 = 2 →
    (∀ d ∈ ({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797} : Finset ℕ), e % (2*d) ≠ d) →
    (∀ d ∈ ({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ), a % (2*d) ≠ d) →
    (∀ d ∈ ({31,40,41,43,44,47,49,53,58,61,71,73,79,88,89,92,93,101,103,104,107,109,113,127,128,129,136,137,139,148,151,159,161,163,164,166,167,172,173,174,176,178,179,181,183,184,187,188,191,193,194,197,199,200} : Finset ℕ), a % (2*d) ≠ d) →
    (∀ d ∈ ({2,6,9,11,13,21,23,158,169,219,272,302,332,356,373} : Finset ℕ), a % (2*d) ≠ d) →
    (∀ r : ℕ, r.Prime → r % 120 = 29 → e % (r-1) ≠ r/2) →
    (∀ r : ℕ, r.Prime → r % 40 = 19 → a % (r-1) ≠ r/2) →
    2^20 ∣ a →
    (∀ t ∈ ({21,22,23,25,26,27,28,29,30,31,32,36,37,38,39} : Finset ℕ), a % 2^(t+1) ≠ 2^t) →
    (∀ r x y : ℕ, r.Prime → r % 5 = 4 → Odd y → r = x^2 + 16*y^2 → a % ((r-1)/2) ≠ (r-1)/4) →
    (∀ q : ℕ, q.Prime → q ∣ 2^a + 1 → 2^22 ∣ q - 1 ∧ ¬∃ j k : ℕ, q + 1 = 2^j * 3^k) →
    (∀ s : ℕ, a % 2^(s+1) = 2^s → (2^(2^s) + 1).Prime) →
    (∀ s : ℕ, a % 2^(s+1) = 2^s → (∀ r : ℕ, r.Prime → r % 40 = 19 → 2^s % (r/2) ≠ 1) ∧ ¬8 ∣ s ∧ ¬10 ∣ s) →
    ∀ t : ℕ, 2^t ∣ a → 2^t ≤ B

/-- Bound pure power-of-two binary exponents whose Fermat seed splits into at least two distinct primes. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ,
    let e := n.factorization 3
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < e →
    e % 4 = 2 →
    (∀ d ∈ ({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797} : Finset ℕ), e % (2*d) ≠ d) →
    (∀ d ∈ ({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ), a % (2*d) ≠ d) →
    (∀ d ∈ ({31,40,41,43,44,47,49,53,58,61,71,73,79,88,89,92,93,101,103,104,107,109,113,127,128,129,136,137,139,148,151,159,161,163,164,166,167,172,173,174,176,178,179,181,183,184,187,188,191,193,194,197,199,200} : Finset ℕ), a % (2*d) ≠ d) →
    (∀ d ∈ ({2,6,9,11,13,21,23,158,169,219,272,302,332,356,373} : Finset ℕ), a % (2*d) ≠ d) →
    (∀ r : ℕ, r.Prime → r % 120 = 29 → e % (r-1) ≠ r/2) →
    (∀ r : ℕ, r.Prime → r % 40 = 19 → a % (r-1) ≠ r/2) →
    2^20 ∣ a →
    (∀ t ∈ ({21,22,23,25,26,27,28,29,30,31,32,36,37,38,39} : Finset ℕ), a % 2^(t+1) ≠ 2^t) →
    (∀ r x y : ℕ, r.Prime → r % 5 = 4 → Odd y → r = x^2 + 16*y^2 → a % ((r-1)/2) ≠ (r-1)/4) →
    (∀ q : ℕ, q.Prime → q ∣ 2^a + 1 → 2^22 ∣ q - 1 ∧ ¬∃ j k : ℕ, q + 1 = 2^j * 3^k) →
    (∀ p : ℕ, p.Prime → p ∣ a → p = 2) →
    (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ < q₂ ∧ q₁ ∣ 2^a + 1 ∧ q₂ ∣ 2^a + 1) →
    ∀ t : ℕ, 2^t ∣ a → 2^t ≤ B

/-- Bound powers of two dividing mixed binary exponents (with an odd prime factor) and composite Fermat seed. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ,
    let e := n.factorization 3
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < e →
    e % 4 = 2 →
    (∀ d ∈ ({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797} : Finset ℕ), e % (2*d) ≠ d) →
    (∀ d ∈ ({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ), a % (2*d) ≠ d) →
    (∀ d ∈ ({31,40,41,43,44,47,49,53,58,61,71,73,79,88,89,92,93,101,103,104,107,109,113,127,128,129,136,137,139,148,151,159,161,163,164,166,167,172,173,174,176,178,179,181,183,184,187,188,191,193,194,197,199,200} : Finset ℕ), a % (2*d) ≠ d) →
    (∀ d ∈ ({2,6,9,11,13,21,23,158,169,219,272,302,332,356,373} : Finset ℕ), a % (2*d) ≠ d) →
    (∀ r : ℕ, r.Prime → r % 120 = 29 → e % (r-1) ≠ r/2) →
    (∀ r : ℕ, r.Prime → r % 40 = 19 → a % (r-1) ≠ r/2) →
    2^20 ∣ a →
    (∀ t ∈ ({21,22,23,25,26,27,28,29,30,31,32,36,37,38,39} : Finset ℕ), a % 2^(t+1) ≠ 2^t) →
    (∀ r x y : ℕ, r.Prime → r % 5 = 4 → Odd y → r = x^2 + 16*y^2 → a % ((r-1)/2) ≠ (r-1)/4) →
    (∀ q : ℕ, q.Prime → q ∣ 2^a + 1 → 2^22 ∣ q - 1 ∧ ¬∃ j k : ℕ, q + 1 = 2^j * 3^k) →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ a) →
    (∀ s : ℕ, a % 2^(s+1) = 2^s → ¬(2^(2^s) + 1).Prime) →
    ∀ t : ℕ, 2^t ∣ a → 2^t ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3
  obtain ⟨B1, hB1⟩ := h1
  obtain ⟨B2, hB2⟩ := h2
  obtain ⟨B3, hB3⟩ := h3
  refine ⟨max (max B1 B2) (max B3 16), ?_⟩
  intro n
  dsimp only
  intro hn hS heLarge he se s₁ s₂ s₃ hE hA
  by_cases h20 : 2 ^ 20 ∣ padicValNat 2 n
  · have ha0 : padicValNat 2 n ≠ 0 := by
      have hpos : 0 < padicValNat 2 n :=
        one_le_padicValNat_of_dvd hn.2.ne' (two_dvd_of_isUnitaryPerfect hn)
      omega
    obtain ⟨s₀, u, hu, ha_eq⟩ := Nat.exists_eq_two_pow_mul_odd ha0
    have hs20 : 20 ≤ s₀ := by
      have h20' : 2 ^ 20 ∣ 2 ^ s₀ * u := ha_eq ▸ h20
      have hcop : Nat.Coprime (2 ^ 20) u := (Nat.coprime_two_left.mpr hu).pow_left 20
      exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp (hcop.dvd_of_dvd_mul_right h20')
    have hExt : ∀ t ∈ ({21,22,23,25,26,27,28,29,30,31,32,36,37,38,39} : Finset ℕ),
        padicValNat 2 n % 2 ^ (t + 1) ≠ 2 ^ t := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact kill_t21 hn hS he
      · exact kill_t22 hn hS he
      · exact kill_t23 hn hS he
      · exact kill_t25 hn hS he
      · exact kill_t26 hn hS he
      · exact kill_t27 hn hS he
      · exact kill_t28 hn hS he
      · exact kill_t29 hn hS he
      · exact kill_t30 hn hS he
      · exact kill_t31 hn hS he
      · exact kill_t32 hn hS he
      · exact kill_t36 hn hS he
      · exact kill_t37 hn hS he
      · exact kill_t38 hn hS he
      · exact kill_t39 hn hS he
    have hQuartic : ∀ r x y : ℕ, r.Prime → r % 5 = 4 → Odd y → r = x ^ 2 + 16 * y ^ 2 →
        padicValNat 2 n % ((r - 1) / 2) ≠ (r - 1) / 4 :=
      fun r x y hr hr5 hy hxy => quartic_sieve hn hS he hr hr5 hy hxy
    have hSeed : ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
        2 ^ 22 ∣ q - 1 ∧ ¬ ∃ j k : ℕ, q + 1 = 2 ^ j * 3 ^ k := by
      intro q hq hqd
      refine ⟨lucas_seed_congruence ha0 (t := 20) (by decide) h20 hq hqd, ?_⟩
      rintro ⟨j, k, hsm⟩
      exact no_smooth_seed ha0 ((by decide : 8 ∣ 2 ^ 20).trans h20) hq hqd hsm
    by_cases hFp : (2 ^ (2 ^ s₀) + 1).Prime
    · have hF_all : ∀ s : ℕ, padicValNat 2 n % 2 ^ (s + 1) = 2 ^ s → (2 ^ (2 ^ s) + 1).Prime := by
        intro s hs
        rw [(mod_two_pow_unique hu ha_eq).mp hs]
        exact hFp
      have hSieve_all : ∀ s : ℕ, padicValNat 2 n % 2 ^ (s + 1) = 2 ^ s →
          (∀ r : ℕ, r.Prime → r % 40 = 19 → 2 ^ s % (r / 2) ≠ 1) ∧ ¬ 8 ∣ s ∧ ¬ 10 ∣ s := by
        intro s hs
        have hss : s = s₀ := (mod_two_pow_unique hu ha_eq).mp hs
        exact prime_fermat_sieve hn hS he (by omega) hs (hss ▸ hFp)
      intro t ht
      exact (hB1 n hn hS heLarge he se s₁ s₂ s₃ hE hA h20 hExt hQuartic hSeed hF_all hSieve_all t ht).trans
        ((le_max_left B1 B2).trans (le_max_left _ _))
    · by_cases hu1 : u = 1
      · have ha_pow : padicValNat 2 n = 2 ^ s₀ := by rw [ha_eq, hu1, mul_one]
        have hPure : ∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n → p = 2 := by
          intro p hp hp_dvd
          rw [ha_pow] at hp_dvd
          exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp_dvd)
        have hTwo : ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ < q₂ ∧
            q₁ ∣ 2 ^ padicValNat 2 n + 1 ∧ q₂ ∣ 2 ^ padicValNat 2 n + 1 :=
          two_distinct_factors_of_composite_fermat hn hS
            ((by decide : 2 ∣ 2 ^ 20).trans h20) ha0 (by rwa [ha_pow])
        intro t ht
        exact (hB2 n hn hS heLarge he se s₁ s₂ s₃ hE hA h20 hExt hQuartic hSeed hPure hTwo t ht).trans
          ((le_max_right B1 B2).trans (le_max_left _ _))
      · have hMixed : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ padicValNat 2 n := by
          let p := u.minFac
          have hp : p.Prime := Nat.minFac_prime hu1
          have hpu : p ∣ u := Nat.minFac_dvd u
          have hp2 : p ≠ 2 := by
            rintro heq
            have h2u : 2 ∣ u := heq ▸ hpu
            have hodd := Nat.odd_iff.mp hu
            have hmod := Nat.dvd_iff_mod_eq_zero.mp h2u
            omega
          exact ⟨p, hp, hp2, ha_eq ▸ hpu.mul_left (2 ^ s₀)⟩
        have hFnp_all : ∀ s : ℕ, padicValNat 2 n % 2 ^ (s + 1) = 2 ^ s → ¬ (2 ^ (2 ^ s) + 1).Prime := by
          intro s hs
          rw [(mod_two_pow_unique hu ha_eq).mp hs]
          exact hFp
        intro t ht
        exact (hB3 n hn hS heLarge he se s₁ s₂ s₃ hE hA h20 hExt hQuartic hSeed hMixed hFnp_all t ht).trans
          ((le_max_left B3 16).trans (le_max_right _ _))
  · intro t ht
    have h32 : padicValNat 2 n % 64 ≠ 32 := by
      have h := s₁ 32 (by simp)
      simpa using h
    have h64 : padicValNat 2 n % 128 ≠ 64 := by
      have h := s₁ 64 (by simp)
      simpa using h
    have h128 : padicValNat 2 n % 256 ≠ 128 := by
      have h := s₂ 128 (by simp)
      simpa using h
    have hnot5 : ¬ 2 ^ 5 ∣ padicValNat 2 n :=
      fun h5 => h20 (v2_gap hn hS he h32 h64 h128 h5)
    have ht4 : t ≤ 4 := by
      by_contra hge
      exact hnot5 ((Nat.pow_dvd_pow 2 (by omega)).trans ht)
    have hpow_le : 2 ^ t ≤ 16 :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) ht4).trans (by decide)
    exact hpow_le.trans ((le_max_right B3 16).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
