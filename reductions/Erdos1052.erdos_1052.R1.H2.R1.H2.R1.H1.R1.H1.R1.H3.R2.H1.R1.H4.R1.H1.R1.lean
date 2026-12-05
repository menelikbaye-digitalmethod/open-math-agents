import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1

/-!
The Fermat factor F_12 divides the binary seed in the pure half-order
4096 case. Its five named prime divisors and two further coprime
divisors congruent to 2 modulo 3 force at least seven distinct repeated
seed primes. The known five and the thick-product condition force a
separate repeated prime below 220000. A modular census up to 220000
shows it has to be supplied by an odd component. Branch on whether
such a supplier occurs exactly once.

The F_12 divisors are listed at https://www.fermatsearch.org/news.html.
The primality, divisibility and coprimality used here are checked in Lean.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.Erdos1052H3R2H1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2 (direct_order_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

private theorem two_power_neg_one {r a : ℕ} (hd : r ∣ 2 ^ a + 1) :
    (2 : ZMod r) ^ a = -1 := by
  have hz : ((2 ^ a + 1 : ℕ) : ZMod r) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  exact eq_neg_of_add_eq_zero_left hz

private theorem neg_one_ne_one {r : ℕ} (hr : 2 < r) : (-1 : ZMod r) ≠ 1 := by
  intro h
  have hz : (2 : ZMod r) = 0 := by linear_combination -h
  have h2 : ((2 : ℕ) : ZMod r) = 0 := by exact_mod_cast hz
  exact (not_le_of_gt hr) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 r).mp h2))

private theorem excludes_odd_period {r a t : ℕ} (hr : 2 < r) (ha : 4096 ∣ a)
    (ht : t % 2 = 1) (hpow : (2 : ZMod r) ^ (4096 * t) = 1)
    (hd : r ∣ 2 ^ a + 1) : False := by
  obtain ⟨s, rfl⟩ := ha
  have haNeg := two_power_neg_one hd
  have hh : ((2 : ZMod r) ^ (4096 * s)) ^ t = -1 := by
    rw [haNeg, (Nat.odd_iff.mpr ht).neg_one_pow]
  have h1 : ((2 : ZMod r) ^ (4096 * s)) ^ t = 1 := by
    rw [← pow_mul, mul_assoc, mul_comm s t, ← mul_assoc, pow_mul, hpow, one_pow]
  exact neg_one_ne_one hr (hh.symm.trans h1)

private theorem prime_26017793 : Nat.Prime 26017793 := by
  refine lucas_primality 26017793 (3 : ZMod 26017793) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 26017793) (a := 3)
      (e1 := 0) (e2 := 3252224) (r1 := 1) (r2 := 16282708)
      [true, true, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 26017793) (a := 3)
      (e1 := 3252224) (e2 := 26017792) (r1 := 16282708) (r2 := 1)
      [false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    simpa using proof1
  · have hfac : 26017793 - 1 = 2^16 * 397 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (26017793 - 1) / 397 = 65536 by norm_num]
      have proof0 := zmod_pow_chunk (p := 26017793) (a := 3)
        (e1 := 0) (e2 := 65536) (r1 := 1) (r2 := 6782830)
        [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 26017793) ^ 65536 = ((6782830 : ℕ) : ZMod 26017793) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (26017793 - 1) / 2 = 13008896 by norm_num]
    have proof0 := zmod_pow_chunk (p := 26017793) (a := 3)
      (e1 := 0) (e2 := 3252224) (r1 := 1) (r2 := 16282708)
      [true, true, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 26017793) (a := 3)
      (e1 := 3252224) (e2 := 13008896) (r1 := 16282708) (r2 := 26017792)
      [false, false] proof0 (by decide +kernel) (by decide +kernel)
    have hpow : (3 : ZMod 26017793) ^ 13008896 = ((26017792 : ℕ) : ZMod 26017793) := by
      simpa using proof1
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_63766529 : Nat.Prime 63766529 := by
  refine lucas_primality 63766529 (13 : ZMod 63766529) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 63766529) (a := 13)
      (e1 := 0) (e2 := 3985408) (r1 := 1) (r2 := 43464547)
      [true, true, true, true, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 63766529) (a := 13)
      (e1 := 3985408) (e2 := 63766528) (r1 := 43464547) (r2 := 1)
      [false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    simpa using proof1
  · have hfac : 63766529 - 1 = 2^16 * 7 * 139 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (63766529 - 1) / 139 = 458752 by norm_num]
      have proof0 := zmod_pow_chunk (p := 63766529) (a := 13)
        (e1 := 0) (e2 := 458752) (r1 := 1) (r2 := 36823255)
        [true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (13 : ZMod 63766529) ^ 458752 = ((36823255 : ℕ) : ZMod 63766529) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (63766529 - 1) / 7 = 9109504 by norm_num]
      have proof0 := zmod_pow_chunk (p := 63766529) (a := 13)
        (e1 := 0) (e2 := 2277376) (r1 := 1) (r2 := 19308537)
        [true, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 63766529) (a := 13)
        (e1 := 2277376) (e2 := 9109504) (r1 := 19308537) (r2 := 59264981)
        [false, false] proof0 (by decide +kernel) (by decide +kernel)
      have hpow : (13 : ZMod 63766529) ^ 9109504 = ((59264981 : ℕ) : ZMod 63766529) := by
        simpa using proof1
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (63766529 - 1) / 2 = 31883264 by norm_num]
    have proof0 := zmod_pow_chunk (p := 63766529) (a := 13)
      (e1 := 0) (e2 := 3985408) (r1 := 1) (r2 := 43464547)
      [true, true, true, true, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 63766529) (a := 13)
      (e1 := 3985408) (e2 := 31883264) (r1 := 43464547) (r2 := 63766528)
      [false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    have hpow : (13 : ZMod 63766529) ^ 31883264 = ((63766528 : ℕ) : ZMod 63766529) := by
      simpa using proof1
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_211153 : Nat.Prime 211153 := by
  refine lucas_primality 211153 (5 : ZMod 211153) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 211153) (a := 5)
      (e1 := 0) (e2 := 211152) (r1 := 1) (r2 := 1)
      [true, true, false, false, true, true, true, false, false, false, true, true, false, true, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 211153 - 1 = 2^4 * 3 * 53 * 83 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (211153 - 1) / 83 = 2544 by norm_num]
      have proof0 := zmod_pow_chunk (p := 211153) (a := 5)
        (e1 := 0) (e2 := 2544) (r1 := 1) (r2 := 26513)
        [true, false, false, true, true, true, true, true, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (5 : ZMod 211153) ^ 2544 = ((26513 : ℕ) : ZMod 211153) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (211153 - 1) / 53 = 3984 by norm_num]
      have proof0 := zmod_pow_chunk (p := 211153) (a := 5)
        (e1 := 0) (e2 := 3984) (r1 := 1) (r2 := 167610)
        [true, true, true, true, true, false, false, true, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (5 : ZMod 211153) ^ 3984 = ((167610 : ℕ) : ZMod 211153) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (211153 - 1) / 3 = 70384 by norm_num]
      have proof0 := zmod_pow_chunk (p := 211153) (a := 5)
        (e1 := 0) (e2 := 70384) (r1 := 1) (r2 := 21801)
        [true, false, false, false, true, false, false, true, false, true, true, true, true, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (5 : ZMod 211153) ^ 70384 = ((21801 : ℕ) : ZMod 211153) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (211153 - 1) / 2 = 105576 by norm_num]
    have proof0 := zmod_pow_chunk (p := 211153) (a := 5)
      (e1 := 0) (e2 := 105576) (r1 := 1) (r2 := 211152)
      [true, true, false, false, true, true, true, false, false, false, true, true, false, true, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have hpow : (5 : ZMod 211153) ^ 105576 = ((211152 : ℕ) : ZMod 211153) := by
      simpa using proof0
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_190274191361 : Nat.Prime 190274191361 := by
  refine lucas_primality 190274191361 (3 : ZMod 190274191361) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 190274191361) (a := 3)
      (e1 := 0) (e2 := 2903353) (r1 := 1) (r2 := 75169513341)
      [true, false, true, true, false, false, false, true, false, false, true, true, false, true, false, false, true, true, true, false, false, true] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 190274191361) (a := 3)
      (e1 := 2903353) (e2 := 190274191360) (r1 := 75169513341) (r2 := 1)
      [true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    simpa using proof1
  · have hfac : 190274191361 - 1 = 2^14 * 5 * 11 * 211153 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_211153).mp hlast
      subst q
      rw [show (190274191361 - 1) / 211153 = 901120 by norm_num]
      have proof0 := zmod_pow_chunk (p := 190274191361) (a := 3)
        (e1 := 0) (e2 := 901120) (r1 := 1) (r2 := 21662065745)
        [true, true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 190274191361) ^ 901120 = ((21662065745 : ℕ) : ZMod 190274191361) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (190274191361 - 1) / 11 = 17297653760 by norm_num]
      have proof0 := zmod_pow_chunk (p := 190274191361) (a := 3)
        (e1 := 0) (e2 := 2111530) (r1 := 1) (r2 := 72825774229)
        [true, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, true, false, true, false, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 190274191361) (a := 3)
        (e1 := 2111530) (e2 := 17297653760) (r1 := 72825774229) (r2 := 75995081630)
        [false, false, false, false, false, false, false, false, false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 190274191361) ^ 17297653760 = ((75995081630 : ℕ) : ZMod 190274191361) := by
        simpa using proof1
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (190274191361 - 1) / 5 = 38054838272 by norm_num]
      have proof0 := zmod_pow_chunk (p := 190274191361) (a := 3)
        (e1 := 0) (e2 := 2322683) (r1 := 1) (r2 := 98985796238)
        [true, false, false, false, true, true, false, true, true, true, false, false, false, false, true, true, true, true, true, false, true, true] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 190274191361) (a := 3)
        (e1 := 2322683) (e2 := 38054838272) (r1 := 98985796238) (r2 := 143396534158)
        [false, false, false, false, false, false, false, false, false, false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 190274191361) ^ 38054838272 = ((143396534158 : ℕ) : ZMod 190274191361) := by
        simpa using proof1
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (190274191361 - 1) / 2 = 95137095680 by norm_num]
    have proof0 := zmod_pow_chunk (p := 190274191361) (a := 3)
      (e1 := 0) (e2 := 2903353) (r1 := 1) (r2 := 75169513341)
      [true, false, true, true, false, false, false, true, false, false, true, true, false, true, false, false, true, true, true, false, false, true] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 190274191361) (a := 3)
      (e1 := 2903353) (e2 := 95137095680) (r1 := 75169513341) (r2 := 190274191360)
      [true, true, false, false, false, false, false, false, false, false, false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    have hpow : (3 : ZMod 190274191361) ^ 95137095680 = ((190274191360 : ℕ) : ZMod 190274191361) := by
      simpa using proof1
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_18451 : Nat.Prime 18451 := by
  refine lucas_primality 18451 (3 : ZMod 18451) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 18451) (a := 3)
      (e1 := 0) (e2 := 18450) (r1 := 1) (r2 := 1)
      [true, false, false, true, false, false, false, false, false, false, true, false, false, true, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 18451 - 1 = 2 * 3^2 * 5^2 * 41 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (18451 - 1) / 41 = 450 by norm_num]
      have proof0 := zmod_pow_chunk (p := 18451) (a := 3)
        (e1 := 0) (e2 := 450) (r1 := 1) (r2 := 12594)
        [true, true, true, false, false, false, false, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 18451) ^ 450 = ((12594 : ℕ) : ZMod 18451) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (18451 - 1) / 5 = 3690 by norm_num]
      have proof0 := zmod_pow_chunk (p := 18451) (a := 3)
        (e1 := 0) (e2 := 3690) (r1 := 1) (r2 := 844)
        [true, true, true, false, false, true, true, false, true, false, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 18451) ^ 3690 = ((844 : ℕ) : ZMod 18451) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (18451 - 1) / 3 = 6150 by norm_num]
      have proof0 := zmod_pow_chunk (p := 18451) (a := 3)
        (e1 := 0) (e2 := 6150) (r1 := 1) (r2 := 10076)
        [true, true, false, false, false, false, false, false, false, false, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 18451) ^ 6150 = ((10076 : ℕ) : ZMod 18451) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (18451 - 1) / 2 = 9225 by norm_num]
    have proof0 := zmod_pow_chunk (p := 18451) (a := 3)
      (e1 := 0) (e2 := 9225) (r1 := 1) (r2 := 18450)
      [true, false, false, true, false, false, false, false, false, false, true, false, false, true] (by simp) (by decide +kernel) (by decide +kernel)
    have hpow : (3 : ZMod 18451) ^ 9225 = ((18450 : ℕ) : ZMod 18451) := by
      simpa using proof0
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_184511 : Nat.Prime 184511 := by
  refine lucas_primality 184511 (13 : ZMod 184511) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 184511) (a := 13)
      (e1 := 0) (e2 := 184510) (r1 := 1) (r2 := 1)
      [true, false, true, true, false, true, false, false, false, false, true, false, true, true, true, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 184511 - 1 = 2 * 5 * 18451 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_18451).mp hlast
      subst q
      rw [show (184511 - 1) / 18451 = 10 by norm_num]
      have proof0 := zmod_pow_chunk (p := 184511) (a := 13)
        (e1 := 0) (e2 := 10) (r1 := 1) (r2 := 175644)
        [true, false, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (13 : ZMod 184511) ^ 10 = ((175644 : ℕ) : ZMod 184511) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (184511 - 1) / 5 = 36902 by norm_num]
      have proof0 := zmod_pow_chunk (p := 184511) (a := 13)
        (e1 := 0) (e2 := 36902) (r1 := 1) (r2 := 54846)
        [true, false, false, true, false, false, false, false, false, false, true, false, false, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (13 : ZMod 184511) ^ 36902 = ((54846 : ℕ) : ZMod 184511) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (184511 - 1) / 2 = 92255 by norm_num]
    have proof0 := zmod_pow_chunk (p := 184511) (a := 13)
      (e1 := 0) (e2 := 92255) (r1 := 1) (r2 := 184510)
      [true, false, true, true, false, true, false, false, false, false, true, false, true, true, true, true, true] (by simp) (by decide +kernel) (by decide +kernel)
    have hpow : (13 : ZMod 184511) ^ 92255 = ((184510 : ℕ) : ZMod 184511) := by
      simpa using proof0
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_369023 : Nat.Prime 369023 := by
  refine lucas_primality 369023 (5 : ZMod 369023) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 369023) (a := 5)
      (e1 := 0) (e2 := 369022) (r1 := 1) (r2 := 1)
      [true, false, true, true, false, true, false, false, false, false, true, false, true, true, true, true, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 369023 - 1 = 2 * 184511 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_184511).mp hlast
      subst q
      rw [show (369023 - 1) / 184511 = 2 by norm_num]
      have proof0 := zmod_pow_chunk (p := 369023) (a := 5)
        (e1 := 0) (e2 := 2) (r1 := 1) (r2 := 25)
        [true, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (5 : ZMod 369023) ^ 2 = ((25 : ℕ) : ZMod 369023) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (369023 - 1) / 2 = 184511 by norm_num]
    have proof0 := zmod_pow_chunk (p := 369023) (a := 5)
      (e1 := 0) (e2 := 184511) (r1 := 1) (r2 := 369022)
      [true, false, true, true, false, true, false, false, false, false, true, false, true, true, true, true, true, true] (by simp) (by decide +kernel) (by decide +kernel)
    have hpow : (5 : ZMod 369023) ^ 184511 = ((369022 : ℕ) : ZMod 369023) := by
      simpa using proof0
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_29521841 : Nat.Prime 29521841 := by
  refine lucas_primality 29521841 (3 : ZMod 29521841) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 29521841) (a := 3)
      (e1 := 0) (e2 := 3690230) (r1 := 1) (r2 := 4972279)
      [true, true, true, false, false, false, false, true, false, false, true, true, true, false, true, true, true, true, false, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 29521841) (a := 3)
      (e1 := 3690230) (e2 := 29521840) (r1 := 4972279) (r2 := 1)
      [false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    simpa using proof1
  · have hfac : 29521841 - 1 = 2^4 * 5 * 369023 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_369023).mp hlast
      subst q
      rw [show (29521841 - 1) / 369023 = 80 by norm_num]
      have proof0 := zmod_pow_chunk (p := 29521841) (a := 3)
        (e1 := 0) (e2 := 80) (r1 := 1) (r2 := 959861)
        [true, false, true, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 29521841) ^ 80 = ((959861 : ℕ) : ZMod 29521841) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (29521841 - 1) / 5 = 5904368 by norm_num]
      have proof0 := zmod_pow_chunk (p := 29521841) (a := 3)
        (e1 := 0) (e2 := 2952184) (r1 := 1) (r2 := 18618188)
        [true, false, true, true, false, true, false, false, false, false, true, false, true, true, true, true, true, true, true, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 29521841) (a := 3)
        (e1 := 2952184) (e2 := 5904368) (r1 := 18618188) (r2 := 28715234)
        [false] proof0 (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 29521841) ^ 5904368 = ((28715234 : ℕ) : ZMod 29521841) := by
        simpa using proof1
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (29521841 - 1) / 2 = 14760920 by norm_num]
    have proof0 := zmod_pow_chunk (p := 29521841) (a := 3)
      (e1 := 0) (e2 := 3690230) (r1 := 1) (r2 := 4972279)
      [true, true, true, false, false, false, false, true, false, false, true, true, true, false, true, true, true, true, false, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 29521841) (a := 3)
      (e1 := 3690230) (e2 := 14760920) (r1 := 4972279) (r2 := 29521840)
      [false, false] proof0 (by decide +kernel) (by decide +kernel)
    have hpow : (3 : ZMod 29521841) ^ 14760920 = ((29521840 : ℕ) : ZMod 29521841) := by
      simpa using proof1
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_1256132134125569 : Nat.Prime 1256132134125569 := by
  refine lucas_primality 1256132134125569 (3 : ZMod 1256132134125569) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 1256132134125569) (a := 3)
      (e1 := 0) (e2 := 2339728) (r1 := 1) (r2 := 589499174086953)
      [true, false, false, false, true, true, true, false, true, true, false, false, true, true, true, false, false, true, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 1256132134125569) (a := 3)
      (e1 := 2339728) (e2 := 9813532297856) (r1 := 589499174086953) (r2 := 1059014895531657)
      [false, true, true, false, true, true, false, true, false, false, true, false, true, false, true, false, false, false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    have proof2 := zmod_pow_chunk (p := 1256132134125569) (a := 3)
      (e1 := 9813532297856) (e2 := 1256132134125568) (r1 := 1059014895531657) (r2 := 1)
      [false, false, false, false, false, false, false] proof1 (by decide +kernel) (by decide +kernel)
    simpa using proof2
  · have hfac : 1256132134125569 - 1 = 2^14 * 7^2 * 53 * 29521841 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_29521841).mp hlast
      subst q
      rw [show (1256132134125569 - 1) / 29521841 = 42549248 by norm_num]
      have proof0 := zmod_pow_chunk (p := 1256132134125569) (a := 3)
        (e1 := 0) (e2 := 2659328) (r1 := 1) (r2 := 344847660300586)
        [true, false, true, false, false, false, true, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 1256132134125569) (a := 3)
        (e1 := 2659328) (e2 := 42549248) (r1 := 344847660300586) (r2 := 537359989796777)
        [false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 1256132134125569) ^ 42549248 = ((537359989796777 : ℕ) : ZMod 1256132134125569) := by
        simpa using proof1
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1256132134125569 - 1) / 53 = 23700606304256 by norm_num]
      have proof0 := zmod_pow_chunk (p := 1256132134125569) (a := 3)
        (e1 := 0) (e2 := 2825332) (r1 := 1) (r2 := 815146167038749)
        [true, false, true, false, true, true, false, false, false, true, true, true, false, false, false, true, true, true, false, true, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 1256132134125569) (a := 3)
        (e1 := 2825332) (e2 := 11850303152128) (r1 := 815146167038749) (r2 := 1094519691667281)
        [false, true, true, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
      have proof2 := zmod_pow_chunk (p := 1256132134125569) (a := 3)
        (e1 := 11850303152128) (e2 := 23700606304256) (r1 := 1094519691667281) (r2 := 159358420649732)
        [false] proof1 (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 1256132134125569) ^ 23700606304256 = ((159358420649732 : ℕ) : ZMod 1256132134125569) := by
        simpa using proof2
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (1256132134125569 - 1) / 7 = 179447447732224 by norm_num]
      have proof0 := zmod_pow_chunk (p := 1256132134125569) (a := 3)
        (e1 := 0) (e2 := 2673975) (r1 := 1) (r2 := 1173804741812580)
        [true, false, true, false, false, false, true, true, false, false, true, true, false, true, false, false, true, true, false, true, true, true] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 1256132134125569) (a := 3)
        (e1 := 2673975) (e2 := 11215465483264) (r1 := 1173804741812580) (r2 := 108013813068335)
        [false, true, false, true, true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
      have proof2 := zmod_pow_chunk (p := 1256132134125569) (a := 3)
        (e1 := 11215465483264) (e2 := 179447447732224) (r1 := 108013813068335) (r2 := 570934364061052)
        [false, false, false, false] proof1 (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 1256132134125569) ^ 179447447732224 = ((570934364061052 : ℕ) : ZMod 1256132134125569) := by
        simpa using proof2
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (1256132134125569 - 1) / 2 = 628066067062784 by norm_num]
    have proof0 := zmod_pow_chunk (p := 1256132134125569) (a := 3)
      (e1 := 0) (e2 := 2339728) (r1 := 1) (r2 := 589499174086953)
      [true, false, false, false, true, true, true, false, true, true, false, false, true, true, true, false, false, true, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 1256132134125569) (a := 3)
      (e1 := 2339728) (e2 := 9813532297856) (r1 := 589499174086953) (r2 := 1059014895531657)
      [false, true, true, false, true, true, false, true, false, false, true, false, true, false, true, false, false, false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    have proof2 := zmod_pow_chunk (p := 1256132134125569) (a := 3)
      (e1 := 9813532297856) (e2 := 628066067062784) (r1 := 1059014895531657) (r2 := 1256132134125568)
      [false, false, false, false, false, false] proof1 (by decide +kernel) (by decide +kernel)
    have hpow : (3 : ZMod 1256132134125569) ^ 628066067062784 = ((1256132134125568 : ℕ) : ZMod 1256132134125569) := by
      simpa using proof2
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem simple_factorization {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ n) (hnot : q ∉ S) :
    n.factorization q = 1 := by
  have hp := hq.factorization_pos_of_dvd hn hd
  have hlt : ¬ 2 ≤ n.factorization q :=
    fun h => hnot ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn).mpr h⟩)
  omega

private theorem seed_two_dvd {n : ℕ} (ha : 0 < padicValNat 2 n) : 2 ∣ n := by
  apply Nat.dvd_of_factorization_pos
  rw [Nat.factorization_def n Nat.prime_two]
  exact ha.ne'

private theorem has_charge (m : ℕ) (hm : m % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 3 = 2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    obtain ⟨k, hk⟩ := Nat.minFac_dvd m
    change m = p * k at hk
    by_cases hcharge : p % 3 = 2
    · exact ⟨p, hp, ⟨k, hk⟩, hcharge⟩
    have hmod : 2 = (p % 3 * (k % 3)) % 3 := by
      calc
        2 = m % 3 := hm.symm
        _ = (p % 3 * (k % 3)) % 3 := by rw [hk, Nat.mul_mod]
    have hpmod : p % 3 = 1 := by
      by_contra hne
      have hzero : p % 3 = 0 := by omega
      simp [hzero] at hmod
    have hkmod : k % 3 = 2 := by simpa [hpmod] using hmod.symm
    have hkpos : 0 < k := by
      by_contra! h
      have he : k = 0 := by omega
      simp [he] at hk
      omega
    have hlt : k < m := by nlinarith [hp.two_le]
    obtain ⟨q, hq, hqk, hq3⟩ := ih k hlt hkmod
    exact ⟨q, hq, hqk.trans ⟨p, hk.trans (mul_comm _ _)⟩, hq3⟩

/- If p and 5 were simple, their two contributions of 3 would force
3 itself into the repeated support. The support bound rules that out. -/
private theorem charge_repeats {n p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hmin : ∀ q ∈ S, 128 ≤ q) (h5 : 5 ∣ n) (hp : p.Prime)
    (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hpn : p ∣ n) (hpc : p % 3 = 2) : p ∈ S := by
  by_contra hpout
  have h5out : 5 ∉ S := fun h => (by decide : ¬128 ≤ (5 : ℕ)) (hmin 5 h)
  have h5e := simple_factorization hn.2.ne' hS (by norm_num : Nat.Prime 5)
    (by decide) h5 h5out
  have hpe := simple_factorization hn.2.ne' hS hp hp2 hpn hpout
  have h5prime : Nat.Prime 5 := by norm_num
  have h5mem := Nat.mem_primeFactors.mpr ⟨h5prime, h5, hn.2.ne'⟩
  have hpmem := Finset.mem_erase.mpr ⟨hp5, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩⟩
  let f := fun q : ℕ => 1 + q^n.factorization q
  have h5src : 3 ∣ f 5 := by simp only [f, h5e, pow_one]; decide
  have hpsrc : 3 ∣ f p := by
    simp only [f, hpe, pow_one]
    apply Nat.dvd_of_mod_eq_zero
    omega
  have hd : 3 ∣ ∏ q ∈ n.primeFactors.erase 5, f q :=
    hpsrc.trans (Finset.dvd_prod_of_mem f hpmem)
  have hrep : 3^2 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, ← Finset.mul_prod_erase n.primeFactors f h5mem]
    simpa [pow_two] using mul_dvd_mul h5src hd
  have h3 := (by decide : (3^2 : ℕ).Coprime 2).dvd_of_dvd_mul_left hrep
  exact (by decide : ¬128 ≤ (3 : ℕ)) (hmin 3 ((hS 3).mpr ⟨by norm_num, by decide, h3⟩))

set_option maxRecDepth 4096 in
private theorem isolated_seed {a p : ℕ} (hres : a % 8192 = 4096)
    (hp : p.Prime) (hp2 : 2 < p) (hbound : p < 220000) (hpseed : p ∣ 2^a+1) :
    p = 114689 := by
  have h4096 : 2^12 ∣ a := by
    change 4096 ∣ a
    omega
  have hpmod : 8192 ∣ p-1 := direct_order_dvd (k := 12) hp hp2 h4096 hpseed
  obtain ⟨j,hj⟩ := hpmod
  have hp_eq : p = 8192*j+1 := by omega
  have hj1 : 1 ≤ j := by omega
  have hj26 : j ≤ 26 := by omega
  have hcover : p ∈ ([40961,65537,114689,147457,163841,188417] : List ℕ) := by
    have htable : ∀ i ∈ List.range' 1 26,
        8192*i+1 ∈ ([40961,65537,114689,147457,163841,188417] : List ℕ) ∨
        ∃ f ∈ ([3,5,7,11,13,17,71,97] : List ℕ), 1 < f ∧ f < 8192*i+1 ∧ f ∣ 8192*i+1 :=
      by decide +kernel
    rcases htable j (List.mem_range'.mpr ⟨j-1,by omega,by omega⟩) with hg | ⟨f,_,hf,hfp,hfd⟩
    · rwa [hp_eq]
    · rw [←hp_eq] at hfp hfd
      exact (hfp.ne ((hp.dvd_iff_eq (ne_of_gt hf)).mp hfd).symm).elim
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcover
  rcases hcover with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (excludes_odd_period hp2 h4096 (by decide : 5%2=1)
      (zmod_pow_one_bits (p := 40961) (a := 2) (e := 4096*5) [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false]
        (by decide +kernel) (by decide +kernel)) hpseed).elim
  · exact (excludes_odd_period hp2 h4096 (by decide : 1%2=1)
      (zmod_pow_one_bits (p := 65537) (a := 2) (e := 4096*1) [true, false, false, false, false, false, false, false, false, false, false, false, false]
        (by decide +kernel) (by decide +kernel)) hpseed).elim
  · rfl
  · exact (excludes_odd_period hp2 h4096 (by decide : 9%2=1)
      (zmod_pow_one_bits (p := 147457) (a := 2) (e := 4096*9) [true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false]
        (by decide +kernel) (by decide +kernel)) hpseed).elim
  · have hpow : (2 : ZMod 163841)^40960 = -1 := by
      have h := zmod_pow_chunk (p := 163841) (a := 2) (e1 := 0) (r1 := 1)
        (e2 := 40960) (r2 := 163840) [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false]
        (by simp) (by decide +kernel) (by decide +kernel)
      have heq : (2 : ZMod 163841)^40960 = ((163840 : ℕ) : ZMod 163841) := by
        simpa only [Nat.cast_ofNat] using h
      rw [heq]
      decide +kernel
    have he : a = 4096*(2*(a/8192)+1) := by omega
    have hleft : ((2 : ZMod 163841)^a)^10 = 1 := by
      rw [two_power_neg_one hpseed]
      norm_num
    have hexponent : a*10 = 40960*(2*(a/8192)+1) := by omega
    have hright : ((2 : ZMod 163841)^a)^10 = -1 := calc
      _ = ((2 : ZMod 163841)^40960)^(2*(a/8192)+1) := by
        rw [←pow_mul,←pow_mul,hexponent]
      _ = -1 := by
        rw [hpow, (show Odd (2*(a/8192)+1) from ⟨_,rfl⟩).neg_one_pow]
    exact (neg_one_ne_one hp2 (hright.symm.trans hleft)).elim
  · exact (excludes_odd_period hp2 h4096 (by decide : 23%2=1)
      (zmod_pow_one_bits (p := 188417) (a := 2) (e := 4096*23) [true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false]
        (by decide +kernel) (by decide +kernel)) hpseed).elim

private def knownFive : Finset ℕ :=
  {114689,26017793,63766529,190274191361,1256132134125569}

private def extraDivisor : ℕ := 568630647535356955169033410940867804839360742060818433
private def remainingDivisor : ℕ := 40386086203521847842442038116961395908045388225743593887534051882867088867451422279926227658353369309602134937818767935489955578234805439581534625494985324713549730074875381338741302421655631135507379857269344735228428553001352597596691638801743636629329355013511352942721273050339170429834278987040381747960884411851433916486144170476008852597093750739127802680309124526032940172579802008470093339990359384991503503614458710698904103258512429909701566697333753540519871100983916899540657050034590964623607736274756781417764221105569531562147057912826327014822324375878810085123801163054580870423717464500275259286644790292287618742984022979008217487409481420224445378839089353872030913057691176817044086502550278535272750787424451118761716552849620868806555149154293300951201837849814408323169458959040706805689440625767829357238882085766112685307073105174963070427573702738362159098805163558648031695168433171835632969724871377060199849541218845177450315677176119955499412825504179204908105894697957170244421770769366517833025139901383316838896066622320648993411213811241118825043233830644947321875736006536117418021434702300430337

private theorem seed_groups :
    2^4096+1 = (114689*26017793*63766529*190274191361*1256132134125569) *
      (extraDivisor * remainingDivisor) := by decide +kernel

private theorem fixed_support {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hmin : ∀ p ∈ S, 128 ≤ p) (h5 : 5 ∣ n)
    (ha : padicValNat 2 n % 8192 = 4096) (hr : 114689 ∈ S) :
    knownFive ⊆ S ∧ ∃ T : Finset ℕ, T ⊆ S ∧ 7 ≤ T.card ∧
      ∀ p ∈ T, p ∣ 2^padicValNat 2 n + 1 := by
  classical
  have haPos : 0 < padicValNat 2 n := by omega
  have h2 : 2 ∣ n := seed_two_dvd haPos
  have hf : 2^4096+1 ∣ 2^padicValNat 2 n+1 := by
    have he : padicValNat 2 n = 4096*(2*(padicValNat 2 n / 8192)+1) := by omega
    conv_rhs => rw [he,pow_mul]
    simpa only [one_pow] using (Odd.nat_add_dvd_pow_add_pow (2^4096) 1
      (n := 2*(padicValNat 2 n / 8192)+1) ⟨_,rfl⟩)
  have forceRepeat {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
      (hmod : p%3=2) (hseed : p ∣ 2^4096+1) : p ∈ S := by
    have hd := hseed.trans hf
    have hpn : p ∣ n := by
      apply component_dvd hn Nat.prime_two h2 hp hp2
      rwa [Nat.factorization_def n Nat.prime_two]
    exact charge_repeats hn hS hmin h5 hp hp2 hp5 hpn hmod
  have q26017793 : 26017793 ∈ S := forceRepeat prime_26017793
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have q63766529 : 63766529 ∈ S := forceRepeat prime_63766529
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have q190274191361 : 190274191361 ∈ S := forceRepeat prime_190274191361
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have q1256132134125569 : 1256132134125569 ∈ S := forceRepeat prime_1256132134125569
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have hT : knownFive ⊆ S := by
    simp [knownFive, Finset.insert_subset_iff, hr, q26017793, q63766529,
      q190274191361, q1256132134125569]
  obtain ⟨u, hu, hud, hu3⟩ := has_charge extraDivisor (by decide +kernel)
  obtain ⟨v, hv, hvd, hv3⟩ := has_charge remainingDivisor (by decide +kernel)
  have hu2 : u ≠ 2 := fun h => (by decide +kernel : ¬2 ∣ extraDivisor) (h ▸ hud)
  have hv2 : v ≠ 2 := fun h => (by decide +kernel : ¬2 ∣ remainingDivisor) (h ▸ hvd)
  have hu5 : u ≠ 5 := fun h => (by decide +kernel : ¬5 ∣ extraDivisor) (h ▸ hud)
  have hv5 : v ≠ 5 := fun h => (by decide +kernel : ¬5 ∣ remainingDivisor) (h ▸ hvd)
  have hudSeed : u ∣ 2^4096+1 := by
    rw [seed_groups]
    exact (hud.trans (dvd_mul_right extraDivisor remainingDivisor)).trans (dvd_mul_left _ _)
  have hvdSeed : v ∣ 2^4096+1 := by
    rw [seed_groups]
    exact (hvd.trans (dvd_mul_left remainingDivisor extraDivisor)).trans (dvd_mul_left _ _)
  have huv : u ≠ v := by
    intro h
    have hd := Nat.dvd_gcd hud (h.symm ▸ hvd)
    rw [show Nat.gcd extraDivisor remainingDivisor = 1 by decide +kernel] at hd
    exact hu.not_dvd_one hd
  have huout : u ∉ knownFive := by
    intro h
    simp only [knownFive, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      exact (by decide +kernel : ¬ _ ∣ extraDivisor) hud
  have hvout : v ∉ knownFive := by
    intro h
    simp only [knownFive, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      exact (by decide +kernel : ¬ _ ∣ remainingDivisor) hvd
  have huout' : u ∉ insert v knownFive := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨huv,huout⟩
  have hcard : (insert u (insert v knownFive)).card = 7 := by
    rw [Finset.card_insert_of_notMem huout', Finset.card_insert_of_notMem hvout]
    have : knownFive.card = 5 := by decide +kernel
    omega
  refine ⟨hT, insert u (insert v knownFive), ?_, by omega, ?_⟩
  · exact Finset.insert_subset (forceRepeat hu hu2 hu5 hu3 hudSeed)
      (Finset.insert_subset (forceRepeat hv hv2 hv5 hv3 hvdSeed) hT)
  · intro p hp
    simp only [Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · exact hudSeed.trans hf
    · exact hvdSeed.trans hf
    · simp only [knownFive, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        exact (by decide +kernel : _ ∣ 2^4096+1).trans hf

private theorem small_extra {S : Finset ℕ} (hT : knownFive ⊆ S) (hs : S.card ≤ 20)
    (hthick : (2501 : ℚ)/2500 < ∏ p ∈ S, (1+5/(p:ℚ))) :
    ∃ p ∈ S, p ∉ knownFive ∧ p < 220000 := by
  classical
  by_contra! h
  let weight := fun p : ℕ => 1 + (5:ℚ)/p
  let rest := S \ knownFive
  have hcount : rest.card ≤ 15 := by
    have hfive : knownFive.card = 5 := by decide +kernel
    have hsum := Finset.card_sdiff_of_subset hT
    change rest.card = S.card - knownFive.card at hsum
    omega
  have hb (p : ℕ) (hp : p ∈ rest) : weight p ≤ 1 + (5:ℚ)/220000 := by
    have hp' := Finset.mem_sdiff.mp hp
    have hle : (220000:ℚ) ≤ p := by exact_mod_cast h p hp'.1 hp'.2
    have hdiv : (5:ℚ) / p ≤ 5 / 220000 :=
      div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 5)
        (by norm_num : (0:ℚ) < 220000) hle
    exact add_le_add le_rfl hdiv
  have hg (p : ℕ) (hp : p ∈ rest) : 0 ≤ weight p := by dsimp [weight]; positivity
  have hr : (∏ p ∈ rest, weight p) ≤ (1+(5:ℚ)/220000)^15 := by
    calc
      _ ≤ ∏ _p ∈ rest, (1 + (5:ℚ)/220000) := Finset.prod_le_prod hg hb
      _ = (1+(5:ℚ)/220000)^rest.card := by rw [Finset.prod_const]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hcount
  have hknown : (∏ p ∈ knownFive, weight p) =
      (1+5/(114689:ℚ))*(1+5/26017793)*(1+5/63766529)*
        (1+5/190274191361)*(1+5/1256132134125569) := by decide +kernel
  have hknown0 : 0 ≤ ∏ p ∈ knownFive, weight p :=
    Finset.prod_nonneg fun p _ => by dsimp [weight]; positivity
  change (2501:ℚ)/2500 < ∏ p ∈ S, weight p at hthick
  rw [← Finset.prod_sdiff hT (f := weight)] at hthick
  have hu := mul_le_mul_of_nonneg_right hr hknown0
  rw [hknown] at hu hthick
  have hnum : (1+(5:ℚ)/220000)^15 *
    ((1+5/(114689:ℚ))*(1+5/26017793)*(1+5/63766529)*
      (1+5/190274191361)*(1+5/1256132134125569)) ≤ 2501/2500 := by decide +kernel
  exact (not_lt_of_ge (hu.trans hnum)) hthick

private theorem supply {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hnoseed : ¬ p ∣ 2^padicValNat 2 n + 1) :
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ p ∧ p ∣ q^n.factorization q+1 := by
  let f := fun q : ℕ => 1 + q^n.factorization q
  have hdiv : p ∣ ∏ q ∈ n.primeFactors, f q := by
    rw [prod_eq_two_mul h]
    exact hpn.trans (dvd_mul_left n 2)
  obtain ⟨q,hq,hqdiv⟩ := (hp.prime.dvd_finsetProd_iff f).mp hdiv
  have hd : p ∣ q^n.factorization q+1 := by simpa only [f,add_comm] using hqdiv
  have hnot2 : q ≠ 2 := by
    rintro rfl
    exact hnoseed (by simpa only [Nat.factorization_def n Nat.prime_two] using hd)
  have hnotp : q ≠ p := by
    intro he
    subst q
    have hpos := hp.factorization_pos_of_dvd h.2.ne' hpn
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p hpos.ne')).mp hd)
  exact ⟨q,hq,hnot2,hnotp,hd⟩


def H1 : Prop :=
  let r := 114689
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 2304 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → 2 ≤ S.card → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 → 256 ∣ padicValNat 2 n → ¬ 16384 ∣ padicValNat 2 n →
      padicValNat 2 n % 8192 = 4096 → 8 ≤ S.card →
        (∃ p ∈ S, p ≠ 114689 ∧ p < 220000 ∧ ¬p ∣ 2^padicValNat 2 n+1 ∧
          (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ∉ S ∧ p ∣ q+1)) → padicValNat 2 n ≤ A

def H2 : Prop :=
  let r := 114689
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 2304 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → 2 ≤ S.card → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 → 256 ∣ padicValNat 2 n → ¬ 16384 ∣ padicValNat 2 n →
      padicValNat 2 n % 8192 = 4096 → 8 ≤ S.card →
        (∃ p ∈ S, p ≠ 114689 ∧ p < 220000 ∧ ¬p ∣ 2^padicValNat 2 n+1 ∧
          (¬∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ∉ S ∧ p ∣ q+1) ∧
          (∃ q ∈ S, q ≠ p ∧ p ∣ q^n.factorization q+1)) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1.H1 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hns S hS hdom hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
    h223 h991 h1783 h2304 hthick hcard h20 hr hseed h256 hhigh ha
  have hn0 := hn.2.ne'
  obtain ⟨hknown,T,hTS,h7T,hTseed⟩ :=
    fixed_support hn hS (fun p hp => (hdom p hp).1) h5 ha hr
  obtain ⟨p,hp,hout,hpbound⟩ := small_extra hknown h20 hthick
  have hpR : p ≠ 114689 := fun h => hout (by simp [knownFive,h])
  have hp' := (hS p).mp hp
  have hp2 : 2 < p := (by decide : 2 < 128).trans_le (hdom p hp).1
  have hpnoseed : ¬p ∣ 2^padicValNat 2 n+1 :=
    fun hx => hpR (isolated_seed ha hp'.1 hp2 hpbound hx)
  have hpout : p ∉ T := fun hx => hpnoseed (hTseed p hx)
  have h8S : 8 ≤ S.card := by
    have hc := Finset.card_le_card (Finset.insert_subset hp hTS)
    rw [Finset.card_insert_of_notMem hpout] at hc
    exact (Nat.succ_le_succ h7T).trans hc
  have useA := hA n hn hns S hS hdom hcap h4 h3 h5 h7 h19 hN h16 h64 h31
    hsmall h223 h991 h1783 h2304 hthick hcard h20 hr hseed h256 hhigh ha h8S
  have useB := hB n hn hns S hS hdom hcap h4 h3 h5 h7 h19 hN h16 h64 h31
    hsmall h223 h991 h1783 h2304 hthick hcard h20 hr hseed h256 hhigh ha h8S
  by_cases hsimple : ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ∉ S ∧ p ∣ q+1
  · exact (useA ⟨p,hp,hpR,hpbound,hpnoseed,hsimple⟩).trans (le_max_left _ _)
  · have hpn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp'.2.2
    obtain ⟨q,hq,hq2,hqp,hqd⟩ := supply hn hp'.1 hpn hpnoseed
    have hqs : q ∈ S := by
      by_contra hqout
      have hqe := simple_factorization hn0 hS (Nat.prime_of_mem_primeFactors hq) hq2
        (Nat.dvd_of_mem_primeFactors hq) hqout
      exact hsimple ⟨q,hq,hq2,hqout,by simpa only [hqe,pow_one] using hqd⟩
    exact (useB ⟨p,hp,hpR,hpbound,hpnoseed,hsimple,q,hqs,hqp,hqd⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1_H1_R1
