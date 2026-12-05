import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1
import Mathlib.Data.List.Prime

/-!
The 128 mod 256 direct-supplier branch has both prime factors of the seventh
Fermat number repeated. The second factor has exponent divisible by eight.
Checking the possible direct suppliers fixes the residue of the two-adic
exponent and splits the remaining cases by its half-order.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.Erdos1052H3R2H1

private theorem power_eq_of_bits {r d c : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) 0 = d)
    (hc : bits.foldl
      (fun x bit => if bit then (x * x % r) * (2 % r) % r else x * x % r) 1 = c) :
    (2 : ZMod r) ^ d = (c : ZMod r) :=
  zmod_pow_chunk (a := 2) bits (by simp) he hc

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

private theorem excludes_odd_period {r a t : ℕ} (hr : 2 < r) (ha : 128 ∣ a)
    (ht : t % 2 = 1) (hpow : (2 : ZMod r) ^ (128 * t) = 1)
    (hd : r ∣ 2 ^ a + 1) : False := by
  obtain ⟨s, rfl⟩ := ha
  have haNeg := two_power_neg_one hd
  have hh : ((2 : ZMod r) ^ (128 * s)) ^ t = -1 := by
    rw [haNeg, (Nat.odd_iff.mpr ht).neg_one_pow]
  have h1 : ((2 : ZMod r) ^ (128 * s)) ^ t = 1 := by
    rw [← pow_mul, mul_assoc, mul_comm s t, ← mul_assoc, pow_mul, hpow, one_pow]
  exact neg_one_ne_one hr (hh.symm.trans h1)

private theorem order_from_prime_factors {M : Type} [Monoid M] {x : M} {n : ℕ}
    (hpow : x ^ n = 1) (htest : ∀ p : ℕ, p.Prime → p ∣ n → x ^ (n / p) ≠ 1) :
    orderOf x = n := by
  obtain ⟨d, hd⟩ := orderOf_dvd_of_pow_eq_one hpow
  by_cases hd1 : d = 1
  · simpa [hd1] using hd.symm
  let p := d.minFac
  have hp : p.Prime := Nat.minFac_prime hd1
  obtain ⟨f, hf⟩ := Nat.minFac_dvd d
  have hmul : orderOf x * p ∣ n := ⟨f, by
    calc
      n = orderOf x * d := hd
      _ = orderOf x * (p * f) := by rw [← hf]
      _ = (orderOf x * p) * f := (Nat.mul_assoc _ _ _).symm⟩
  have hpN : p ∣ n := (dvd_mul_left p (orderOf x)).trans hmul
  have hdvd : orderOf x ∣ n / p := (Nat.dvd_div_iff_mul_dvd hpN).mpr (by
    simpa only [mul_comm p (orderOf x)] using hmul)
  exact False.elim (htest p hp hpN (orderOf_dvd_iff_pow_eq_one.mp hdvd))

private theorem certified_residue {r d a : ℕ} {ps : List ℕ} (hprime : r.Prime)
    (hr : 2 < r) (hd : 896 ≤ d) (hprod : ps.prod = 2 * d)
    (hhalf : (2 : ZMod r) ^ d = ((r - 1 : ℕ) : ZMod r))
    (htests : ∀ p ∈ ps, p.Prime ∧ (2 : ZMod r) ^ ((2 * d) / p) ≠ 1)
    (hseed : r ∣ 2 ^ a + 1) : a % (2 * d) = d := by
  let _ : Fact r.Prime := ⟨hprime⟩
  have hrPred : ((r - 1 : ℕ) : ZMod r) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have hsum : (r - 1) + 1 = r := by omega
    rw [← Nat.cast_one (R := ZMod r), ← Nat.cast_add, hsum, ZMod.natCast_self]
  have hh : (2 : ZMod r) ^ d = -1 := hhalf.trans hrPred
  have hfull : (2 : ZMod r) ^ (2 * d) = 1 := by
    rw [mul_comm, pow_mul, hh]
    norm_num
  have ho : orderOf (2 : ZMod r) = 2 * d := by
    refine order_from_prime_factors hfull ?_
    intro p hp hpd
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_prod_iff hp.prime).mp (hprod.symm ▸ hpd)
    have he := (Nat.prime_dvd_prime_iff_eq hp (htests q hq).1).mp hpq
    exact he ▸ (htests q hq).2
  have h2 : (2 : ZMod r) ≠ 0 := by
    intro he
    have hz : ((2 : ℕ) : ZMod r) = 0 := by exact_mod_cast he
    exact (not_le_of_gt hr) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 r).mp hz))
  let x : (ZMod r)ˣ := Units.mk0 (2 : ZMod r) h2
  have he : x ^ a = x ^ d := by
    apply Units.ext
    exact (two_power_neg_one hseed).trans hh.symm
  have hc := (pow_eq_pow_iff_modEq (x := x)).mp he
  rw [← orderOf_units] at hc
  change a ≡ d [MOD orderOf (2 : ZMod r)] at hc
  rw [ho] at hc
  change a % (2 * d) = d % (2 * d) at hc
  exact hc.trans (Nat.mod_eq_of_lt (by omega : d < 2 * d))

private theorem prime_12497 : Nat.Prime 12497 := by
  refine lucas_primality 12497 (3 : ZMod 12497) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 12497) (a := 3)
      (e1 := 0) (e2 := 12496) (r1 := 1) (r2 := 1)
      [true, true, false, false, false, false, true, true, false, true, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 12497 - 1 = 2^4 * 11 * 71 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (12497 - 1) / 71 = 176 by norm_num]
      have proof0 := zmod_pow_chunk (p := 12497) (a := 3)
        (e1 := 0) (e2 := 176) (r1 := 1) (r2 := 9013)
        [true, false, true, true, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 12497) ^ 176 = ((9013 : ℕ) : ZMod 12497) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (12497 - 1) / 11 = 1136 by norm_num]
      have proof0 := zmod_pow_chunk (p := 12497) (a := 3)
        (e1 := 0) (e2 := 1136) (r1 := 1) (r2 := 5687)
        [true, false, false, false, true, true, true, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 12497) ^ 1136 = ((5687 : ℕ) : ZMod 12497) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (12497 - 1) / 2 = 6248 by norm_num]
    have proof0 := zmod_pow_chunk (p := 12497) (a := 3)
      (e1 := 0) (e2 := 6248) (r1 := 1) (r2 := 12496)
      [true, true, false, false, false, false, true, true, false, true, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have hpow : (3 : ZMod 12497) ^ 6248 = ((12496 : ℕ) : ZMod 12497) := by
      simpa using proof0
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_2203 : Nat.Prime 2203 := by
  refine lucas_primality 2203 (5 : ZMod 2203) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 2203) (a := 5)
      (e1 := 0) (e2 := 2202) (r1 := 1) (r2 := 1)
      [true, false, false, false, true, false, false, true, true, false, true, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 2203 - 1 = 2 * 3 * 367 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (2203 - 1) / 367 = 6 by norm_num]
      have proof0 := zmod_pow_chunk (p := 2203) (a := 5)
        (e1 := 0) (e2 := 6) (r1 := 1) (r2 := 204)
        [true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (5 : ZMod 2203) ^ 6 = ((204 : ℕ) : ZMod 2203) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (2203 - 1) / 3 = 734 by norm_num]
      have proof0 := zmod_pow_chunk (p := 2203) (a := 5)
        (e1 := 0) (e2 := 734) (r1 := 1) (r2 := 285)
        [true, false, true, true, false, true, true, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (5 : ZMod 2203) ^ 734 = ((285 : ℕ) : ZMod 2203) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (2203 - 1) / 2 = 1101 by norm_num]
    have proof0 := zmod_pow_chunk (p := 2203) (a := 5)
      (e1 := 0) (e2 := 1101) (r1 := 1) (r2 := 2202)
      [true, false, false, false, true, false, false, true, true, false, true] (by simp) (by decide +kernel) (by decide +kernel)
    have hpow : (5 : ZMod 2203) ^ 1101 = ((2202 : ℕ) : ZMod 2203) := by
      simpa using proof0
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_1783 : Nat.Prime 1783 := by
  refine lucas_primality 1783 (10 : ZMod 1783) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 1783) (a := 10)
      (e1 := 0) (e2 := 1782) (r1 := 1) (r2 := 1)
      [true, true, false, true, true, true, true, false, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 1783 - 1 = 2 * 3^4 * 11 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1783 - 1) / 11 = 162 by norm_num]
      have proof0 := zmod_pow_chunk (p := 1783) (a := 10)
        (e1 := 0) (e2 := 162) (r1 := 1) (r2 := 367)
        [true, false, true, false, false, false, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (10 : ZMod 1783) ^ 162 = ((367 : ℕ) : ZMod 1783) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (1783 - 1) / 3 = 594 by norm_num]
      have proof0 := zmod_pow_chunk (p := 1783) (a := 10)
        (e1 := 0) (e2 := 594) (r1 := 1) (r2 := 1589)
        [true, false, false, true, false, true, false, false, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (10 : ZMod 1783) ^ 594 = ((1589 : ℕ) : ZMod 1783) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (1783 - 1) / 2 = 891 by norm_num]
    have proof0 := zmod_pow_chunk (p := 1783) (a := 10)
      (e1 := 0) (e2 := 891) (r1 := 1) (r2 := 1782)
      [true, true, false, true, true, true, true, false, true, true] (by simp) (by decide +kernel) (by decide +kernel)
    have hpow : (10 : ZMod 1783) ^ 891 = ((1782 : ℕ) : ZMod 1783) := by
      simpa using proof0
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_6939437 : Nat.Prime 6939437 := by
  refine lucas_primality 6939437 (2 : ZMod 6939437) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 6939437) (a := 2)
      (e1 := 0) (e2 := 3469718) (r1 := 1) (r2 := 6939436)
      [true, true, false, true, false, false, true, true, true, true, false, false, false, true, true, false, false, true, false, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 6939437) (a := 2)
      (e1 := 3469718) (e2 := 6939436) (r1 := 6939436) (r2 := 1)
      [false] proof0 (by decide +kernel) (by decide +kernel)
    simpa using proof1
  · have hfac : 6939437 - 1 = 2^2 * 7 * 139 * 1783 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_1783).mp hlast
      subst q
      rw [show (6939437 - 1) / 1783 = 3892 by norm_num]
      have proof0 := zmod_pow_chunk (p := 6939437) (a := 2)
        (e1 := 0) (e2 := 3892) (r1 := 1) (r2 := 1814079)
        [true, true, true, true, false, false, true, true, false, true, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (2 : ZMod 6939437) ^ 3892 = ((1814079 : ℕ) : ZMod 6939437) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (6939437 - 1) / 139 = 49924 by norm_num]
      have proof0 := zmod_pow_chunk (p := 6939437) (a := 2)
        (e1 := 0) (e2 := 49924) (r1 := 1) (r2 := 4771566)
        [true, true, false, false, false, false, true, true, false, false, false, false, false, true, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (2 : ZMod 6939437) ^ 49924 = ((4771566 : ℕ) : ZMod 6939437) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (6939437 - 1) / 7 = 991348 by norm_num]
      have proof0 := zmod_pow_chunk (p := 6939437) (a := 2)
        (e1 := 0) (e2 := 991348) (r1 := 1) (r2 := 4173844)
        [true, true, true, true, false, false, true, false, false, false, false, false, false, true, true, true, false, true, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (2 : ZMod 6939437) ^ 991348 = ((4173844 : ℕ) : ZMod 6939437) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (6939437 - 1) / 2 = 3469718 by norm_num]
    have proof0 := zmod_pow_chunk (p := 6939437) (a := 2)
      (e1 := 0) (e2 := 3469718) (r1 := 1) (r2 := 6939436)
      [true, true, false, true, false, false, true, true, true, true, false, false, false, true, true, false, false, true, false, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
    have hpow : (2 : ZMod 6939437) ^ 3469718 = ((6939436 : ℕ) : ZMod 6939437) := by
      simpa using proof0
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_55515497 : Nat.Prime 55515497 := by
  refine lucas_primality 55515497 (3 : ZMod 55515497) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 55515497) (a := 3)
      (e1 := 0) (e2 := 3469718) (r1 := 1) (r2 := 40500360)
      [true, true, false, true, false, false, true, true, true, true, false, false, false, true, true, false, false, true, false, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 55515497) (a := 3)
      (e1 := 3469718) (e2 := 55515496) (r1 := 40500360) (r2 := 1)
      [true, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    simpa using proof1
  · have hfac : 55515497 - 1 = 2^3 * 6939437 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_6939437).mp hlast
      subst q
      rw [show (55515497 - 1) / 6939437 = 8 by norm_num]
      have proof0 := zmod_pow_chunk (p := 55515497) (a := 3)
        (e1 := 0) (e2 := 8) (r1 := 1) (r2 := 6561)
        [true, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 55515497) ^ 8 = ((6561 : ℕ) : ZMod 55515497) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (55515497 - 1) / 2 = 27757748 by norm_num]
    have proof0 := zmod_pow_chunk (p := 55515497) (a := 3)
      (e1 := 0) (e2 := 3469718) (r1 := 1) (r2 := 40500360)
      [true, true, false, true, false, false, true, true, true, true, false, false, false, true, true, false, false, true, false, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 55515497) (a := 3)
      (e1 := 3469718) (e2 := 27757748) (r1 := 40500360) (r2 := 55515496)
      [true, false, false] proof0 (by decide +kernel) (by decide +kernel)
    have hpow : (3 : ZMod 55515497) ^ 27757748 = ((55515496 : ℕ) : ZMod 55515497) := by
      simpa using proof1
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_733803839347 : Nat.Prime 733803839347 := by
  refine lucas_primality 733803839347 (2 : ZMod 733803839347) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 733803839347) (a := 2)
      (e1 := 0) (e2 := 2799239) (r1 := 1) (r2 := 188180097255)
      [true, false, true, false, true, false, true, false, true, true, false, true, true, false, true, false, false, false, false, true, true, true] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 733803839347) (a := 2)
      (e1 := 2799239) (e2 := 733803839346) (r1 := 188180097255) (r2 := 1)
      [false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, false, true, false] proof0 (by decide +kernel) (by decide +kernel)
    simpa using proof1
  · have hfac : 733803839347 - 1 = 2 * 3 * 2203 * 55515497 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_55515497).mp hlast
      subst q
      rw [show (733803839347 - 1) / 55515497 = 13218 by norm_num]
      have proof0 := zmod_pow_chunk (p := 733803839347) (a := 2)
        (e1 := 0) (e2 := 13218) (r1 := 1) (r2 := 232562832822)
        [true, true, false, false, true, true, true, false, true, false, false, false, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (2 : ZMod 733803839347) ^ 13218 = ((232562832822 : ℕ) : ZMod 733803839347) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_2203).mp hlast
      subst q
      rw [show (733803839347 - 1) / 2203 = 333092982 by norm_num]
      have proof0 := zmod_pow_chunk (p := 733803839347) (a := 2)
        (e1 := 0) (e2 := 2602288) (r1 := 1) (r2 := 241827709456)
        [true, false, false, true, true, true, true, false, true, true, false, true, false, true, false, false, true, true, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 733803839347) (a := 2)
        (e1 := 2602288) (e2 := 333092982) (r1 := 241827709456) (r2 := 589562106673)
        [true, true, true, false, true, true, false] proof0 (by decide +kernel) (by decide +kernel)
      have hpow : (2 : ZMod 733803839347) ^ 333092982 = ((589562106673 : ℕ) : ZMod 733803839347) := by
        simpa using proof1
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (733803839347 - 1) / 3 = 244601279782 by norm_num]
      have proof0 := zmod_pow_chunk (p := 733803839347) (a := 2)
        (e1 := 0) (e2 := 3732319) (r1 := 1) (r2 := 505884146712)
        [true, true, true, false, false, false, true, true, true, true, false, false, true, true, false, true, false, true, true, true, true, true] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 733803839347) (a := 2)
        (e1 := 3732319) (e2 := 244601279782) (r1 := 505884146712) (r2 := 401179229705)
        [false, true, false, true, false, true, false, true, false, false, true, false, false, true, true, false] proof0 (by decide +kernel) (by decide +kernel)
      have hpow : (2 : ZMod 733803839347) ^ 244601279782 = ((401179229705 : ℕ) : ZMod 733803839347) := by
        simpa using proof1
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (733803839347 - 1) / 2 = 366901919673 by norm_num]
    have proof0 := zmod_pow_chunk (p := 733803839347) (a := 2)
      (e1 := 0) (e2 := 2799239) (r1 := 1) (r2 := 188180097255)
      [true, false, true, false, true, false, true, false, true, true, false, true, true, false, true, false, false, false, false, true, true, true] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 733803839347) (a := 2)
      (e1 := 2799239) (e2 := 366901919673) (r1 := 188180097255) (r2 := 733803839346)
      [false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, false, true] proof0 (by decide +kernel) (by decide +kernel)
    have hpow : (2 : ZMod 733803839347) ^ 366901919673 = ((733803839346 : ℕ) : ZMod 733803839347) := by
      simpa using proof1
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  refine lucas_primality 5704689200685129054721 (21 : ZMod 5704689200685129054721) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 5704689200685129054721) (a := 21)
      (e1 := 0) (e2 := 2533390) (r1 := 1) (r2 := 1538678097222149757285)
      [true, false, false, true, true, false, true, false, true, false, true, false, false, false, false, false, false, false, true, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 5704689200685129054721) (a := 21)
      (e1 := 2533390) (e2 := 10625811667526) (r1 := 1538678097222149757285) (r2 := 2239947059241204387623)
      [true, true, true, false, true, false, true, true, false, true, true, false, true, false, false, true, false, false, false, true, true, false] proof0 (by decide +kernel) (by decide +kernel)
    have proof2 := zmod_pow_chunk (p := 5704689200685129054721) (a := 21)
      (e1 := 10625811667526) (e2 := 44567884380352570740) (r1 := 2239947059241204387623) (r2 := 5169526401524176701382)
      [false, true, true, false, false, false, false, true, true, false, false, true, false, true, false, true, true, true, false, true, false, false] proof1 (by decide +kernel) (by decide +kernel)
    have proof3 := zmod_pow_chunk (p := 5704689200685129054721) (a := 21)
      (e1 := 44567884380352570740) (e2 := 5704689200685129054720) (r1 := 5169526401524176701382) (r2 := 1)
      [false, false, false, false, false, false, false] proof2 (by decide +kernel) (by decide +kernel)
    simpa using proof3
  · have hfac : 5704689200685129054721 - 1 = 2^9 * 3^5 * 5 * 12497 * 733803839347 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_733803839347).mp hlast
      subst q
      rw [show (5704689200685129054721 - 1) / 733803839347 = 7774133760 by norm_num]
      have proof0 := zmod_pow_chunk (p := 5704689200685129054721) (a := 21)
        (e1 := 0) (e2 := 3795963) (r1 := 1) (r2 := 5494382610817935289906)
        [true, true, true, false, false, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 5704689200685129054721) (a := 21)
        (e1 := 3795963) (e2 := 7774133760) (r1 := 5494382610817935289906) (r2 := 5188443542004454288865)
        [true, true, false, false, false, false, false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
      have hpow : (21 : ZMod 5704689200685129054721) ^ 7774133760 = ((5188443542004454288865 : ℕ) : ZMod 5704689200685129054721) := by
        simpa using proof1
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_12497).mp hlast
      subst q
      rw [show (5704689200685129054721 - 1) / 12497 = 456484692380981760 by norm_num]
      have proof0 := zmod_pow_chunk (p := 5704689200685129054721) (a := 21)
        (e1 := 0) (e2 := 3321363) (r1 := 1) (r2 := 2022416862237963879208)
        [true, true, false, false, true, false, true, false, true, false, true, true, true, false, false, false, false, true, false, false, true, true] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 5704689200685129054721) (a := 21)
        (e1 := 3321363) (e2 := 13930807262603) (r1 := 2022416862237963879208) (r2 := 5583613907218840987554)
        [false, true, false, false, false, true, false, true, true, true, true, true, false, true, true, false, false, false, true, false, true, true] proof0 (by decide +kernel) (by decide +kernel)
      have proof2 := zmod_pow_chunk (p := 5704689200685129054721) (a := 21)
        (e1 := 13930807262603) (e2 := 456484692380981760) (r1 := 5583613907218840987554) (r2 := 1509085296944985134886)
        [false, false, true, true, false, true, false, false, false, false, false, false, false, false, false] proof1 (by decide +kernel) (by decide +kernel)
      have hpow : (21 : ZMod 5704689200685129054721) ^ 456484692380981760 = ((1509085296944985134886 : ℕ) : ZMod 5704689200685129054721) := by
        simpa using proof2
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (5704689200685129054721 - 1) / 5 = 1140937840137025810944 by norm_num]
      have proof0 := zmod_pow_chunk (p := 5704689200685129054721) (a := 21)
        (e1 := 0) (e2 := 4053425) (r1 := 1) (r2 := 939619433993709168427)
        [true, true, true, true, false, true, true, true, false, true, true, false, false, true, true, false, true, true, false, false, false, true] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 5704689200685129054721) (a := 21)
        (e1 := 4053425) (e2 := 17001298668042) (r1 := 939619433993709168427) (r2 := 2169640802081601607656)
        [false, true, true, true, true, false, false, false, true, false, true, false, true, false, false, false, false, false, true, false, true, false] proof0 (by decide +kernel) (by decide +kernel)
      have proof2 := zmod_pow_chunk (p := 5704689200685129054721) (a := 21)
        (e1 := 17001298668042) (e2 := 71308615008564113184) (r1 := 2169640802081601607656) (r2 := 1550061800926018747502)
        [false, false, true, true, false, true, false, true, true, false, true, true, true, true, false, false, true, false, false, false, false, false] proof1 (by decide +kernel) (by decide +kernel)
      have proof3 := zmod_pow_chunk (p := 5704689200685129054721) (a := 21)
        (e1 := 71308615008564113184) (e2 := 1140937840137025810944) (r1 := 1550061800926018747502) (r2 := 10029027896913374990)
        [false, false, false, false] proof2 (by decide +kernel) (by decide +kernel)
      have hpow : (21 : ZMod 5704689200685129054721) ^ 1140937840137025810944 = ((10029027896913374990 : ℕ) : ZMod 5704689200685129054721) := by
        simpa using proof3
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (5704689200685129054721 - 1) / 3 = 1901563066895043018240 by norm_num]
      have proof0 := zmod_pow_chunk (p := 5704689200685129054721) (a := 21)
        (e1 := 0) (e2 := 3377854) (r1 := 1) (r2 := 4479671460948708676431)
        [true, true, false, false, true, true, true, false, false, false, true, false, true, false, true, false, true, true, true, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 5704689200685129054721) (a := 21)
        (e1 := 3377854) (e2 := 14167748890035) (r1 := 4479671460948708676431) (r2 := 1504510468956639624447)
        [true, false, false, false, true, true, true, true, false, false, true, true, false, true, true, false, true, true, false, false, true, true] proof0 (by decide +kernel) (by decide +kernel)
      have proof2 := zmod_pow_chunk (p := 5704689200685129054721) (a := 21)
        (e1 := 14167748890035) (e2 := 59423845840470094320) (r1 := 1504510468956639624447) (r2 := 3356444281372411863596)
        [false, false, true, false, true, true, false, false, true, true, false, false, false, true, true, true, true, true, false, false, false, false] proof1 (by decide +kernel) (by decide +kernel)
      have proof3 := zmod_pow_chunk (p := 5704689200685129054721) (a := 21)
        (e1 := 59423845840470094320) (e2 := 1901563066895043018240) (r1 := 3356444281372411863596) (r2 := 2079877874432748107725)
        [false, false, false, false, false] proof2 (by decide +kernel) (by decide +kernel)
      have hpow : (21 : ZMod 5704689200685129054721) ^ 1901563066895043018240 = ((2079877874432748107725 : ℕ) : ZMod 5704689200685129054721) := by
        simpa using proof3
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (5704689200685129054721 - 1) / 2 = 2852344600342564527360 by norm_num]
    have proof0 := zmod_pow_chunk (p := 5704689200685129054721) (a := 21)
      (e1 := 0) (e2 := 2533390) (r1 := 1) (r2 := 1538678097222149757285)
      [true, false, false, true, true, false, true, false, true, false, true, false, false, false, false, false, false, false, true, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 5704689200685129054721) (a := 21)
      (e1 := 2533390) (e2 := 10625811667526) (r1 := 1538678097222149757285) (r2 := 2239947059241204387623)
      [true, true, true, false, true, false, true, true, false, true, true, false, true, false, false, true, false, false, false, true, true, false] proof0 (by decide +kernel) (by decide +kernel)
    have proof2 := zmod_pow_chunk (p := 5704689200685129054721) (a := 21)
      (e1 := 10625811667526) (e2 := 44567884380352570740) (r1 := 2239947059241204387623) (r2 := 5169526401524176701382)
      [false, true, true, false, false, false, false, true, true, false, false, true, false, true, false, true, true, true, false, true, false, false] proof1 (by decide +kernel) (by decide +kernel)
    have proof3 := zmod_pow_chunk (p := 5704689200685129054721) (a := 21)
      (e1 := 44567884380352570740) (e2 := 2852344600342564527360) (r1 := 5169526401524176701382) (r2 := 5704689200685129054720)
      [false, false, false, false, false, false] proof2 (by decide +kernel) (by decide +kernel)
    have hpow : (21 : ZMod 5704689200685129054721) ^ 2852344600342564527360 = ((5704689200685129054720 : ℕ) : ZMod 5704689200685129054721) := by
      simpa using proof3
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)



open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem two_le_of_even_pos {e : ℕ} (hp : 0 < e) (he : Even e) : 2 ≤ e := by
  obtain ⟨b, hb⟩ := he
  omega

private theorem repeat_min {S : Finset ℕ} (hcard : 2 ≤ S.card)
    (hdom : ∀ p ∈ S, S.card + 3 ≤ p)
    (hcap : (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097) :
    ∀ p ∈ S, 2626 ≤ p := by
  let w := fun p : ℕ => ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))
  have hcardQ : (2 : ℚ) ≤ S.card := by exact_mod_cast hcard
  have hden {p : ℕ} (hp : p ∈ S) : 0 < (p : ℚ) - 2 - (S.card : ℚ) := by
    have hl : (S.card : ℚ) + 3 ≤ p := by exact_mod_cast hdom p hp
    linarith only [hl]
  have hw : ∀ p ∈ S, 1 ≤ w p := by
    intro p hp
    apply (le_div_iff₀ (hden hp)).2
    linarith only [hcardQ]
  intro p hp
  have hwp : w p ≤ (2101 : ℚ) / 2097 := calc
    _ ≤ ∏ q ∈ S, w q := by
      rw [← Finset.mul_prod_erase S w hp]
      exact le_mul_of_one_le_right (le_trans zero_le_one (hw p hp))
        (Finset.one_le_prod fun q hq => hw q (Finset.mem_of_mem_erase hq))
    _ ≤ _ := hcap
  have hineq : (p : ℚ) + 1 ≤ 2101 / 2097 * ((p : ℚ) - 2 - (S.card : ℚ)) :=
    (div_le_iff₀ (hden hp)).1 hwp
  by_contra! hsmallP
  have hb : (p : ℚ) ≤ 2625 := by exact_mod_cast (Nat.le_of_lt_succ hsmallP)
  linarith only [hineq, hcardQ, hb]

/-- The second Fermat factor must be repeated, since an odd exponent there
and the simple component at 223 would both supply the same prime 7. -/
private theorem second_fermat_repeat {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n % 256 = 128)
    (h223 : 223 ∣ n) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmin : ∀ p ∈ S, 2626 ≤ p)
    (hall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) :
    5704689200685129054721 ∈ S ∧ 8 ∣ n.factorization 5704689200685129054721 := by
  let q := 5704689200685129054721
  let e := n.factorization q
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  have hp : q.Prime := prime_5704689200685129054721
  have hn := h.2.ne'
  have hapos : 0 < padicValNat 2 n :=
    lt_of_lt_of_le (by decide : 0 < 128) (ha ▸ Nat.mod_le _ _)
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by
    rw [Nat.factorization_def n Nat.prime_two]
    exact hapos.ne')
  have hpow : q ∣ 2 ^ padicValNat 2 n + 1 :=
    lift_odd_dvd (d := 128) ha ⟨59649589127497217, by decide +kernel⟩
  have hqd : q ∣ n := component_dvd h Nat.prime_two h2 hp (by decide) (by
    rw [Nat.factorization_def n Nat.prime_two]; exact hpow)
  have hqp : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hqd, hn⟩
  have h223p : Nat.Prime 223 := by norm_num
  have h223mem : 223 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h223p, h223, hn⟩
  have h223e : n.factorization 223 = 1 := by
    have hpos := h223p.factorization_pos_of_dvd hn h223
    have hlt : ¬2 ≤ n.factorization 223 := by
      intro hge
      have hmem : 223 ∈ S := (hS 223).mpr ⟨h223p, by decide,
        (h223p.pow_dvd_iff_le_factorization hn).mpr hge⟩
      exact (by decide : ¬2626 ≤ (223 : ℕ)) (hmin _ hmem)
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)) hpos
  have heven : Even e := by
    by_contra h
    have ho : Odd e := Nat.not_even_iff_odd.mp h
    have h7q : 7 ∣ f q := by
      rw [show f q = q ^ e + 1 by simp [f, e, add_comm]]
      exact dvd_trans (by decide +kernel : 7 ∣ q + 1) (by simpa using ho.nat_add_dvd_pow_add_pow q 1)
    have h7223 : 7 ∣ f 223 := by simp only [f, h223e, pow_one]; decide
    have hmem : q ∈ n.primeFactors.erase 223 := Finset.mem_erase.mpr ⟨by decide, hqp⟩
    have hrest := h7q.trans (Finset.dvd_prod_of_mem f hmem)
    have hd : 7 ^ 2 ∣ 2 * n := by
      rw [← prod_eq_two_mul ‹Erdos1052.IsUnitaryPerfect n›, ← Finset.mul_prod_erase n.primeFactors f h223mem]
      simpa only [pow_two] using Nat.mul_dvd_mul h7223 hrest
    have h7n : 7 ^ 2 ∣ n := (by decide : (7^2 : ℕ).Coprime 2).dvd_of_dvd_mul_left hd
    have h7 : 7 ∈ S := (hS 7).mpr ⟨by norm_num, by decide, h7n⟩
    exact (by decide : ¬2626 ≤ (7 : ℕ)) (hmin _ h7)
  have hSat : q ∈ S := by
    have hpos : 0 < e := hp.factorization_pos_of_dvd hn hqd
    exact (hS q).mpr ⟨hp, by decide,
      (hp.pow_dvd_iff_le_factorization hn).mpr (two_le_of_even_pos hpos heven)⟩
  have hnot2 : e % 4 ≠ 2 := not_mod_of_witness (d := 2) h hp hqd (q := 277)
    (by norm_num) (by decide) (by decide) (by decide) hall (by decide +kernel)
  have hnot4 : e % 8 ≠ 4 := not_mod_of_witness (d := 4) h hp hqd (q := 17)
    (by norm_num) (by decide) (by decide) (by decide) hall (by decide +kernel)
  exact ⟨hSat, eight_of_even_mod heven hnot2 hnot4⟩

private theorem three_repeated {r : ℕ} {S : Finset ℕ}
    (hrmax : r < 250100) (hr : r ∈ S) (hp : 59649589127497217 ∈ S)
    (hq : 5704689200685129054721 ∈ S) : 3 ≤ S.card := by
  have hsub : ({r, 59649589127497217, 5704689200685129054721} : Finset ℕ) ⊆ S := by
    simp [Finset.insert_subset_iff, hr, hp, hq]
  have hcard := Finset.card_le_card hsub
  have hrp : r ≠ 59649589127497217 := ne_of_lt (hrmax.trans (by decide))
  have hrq : r ≠ 5704689200685129054721 := ne_of_lt (hrmax.trans (by decide))
  simpa [Finset.card_insert_of_notMem, hrp, hrq] using hcard

set_option maxHeartbeats 600000 in
private theorem four_repeated {r : ℕ} {S : Finset ℕ}
    (hrmax : r < 250100) (hrmin : 12501 ≤ r) (hr : r ∈ S)
    (hp : 59649589127497217 ∈ S) (hq : 5704689200685129054721 ∈ S)
    (hthick : (2501 : ℚ) / 2500 < ∏ p ∈ S, (1 + 5 / (p : ℚ))) : 4 ≤ S.card := by
  by_contra! hlt
  let P : Finset ℕ := {r, 59649589127497217, 5704689200685129054721}
  have hsub : P ⊆ S := by simp [P, Finset.insert_subset_iff, hr, hp, hq]
  have hrp : r ≠ 59649589127497217 := ne_of_lt (hrmax.trans (by decide))
  have hrq : r ≠ 5704689200685129054721 := ne_of_lt (hrmax.trans (by decide))
  have hpc : P.card = 3 := by simp [P, Finset.card_insert_of_notMem, hrp, hrq]
  have hEq : P = S := Finset.eq_of_subset_of_card_le hsub (hpc.symm ▸ Nat.le_of_lt_succ hlt)
  rw [← hEq] at hthick
  have hnot : r ∉ ({59649589127497217, 5704689200685129054721} : Finset ℕ) := by
    simp [hrp, hrq]
  have hnot' : (59649589127497217 : ℕ) ∉ ({5704689200685129054721} : Finset ℕ) := by decide
  simp only [P, Finset.prod_insert hnot, Finset.prod_insert hnot', Finset.prod_singleton] at hthick
  have hrQ : (12501 : ℚ) ≤ r := by exact_mod_cast hrmin
  have hrdiv : (5 : ℚ) / r ≤ 5 / 12501 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hrQ
  have hrbound : 1 + (5 : ℚ) / r ≤ 1 + 5 / 12501 := add_le_add le_rfl hrdiv
  have hc : (1 + (5 : ℚ) / 12501) *
      ((1 + 5 / 59649589127497217) * (1 + 5 / 5704689200685129054721)) ≤ 2501 / 2500 := by
    norm_num
  have hbound := (mul_le_mul_of_nonneg_right hrbound (by positivity :
    0 ≤ (1 + (5 : ℚ) / 59649589127497217) * (1 + 5 / 5704689200685129054721))).trans hc
  exact (not_lt_of_ge hbound) (by simpa using hthick)


private theorem excludes_higher_order {r k t : ℕ} (hr : 2 < r) (hp : r.Prime)
    (h256 : 256 ∣ orderOf (2 : ZMod r)) (h512 : ¬ 512 ∣ orderOf (2 : ZMod r))
    (hfactor : r - 1 = 2 ^ k * t) (hne : (2 : ZMod r) ^ (256 * t) ≠ 1) : False := by
  let _ : Fact r.Prime := ⟨hp⟩
  have htwo : (2 : ZMod r) ≠ 0 := by
    intro h
    have hz : ((2 : ℕ) : ZMod r) = 0 := by exact_mod_cast h
    exact (not_le_of_gt hr) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 r).mp hz))
  have hd := ZMod.orderOf_dvd_card_sub_one htwo
  obtain ⟨v, hv⟩ := h256
  have hnot : ¬ 2 ∣ v := by
    rintro ⟨w, rfl⟩
    apply h512
    exact ⟨w, by rw [hv]; ring⟩
  have hvd : v ∣ r - 1 := ((dvd_mul_left v 256).trans (hv ▸ hd))
  rw [hfactor] at hvd
  have hcp : v.Coprime 2 := ((Nat.prime_two.coprime_iff_not_dvd).mpr hnot).symm
  have hvt : v ∣ t := (hcp.pow_right k).dvd_of_dvd_mul_left hvd
  have hmod : orderOf (2 : ZMod r) ∣ 256 * t := by
    rw [hv]
    exact Nat.mul_dvd_mul_left _ hvt
  exact hne (orderOf_dvd_iff_pow_eq_one.mp hmod)

private theorem supplier_index {r : ℕ} (hrmax : r < 250100) (hrmin : 1899 ≤ r)
    (hrmod : r % 256 = 1) :
    ∃ j < 16, ∃ i ∈ List.range' (j * 61) 61, r = 257 + 256 * i := by
  let i := r / 256 - 1
  have hi : i < 976 := by dsimp [i]; omega
  have hir : r = 257 + 256 * i := by dsimp [i]; omega
  let j := i / 61
  have hj : j < 16 := by dsimp [j]; omega
  refine ⟨j, hj, i, List.mem_range'.mpr ⟨i % 61, by omega, ?_⟩, hir⟩
  dsimp [j]
  omega

private theorem checked_chunk {i a base : ℕ} {allowed : List ℕ}
    {rows : List (ℕ × ℕ × ℕ × ℕ × List Bool)}
    (hindex : rows.map Prod.fst = List.range' base 61)
    (hcheck : ∀ row ∈ rows,
      let s := 257 + 256 * row.1
      let f := row.2.1
      let k := row.2.2.1
      let t := row.2.2.2.1
      let bits := row.2.2.2.2
      let exponent := bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) 0
      let residue := bits.foldl (fun x bit => if bit then (x * x % s) * (2 % s) % s else x * x % s) 1
      s ∈ allowed ∨ (1 < f ∧ f < s ∧ f ∣ s) ∨
        (t % 2 = 1 ∧ exponent = 128 * t ∧ residue = 1) ∨
        (s - 1 = 2 ^ k * t ∧ exponent = 256 * t ∧ residue % s ≠ 1 % s))
    (hi : i ∈ List.range' base 61) (hp : (257 + 256 * i).Prime) (hr : 2 < 257 + 256 * i)
    (h128 : 128 ∣ a) (hseed : 257 + 256 * i ∣ 2 ^ a + 1)
    (h256 : 256 ∣ orderOf (2 : ZMod (257 + 256 * i)))
    (h512 : ¬ 512 ∣ orderOf (2 : ZMod (257 + 256 * i))) : 257 + 256 * i ∈ allowed := by
  rw [← hindex] at hi
  obtain ⟨⟨j, f, k, t, bits⟩, hj, hji⟩ := List.mem_map.mp hi
  change j = i at hji
  subst j
  rcases hcheck (i, f, k, t, bits) hj with good | ⟨hf1, hfr, hfd⟩ | ⟨hodd, hexp, hmod⟩ |
    ⟨hfactor, hexp, hmod⟩
  · exact good
  · exact ((ne_of_gt hfr) ((hp.dvd_iff_eq (ne_of_gt hf1)).mp hfd)).elim
  · have hone : (2 : ZMod (257 + 256 * i)) ^ (128 * t) = 1 := by
      simpa only [Nat.cast_one] using power_eq_of_bits bits hexp hmod
    exact (excludes_odd_period hr h128 hodd hone hseed).elim
  · have hne : (2 : ZMod (257 + 256 * i)) ^ (256 * t) ≠ 1 := by
      rw [power_eq_of_bits bits hexp rfl]
      exact zmod_ne_one hmod
    exact (excludes_higher_order hr hp h256 h512 hfactor hne).elim

set_option maxRecDepth 10000 in
private theorem supplier_chunk_0 {i a : ℕ}
    (hi : i ∈ List.range' 0 61) (hp : (257 + 256 * i).Prime) (hr : 2 < 257 + 256 * i)
    (h128 : 128 ∣ a) (hseed : 257 + 256 * i ∣ 2 ^ a + 1)
    (h256 : 256 ∣ orderOf (2 : ZMod (257 + 256 * i)))
    (h512 : ¬ 512 ∣ orderOf (2 : ZMod (257 + 256 * i))) :
    257 + 256 * i ∈ [7681, 10753, 15361, 17921, 18433, 19457, 26113, 32257, 36353, 45569,
          51713, 58369, 70657, 76289, 113153, 118273, 125441, 133633, 136193, 138241,
          155137, 161281, 170497, 183809, 202753, 211457, 211969, 216577, 219649, 226817,
          235009] := by
  exact checked_chunk (rows := [(0, 0, 0, 1, [true, false, false, false, false, false, false, false]), (1, 3, 0, 0, []), (2, 0, 0, 3, [true, true, false, false, false, false, false, false, false]), (3, 5, 0, 0, []),
          (4, 3, 0, 0, []), (5, 29, 0, 0, []), (6, 11, 0, 0, []), (7, 3, 0, 0, []),
          (8, 5, 0, 0, []), (9, 13, 0, 0, []), (10, 3, 0, 0, []), (11, 7, 0, 0, []),
          (12, 0, 0, 13, [true, true, false, true, false, false, false, false, false, false, false]), (13, 3, 0, 0, []), (14, 23, 0, 0, []), (15, 17, 0, 0, []),
          (16, 3, 0, 0, []), (17, 11, 0, 0, []), (18, 5, 0, 0, []), (19, 3, 0, 0, []),
          (20, 19, 0, 0, []), (21, 43, 0, 0, []), (22, 3, 0, 0, []), (23, 5, 0, 0, []),
          (24, 37, 0, 0, []), (25, 3, 0, 0, []), (26, 31, 0, 0, []), (27, 67, 0, 0, []),
          (28, 3, 0, 0, []), (29, 0, 0, 0, []), (30, 0, 0, 31, [true, true, true, true, true, false, false, false, false, false, false, false]), (31, 3, 0, 0, []),
          (32, 7, 0, 0, []), (33, 5, 0, 0, []), (34, 3, 0, 0, []), (35, 13, 0, 0, []),
          (36, 0, 0, 37, [true, false, false, true, false, true, false, false, false, false, false, false, false]), (37, 3, 0, 0, []), (38, 5, 0, 0, []), (39, 7, 0, 0, []),
          (40, 3, 0, 0, []), (41, 0, 0, 0, []), (42, 101, 0, 0, []), (43, 3, 0, 0, []),
          (44, 41, 0, 0, []), (45, 0, 0, 23, [true, false, true, true, true, false, false, false, false, false, false, false]), (46, 3, 0, 0, []), (47, 0, 12, 3, [true, true, false, false, false, false, false, false, false, false]),
          (48, 5, 0, 0, []), (49, 3, 0, 0, []), (50, 11, 0, 0, []), (51, 0, 10, 13, [true, true, false, true, false, false, false, false, false, false, false, false]),
          (52, 3, 0, 0, []), (53, 5, 0, 0, []), (54, 0, 0, 55, [true, true, false, true, true, true, false, false, false, false, false, false, false]), (55, 3, 0, 0, []),
          (56, 0, 0, 57, [true, true, true, false, false, true, false, false, false, false, false, false, false]), (57, 31, 0, 0, []), (58, 3, 0, 0, []), (59, 0, 0, 0, []),
          (60, 7, 0, 0, [])]) (base := 0) (by decide +kernel) (by decide +kernel)
    hi hp hr h128 hseed h256 h512

set_option maxRecDepth 10000 in
private theorem supplier_chunk_1 {i a : ℕ}
    (hi : i ∈ List.range' 61 61) (hp : (257 + 256 * i).Prime) (hr : 2 < 257 + 256 * i)
    (h128 : 128 ∣ a) (hseed : 257 + 256 * i ∣ 2 ^ a + 1)
    (h256 : 256 ∣ orderOf (2 : ZMod (257 + 256 * i)))
    (h512 : ¬ 512 ∣ orderOf (2 : ZMod (257 + 256 * i))) :
    257 + 256 * i ∈ [7681, 10753, 15361, 17921, 18433, 19457, 26113, 32257, 36353, 45569,
          51713, 58369, 70657, 76289, 113153, 118273, 125441, 133633, 136193, 138241,
          155137, 161281, 170497, 183809, 202753, 211457, 211969, 216577, 219649, 226817,
          235009] := by
  exact checked_chunk (rows := [(61, 3, 0, 0, []), (62, 127, 0, 0, []), (63, 5, 0, 0, []), (64, 3, 0, 0, []),
          (65, 61, 0, 0, []), (66, 17, 0, 0, []), (67, 3, 0, 0, []), (68, 5, 0, 0, []),
          (69, 0, 0, 0, []), (70, 3, 0, 0, []), (71, 0, 0, 0, []), (72, 11, 0, 0, []),
          (73, 3, 0, 0, []), (74, 7, 0, 0, []), (75, 0, 0, 0, []), (76, 3, 0, 0, []),
          (77, 19, 0, 0, []), (78, 5, 0, 0, []), (79, 3, 0, 0, []), (80, 89, 0, 0, []),
          (81, 7, 0, 0, []), (82, 3, 0, 0, []), (83, 5, 0, 0, []), (84, 47, 0, 0, []),
          (85, 3, 0, 0, []), (86, 0, 0, 87, [true, false, true, false, true, true, true, false, false, false, false, false, false, false]), (87, 13, 0, 0, []), (88, 3, 0, 0, []),
          (89, 0, 0, 45, [true, false, true, true, false, true, false, false, false, false, false, false, false]), (90, 0, 0, 91, [true, false, true, true, false, true, true, false, false, false, false, false, false, false]), (91, 3, 0, 0, []), (92, 29, 0, 0, []),
          (93, 5, 0, 0, []), (94, 3, 0, 0, []), (95, 7, 0, 0, []), (96, 19, 0, 0, []),
          (97, 3, 0, 0, []), (98, 5, 0, 0, []), (99, 0, 0, 25, [true, true, false, false, true, false, false, false, false, false, false, false]), (100, 3, 0, 0, []),
          (101, 0, 0, 0, []), (102, 7, 0, 0, []), (103, 3, 0, 0, []), (104, 0, 0, 105, [true, true, false, true, false, false, true, false, false, false, false, false, false, false]),
          (105, 11, 0, 0, []), (106, 3, 0, 0, []), (107, 43, 0, 0, []), (108, 5, 0, 0, []),
          (109, 3, 0, 0, []), (110, 157, 0, 0, []), (111, 53, 0, 0, []), (112, 3, 0, 0, []),
          (113, 5, 0, 0, []), (114, 59, 0, 0, []), (115, 3, 0, 0, []), (116, 7, 0, 0, []),
          (117, 17, 0, 0, []), (118, 3, 0, 0, []), (119, 31, 0, 0, []), (120, 0, 0, 121, [true, true, true, true, false, false, true, false, false, false, false, false, false, false]),
          (121, 3, 0, 0, [])]) (base := 61) (by decide +kernel) (by decide +kernel)
    hi hp hr h128 hseed h256 h512

set_option maxRecDepth 10000 in
private theorem supplier_chunk_2 {i a : ℕ}
    (hi : i ∈ List.range' 122 61) (hp : (257 + 256 * i).Prime) (hr : 2 < 257 + 256 * i)
    (h128 : 128 ∣ a) (hseed : 257 + 256 * i ∣ 2 ^ a + 1)
    (h256 : 256 ∣ orderOf (2 : ZMod (257 + 256 * i)))
    (h512 : ¬ 512 ∣ orderOf (2 : ZMod (257 + 256 * i))) :
    257 + 256 * i ∈ [7681, 10753, 15361, 17921, 18433, 19457, 26113, 32257, 36353, 45569,
          51713, 58369, 70657, 76289, 113153, 118273, 125441, 133633, 136193, 138241,
          155137, 161281, 170497, 183809, 202753, 211457, 211969, 216577, 219649, 226817,
          235009] := by
  exact checked_chunk (rows := [(122, 0, 0, 123, [true, true, true, true, false, true, true, false, false, false, false, false, false, false]), (123, 5, 0, 0, []), (124, 3, 0, 0, []), (125, 0, 0, 0, []),
          (126, 13, 0, 0, []), (127, 3, 0, 0, []), (128, 5, 0, 0, []), (129, 23, 0, 0, []),
          (130, 3, 0, 0, []), (131, 47, 0, 0, []), (132, 79, 0, 0, []), (133, 3, 0, 0, []),
          (134, 17, 0, 0, []), (135, 37, 0, 0, []), (136, 3, 0, 0, []), (137, 7, 0, 0, []),
          (138, 5, 0, 0, []), (139, 3, 0, 0, []), (140, 0, 0, 141, [true, false, false, false, true, true, false, true, false, false, false, false, false, false, false]), (141, 0, 0, 0, []),
          (142, 3, 0, 0, []), (143, 5, 0, 0, []), (144, 7, 0, 0, []), (145, 3, 0, 0, []),
          (146, 0, 0, 147, [true, false, false, true, false, false, true, true, false, false, false, false, false, false, false]), (147, 0, 10, 37, [true, false, false, true, false, true, false, false, false, false, false, false, false, false]), (148, 3, 0, 0, []), (149, 11, 0, 0, []),
          (150, 29, 0, 0, []), (151, 3, 0, 0, []), (152, 13, 0, 0, []), (153, 5, 0, 0, []),
          (154, 3, 0, 0, []), (155, 0, 10, 39, [true, false, false, true, true, true, false, false, false, false, false, false, false, false]), (156, 0, 0, 157, [true, false, false, true, true, true, false, true, false, false, false, false, false, false, false]), (157, 3, 0, 0, []),
          (158, 5, 0, 0, []), (159, 0, 13, 5, [true, false, true, false, false, false, false, false, false, false, false]), (160, 3, 0, 0, []), (161, 67, 0, 0, []),
          (162, 0, 0, 163, [true, false, true, false, false, false, true, true, false, false, false, false, false, false, false]), (163, 3, 0, 0, []), (164, 53, 0, 0, []), (165, 7, 0, 0, []),
          (166, 3, 0, 0, []), (167, 41, 0, 0, []), (168, 5, 0, 0, []), (169, 3, 0, 0, []),
          (170, 0, 0, 171, [true, false, true, false, true, false, true, true, false, false, false, false, false, false, false]), (171, 11, 0, 0, []), (172, 3, 0, 0, []), (173, 5, 0, 0, []),
          (174, 71, 0, 0, []), (175, 3, 0, 0, []), (176, 113, 0, 0, []), (177, 0, 0, 0, []),
          (178, 3, 0, 0, []), (179, 7, 0, 0, []), (180, 0, 0, 181, [true, false, true, true, false, true, false, true, false, false, false, false, false, false, false]), (181, 3, 0, 0, []),
          (182, 11, 0, 0, [])]) (base := 122) (by decide +kernel) (by decide +kernel)
    hi hp hr h128 hseed h256 h512

set_option maxRecDepth 10000 in
private theorem supplier_chunk_3 {i a : ℕ}
    (hi : i ∈ List.range' 183 61) (hp : (257 + 256 * i).Prime) (hr : 2 < 257 + 256 * i)
    (h128 : 128 ∣ a) (hseed : 257 + 256 * i ∣ 2 ^ a + 1)
    (h256 : 256 ∣ orderOf (2 : ZMod (257 + 256 * i)))
    (h512 : ¬ 512 ∣ orderOf (2 : ZMod (257 + 256 * i))) :
    257 + 256 * i ∈ [7681, 10753, 15361, 17921, 18433, 19457, 26113, 32257, 36353, 45569,
          51713, 58369, 70657, 76289, 113153, 118273, 125441, 133633, 136193, 138241,
          155137, 161281, 170497, 183809, 202753, 211457, 211969, 216577, 219649, 226817,
          235009] := by
  exact checked_chunk (rows := [(183, 5, 0, 0, []), (184, 3, 0, 0, []), (185, 17, 0, 0, []), (186, 7, 0, 0, []),
          (187, 3, 0, 0, []), (188, 5, 0, 0, []), (189, 127, 0, 0, []), (190, 3, 0, 0, []),
          (191, 13, 0, 0, []), (192, 0, 0, 193, [true, true, false, false, false, false, false, true, false, false, false, false, false, false, false]), (193, 3, 0, 0, []), (194, 0, 0, 195, [true, true, false, false, false, false, true, true, false, false, false, false, false, false, false]),
          (195, 0, 0, 49, [true, true, false, false, false, true, false, false, false, false, false, false, false]), (196, 3, 0, 0, []), (197, 173, 0, 0, []), (198, 5, 0, 0, []),
          (199, 3, 0, 0, []), (200, 7, 0, 0, []), (201, 0, 0, 0, []), (202, 3, 0, 0, []),
          (203, 5, 0, 0, []), (204, 11, 0, 0, []), (205, 3, 0, 0, []), (206, 197, 0, 0, []),
          (207, 7, 0, 0, []), (208, 3, 0, 0, []), (209, 37, 0, 0, []), (210, 19, 0, 0, []),
          (211, 3, 0, 0, []), (212, 31, 0, 0, []), (213, 5, 0, 0, []), (214, 3, 0, 0, []),
          (215, 11, 0, 0, []), (216, 73, 0, 0, []), (217, 3, 0, 0, []), (218, 5, 0, 0, []),
          (219, 17, 0, 0, []), (220, 3, 0, 0, []), (221, 7, 0, 0, []), (222, 0, 0, 223, [true, true, false, true, true, true, true, true, false, false, false, false, false, false, false]),
          (223, 3, 0, 0, []), (224, 0, 0, 225, [true, true, true, false, false, false, false, true, false, false, false, false, false, false, false]), (225, 47, 0, 0, []), (226, 3, 0, 0, []),
          (227, 0, 0, 0, []), (228, 5, 0, 0, []), (229, 3, 0, 0, []), (230, 13, 0, 0, []),
          (231, 0, 0, 29, [true, true, true, false, true, false, false, false, false, false, false, false]), (232, 3, 0, 0, []), (233, 5, 0, 0, []), (234, 0, 0, 235, [true, true, true, false, true, false, true, true, false, false, false, false, false, false, false]),
          (235, 3, 0, 0, []), (236, 17, 0, 0, []), (237, 11, 0, 0, []), (238, 3, 0, 0, []),
          (239, 0, 12, 15, [true, true, true, true, false, false, false, false, false, false, false, false]), (240, 103, 0, 0, []), (241, 3, 0, 0, []), (242, 7, 0, 0, []),
          (243, 5, 0, 0, [])]) (base := 183) (by decide +kernel) (by decide +kernel)
    hi hp hr h128 hseed h256 h512

set_option maxRecDepth 10000 in
private theorem supplier_chunk_4 {i a : ℕ}
    (hi : i ∈ List.range' 244 61) (hp : (257 + 256 * i).Prime) (hr : 2 < 257 + 256 * i)
    (h128 : 128 ∣ a) (hseed : 257 + 256 * i ∣ 2 ^ a + 1)
    (h256 : 256 ∣ orderOf (2 : ZMod (257 + 256 * i)))
    (h512 : ¬ 512 ∣ orderOf (2 : ZMod (257 + 256 * i))) :
    257 + 256 * i ∈ [7681, 10753, 15361, 17921, 18433, 19457, 26113, 32257, 36353, 45569,
          51713, 58369, 70657, 76289, 113153, 118273, 125441, 133633, 136193, 138241,
          155137, 161281, 170497, 183809, 202753, 211457, 211969, 216577, 219649, 226817,
          235009] := by
  exact checked_chunk (rows := [(244, 3, 0, 0, []), (245, 71, 0, 0, []), (246, 37, 0, 0, []), (247, 3, 0, 0, []),
          (248, 5, 0, 0, []), (249, 7, 0, 0, []), (250, 3, 0, 0, []), (251, 0, 10, 63, [true, true, true, true, true, true, false, false, false, false, false, false, false, false]),
          (252, 239, 0, 0, []), (253, 3, 0, 0, []), (254, 97, 0, 0, []), (255, 0, 0, 1, [true, false, false, false, false, false, false, false]),
          (256, 3, 0, 0, []), (257, 257, 0, 0, []), (258, 5, 0, 0, []), (259, 3, 0, 0, []),
          (260, 109, 0, 0, []), (261, 0, 0, 131, [true, false, false, false, false, false, true, true, false, false, false, false, false, false, false]), (262, 3, 0, 0, []), (263, 5, 0, 0, []),
          (264, 179, 0, 0, []), (265, 3, 0, 0, []), (266, 29, 0, 0, []), (267, 19, 0, 0, []),
          (268, 3, 0, 0, []), (269, 13, 0, 0, []), (270, 7, 0, 0, []), (271, 3, 0, 0, []),
          (272, 47, 0, 0, []), (273, 5, 0, 0, []), (274, 3, 0, 0, []), (275, 0, 0, 0, []),
          (276, 0, 0, 277, [true, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false]), (277, 3, 0, 0, []), (278, 5, 0, 0, []), (279, 43, 0, 0, []),
          (280, 3, 0, 0, []), (281, 11, 0, 0, []), (282, 13, 0, 0, []), (283, 3, 0, 0, []),
          (284, 7, 0, 0, []), (285, 211, 0, 0, []), (286, 3, 0, 0, []), (287, 17, 0, 0, []),
          (288, 5, 0, 0, []), (289, 3, 0, 0, []), (290, 23, 0, 0, []), (291, 7, 0, 0, []),
          (292, 3, 0, 0, []), (293, 5, 0, 0, []), (294, 0, 0, 295, [true, false, false, true, false, false, true, true, true, false, false, false, false, false, false, false]), (295, 3, 0, 0, []),
          (296, 139, 0, 0, []), (297, 0, 0, 0, []), (298, 3, 0, 0, []), (299, 0, 10, 75, [true, false, false, true, false, true, true, false, false, false, false, false, false, false, false]),
          (300, 251, 0, 0, []), (301, 3, 0, 0, []), (302, 0, 0, 303, [true, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false]), (303, 5, 0, 0, []),
          (304, 3, 0, 0, [])]) (base := 244) (by decide +kernel) (by decide +kernel)
    hi hp hr h128 hseed h256 h512

set_option maxRecDepth 10000 in
private theorem supplier_chunk_5 {i a : ℕ}
    (hi : i ∈ List.range' 305 61) (hp : (257 + 256 * i).Prime) (hr : 2 < 257 + 256 * i)
    (h128 : 128 ∣ a) (hseed : 257 + 256 * i ∣ 2 ^ a + 1)
    (h256 : 256 ∣ orderOf (2 : ZMod (257 + 256 * i)))
    (h512 : ¬ 512 ∣ orderOf (2 : ZMod (257 + 256 * i))) :
    257 + 256 * i ∈ [7681, 10753, 15361, 17921, 18433, 19457, 26113, 32257, 36353, 45569,
          51713, 58369, 70657, 76289, 113153, 118273, 125441, 133633, 136193, 138241,
          155137, 161281, 170497, 183809, 202753, 211457, 211969, 216577, 219649, 226817,
          235009] := by
  exact checked_chunk (rows := [(305, 7, 0, 0, []), (306, 0, 0, 307, [true, false, false, true, true, false, false, true, true, false, false, false, false, false, false, false]), (307, 3, 0, 0, []), (308, 5, 0, 0, []),
          (309, 61, 0, 0, []), (310, 3, 0, 0, []), (311, 0, 11, 39, [true, false, false, true, true, true, false, false, false, false, false, false, false, false]), (312, 7, 0, 0, []),
          (313, 3, 0, 0, []), (314, 11, 0, 0, []), (315, 0, 10, 79, [true, false, false, true, true, true, true, false, false, false, false, false, false, false, false]), (316, 3, 0, 0, []),
          (317, 0, 0, 159, [true, false, false, true, true, true, true, true, false, false, false, false, false, false, false]), (318, 5, 0, 0, []), (319, 3, 0, 0, []), (320, 37, 0, 0, []),
          (321, 13, 0, 0, []), (322, 3, 0, 0, []), (323, 5, 0, 0, []), (324, 19, 0, 0, []),
          (325, 3, 0, 0, []), (326, 7, 0, 0, []), (327, 0, 11, 41, [true, false, true, false, false, true, false, false, false, false, false, false, false, false]), (328, 3, 0, 0, []),
          (329, 0, 0, 165, [true, false, true, false, false, true, false, true, false, false, false, false, false, false, false]), (330, 0, 0, 331, [true, false, true, false, false, true, false, true, true, false, false, false, false, false, false, false]), (331, 3, 0, 0, []), (332, 163, 0, 0, []),
          (333, 5, 0, 0, []), (334, 3, 0, 0, []), (335, 0, 12, 21, [true, false, true, false, true, false, false, false, false, false, false, false, false]), (336, 11, 0, 0, []),
          (337, 3, 0, 0, []), (338, 5, 0, 0, []), (339, 0, 10, 85, [true, false, true, false, true, false, true, false, false, false, false, false, false, false, false]), (340, 3, 0, 0, []),
          (341, 0, 0, 171, [true, false, true, false, true, false, true, true, false, false, false, false, false, false, false]), (342, 277, 0, 0, []), (343, 3, 0, 0, []), (344, 0, 0, 345, [true, false, true, false, true, true, false, false, true, false, false, false, false, false, false, false]),
          (345, 101, 0, 0, []), (346, 3, 0, 0, []), (347, 7, 0, 0, []), (348, 5, 0, 0, []),
          (349, 3, 0, 0, []), (350, 59, 0, 0, []), (351, 97, 0, 0, []), (352, 3, 0, 0, []),
          (353, 5, 0, 0, []), (354, 7, 0, 0, []), (355, 3, 0, 0, []), (356, 0, 0, 357, [true, false, true, true, false, false, true, false, true, false, false, false, false, false, false, false]),
          (357, 37, 0, 0, []), (358, 3, 0, 0, []), (359, 23, 0, 0, []), (360, 13, 0, 0, []),
          (361, 3, 0, 0, []), (362, 19, 0, 0, []), (363, 5, 0, 0, []), (364, 3, 0, 0, []),
          (365, 43, 0, 0, [])]) (base := 305) (by decide +kernel) (by decide +kernel)
    hi hp hr h128 hseed h256 h512

set_option maxRecDepth 10000 in
private theorem supplier_chunk_6 {i a : ℕ}
    (hi : i ∈ List.range' 366 61) (hp : (257 + 256 * i).Prime) (hr : 2 < 257 + 256 * i)
    (h128 : 128 ∣ a) (hseed : 257 + 256 * i ∣ 2 ^ a + 1)
    (h256 : 256 ∣ orderOf (2 : ZMod (257 + 256 * i)))
    (h512 : ¬ 512 ∣ orderOf (2 : ZMod (257 + 256 * i))) :
    257 + 256 * i ∈ [7681, 10753, 15361, 17921, 18433, 19457, 26113, 32257, 36353, 45569,
          51713, 58369, 70657, 76289, 113153, 118273, 125441, 133633, 136193, 138241,
          155137, 161281, 170497, 183809, 202753, 211457, 211969, 216577, 219649, 226817,
          235009] := by
  exact checked_chunk (rows := [(366, 47, 0, 0, []), (367, 3, 0, 0, []), (368, 5, 0, 0, []), (369, 11, 0, 0, []),
          (370, 3, 0, 0, []), (371, 0, 10, 93, [true, false, true, true, true, false, true, false, false, false, false, false, false, false, false]), (372, 17, 0, 0, []), (373, 3, 0, 0, []),
          (374, 0, 0, 375, [true, false, true, true, true, false, true, true, true, false, false, false, false, false, false, false]), (375, 7, 0, 0, []), (376, 3, 0, 0, []), (377, 0, 0, 189, [true, false, true, true, true, true, false, true, false, false, false, false, false, false, false]),
          (378, 5, 0, 0, []), (379, 3, 0, 0, []), (380, 11, 0, 0, []), (381, 19, 0, 0, []),
          (382, 3, 0, 0, []), (383, 5, 0, 0, []), (384, 0, 0, 385, [true, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false]), (385, 3, 0, 0, []),
          (386, 13, 0, 0, []), (387, 71, 0, 0, []), (388, 3, 0, 0, []), (389, 7, 0, 0, []),
          (390, 199, 0, 0, []), (391, 3, 0, 0, []), (392, 0, 0, 393, [true, true, false, false, false, true, false, false, true, false, false, false, false, false, false, false]), (393, 5, 0, 0, []),
          (394, 3, 0, 0, []), (395, 0, 10, 99, [true, true, false, false, false, true, true, false, false, false, false, false, false, false, false]), (396, 7, 0, 0, []), (397, 3, 0, 0, []),
          (398, 5, 0, 0, []), (399, 13, 0, 0, []), (400, 3, 0, 0, []), (401, 0, 0, 201, [true, true, false, false, true, false, false, true, false, false, false, false, false, false, false]),
          (402, 11, 0, 0, []), (403, 3, 0, 0, []), (404, 0, 0, 405, [true, true, false, false, true, false, true, false, true, false, false, false, false, false, false, false]), (405, 23, 0, 0, []),
          (406, 3, 0, 0, []), (407, 149, 0, 0, []), (408, 5, 0, 0, []), (409, 3, 0, 0, []),
          (410, 7, 0, 0, []), (411, 29, 0, 0, []), (412, 3, 0, 0, []), (413, 5, 0, 0, []),
          (414, 131, 0, 0, []), (415, 3, 0, 0, []), (416, 0, 0, 417, [true, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false]), (417, 7, 0, 0, []),
          (418, 3, 0, 0, []), (419, 19, 0, 0, []), (420, 0, 0, 421, [true, true, false, true, false, false, true, false, true, false, false, false, false, false, false, false]), (421, 3, 0, 0, []),
          (422, 0, 0, 423, [true, true, false, true, false, false, true, true, true, false, false, false, false, false, false, false]), (423, 5, 0, 0, []), (424, 3, 0, 0, []), (425, 13, 0, 0, []),
          (426, 0, 0, 427, [true, true, false, true, false, true, false, true, true, false, false, false, false, false, false, false])]) (base := 366) (by decide +kernel) (by decide +kernel)
    hi hp hr h128 hseed h256 h512

set_option maxRecDepth 10000 in
private theorem supplier_chunk_7 {i a : ℕ}
    (hi : i ∈ List.range' 427 61) (hp : (257 + 256 * i).Prime) (hr : 2 < 257 + 256 * i)
    (h128 : 128 ∣ a) (hseed : 257 + 256 * i ∣ 2 ^ a + 1)
    (h256 : 256 ∣ orderOf (2 : ZMod (257 + 256 * i)))
    (h512 : ¬ 512 ∣ orderOf (2 : ZMod (257 + 256 * i))) :
    257 + 256 * i ∈ [7681, 10753, 15361, 17921, 18433, 19457, 26113, 32257, 36353, 45569,
          51713, 58369, 70657, 76289, 113153, 118273, 125441, 133633, 136193, 138241,
          155137, 161281, 170497, 183809, 202753, 211457, 211969, 216577, 219649, 226817,
          235009] := by
  exact checked_chunk (rows := [(427, 3, 0, 0, []), (428, 5, 0, 0, []), (429, 31, 0, 0, []), (430, 3, 0, 0, []),
          (431, 7, 0, 0, []), (432, 0, 0, 433, [true, true, false, true, true, false, false, false, true, false, false, false, false, false, false, false]), (433, 3, 0, 0, []), (434, 193, 0, 0, []),
          (435, 11, 0, 0, []), (436, 3, 0, 0, []), (437, 0, 0, 219, [true, true, false, true, true, false, true, true, false, false, false, false, false, false, false]), (438, 5, 0, 0, []),
          (439, 3, 0, 0, []), (440, 17, 0, 0, []), (441, 0, 0, 0, []), (442, 3, 0, 0, []),
          (443, 5, 0, 0, []), (444, 0, 0, 445, [true, true, false, true, true, true, true, false, true, false, false, false, false, false, false, false]), (445, 3, 0, 0, []), (446, 11, 0, 0, []),
          (447, 0, 14, 7, [true, true, true, false, false, false, false, false, false, false, false]), (448, 3, 0, 0, []), (449, 0, 0, 225, [true, true, true, false, false, false, false, true, false, false, false, false, false, false, false]), (450, 263, 0, 0, []),
          (451, 3, 0, 0, []), (452, 7, 0, 0, []), (453, 5, 0, 0, []), (454, 3, 0, 0, []),
          (455, 107, 0, 0, []), (456, 0, 0, 457, [true, true, true, false, false, true, false, false, true, false, false, false, false, false, false, false]), (457, 3, 0, 0, []), (458, 5, 0, 0, []),
          (459, 7, 0, 0, []), (460, 3, 0, 0, []), (461, 0, 0, 0, []), (462, 0, 0, 463, [true, true, true, false, false, true, true, true, true, false, false, false, false, false, false, false]),
          (463, 3, 0, 0, []), (464, 13, 0, 0, []), (465, 0, 0, 233, [true, true, true, false, true, false, false, true, false, false, false, false, false, false, false]), (466, 3, 0, 0, []),
          (467, 0, 10, 117, [true, true, true, false, true, false, true, false, false, false, false, false, false, false, false]), (468, 5, 0, 0, []), (469, 3, 0, 0, []), (470, 0, 0, 471, [true, true, true, false, true, false, true, true, true, false, false, false, false, false, false, false]),
          (471, 0, 11, 59, [true, true, true, false, true, true, false, false, false, false, false, false, false, false]), (472, 3, 0, 0, []), (473, 5, 0, 0, []), (474, 17, 0, 0, []),
          (475, 3, 0, 0, []), (476, 19, 0, 0, []), (477, 13, 0, 0, []), (478, 3, 0, 0, []),
          (479, 11, 0, 0, []), (480, 7, 0, 0, []), (481, 3, 0, 0, []), (482, 53, 0, 0, []),
          (483, 5, 0, 0, []), (484, 3, 0, 0, []), (485, 83, 0, 0, []), (486, 0, 0, 487, [true, true, true, true, false, false, true, true, true, false, false, false, false, false, false, false]),
          (487, 3, 0, 0, [])]) (base := 427) (by decide +kernel) (by decide +kernel)
    hi hp hr h128 hseed h256 h512

set_option maxRecDepth 10000 in
private theorem supplier_chunk_8 {i a : ℕ}
    (hi : i ∈ List.range' 488 61) (hp : (257 + 256 * i).Prime) (hr : 2 < 257 + 256 * i)
    (h128 : 128 ∣ a) (hseed : 257 + 256 * i ∣ 2 ^ a + 1)
    (h256 : 256 ∣ orderOf (2 : ZMod (257 + 256 * i)))
    (h512 : ¬ 512 ∣ orderOf (2 : ZMod (257 + 256 * i))) :
    257 + 256 * i ∈ [7681, 10753, 15361, 17921, 18433, 19457, 26113, 32257, 36353, 45569,
          51713, 58369, 70657, 76289, 113153, 118273, 125441, 133633, 136193, 138241,
          155137, 161281, 170497, 183809, 202753, 211457, 211969, 216577, 219649, 226817,
          235009] := by
  exact checked_chunk (rows := [(488, 5, 0, 0, []), (489, 0, 0, 0, []), (490, 3, 0, 0, []), (491, 17, 0, 0, []),
          (492, 61, 0, 0, []), (493, 3, 0, 0, []), (494, 7, 0, 0, []), (495, 19, 0, 0, []),
          (496, 3, 0, 0, []), (497, 23, 0, 0, []), (498, 5, 0, 0, []), (499, 3, 0, 0, []),
          (500, 0, 0, 501, [true, true, true, true, true, false, true, false, true, false, false, false, false, false, false, false]), (501, 7, 0, 0, []), (502, 3, 0, 0, []), (503, 5, 0, 0, []),
          (504, 0, 0, 505, [true, true, true, true, true, true, false, false, true, false, false, false, false, false, false, false]), (505, 3, 0, 0, []), (506, 0, 0, 507, [true, true, true, true, true, true, false, true, true, false, false, false, false, false, false, false]), (507, 47, 0, 0, []),
          (508, 3, 0, 0, []), (509, 137, 0, 0, []), (510, 0, 0, 511, [true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false]), (511, 3, 0, 0, []),
          (512, 11, 0, 0, []), (513, 5, 0, 0, []), (514, 3, 0, 0, []), (515, 7, 0, 0, []),
          (516, 13, 0, 0, []), (517, 3, 0, 0, []), (518, 5, 0, 0, []), (519, 0, 11, 65, [true, false, false, false, false, false, true, false, false, false, false, false, false, false, false]),
          (520, 3, 0, 0, []), (521, 0, 0, 0, []), (522, 7, 0, 0, []), (523, 3, 0, 0, []),
          (524, 0, 0, 525, [true, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false]), (525, 17, 0, 0, []), (526, 3, 0, 0, []), (527, 29, 0, 0, []),
          (528, 5, 0, 0, []), (529, 3, 0, 0, []), (530, 0, 0, 531, [true, false, false, false, false, true, false, false, true, true, false, false, false, false, false, false, false]), (531, 0, 0, 0, []),
          (532, 3, 0, 0, []), (533, 5, 0, 0, []), (534, 11, 0, 0, []), (535, 3, 0, 0, []),
          (536, 7, 0, 0, []), (537, 43, 0, 0, []), (538, 3, 0, 0, []), (539, 0, 0, 0, []),
          (540, 0, 0, 541, [true, false, false, false, false, true, true, true, false, true, false, false, false, false, false, false, false]), (541, 3, 0, 0, []), (542, 13, 0, 0, []), (543, 5, 0, 0, []),
          (544, 3, 0, 0, []), (545, 11, 0, 0, []), (546, 233, 0, 0, []), (547, 3, 0, 0, []),
          (548, 5, 0, 0, [])]) (base := 488) (by decide +kernel) (by decide +kernel)
    hi hp hr h128 hseed h256 h512

set_option maxRecDepth 10000 in
private theorem supplier_chunk_9 {i a : ℕ}
    (hi : i ∈ List.range' 549 61) (hp : (257 + 256 * i).Prime) (hr : 2 < 257 + 256 * i)
    (h128 : 128 ∣ a) (hseed : 257 + 256 * i ∣ 2 ^ a + 1)
    (h256 : 256 ∣ orderOf (2 : ZMod (257 + 256 * i)))
    (h512 : ¬ 512 ∣ orderOf (2 : ZMod (257 + 256 * i))) :
    257 + 256 * i ∈ [7681, 10753, 15361, 17921, 18433, 19457, 26113, 32257, 36353, 45569,
          51713, 58369, 70657, 76289, 113153, 118273, 125441, 133633, 136193, 138241,
          155137, 161281, 170497, 183809, 202753, 211457, 211969, 216577, 219649, 226817,
          235009] := by
  exact checked_chunk (rows := [(549, 103, 0, 0, []), (550, 3, 0, 0, []), (551, 251, 0, 0, []), (552, 19, 0, 0, []),
          (553, 3, 0, 0, []), (554, 47, 0, 0, []), (555, 13, 0, 0, []), (556, 3, 0, 0, []),
          (557, 7, 0, 0, []), (558, 5, 0, 0, []), (559, 3, 0, 0, []), (560, 0, 0, 561, [true, false, false, false, true, true, false, false, false, true, false, false, false, false, false, false, false]),
          (561, 0, 0, 281, [true, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false]), (562, 3, 0, 0, []), (563, 5, 0, 0, []), (564, 7, 0, 0, []),
          (565, 3, 0, 0, []), (566, 23, 0, 0, []), (567, 11, 0, 0, []), (568, 3, 0, 0, []),
          (569, 337, 0, 0, []), (570, 127, 0, 0, []), (571, 3, 0, 0, []), (572, 383, 0, 0, []),
          (573, 5, 0, 0, []), (574, 3, 0, 0, []), (575, 0, 14, 9, [true, false, false, true, false, false, false, false, false, false, false, false]), (576, 17, 0, 0, []),
          (577, 3, 0, 0, []), (578, 5, 0, 0, []), (579, 37, 0, 0, []), (580, 3, 0, 0, []),
          (581, 13, 0, 0, []), (582, 0, 0, 583, [true, false, false, true, false, false, false, true, true, true, false, false, false, false, false, false, false]), (583, 3, 0, 0, []), (584, 31, 0, 0, []),
          (585, 7, 0, 0, []), (586, 3, 0, 0, []), (587, 109, 0, 0, []), (588, 5, 0, 0, []),
          (589, 3, 0, 0, []), (590, 19, 0, 0, []), (591, 0, 12, 37, [true, false, false, true, false, true, false, false, false, false, false, false, false, false]), (592, 3, 0, 0, []),
          (593, 5, 0, 0, []), (594, 13, 0, 0, []), (595, 3, 0, 0, []), (596, 0, 0, 597, [true, false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false]),
          (597, 0, 0, 299, [true, false, false, true, false, true, false, true, true, false, false, false, false, false, false, false]), (598, 3, 0, 0, []), (599, 7, 0, 0, []), (600, 11, 0, 0, []),
          (601, 3, 0, 0, []), (602, 0, 0, 603, [true, false, false, true, false, true, true, false, true, true, false, false, false, false, false, false, false]), (603, 5, 0, 0, []), (604, 3, 0, 0, []),
          (605, 0, 0, 0, []), (606, 7, 0, 0, []), (607, 3, 0, 0, []), (608, 5, 0, 0, []),
          (609, 19, 0, 0, [])]) (base := 549) (by decide +kernel) (by decide +kernel)
    hi hp hr h128 hseed h256 h512

set_option maxRecDepth 10000 in
private theorem supplier_chunk_10 {i a : ℕ}
    (hi : i ∈ List.range' 610 61) (hp : (257 + 256 * i).Prime) (hr : 2 < 257 + 256 * i)
    (h128 : 128 ∣ a) (hseed : 257 + 256 * i ∣ 2 ^ a + 1)
    (h256 : 256 ∣ orderOf (2 : ZMod (257 + 256 * i)))
    (h512 : ¬ 512 ∣ orderOf (2 : ZMod (257 + 256 * i))) :
    257 + 256 * i ∈ [7681, 10753, 15361, 17921, 18433, 19457, 26113, 32257, 36353, 45569,
          51713, 58369, 70657, 76289, 113153, 118273, 125441, 133633, 136193, 138241,
          155137, 161281, 170497, 183809, 202753, 211457, 211969, 216577, 219649, 226817,
          235009] := by
  exact checked_chunk (rows := [(610, 3, 0, 0, []), (611, 11, 0, 0, []), (612, 23, 0, 0, []), (613, 3, 0, 0, []),
          (614, 29, 0, 0, []), (615, 31, 0, 0, []), (616, 3, 0, 0, []), (617, 0, 0, 309, [true, false, false, true, true, false, true, false, true, false, false, false, false, false, false, false]),
          (618, 5, 0, 0, []), (619, 3, 0, 0, []), (620, 7, 0, 0, []), (621, 0, 0, 311, [true, false, false, true, true, false, true, true, true, false, false, false, false, false, false, false]),
          (622, 3, 0, 0, []), (623, 5, 0, 0, []), (624, 0, 0, 625, [true, false, false, true, true, true, false, false, false, true, false, false, false, false, false, false, false]), (625, 3, 0, 0, []),
          (626, 151, 0, 0, []), (627, 7, 0, 0, []), (628, 3, 0, 0, []), (629, 0, 0, 0, []),
          (630, 67, 0, 0, []), (631, 3, 0, 0, []), (632, 347, 0, 0, []), (633, 5, 0, 0, []),
          (634, 3, 0, 0, []), (635, 23, 0, 0, []), (636, 313, 0, 0, []), (637, 3, 0, 0, []),
          (638, 5, 0, 0, []), (639, 0, 15, 5, [true, false, true, false, false, false, false, false, false, false, false]), (640, 3, 0, 0, []), (641, 7, 0, 0, []),
          (642, 97, 0, 0, []), (643, 3, 0, 0, []), (644, 11, 0, 0, []), (645, 59, 0, 0, []),
          (646, 3, 0, 0, []), (647, 19, 0, 0, []), (648, 5, 0, 0, []), (649, 3, 0, 0, []),
          (650, 0, 0, 651, [true, false, true, false, false, false, true, false, true, true, false, false, false, false, false, false, false]), (651, 83, 0, 0, []), (652, 3, 0, 0, []), (653, 5, 0, 0, []),
          (654, 73, 0, 0, []), (655, 3, 0, 0, []), (656, 0, 0, 657, [true, false, true, false, false, true, false, false, false, true, false, false, false, false, false, false, false]), (657, 0, 0, 329, [true, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false]),
          (658, 3, 0, 0, []), (659, 13, 0, 0, []), (660, 0, 0, 661, [true, false, true, false, false, true, false, true, false, true, false, false, false, false, false, false, false]), (661, 3, 0, 0, []),
          (662, 7, 0, 0, []), (663, 5, 0, 0, []), (664, 3, 0, 0, []), (665, 0, 0, 0, []),
          (666, 11, 0, 0, []), (667, 3, 0, 0, []), (668, 5, 0, 0, []), (669, 7, 0, 0, []),
          (670, 3, 0, 0, [])]) (base := 610) (by decide +kernel) (by decide +kernel)
    hi hp hr h128 hseed h256 h512

set_option maxRecDepth 10000 in
private theorem supplier_chunk_11 {i a : ℕ}
    (hi : i ∈ List.range' 671 61) (hp : (257 + 256 * i).Prime) (hr : 2 < 257 + 256 * i)
    (h128 : 128 ∣ a) (hseed : 257 + 256 * i ∣ 2 ^ a + 1)
    (h256 : 256 ∣ orderOf (2 : ZMod (257 + 256 * i)))
    (h512 : ¬ 512 ∣ orderOf (2 : ZMod (257 + 256 * i))) :
    257 + 256 * i ∈ [7681, 10753, 15361, 17921, 18433, 19457, 26113, 32257, 36353, 45569,
          51713, 58369, 70657, 76289, 113153, 118273, 125441, 133633, 136193, 138241,
          155137, 161281, 170497, 183809, 202753, 211457, 211969, 216577, 219649, 226817,
          235009] := by
  exact checked_chunk (rows := [(671, 71, 0, 0, []), (672, 13, 0, 0, []), (673, 3, 0, 0, []), (674, 0, 0, 675, [true, false, true, false, true, false, false, false, true, true, false, false, false, false, false, false, false]),
          (675, 61, 0, 0, []), (676, 3, 0, 0, []), (677, 11, 0, 0, []), (678, 5, 0, 0, []),
          (679, 3, 0, 0, []), (680, 0, 0, 681, [true, false, true, false, true, false, true, false, false, true, false, false, false, false, false, false, false]), (681, 23, 0, 0, []), (682, 3, 0, 0, []),
          (683, 5, 0, 0, []), (684, 0, 0, 685, [true, false, true, false, true, false, true, true, false, true, false, false, false, false, false, false, false]), (685, 3, 0, 0, []), (686, 0, 0, 687, [true, false, true, false, true, false, true, true, true, true, false, false, false, false, false, false, false]),
          (687, 0, 0, 43, [true, false, true, false, true, true, false, false, false, false, false, false, false]), (688, 3, 0, 0, []), (689, 0, 0, 345, [true, false, true, false, true, true, false, false, true, false, false, false, false, false, false, false]), (690, 7, 0, 0, []),
          (691, 3, 0, 0, []), (692, 0, 0, 693, [true, false, true, false, true, true, false, true, false, true, false, false, false, false, false, false, false]), (693, 5, 0, 0, []), (694, 3, 0, 0, []),
          (695, 17, 0, 0, []), (696, 109, 0, 0, []), (697, 3, 0, 0, []), (698, 5, 0, 0, []),
          (699, 11, 0, 0, []), (700, 3, 0, 0, []), (701, 29, 0, 0, []), (702, 0, 0, 703, [true, false, true, false, true, true, true, true, true, true, false, false, false, false, false, false, false]),
          (703, 3, 0, 0, []), (704, 7, 0, 0, []), (705, 149, 0, 0, []), (706, 3, 0, 0, []),
          (707, 211, 0, 0, []), (708, 5, 0, 0, []), (709, 3, 0, 0, []), (710, 11, 0, 0, []),
          (711, 7, 0, 0, []), (712, 3, 0, 0, []), (713, 5, 0, 0, []), (714, 0, 0, 715, [true, false, true, true, false, false, true, false, true, true, false, false, false, false, false, false, false]),
          (715, 3, 0, 0, []), (716, 173, 0, 0, []), (717, 0, 0, 0, []), (718, 3, 0, 0, []),
          (719, 0, 12, 45, [true, false, true, true, false, true, false, false, false, false, false, false, false, false]), (720, 0, 0, 721, [true, false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false]), (721, 3, 0, 0, []), (722, 0, 0, 723, [true, false, true, true, false, true, false, false, true, true, false, false, false, false, false, false, false]),
          (723, 5, 0, 0, []), (724, 3, 0, 0, []), (725, 7, 0, 0, []), (726, 0, 0, 727, [true, false, true, true, false, true, false, true, true, true, false, false, false, false, false, false, false]),
          (727, 3, 0, 0, []), (728, 5, 0, 0, []), (729, 17, 0, 0, []), (730, 3, 0, 0, []),
          (731, 0, 10, 183, [true, false, true, true, false, true, true, true, false, false, false, false, false, false, false, false])]) (base := 671) (by decide +kernel) (by decide +kernel)
    hi hp hr h128 hseed h256 h512

set_option maxRecDepth 10000 in
private theorem supplier_chunk_12 {i a : ℕ}
    (hi : i ∈ List.range' 732 61) (hp : (257 + 256 * i).Prime) (hr : 2 < 257 + 256 * i)
    (h128 : 128 ∣ a) (hseed : 257 + 256 * i ∣ 2 ^ a + 1)
    (h256 : 256 ∣ orderOf (2 : ZMod (257 + 256 * i)))
    (h512 : ¬ 512 ∣ orderOf (2 : ZMod (257 + 256 * i))) :
    257 + 256 * i ∈ [7681, 10753, 15361, 17921, 18433, 19457, 26113, 32257, 36353, 45569,
          51713, 58369, 70657, 76289, 113153, 118273, 125441, 133633, 136193, 138241,
          155137, 161281, 170497, 183809, 202753, 211457, 211969, 216577, 219649, 226817,
          235009] := by
  exact checked_chunk (rows := [(732, 7, 0, 0, []), (733, 3, 0, 0, []), (734, 83, 0, 0, []), (735, 0, 13, 23, [true, false, true, true, true, false, false, false, false, false, false, false, false]),
          (736, 3, 0, 0, []), (737, 13, 0, 0, []), (738, 5, 0, 0, []), (739, 3, 0, 0, []),
          (740, 0, 0, 741, [true, false, true, true, true, false, false, true, false, true, false, false, false, false, false, false, false]), (741, 41, 0, 0, []), (742, 3, 0, 0, []), (743, 5, 0, 0, []),
          (744, 269, 0, 0, []), (745, 3, 0, 0, []), (746, 7, 0, 0, []), (747, 53, 0, 0, []),
          (748, 3, 0, 0, []), (749, 101, 0, 0, []), (750, 13, 0, 0, []), (751, 3, 0, 0, []),
          (752, 43, 0, 0, []), (753, 5, 0, 0, []), (754, 3, 0, 0, []), (755, 103, 0, 0, []),
          (756, 0, 0, 757, [true, false, true, true, true, true, false, true, false, true, false, false, false, false, false, false, false]), (757, 3, 0, 0, []), (758, 5, 0, 0, []), (759, 29, 0, 0, []),
          (760, 3, 0, 0, []), (761, 19, 0, 0, []), (762, 0, 0, 763, [true, false, true, true, true, true, true, false, true, true, false, false, false, false, false, false, false]), (763, 3, 0, 0, []),
          (764, 37, 0, 0, []), (765, 11, 0, 0, []), (766, 3, 0, 0, []), (767, 7, 0, 0, []),
          (768, 5, 0, 0, []), (769, 3, 0, 0, []), (770, 31, 0, 0, []), (771, 257, 0, 0, []),
          (772, 3, 0, 0, []), (773, 5, 0, 0, []), (774, 7, 0, 0, []), (775, 3, 0, 0, []),
          (776, 11, 0, 0, []), (777, 151, 0, 0, []), (778, 3, 0, 0, []), (779, 233, 0, 0, []),
          (780, 17, 0, 0, []), (781, 3, 0, 0, []), (782, 41, 0, 0, []), (783, 5, 0, 0, []),
          (784, 3, 0, 0, []), (785, 311, 0, 0, []), (786, 0, 0, 787, [true, true, false, false, false, true, false, false, true, true, false, false, false, false, false, false, false]), (787, 3, 0, 0, []),
          (788, 5, 0, 0, []), (789, 13, 0, 0, []), (790, 3, 0, 0, []), (791, 0, 0, 0, []),
          (792, 89, 0, 0, [])]) (base := 732) (by decide +kernel) (by decide +kernel)
    hi hp hr h128 hseed h256 h512

set_option maxRecDepth 10000 in
private theorem supplier_chunk_13 {i a : ℕ}
    (hi : i ∈ List.range' 793 61) (hp : (257 + 256 * i).Prime) (hr : 2 < 257 + 256 * i)
    (h128 : 128 ∣ a) (hseed : 257 + 256 * i ∣ 2 ^ a + 1)
    (h256 : 256 ∣ orderOf (2 : ZMod (257 + 256 * i)))
    (h512 : ¬ 512 ∣ orderOf (2 : ZMod (257 + 256 * i))) :
    257 + 256 * i ∈ [7681, 10753, 15361, 17921, 18433, 19457, 26113, 32257, 36353, 45569,
          51713, 58369, 70657, 76289, 113153, 118273, 125441, 133633, 136193, 138241,
          155137, 161281, 170497, 183809, 202753, 211457, 211969, 216577, 219649, 226817,
          235009] := by
  exact checked_chunk (rows := [(793, 3, 0, 0, []), (794, 271, 0, 0, []), (795, 7, 0, 0, []), (796, 3, 0, 0, []),
          (797, 17, 0, 0, []), (798, 5, 0, 0, []), (799, 3, 0, 0, []), (800, 53, 0, 0, []),
          (801, 31, 0, 0, []), (802, 3, 0, 0, []), (803, 5, 0, 0, []), (804, 0, 0, 805, [true, true, false, false, true, false, false, true, false, true, false, false, false, false, false, false, false]),
          (805, 3, 0, 0, []), (806, 0, 0, 807, [true, true, false, false, true, false, false, true, true, true, false, false, false, false, false, false, false]), (807, 131, 0, 0, []), (808, 3, 0, 0, []),
          (809, 7, 0, 0, []), (810, 191, 0, 0, []), (811, 3, 0, 0, []), (812, 0, 0, 813, [true, true, false, false, true, false, true, true, false, true, false, false, false, false, false, false, false]),
          (813, 5, 0, 0, []), (814, 3, 0, 0, []), (815, 13, 0, 0, []), (816, 7, 0, 0, []),
          (817, 3, 0, 0, []), (818, 5, 0, 0, []), (819, 23, 0, 0, []), (820, 3, 0, 0, []),
          (821, 163, 0, 0, []), (822, 59, 0, 0, []), (823, 3, 0, 0, []), (824, 127, 0, 0, []),
          (825, 0, 0, 0, []), (826, 3, 0, 0, []), (827, 0, 0, 0, []), (828, 5, 0, 0, []),
          (829, 3, 0, 0, []), (830, 7, 0, 0, []), (831, 11, 0, 0, []), (832, 3, 0, 0, []),
          (833, 5, 0, 0, []), (834, 181, 0, 0, []), (835, 3, 0, 0, []), (836, 47, 0, 0, []),
          (837, 7, 0, 0, []), (838, 3, 0, 0, []), (839, 359, 0, 0, []), (840, 0, 0, 841, [true, true, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false]),
          (841, 3, 0, 0, []), (842, 11, 0, 0, []), (843, 5, 0, 0, []), (844, 3, 0, 0, []),
          (845, 0, 0, 0, []), (846, 29, 0, 0, []), (847, 3, 0, 0, []), (848, 5, 0, 0, []),
          (849, 167, 0, 0, []), (850, 3, 0, 0, []), (851, 7, 0, 0, []), (852, 139, 0, 0, []),
          (853, 3, 0, 0, [])]) (base := 793) (by decide +kernel) (by decide +kernel)
    hi hp hr h128 hseed h256 h512

set_option maxRecDepth 10000 in
private theorem supplier_chunk_14 {i a : ℕ}
    (hi : i ∈ List.range' 854 61) (hp : (257 + 256 * i).Prime) (hr : 2 < 257 + 256 * i)
    (h128 : 128 ∣ a) (hseed : 257 + 256 * i ∣ 2 ^ a + 1)
    (h256 : 256 ∣ orderOf (2 : ZMod (257 + 256 * i)))
    (h512 : ¬ 512 ∣ orderOf (2 : ZMod (257 + 256 * i))) :
    257 + 256 * i ∈ [7681, 10753, 15361, 17921, 18433, 19457, 26113, 32257, 36353, 45569,
          51713, 58369, 70657, 76289, 113153, 118273, 125441, 133633, 136193, 138241,
          155137, 161281, 170497, 183809, 202753, 211457, 211969, 216577, 219649, 226817,
          235009] := by
  exact checked_chunk (rows := [(854, 13, 0, 0, []), (855, 419, 0, 0, []), (856, 3, 0, 0, []), (857, 0, 0, 0, []),
          (858, 5, 0, 0, []), (859, 3, 0, 0, []), (860, 227, 0, 0, []), (861, 0, 0, 431, [true, true, false, true, false, true, true, true, true, false, false, false, false, false, false, false]),
          (862, 3, 0, 0, []), (863, 5, 0, 0, []), (864, 11, 0, 0, []), (865, 3, 0, 0, []),
          (866, 0, 0, 867, [true, true, false, true, true, false, false, false, true, true, false, false, false, false, false, false, false]), (867, 13, 0, 0, []), (868, 3, 0, 0, []), (869, 283, 0, 0, []),
          (870, 0, 0, 871, [true, true, false, true, true, false, false, true, true, true, false, false, false, false, false, false, false]), (871, 3, 0, 0, []), (872, 7, 0, 0, []), (873, 5, 0, 0, []),
          (874, 3, 0, 0, []), (875, 11, 0, 0, []), (876, 0, 0, 877, [true, true, false, true, true, false, true, true, false, true, false, false, false, false, false, false, false]), (877, 3, 0, 0, []),
          (878, 5, 0, 0, []), (879, 7, 0, 0, []), (880, 3, 0, 0, []), (881, 43, 0, 0, []),
          (882, 17, 0, 0, []), (883, 3, 0, 0, []), (884, 71, 0, 0, []), (885, 0, 0, 0, []),
          (886, 3, 0, 0, []), (887, 281, 0, 0, []), (888, 5, 0, 0, []), (889, 3, 0, 0, []),
          (890, 0, 0, 891, [true, true, false, true, true, true, true, false, true, true, false, false, false, false, false, false, false]), (891, 0, 10, 223, [true, true, false, true, true, true, true, true, false, false, false, false, false, false, false, false]), (892, 3, 0, 0, []), (893, 5, 0, 0, []),
          (894, 19, 0, 0, []), (895, 3, 0, 0, []), (896, 277, 0, 0, []), (897, 11, 0, 0, []),
          (898, 3, 0, 0, []), (899, 17, 0, 0, []), (900, 7, 0, 0, []), (901, 3, 0, 0, []),
          (902, 0, 0, 903, [true, true, true, false, false, false, false, true, true, true, false, false, false, false, false, false, false]), (903, 5, 0, 0, []), (904, 3, 0, 0, []), (905, 41, 0, 0, []),
          (906, 13, 0, 0, []), (907, 3, 0, 0, []), (908, 5, 0, 0, []), (909, 0, 0, 455, [true, true, true, false, false, false, true, true, true, false, false, false, false, false, false, false]),
          (910, 3, 0, 0, []), (911, 23, 0, 0, []), (912, 37, 0, 0, []), (913, 3, 0, 0, []),
          (914, 7, 0, 0, [])]) (base := 854) (by decide +kernel) (by decide +kernel)
    hi hp hr h128 hseed h256 h512

set_option maxRecDepth 10000 in
private theorem supplier_chunk_15 {i a : ℕ}
    (hi : i ∈ List.range' 915 61) (hp : (257 + 256 * i).Prime) (hr : 2 < 257 + 256 * i)
    (h128 : 128 ∣ a) (hseed : 257 + 256 * i ∣ 2 ^ a + 1)
    (h256 : 256 ∣ orderOf (2 : ZMod (257 + 256 * i)))
    (h512 : ¬ 512 ∣ orderOf (2 : ZMod (257 + 256 * i))) :
    257 + 256 * i ∈ [7681, 10753, 15361, 17921, 18433, 19457, 26113, 32257, 36353, 45569,
          51713, 58369, 70657, 76289, 113153, 118273, 125441, 133633, 136193, 138241,
          155137, 161281, 170497, 183809, 202753, 211457, 211969, 216577, 219649, 226817,
          235009] := by
  exact checked_chunk (rows := [(915, 421, 0, 0, []), (916, 3, 0, 0, []), (917, 0, 0, 0, []), (918, 5, 0, 0, []),
          (919, 3, 0, 0, []), (920, 137, 0, 0, []), (921, 7, 0, 0, []), (922, 3, 0, 0, []),
          (923, 5, 0, 0, []), (924, 43, 0, 0, []), (925, 3, 0, 0, []), (926, 0, 0, 927, [true, true, true, false, false, true, true, true, true, true, false, false, false, false, false, false, false]),
          (927, 353, 0, 0, []), (928, 3, 0, 0, []), (929, 0, 0, 465, [true, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false]), (930, 11, 0, 0, []),
          (931, 3, 0, 0, []), (932, 13, 0, 0, []), (933, 5, 0, 0, []), (934, 3, 0, 0, []),
          (935, 7, 0, 0, []), (936, 0, 0, 937, [true, true, true, false, true, false, true, false, false, true, false, false, false, false, false, false, false]), (937, 3, 0, 0, []), (938, 5, 0, 0, []),
          (939, 0, 0, 235, [true, true, true, false, true, false, true, true, false, false, false, false, false, false, false]), (940, 3, 0, 0, []), (941, 11, 0, 0, []), (942, 7, 0, 0, []),
          (943, 3, 0, 0, []), (944, 0, 0, 945, [true, true, true, false, true, true, false, false, false, true, false, false, false, false, false, false, false]), (945, 13, 0, 0, []), (946, 3, 0, 0, []),
          (947, 0, 10, 237, [true, true, true, false, true, true, false, true, false, false, false, false, false, false, false, false]), (948, 5, 0, 0, []), (949, 3, 0, 0, []), (950, 17, 0, 0, []),
          (951, 19, 0, 0, []), (952, 3, 0, 0, []), (953, 5, 0, 0, []), (954, 0, 0, 955, [true, true, true, false, true, true, true, false, true, true, false, false, false, false, false, false, false]),
          (955, 3, 0, 0, []), (956, 7, 0, 0, []), (957, 23, 0, 0, []), (958, 3, 0, 0, []),
          (959, 53, 0, 0, []), (960, 0, 0, 961, [true, true, true, true, false, false, false, false, false, true, false, false, false, false, false, false, false]), (961, 3, 0, 0, []), (962, 29, 0, 0, []),
          (963, 5, 0, 0, []), (964, 3, 0, 0, []), (965, 67, 0, 0, []), (966, 0, 0, 967, [true, true, true, true, false, false, false, true, true, true, false, false, false, false, false, false, false]),
          (967, 3, 0, 0, []), (968, 5, 0, 0, []), (969, 239, 0, 0, []), (970, 3, 0, 0, []),
          (971, 13, 0, 0, []), (972, 0, 0, 973, [true, true, true, true, false, false, true, true, false, true, false, false, false, false, false, false, false]), (973, 3, 0, 0, []), (974, 11, 0, 0, []),
          (975, 0, 12, 61, [true, true, true, true, false, true, false, false, false, false, false, false, false, false])]) (base := 915) (by decide +kernel) (by decide +kernel)
    hi hp hr h128 hseed h256 h512


private theorem small_index_cases (j : ℕ) (hj : j < 16) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega

private theorem supplier_list {r a : ℕ} (hrmax : r < 250100) (hrmin : 1899 ≤ r)
    (hrmod : r % 256 = 1) (hp : r.Prime) (hseed : r ∣ 2 ^ a + 1) (h128 : 128 ∣ a)
    (h256 : 256 ∣ orderOf (2 : ZMod r)) (h512 : ¬ 512 ∣ orderOf (2 : ZMod r)) :
    r ∈ [7681, 10753, 15361, 17921, 18433, 19457, 26113, 32257, 36353, 45569,
          51713, 58369, 70657, 76289, 113153, 118273, 125441, 133633, 136193, 138241,
          155137, 161281, 170497, 183809, 202753, 211457, 211969, 216577, 219649, 226817,
          235009] := by
  have hr : 2 < r := lt_of_lt_of_le (by decide) hrmin
  obtain ⟨j, hj, i, hi, rfl⟩ := supplier_index hrmax hrmin hrmod
  rcases small_index_cases j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact supplier_chunk_0 hi hp hr h128 hseed h256 h512
  · exact supplier_chunk_1 hi hp hr h128 hseed h256 h512
  · exact supplier_chunk_2 hi hp hr h128 hseed h256 h512
  · exact supplier_chunk_3 hi hp hr h128 hseed h256 h512
  · exact supplier_chunk_4 hi hp hr h128 hseed h256 h512
  · exact supplier_chunk_5 hi hp hr h128 hseed h256 h512
  · exact supplier_chunk_6 hi hp hr h128 hseed h256 h512
  · exact supplier_chunk_7 hi hp hr h128 hseed h256 h512
  · exact supplier_chunk_8 hi hp hr h128 hseed h256 h512
  · exact supplier_chunk_9 hi hp hr h128 hseed h256 h512
  · exact supplier_chunk_10 hi hp hr h128 hseed h256 h512
  · exact supplier_chunk_11 hi hp hr h128 hseed h256 h512
  · exact supplier_chunk_12 hi hp hr h128 hseed h256 h512
  · exact supplier_chunk_13 hi hp hr h128 hseed h256 h512
  · exact supplier_chunk_14 hi hp hr h128 hseed h256 h512
  · exact supplier_chunk_15 hi hp hr h128 hseed h256 h512

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem supplier_certificate {r a : ℕ} (hrmax : r < 250100) (hrmin : 1899 ≤ r)
    (hrmod : r % 256 = 1) (hp : r.Prime) (hseed : r ∣ 2 ^ a + 1) (h128 : 128 ∣ a)
    (h256 : 256 ∣ orderOf (2 : ZMod r)) (h512 : ¬ 512 ∣ orderOf (2 : ZMod r)) :
    896 ≤ a ∧
      ((∃ d : ℕ, (r, d) ∈ [(7681, 1920), (10753, 896)] ∧ a % (2 * d) = d) ∨
        (∃ d : ℕ, 12501 ≤ r ∧ (r, d) ∈ [(15361, 1920), (18433, 1152), (26113, 6528), (32257, 8064), (58369, 7296),
          (118273, 29568), (133633, 33408), (138241, 17280), (170497, 42624), (202753, 12672),
          (211969, 26496), (216577, 54144), (235009, 19584)] ∧ a % (2 * d) = d) ∨
        (∃ d : ℕ, 12501 ≤ r ∧ (r, d) ∈ [(17921, 4480), (19457, 2432), (36353, 9088), (45569, 11392), (51713, 12928),
          (70657, 2944), (76289, 19072), (113153, 28288), (125441, 6272), (136193, 2432),
          (155137, 12928), (161281, 4480), (183809, 45952), (211457, 7552), (219649, 18304),
          (226817, 56704)] ∧ a % (2 * d) = d)) := by
  let rows : List (ℕ × ℕ × List Bool × List (ℕ × List Bool)) := [(7681, 1920, [true, true, true, true, false, false, false, false, false, false, false], [(2, [true, true, true, true, false, false, false, false, false, false, false]), (2, [true, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, true, true, false, false, false, false, false, false, false]), (2, [true, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, true, true, false, false, false, false, false, false, false]), (2, [true, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, true, true, false, false, false, false, false, false, false]), (2, [true, true, true, true, false, false, false, false, false, false, false]),
          (3, [true, false, true, false, false, false, false, false, false, false, false]), (5, [true, true, false, false, false, false, false, false, false, false])]),
          (10753, 896, [true, true, true, false, false, false, false, false, false, false], [(2, [true, true, true, false, false, false, false, false, false, false]), (2, [true, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, true, false, false, false, false, false, false, false]), (2, [true, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, true, false, false, false, false, false, false, false]), (2, [true, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, true, false, false, false, false, false, false, false]), (2, [true, true, true, false, false, false, false, false, false, false]),
          (7, [true, false, false, false, false, false, false, false, false])]),
          (15361, 1920, [true, true, true, true, false, false, false, false, false, false, false], [(2, [true, true, true, true, false, false, false, false, false, false, false]), (2, [true, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, true, true, false, false, false, false, false, false, false]), (2, [true, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, true, true, false, false, false, false, false, false, false]), (2, [true, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, true, true, false, false, false, false, false, false, false]), (2, [true, true, true, true, false, false, false, false, false, false, false]),
          (3, [true, false, true, false, false, false, false, false, false, false, false]), (5, [true, true, false, false, false, false, false, false, false, false])]),
          (17921, 4480, [true, false, false, false, true, true, false, false, false, false, false, false, false], [(2, [true, false, false, false, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, false, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, false, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, false, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, false, true, true, false, false, false, false, false, false, false]),
          (5, [true, true, true, false, false, false, false, false, false, false, false]), (7, [true, false, true, false, false, false, false, false, false, false, false])]),
          (18433, 1152, [true, false, false, true, false, false, false, false, false, false, false], [(2, [true, false, false, true, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, false, false, false, false, false, false]),
          (3, [true, true, false, false, false, false, false, false, false, false]), (3, [true, true, false, false, false, false, false, false, false, false])]),
          (19457, 2432, [true, false, false, true, true, false, false, false, false, false, false, false], [(2, [true, false, false, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, true, true, false, false, false, false, false, false, false]),
          (19, [true, false, false, false, false, false, false, false, false])]),
          (26113, 6528, [true, true, false, false, true, true, false, false, false, false, false, false, false], [(2, [true, true, false, false, true, true, false, false, false, false, false, false, false]), (2, [true, true, false, false, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, false, true, true, false, false, false, false, false, false, false]), (2, [true, true, false, false, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, false, true, true, false, false, false, false, false, false, false]), (2, [true, true, false, false, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, false, true, true, false, false, false, false, false, false, false]), (2, [true, true, false, false, true, true, false, false, false, false, false, false, false]),
          (3, [true, false, false, false, true, false, false, false, false, false, false, false, false]), (17, [true, true, false, false, false, false, false, false, false, false])]),
          (32257, 8064, [true, true, true, true, true, true, false, false, false, false, false, false, false], [(2, [true, true, true, true, true, true, false, false, false, false, false, false, false]), (2, [true, true, true, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, true, true, true, true, false, false, false, false, false, false, false]), (2, [true, true, true, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, true, true, true, true, false, false, false, false, false, false, false]), (2, [true, true, true, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, true, true, true, true, false, false, false, false, false, false, false]), (2, [true, true, true, true, true, true, false, false, false, false, false, false, false]),
          (3, [true, false, true, false, true, false, false, false, false, false, false, false, false]), (3, [true, false, true, false, true, false, false, false, false, false, false, false, false]),
          (7, [true, false, false, true, false, false, false, false, false, false, false, false])]),
          (36353, 9088, [true, false, false, false, true, true, true, false, false, false, false, false, false, false], [(2, [true, false, false, false, true, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, false, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, true, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, false, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, true, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, false, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, true, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, false, true, true, true, false, false, false, false, false, false, false]),
          (71, [true, false, false, false, false, false, false, false, false])]),
          (45569, 11392, [true, false, true, true, false, false, true, false, false, false, false, false, false, false], [(2, [true, false, true, true, false, false, true, false, false, false, false, false, false, false]), (2, [true, false, true, true, false, false, true, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, false, false, true, false, false, false, false, false, false, false]), (2, [true, false, true, true, false, false, true, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, false, false, true, false, false, false, false, false, false, false]), (2, [true, false, true, true, false, false, true, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, false, false, true, false, false, false, false, false, false, false]), (2, [true, false, true, true, false, false, true, false, false, false, false, false, false, false]),
          (89, [true, false, false, false, false, false, false, false, false])]),
          (51713, 12928, [true, true, false, false, true, false, true, false, false, false, false, false, false, false], [(2, [true, true, false, false, true, false, true, false, false, false, false, false, false, false]), (2, [true, true, false, false, true, false, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, false, true, false, true, false, false, false, false, false, false, false]), (2, [true, true, false, false, true, false, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, false, true, false, true, false, false, false, false, false, false, false]), (2, [true, true, false, false, true, false, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, false, true, false, true, false, false, false, false, false, false, false]), (2, [true, true, false, false, true, false, true, false, false, false, false, false, false, false]),
          (101, [true, false, false, false, false, false, false, false, false])]),
          (58369, 7296, [true, true, true, false, false, true, false, false, false, false, false, false, false], [(2, [true, true, true, false, false, true, false, false, false, false, false, false, false]), (2, [true, true, true, false, false, true, false, false, false, false, false, false, false]),
          (2, [true, true, true, false, false, true, false, false, false, false, false, false, false]), (2, [true, true, true, false, false, true, false, false, false, false, false, false, false]),
          (2, [true, true, true, false, false, true, false, false, false, false, false, false, false]), (2, [true, true, true, false, false, true, false, false, false, false, false, false, false]),
          (2, [true, true, true, false, false, true, false, false, false, false, false, false, false]), (2, [true, true, true, false, false, true, false, false, false, false, false, false, false]),
          (3, [true, false, false, true, true, false, false, false, false, false, false, false, false]), (19, [true, true, false, false, false, false, false, false, false, false])]),
          (70657, 2944, [true, false, true, true, true, false, false, false, false, false, false, false], [(2, [true, false, true, true, true, false, false, false, false, false, false, false]), (2, [true, false, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, true, false, false, false, false, false, false, false]), (2, [true, false, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, true, false, false, false, false, false, false, false]), (2, [true, false, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, true, false, false, false, false, false, false, false]), (2, [true, false, true, true, true, false, false, false, false, false, false, false]),
          (23, [true, false, false, false, false, false, false, false, false])]),
          (76289, 19072, [true, false, false, true, false, true, false, true, false, false, false, false, false, false, false], [(2, [true, false, false, true, false, true, false, true, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, true, false, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, true, false, true, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, true, false, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, true, false, true, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, true, false, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, true, false, true, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, true, false, true, false, false, false, false, false, false, false]),
          (149, [true, false, false, false, false, false, false, false, false])]),
          (113153, 28288, [true, true, false, true, true, true, false, true, false, false, false, false, false, false, false], [(2, [true, true, false, true, true, true, false, true, false, false, false, false, false, false, false]), (2, [true, true, false, true, true, true, false, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, true, true, true, false, true, false, false, false, false, false, false, false]), (2, [true, true, false, true, true, true, false, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, true, true, true, false, true, false, false, false, false, false, false, false]), (2, [true, true, false, true, true, true, false, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, true, true, true, false, true, false, false, false, false, false, false, false]), (2, [true, true, false, true, true, true, false, true, false, false, false, false, false, false, false]),
          (13, [true, false, false, false, true, false, false, false, false, false, false, false, false]), (17, [true, true, false, true, false, false, false, false, false, false, false, false])]),
          (118273, 29568, [true, true, true, false, false, true, true, true, false, false, false, false, false, false, false], [(2, [true, true, true, false, false, true, true, true, false, false, false, false, false, false, false]), (2, [true, true, true, false, false, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, true, false, false, true, true, true, false, false, false, false, false, false, false]), (2, [true, true, true, false, false, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, true, false, false, true, true, true, false, false, false, false, false, false, false]), (2, [true, true, true, false, false, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, true, false, false, true, true, true, false, false, false, false, false, false, false]), (2, [true, true, true, false, false, true, true, true, false, false, false, false, false, false, false]),
          (3, [true, false, false, true, true, false, true, false, false, false, false, false, false, false, false]), (7, [true, false, false, false, false, true, false, false, false, false, false, false, false, false]),
          (11, [true, false, true, false, true, false, false, false, false, false, false, false, false])]),
          (125441, 6272, [true, true, false, false, false, true, false, false, false, false, false, false, false], [(2, [true, true, false, false, false, true, false, false, false, false, false, false, false]), (2, [true, true, false, false, false, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, false, false, true, false, false, false, false, false, false, false]), (2, [true, true, false, false, false, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, false, false, true, false, false, false, false, false, false, false]), (2, [true, true, false, false, false, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, false, false, true, false, false, false, false, false, false, false]), (2, [true, true, false, false, false, true, false, false, false, false, false, false, false]),
          (7, [true, true, true, false, false, false, false, false, false, false, false]), (7, [true, true, true, false, false, false, false, false, false, false, false])]),
          (133633, 33408, [true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false], [(2, [true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false]), (2, [true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false]), (2, [true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false]), (2, [true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false]), (2, [true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false]),
          (3, [true, false, true, false, true, true, true, false, false, false, false, false, false, false, false]), (3, [true, false, true, false, true, true, true, false, false, false, false, false, false, false, false]),
          (29, [true, false, false, true, false, false, false, false, false, false, false, false])]),
          (136193, 2432, [true, false, false, true, true, false, false, false, false, false, false, false], [(2, [true, false, false, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, true, true, false, false, false, false, false, false, false]),
          (19, [true, false, false, false, false, false, false, false, false])]),
          (138241, 17280, [true, false, false, false, false, true, true, true, false, false, false, false, false, false, false], [(2, [true, false, false, false, false, true, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, false, false, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, false, true, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, false, false, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, false, true, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, false, false, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, false, true, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, false, false, true, true, true, false, false, false, false, false, false, false]),
          (3, [true, false, true, true, false, true, false, false, false, false, false, false, false, false]), (3, [true, false, true, true, false, true, false, false, false, false, false, false, false, false]),
          (3, [true, false, true, true, false, true, false, false, false, false, false, false, false, false]), (5, [true, true, false, true, true, false, false, false, false, false, false, false, false])]),
          (155137, 12928, [true, true, false, false, true, false, true, false, false, false, false, false, false, false], [(2, [true, true, false, false, true, false, true, false, false, false, false, false, false, false]), (2, [true, true, false, false, true, false, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, false, true, false, true, false, false, false, false, false, false, false]), (2, [true, true, false, false, true, false, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, false, true, false, true, false, false, false, false, false, false, false]), (2, [true, true, false, false, true, false, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, false, true, false, true, false, false, false, false, false, false, false]), (2, [true, true, false, false, true, false, true, false, false, false, false, false, false, false]),
          (101, [true, false, false, false, false, false, false, false, false])]),
          (161281, 4480, [true, false, false, false, true, true, false, false, false, false, false, false, false], [(2, [true, false, false, false, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, false, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, false, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, false, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, false, true, true, false, false, false, false, false, false, false]),
          (5, [true, true, true, false, false, false, false, false, false, false, false]), (7, [true, false, true, false, false, false, false, false, false, false, false])]),
          (170497, 42624, [true, false, true, false, false, true, true, false, true, false, false, false, false, false, false, false], [(2, [true, false, true, false, false, true, true, false, true, false, false, false, false, false, false, false]), (2, [true, false, true, false, false, true, true, false, true, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, false, true, true, false, true, false, false, false, false, false, false, false]), (2, [true, false, true, false, false, true, true, false, true, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, false, true, true, false, true, false, false, false, false, false, false, false]), (2, [true, false, true, false, false, true, true, false, true, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, false, true, true, false, true, false, false, false, false, false, false, false]), (2, [true, false, true, false, false, true, true, false, true, false, false, false, false, false, false, false]),
          (3, [true, true, false, true, true, true, true, false, false, false, false, false, false, false, false]), (3, [true, true, false, true, true, true, true, false, false, false, false, false, false, false, false]),
          (37, [true, false, false, true, false, false, false, false, false, false, false, false])]),
          (183809, 45952, [true, false, true, true, false, false, true, true, true, false, false, false, false, false, false, false], [(2, [true, false, true, true, false, false, true, true, true, false, false, false, false, false, false, false]), (2, [true, false, true, true, false, false, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, false, false, true, true, true, false, false, false, false, false, false, false]), (2, [true, false, true, true, false, false, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, false, false, true, true, true, false, false, false, false, false, false, false]), (2, [true, false, true, true, false, false, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, false, false, true, true, true, false, false, false, false, false, false, false]), (2, [true, false, true, true, false, false, true, true, true, false, false, false, false, false, false, false]),
          (359, [true, false, false, false, false, false, false, false, false])]),
          (202753, 12672, [true, true, false, false, false, true, true, false, false, false, false, false, false, false], [(2, [true, true, false, false, false, true, true, false, false, false, false, false, false, false]), (2, [true, true, false, false, false, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, false, false, true, true, false, false, false, false, false, false, false]), (2, [true, true, false, false, false, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, false, false, true, true, false, false, false, false, false, false, false]), (2, [true, true, false, false, false, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, false, false, true, true, false, false, false, false, false, false, false]), (2, [true, true, false, false, false, true, true, false, false, false, false, false, false, false]),
          (3, [true, false, false, false, false, true, false, false, false, false, false, false, false, false]), (3, [true, false, false, false, false, true, false, false, false, false, false, false, false, false]),
          (11, [true, false, false, true, false, false, false, false, false, false, false, false])]),
          (211457, 7552, [true, true, true, false, true, true, false, false, false, false, false, false, false], [(2, [true, true, true, false, true, true, false, false, false, false, false, false, false]), (2, [true, true, true, false, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, true, false, true, true, false, false, false, false, false, false, false]), (2, [true, true, true, false, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, true, false, true, true, false, false, false, false, false, false, false]), (2, [true, true, true, false, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, true, false, true, true, false, false, false, false, false, false, false]), (2, [true, true, true, false, true, true, false, false, false, false, false, false, false]),
          (59, [true, false, false, false, false, false, false, false, false])]),
          (211969, 26496, [true, true, false, false, true, true, true, true, false, false, false, false, false, false, false], [(2, [true, true, false, false, true, true, true, true, false, false, false, false, false, false, false]), (2, [true, true, false, false, true, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, false, true, true, true, true, false, false, false, false, false, false, false]), (2, [true, true, false, false, true, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, false, true, true, true, true, false, false, false, false, false, false, false]), (2, [true, true, false, false, true, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, false, true, true, true, true, false, false, false, false, false, false, false]), (2, [true, true, false, false, true, true, true, true, false, false, false, false, false, false, false]),
          (3, [true, false, false, false, true, false, true, false, false, false, false, false, false, false, false]), (3, [true, false, false, false, true, false, true, false, false, false, false, false, false, false, false]),
          (23, [true, false, false, true, false, false, false, false, false, false, false, false])]),
          (216577, 54144, [true, true, false, true, false, false, true, true, true, false, false, false, false, false, false, false], [(2, [true, true, false, true, false, false, true, true, true, false, false, false, false, false, false, false]), (2, [true, true, false, true, false, false, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, true, false, false, true, true, true, false, false, false, false, false, false, false]), (2, [true, true, false, true, false, false, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, true, false, false, true, true, true, false, false, false, false, false, false, false]), (2, [true, true, false, true, false, false, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, true, false, false, true, true, true, false, false, false, false, false, false, false]), (2, [true, true, false, true, false, false, true, true, true, false, false, false, false, false, false, false]),
          (3, [true, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false]), (3, [true, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false]),
          (47, [true, false, false, true, false, false, false, false, false, false, false, false])]),
          (219649, 18304, [true, false, false, false, true, true, true, true, false, false, false, false, false, false, false], [(2, [true, false, false, false, true, true, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, false, true, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, true, true, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, false, true, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, true, true, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, false, true, true, true, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, true, true, true, true, false, false, false, false, false, false, false]), (2, [true, false, false, false, true, true, true, true, false, false, false, false, false, false, false]),
          (11, [true, true, false, true, false, false, false, false, false, false, false, false]), (13, [true, false, true, true, false, false, false, false, false, false, false, false])]),
          (226817, 56704, [true, true, false, true, true, true, false, true, true, false, false, false, false, false, false, false], [(2, [true, true, false, true, true, true, false, true, true, false, false, false, false, false, false, false]), (2, [true, true, false, true, true, true, false, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, true, true, true, false, true, true, false, false, false, false, false, false, false]), (2, [true, true, false, true, true, true, false, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, true, true, true, false, true, true, false, false, false, false, false, false, false]), (2, [true, true, false, true, true, true, false, true, true, false, false, false, false, false, false, false]),
          (2, [true, true, false, true, true, true, false, true, true, false, false, false, false, false, false, false]), (2, [true, true, false, true, true, true, false, true, true, false, false, false, false, false, false, false]),
          (443, [true, false, false, false, false, false, false, false, false])]),
          (235009, 19584, [true, false, false, true, true, false, false, true, false, false, false, false, false, false, false], [(2, [true, false, false, true, true, false, false, true, false, false, false, false, false, false, false]), (2, [true, false, false, true, true, false, false, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, true, false, false, true, false, false, false, false, false, false, false]), (2, [true, false, false, true, true, false, false, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, true, false, false, true, false, false, false, false, false, false, false]), (2, [true, false, false, true, true, false, false, true, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, true, false, false, true, false, false, false, false, false, false, false]), (2, [true, false, false, true, true, false, false, true, false, false, false, false, false, false, false]),
          (3, [true, true, false, false, true, true, false, false, false, false, false, false, false, false]), (3, [true, true, false, false, true, true, false, false, false, false, false, false, false, false]),
          (17, [true, false, false, true, false, false, false, false, false, false, false, false])])]
  let group1 : List (ℕ × ℕ) := [(7681, 1920), (10753, 896)]
  let group2 : List (ℕ × ℕ) := [(15361, 1920), (18433, 1152), (26113, 6528), (32257, 8064), (58369, 7296),
          (118273, 29568), (133633, 33408), (138241, 17280), (170497, 42624), (202753, 12672),
          (211969, 26496), (216577, 54144), (235009, 19584)]
  let group3 : List (ℕ × ℕ) := [(17921, 4480), (19457, 2432), (36353, 9088), (45569, 11392), (51713, 12928),
          (70657, 2944), (76289, 19072), (113153, 28288), (125441, 6272), (136193, 2432),
          (155137, 12928), (161281, 4480), (183809, 45952), (211457, 7552), (219649, 18304),
          (226817, 56704)]
  let binaryValue (bits : List Bool) :=
    bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) 0
  let modularValue (s : ℕ) (bits : List Bool) := bits.foldl
    (fun x bit => if bit then (x * x % s) * (2 % s) % s else x * x % s) 1
  have checkOrders : ∀ row ∈ rows,
      let s := row.1
      let d := row.2.1
      let bits := row.2.2.1
      let tests := row.2.2.2
      896 ≤ d ∧ (tests.map Prod.fst).prod = 2 * d ∧ binaryValue bits = d ∧
      modularValue s bits = s - 1 ∧
      (∀ test ∈ tests, test.1.Prime ∧ binaryValue test.2 = (2 * d) / test.1 ∧
        modularValue s test.2 % s ≠ 1 % s) ∧
      ((s, d) ∈ group1 ∨ 12501 ≤ s ∧ ((s, d) ∈ group2 ∨ (s, d) ∈ group3)) := by decide +kernel
  have checkPrimes : rows.map Prod.fst = [7681, 10753, 15361, 17921, 18433, 19457, 26113, 32257, 36353, 45569,
          51713, 58369, 70657, 76289, 113153, 118273, 125441, 133633, 136193, 138241,
          155137, 161281, 170497, 183809, 202753, 211457, 211969, 216577, 219649, 226817,
          235009] := by decide +kernel
  have hsmallr : 2 < r := lt_of_lt_of_le (by decide) hrmin
  have hex : r ∈ rows.map Prod.fst := checkPrimes.symm ▸ supplier_list hrmax hrmin hrmod hp hseed h128 h256 h512
  obtain ⟨⟨s, d, bits, tests⟩, hrow, hs⟩ := List.mem_map.mp hex
  change s = r at hs
  subst s
  obtain ⟨hd, hprod, hbits, hhalf, htest, hcases⟩ := checkOrders (r, d, bits, tests) hrow
  have hpowers : ∀ p ∈ tests.map Prod.fst, p.Prime ∧ (2 : ZMod r) ^ ((2 * d) / p) ≠ 1 := by
    intro p hh
    obtain ⟨⟨q, witness⟩, hq, rfl⟩ := List.mem_map.mp hh
    obtain ⟨hpPrime, he, hn⟩ := htest (q, witness) hq
    refine ⟨hpPrime, ?_⟩
    rw [power_eq_of_bits witness he (rfl : modularValue r witness = _)]
    exact zmod_ne_one hn
  have ha := certified_residue hp hsmallr hd hprod (power_eq_of_bits bits hbits hhalf) hpowers hseed
  have hmin : 896 ≤ a := hd.trans (ha ▸ Nat.mod_le a (2 * d))
  refine ⟨hmin, ?_⟩
  rcases hcases with h1 | ⟨hrlarge, h2 | h3⟩
  · exact Or.inl ⟨d, h1, ha⟩
  · exact Or.inr (Or.inl ⟨d, hrlarge, h2, ha⟩)
  · exact Or.inr (Or.inr ⟨d, hrlarge, h3, ha⟩)


private theorem half_mod_dvd {a : ℕ} (ha : a % 256 = 128) : 128 ∣ a := by omega

def H1 : Prop :=
  ∀ r : ℕ,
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
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 896 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n % 256 = 128 →
      59649589127497217 ∈ S → 16 ∣ n.factorization 59649589127497217 →
      n.factorization 59649589127497217 % 128 ≠ 64 →
      n.factorization 59649589127497217 % 256 ≠ 128 →
      5704689200685129054721 ∈ S → 8 ∣ n.factorization 5704689200685129054721 →
      3 ≤ S.card → (∃ d : ℕ, (r, d) ∈ [(7681, 1920), (10753, 896)] ∧ padicValNat 2 n % (2 * d) = d) →
      padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ r : ℕ,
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
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 896 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n % 256 = 128 →
      59649589127497217 ∈ S → 16 ∣ n.factorization 59649589127497217 →
      n.factorization 59649589127497217 % 128 ≠ 64 →
      n.factorization 59649589127497217 % 256 ≠ 128 →
      5704689200685129054721 ∈ S → 8 ∣ n.factorization 5704689200685129054721 →
      4 ≤ S.card → (∃ d : ℕ, (r, d) ∈ [(15361, 1920), (18433, 1152), (26113, 6528), (32257, 8064), (58369, 7296),
          (118273, 29568), (133633, 33408), (138241, 17280), (170497, 42624), (202753, 12672),
          (211969, 26496), (216577, 54144), (235009, 19584)] ∧ padicValNat 2 n % (2 * d) = d) →
      padicValNat 2 n ≤ A

def H3 : Prop :=
  ∀ r : ℕ,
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
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 896 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n % 256 = 128 →
      59649589127497217 ∈ S → 16 ∣ n.factorization 59649589127497217 →
      n.factorization 59649589127497217 % 128 ≠ 64 →
      n.factorization 59649589127497217 % 256 ≠ 128 →
      5704689200685129054721 ∈ S → 8 ∣ n.factorization 5704689200685129054721 →
      4 ≤ S.card → (∃ d : ℕ, (r, d) ∈ [(17921, 4480), (19457, 2432), (36353, 9088), (45569, 11392), (51713, 12928),
          (70657, 2944), (76289, 19072), (113153, 28288), (125441, 6272), (136193, 2432),
          (155137, 12928), (161281, 4480), (183809, 45952), (211457, 7552), (219649, 18304),
          (226817, 56704)] ∧ padicValNat 2 n % (2 * d) = d) →
      padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.H3 := by
  intro hOne hTwo hThree r hrmax hrmin hrmod hord256 hord512
  obtain ⟨A1, b1⟩ := hOne r
  obtain ⟨A2, b2⟩ := hTwo r
  obtain ⟨A3, b3⟩ := hThree r
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hn hnsq S hS hSmin hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
    h223 h991 h1783 _ hthick hcard hrS hseed hmod hF he16 he128 he256
  have hprime := ((hS r).mp hrS).1
  have h128 := half_mod_dvd hmod
  obtain ⟨hmin, hcases⟩ := supplier_certificate hrmax hrmin hrmod hprime hseed h128 hord256 hord512
  have hne : r ≠ 59649589127497217 := ne_of_lt (hrmax.trans (by decide))
  have hsub : ({r, 59649589127497217} : Finset ℕ) ⊆ S := by
    simp [Finset.insert_subset_iff, hrS, hF]
  have hcard2 : 2 ≤ S.card := by simpa [Finset.card_insert_of_notMem, hne] using Finset.card_le_card hsub
  have hminS := repeat_min hcard2 (fun p hp => (hSmin p hp).2) hcap
  obtain ⟨hF2, he8⟩ := second_fermat_repeat hn hmod h223 hS hminS hsmall
  rcases hcases with hclose | ⟨d, hrl, hd, ha⟩ | ⟨d, hrl, hd, ha⟩
  · have hcard3 := three_repeated hrmax hrS hF hF2
    exact (b1 n hn hnsq S hS hSmin hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
      h223 h991 h1783 hmin hthick hcard hrS hseed hmod hF he16 he128 he256 hF2 he8 hcard3 hclose).trans
        (le_max_left ..)
  · have hcard4 := four_repeated hrmax hrl hrS hF hF2 hthick
    exact (b2 n hn hnsq S hS hSmin hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
      h223 h991 h1783 hmin hthick hcard hrS hseed hmod hF he16 he128 he256 hF2 he8 hcard4 ⟨d, hd, ha⟩).trans
        ((le_max_left A2 A3).trans (le_max_right ..))
  · have hcard4 := four_repeated hrmax hrl hrS hF hF2 hthick
    exact (b3 n hn hnsq S hS hSmin hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
      h223 h991 h1783 hmin hthick hcard hrS hseed hmod hF he16 he128 he256 hF2 he8 hcard4 ⟨d, hd, ha⟩).trans
        ((le_max_right A2 A3).trans (le_max_right ..))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1
