import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1

/-!
An odd binary index divisible by b supplies every prime divisor of 2^b+1.
A simple seed prime must supply each odd prime divisor of its successor.
The simple-prime residue condition forces every resulting prime equal to
2 modulo 3 into the repeated support. The nine index divisors tabulated
here have disjoint choices for the single repeated prime besides 5, so
at most one can divide the index. Divisor 139 forces two distinct repeated
primes other than 5 and is impossible. When 7 divides the index, the only
possible other repeated prime is 11 or 43, with even exponent in both cases.

The seed candidates come from https://factordb.com/. Each prime and
divisibility test is checked by Lean.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq cop2 dvd_two_mul_of_src)

private theorem zmod_pow_foldl {m b : ℕ} : ∀ (bits : List Bool) (acc e : ℕ),
    (b : ZMod m) ^ e = (acc : ZMod m) →
    (b : ZMod m) ^ (bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) e) =
      ((bits.foldl (fun x bit => if bit then (x * x % m) * (b % m) % m else x * x % m) acc : ℕ) :
        ZMod m)
  | [], _, _, h => h
  | false :: bs, acc, e, h => by
    simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
    refine zmod_pow_foldl bs (acc * acc % m) (2 * e) ?_
    rw [show 2 * e = e + e by omega, pow_add, h, ZMod.natCast_mod, Nat.cast_mul]
  | true :: bs, acc, e, h => by
    simp only [List.foldl_cons, ↓reduceIte]
    refine zmod_pow_foldl bs ((acc * acc % m) * (b % m) % m) (2 * e + 1) ?_
    rw [show 2 * e + 1 = e + e + 1 by omega, pow_succ, pow_add, h]
    simp only [ZMod.natCast_mod, Nat.cast_mul]

private theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := fun h' =>
  h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using h'))

private theorem zmod_pow_chunk {p a e1 r1 e2 r2 : ℕ} (bits : List Bool)
    (h : (a : ZMod p) ^ e1 = (r1 : ZMod p))
    (he : bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) e1 = e2)
    (hr : bits.foldl (fun x bit => if bit then (x * x % p) * (a % p) % p else x * x % p) r1 = r2) :
    (a : ZMod p) ^ e2 = (r2 : ZMod p) := by
  have h' := zmod_pow_foldl (m := p) (b := a) bits r1 e1 h
  rwa [he, hr] at h'

private def bitsOf (e width : ℕ) : List Bool :=
  (List.range width).reverse.map (fun j => e.testBit j)

private def modCheck (p g e width : ℕ) : ℕ :=
  (bitsOf e width).foldl
    (fun x bit => if bit then (x * x % p) * (g % p) % p else x * x % p) 1

private theorem check_power_one {p g e : ℕ} (width : ℕ)
    (he : (bitsOf e width).foldl (fun x bit => if bit then 2*x+1 else 2*x) 0 = e)
    (hr : modCheck p g e width = 1) : (g : ZMod p)^e = 1 := by
  simpa using zmod_pow_chunk (p := p) (a := g) (e1 := 0) (r1 := 1)
    (bitsOf e width) (by simp) he hr

private theorem check_power_ne_one {p g e : ℕ} (width : ℕ) {r : ℕ}
    (he : (bitsOf e width).foldl (fun x bit => if bit then 2*x+1 else 2*x) 0 = e)
    (hr : modCheck p g e width = r) (hn : r % p ≠ 1 % p) : (g : ZMod p)^e ≠ 1 := by
  rw [zmod_pow_chunk (p := p) (a := g) (e1 := 0) (r1 := 1)
    (bitsOf e width) (by simp) he hr]
  exact zmod_ne_one hn

private theorem simple_factorization {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ n) (hnot : q ∉ S) :
    n.factorization q = 1 := by
  have hp := hq.factorization_pos_of_dvd hn hd
  have hlt : ¬ 2 ≤ n.factorization q :=
    fun h => hnot ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn).mpr h⟩)
  omega

private theorem prime_2731 : Nat.Prime 2731 := by
  refine lucas_primality 2731 (3 : ZMod 2731) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 2731) (g := 3) (e := 2730) 12
      (by decide +kernel) (by decide +kernel)
  · have hfac : 2731 - 1 = 2 * 3 * 5 * 7 * 13 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (2731 - 1) / 13 = 210 by norm_num]
      exact check_power_ne_one (p := 2731) (g := 3) (e := 210) 8 (r := 1024)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (2731 - 1) / 7 = 390 by norm_num]
      exact check_power_ne_one (p := 2731) (g := 3) (e := 390) 9 (r := 1238)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (2731 - 1) / 5 = 546 by norm_num]
      exact check_power_ne_one (p := 2731) (g := 3) (e := 546) 10 (r := 1633)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (2731 - 1) / 3 = 910 by norm_num]
      exact check_power_ne_one (p := 2731) (g := 3) (e := 910) 10 (r := 2284)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (2731 - 1) / 2 = 1365 by norm_num]
    exact check_power_ne_one (p := 2731) (g := 3) (e := 1365) 11 (r := 2730)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_5003 : Nat.Prime 5003 := by
  refine lucas_primality 5003 (2 : ZMod 5003) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 5003) (g := 2) (e := 5002) 13
      (by decide +kernel) (by decide +kernel)
  · have hfac : 5003 - 1 = 2 * 41 * 61 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (5003 - 1) / 61 = 82 by norm_num]
      exact check_power_ne_one (p := 5003) (g := 2) (e := 82) 7 (r := 462)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (5003 - 1) / 41 = 122 by norm_num]
      exact check_power_ne_one (p := 5003) (g := 2) (e := 122) 7 (r := 410)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (5003 - 1) / 2 = 2501 by norm_num]
    exact check_power_ne_one (p := 5003) (g := 2) (e := 2501) 12 (r := 5002)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_43691 : Nat.Prime 43691 := by
  refine lucas_primality 43691 (6 : ZMod 43691) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 43691) (g := 6) (e := 43690) 16
      (by decide +kernel) (by decide +kernel)
  · have hfac : 43691 - 1 = 2 * 5 * 17 * 257 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (43691 - 1) / 257 = 170 by norm_num]
      exact check_power_ne_one (p := 43691) (g := 6) (e := 170) 8 (r := 4157)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (43691 - 1) / 17 = 2570 by norm_num]
      exact check_power_ne_one (p := 43691) (g := 6) (e := 2570) 12 (r := 21845)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (43691 - 1) / 5 = 8738 by norm_num]
      exact check_power_ne_one (p := 43691) (g := 6) (e := 8738) 14 (r := 39106)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (43691 - 1) / 2 = 21845 by norm_num]
    exact check_power_ne_one (p := 43691) (g := 6) (e := 21845) 15 (r := 43690)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_174763 : Nat.Prime 174763 := by
  refine lucas_primality 174763 (17 : ZMod 174763) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 174763) (g := 17) (e := 174762) 18
      (by decide +kernel) (by decide +kernel)
  · have hfac : 174763 - 1 = 2 * 3^2 * 7 * 19 * 73 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (174763 - 1) / 73 = 2394 by norm_num]
      exact check_power_ne_one (p := 174763) (g := 17) (e := 2394) 12 (r := 119245)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (174763 - 1) / 19 = 9198 by norm_num]
      exact check_power_ne_one (p := 174763) (g := 17) (e := 9198) 14 (r := 174755)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (174763 - 1) / 7 = 24966 by norm_num]
      exact check_power_ne_one (p := 174763) (g := 17) (e := 24966) 15 (r := 101386)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (174763 - 1) / 3 = 58254 by norm_num]
      exact check_power_ne_one (p := 174763) (g := 17) (e := 58254) 16 (r := 91079)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (174763 - 1) / 2 = 87381 by norm_num]
    exact check_power_ne_one (p := 174763) (g := 17) (e := 87381) 17 (r := 174762)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_8221 : Nat.Prime 8221 := by
  refine lucas_primality 8221 (2 : ZMod 8221) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 8221) (g := 2) (e := 8220) 14
      (by decide +kernel) (by decide +kernel)
  · have hfac : 8221 - 1 = 2^2 * 3 * 5 * 137 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (8221 - 1) / 137 = 60 by norm_num]
      exact check_power_ne_one (p := 8221) (g := 2) (e := 60) 6 (r := 4632)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (8221 - 1) / 5 = 1644 by norm_num]
      exact check_power_ne_one (p := 8221) (g := 2) (e := 1644) 11 (r := 2822)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (8221 - 1) / 3 = 2740 by norm_num]
      exact check_power_ne_one (p := 8221) (g := 2) (e := 2740) 12 (r := 415)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (8221 - 1) / 2 = 4110 by norm_num]
    exact check_power_ne_one (p := 8221) (g := 2) (e := 4110) 13 (r := 8220)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_920753 : Nat.Prime 920753 := by
  refine lucas_primality 920753 (3 : ZMod 920753) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 920753) (g := 3) (e := 920752) 20
      (by decide +kernel) (by decide +kernel)
  · have hfac : 920753 - 1 = 2^4 * 7 * 8221 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_8221).mp hlast
      subst q
      rw [show (920753 - 1) / 8221 = 112 by norm_num]
      exact check_power_ne_one (p := 920753) (g := 3) (e := 112) 7 (r := 11741)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (920753 - 1) / 7 = 131536 by norm_num]
      exact check_power_ne_one (p := 920753) (g := 3) (e := 131536) 18 (r := 207878)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (920753 - 1) / 2 = 460376 by norm_num]
    exact check_power_ne_one (p := 920753) (g := 3) (e := 460376) 19 (r := 920752)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_4506937 : Nat.Prime 4506937 := by
  refine lucas_primality 4506937 (11 : ZMod 4506937) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 4506937) (g := 11) (e := 4506936) 23
      (by decide +kernel) (by decide +kernel)
  · have hfac : 4506937 - 1 = 2^3 * 3 * 7 * 139 * 193 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (4506937 - 1) / 193 = 23352 by norm_num]
      exact check_power_ne_one (p := 4506937) (g := 11) (e := 23352) 15 (r := 3898653)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (4506937 - 1) / 139 = 32424 by norm_num]
      exact check_power_ne_one (p := 4506937) (g := 11) (e := 32424) 15 (r := 4179283)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (4506937 - 1) / 7 = 643848 by norm_num]
      exact check_power_ne_one (p := 4506937) (g := 11) (e := 643848) 20 (r := 4121586)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (4506937 - 1) / 3 = 1502312 by norm_num]
      exact check_power_ne_one (p := 4506937) (g := 11) (e := 1502312) 21 (r := 506639)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (4506937 - 1) / 2 = 2253468 by norm_num]
    exact check_power_ne_one (p := 4506937) (g := 11) (e := 2253468) 22 (r := 4506936)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_116131 : Nat.Prime 116131 := by
  refine lucas_primality 116131 (2 : ZMod 116131) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 116131) (g := 2) (e := 116130) 17
      (by decide +kernel) (by decide +kernel)
  · have hfac : 116131 - 1 = 2 * 3 * 5 * 7^2 * 79 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (116131 - 1) / 79 = 1470 by norm_num]
      exact check_power_ne_one (p := 116131) (g := 2) (e := 1470) 11 (r := 107013)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (116131 - 1) / 7 = 16590 by norm_num]
      exact check_power_ne_one (p := 116131) (g := 2) (e := 16590) 15 (r := 8814)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (116131 - 1) / 5 = 23226 by norm_num]
      exact check_power_ne_one (p := 116131) (g := 2) (e := 23226) 15 (r := 107094)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (116131 - 1) / 3 = 38710 by norm_num]
      exact check_power_ne_one (p := 116131) (g := 2) (e := 38710) 16 (r := 97612)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (116131 - 1) / 2 = 58065 by norm_num]
    exact check_power_ne_one (p := 116131) (g := 2) (e := 58065) 16 (r := 116130)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_25781083 : Nat.Prime 25781083 := by
  refine lucas_primality 25781083 (5 : ZMod 25781083) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 25781083) (g := 5) (e := 25781082) 25
      (by decide +kernel) (by decide +kernel)
  · have hfac : 25781083 - 1 = 2 * 3 * 37 * 116131 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_116131).mp hlast
      subst q
      rw [show (25781083 - 1) / 116131 = 222 by norm_num]
      exact check_power_ne_one (p := 25781083) (g := 5) (e := 222) 8 (r := 10221734)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (25781083 - 1) / 37 = 696786 by norm_num]
      exact check_power_ne_one (p := 25781083) (g := 5) (e := 696786) 20 (r := 1024)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (25781083 - 1) / 3 = 8593694 by norm_num]
      exact check_power_ne_one (p := 25781083) (g := 5) (e := 8593694) 24 (r := 5157975)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (25781083 - 1) / 2 = 12890541 by norm_num]
    exact check_power_ne_one (p := 25781083) (g := 5) (e := 12890541) 24 (r := 25781082)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_715827883 : Nat.Prime 715827883 := by
  refine lucas_primality 715827883 (5 : ZMod 715827883) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 715827883) (g := 5) (e := 715827882) 30
      (by decide +kernel) (by decide +kernel)
  · have hfac : 715827883 - 1 = 2 * 3 * 7 * 11 * 31 * 151 * 331 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (715827883 - 1) / 331 = 2162622 by norm_num]
      exact check_power_ne_one (p := 715827883) (g := 5) (e := 2162622) 22 (r := 446444286)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (715827883 - 1) / 151 = 4740582 by norm_num]
      exact check_power_ne_one (p := 715827883) (g := 5) (e := 4740582) 23 (r := 451339760)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (715827883 - 1) / 31 = 23091222 by norm_num]
      exact check_power_ne_one (p := 715827883) (g := 5) (e := 23091222) 25 (r := 4096)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (715827883 - 1) / 11 = 65075262 by norm_num]
      exact check_power_ne_one (p := 715827883) (g := 5) (e := 65075262) 26 (r := 423957234)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (715827883 - 1) / 7 = 102261126 by norm_num]
      exact check_power_ne_one (p := 715827883) (g := 5) (e := 102261126) 27 (r := 131416656)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (715827883 - 1) / 3 = 238609294 by norm_num]
      exact check_power_ne_one (p := 715827883) (g := 5) (e := 238609294) 28 (r := 151888732)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (715827883 - 1) / 2 = 357913941 by norm_num]
    exact check_power_ne_one (p := 715827883) (g := 5) (e := 357913941) 29 (r := 715827882)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_5419 : Nat.Prime 5419 := by
  refine lucas_primality 5419 (3 : ZMod 5419) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 5419) (g := 3) (e := 5418) 13
      (by decide +kernel) (by decide +kernel)
  · have hfac : 5419 - 1 = 2 * 3^2 * 7 * 43 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (5419 - 1) / 43 = 126 by norm_num]
      exact check_power_ne_one (p := 5419) (g := 3) (e := 126) 7 (r := 4406)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (5419 - 1) / 7 = 774 by norm_num]
      exact check_power_ne_one (p := 5419) (g := 3) (e := 774) 10 (r := 64)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (5419 - 1) / 3 = 1806 by norm_num]
      exact check_power_ne_one (p := 5419) (g := 3) (e := 1806) 11 (r := 5291)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (5419 - 1) / 2 = 2709 by norm_num]
    exact check_power_ne_one (p := 5419) (g := 3) (e := 2709) 12 (r := 5418)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_2932031007403 : Nat.Prime 2932031007403 := by
  refine lucas_primality 2932031007403 (3 : ZMod 2932031007403) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 2932031007403) (g := 3) (e := 2932031007402) 42
      (by decide +kernel) (by decide +kernel)
  · have hfac : 2932031007403 - 1 = 2 * 3 * 7^2 * 43 * 127 * 337 * 5419 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_5419).mp hlast
      subst q
      rw [show (2932031007403 - 1) / 5419 = 541064958 by norm_num]
      exact check_power_ne_one (p := 2932031007403) (g := 3) (e := 541064958) 30 (r := 2145654789947)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (2932031007403 - 1) / 337 = 8700388746 by norm_num]
      exact check_power_ne_one (p := 2932031007403) (g := 3) (e := 8700388746) 34 (r := 1777987394008)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (2932031007403 - 1) / 127 = 23086858326 by norm_num]
      exact check_power_ne_one (p := 2932031007403) (g := 3) (e := 23086858326) 35 (r := 1610672779439)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (2932031007403 - 1) / 43 = 68186767614 by norm_num]
      exact check_power_ne_one (p := 2932031007403) (g := 3) (e := 68186767614) 36 (r := 2931494136491)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (2932031007403 - 1) / 7 = 418861572486 by norm_num]
      exact check_power_ne_one (p := 2932031007403) (g := 3) (e := 418861572486) 39 (r := 622869028911)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (2932031007403 - 1) / 3 = 977343669134 by norm_num]
      exact check_power_ne_one (p := 2932031007403) (g := 3) (e := 977343669134) 40 (r := 1616581872411)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (2932031007403 - 1) / 2 = 1466015503701 by norm_num]
    exact check_power_ne_one (p := 2932031007403) (g := 3) (e := 1466015503701) 41 (r := 2932031007402)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_1058389 : Nat.Prime 1058389 := by
  refine lucas_primality 1058389 (2 : ZMod 1058389) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 1058389) (g := 2) (e := 1058388) 21
      (by decide +kernel) (by decide +kernel)
  · have hfac : 1058389 - 1 = 2^2 * 3 * 89 * 991 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1058389 - 1) / 991 = 1068 by norm_num]
      exact check_power_ne_one (p := 1058389) (g := 2) (e := 1068) 11 (r := 1032556)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1058389 - 1) / 89 = 11892 by norm_num]
      exact check_power_ne_one (p := 1058389) (g := 2) (e := 11892) 14 (r := 568900)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1058389 - 1) / 3 = 352796 by norm_num]
      exact check_power_ne_one (p := 1058389) (g := 2) (e := 352796) 19 (r := 318089)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (1058389 - 1) / 2 = 529194 by norm_num]
    exact check_power_ne_one (p := 1058389) (g := 2) (e := 529194) 20 (r := 1058388)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_2385608807 : Nat.Prime 2385608807 := by
  refine lucas_primality 2385608807 (5 : ZMod 2385608807) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 2385608807) (g := 5) (e := 2385608806) 32
      (by decide +kernel) (by decide +kernel)
  · have hfac : 2385608807 - 1 = 2 * 7^2 * 23 * 1058389 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_1058389).mp hlast
      subst q
      rw [show (2385608807 - 1) / 1058389 = 2254 by norm_num]
      exact check_power_ne_one (p := 2385608807) (g := 5) (e := 2254) 12 (r := 1130128125)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (2385608807 - 1) / 23 = 103722122 by norm_num]
      exact check_power_ne_one (p := 2385608807) (g := 5) (e := 103722122) 27 (r := 465220502)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (2385608807 - 1) / 7 = 340801258 by norm_num]
      exact check_power_ne_one (p := 2385608807) (g := 5) (e := 340801258) 29 (r := 764694285)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (2385608807 - 1) / 2 = 1192804403 by norm_num]
    exact check_power_ne_one (p := 2385608807) (g := 5) (e := 1192804403) 31 (r := 2385608806)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_6713103182899 : Nat.Prime 6713103182899 := by
  refine lucas_primality 6713103182899 (19 : ZMod 6713103182899) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 6713103182899) (g := 19) (e := 6713103182898) 43
      (by decide +kernel) (by decide +kernel)
  · have hfac : 6713103182899 - 1 = 2 * 3 * 7 * 67 * 2385608807 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_2385608807).mp hlast
      subst q
      rw [show (6713103182899 - 1) / 2385608807 = 2814 by norm_num]
      exact check_power_ne_one (p := 6713103182899) (g := 19) (e := 2814) 12 (r := 2695814341727)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (6713103182899 - 1) / 67 = 100195569894 by norm_num]
      exact check_power_ne_one (p := 6713103182899) (g := 19) (e := 100195569894) 37 (r := 6713103051827)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (6713103182899 - 1) / 7 = 959014740414 by norm_num]
      exact check_power_ne_one (p := 6713103182899) (g := 19) (e := 959014740414) 40 (r := 2396912821314)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (6713103182899 - 1) / 3 = 2237701060966 by norm_num]
      exact check_power_ne_one (p := 6713103182899) (g := 19) (e := 2237701060966) 42 (r := 5620661063272)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (6713103182899 - 1) / 2 = 3356551591449 by norm_num]
    exact check_power_ne_one (p := 6713103182899) (g := 19) (e := 3356551591449) 42 (r := 6713103182898)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_8191 : Nat.Prime 8191 := by
  refine lucas_primality 8191 (17 : ZMod 8191) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 8191) (g := 17) (e := 8190) 13
      (by decide +kernel) (by decide +kernel)
  · have hfac : 8191 - 1 = 2 * 3^2 * 5 * 7 * 13 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (8191 - 1) / 13 = 630 by norm_num]
      exact check_power_ne_one (p := 8191) (g := 17) (e := 630) 10 (r := 8)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (8191 - 1) / 7 = 1170 by norm_num]
      exact check_power_ne_one (p := 8191) (g := 17) (e := 1170) 11 (r := 3085)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (8191 - 1) / 5 = 1638 by norm_num]
      exact check_power_ne_one (p := 8191) (g := 17) (e := 1638) 11 (r := 3002)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (8191 - 1) / 3 = 2730 by norm_num]
      exact check_power_ne_one (p := 8191) (g := 17) (e := 2730) 12 (r := 8100)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (8191 - 1) / 2 = 4095 by norm_num]
    exact check_power_ne_one (p := 8191) (g := 17) (e := 4095) 12 (r := 8190)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_121369 : Nat.Prime 121369 := by
  refine lucas_primality 121369 (7 : ZMod 121369) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 121369) (g := 7) (e := 121368) 17
      (by decide +kernel) (by decide +kernel)
  · have hfac : 121369 - 1 = 2^3 * 3 * 13 * 389 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (121369 - 1) / 389 = 312 by norm_num]
      exact check_power_ne_one (p := 121369) (g := 7) (e := 312) 9 (r := 85830)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (121369 - 1) / 13 = 9336 by norm_num]
      exact check_power_ne_one (p := 121369) (g := 7) (e := 9336) 14 (r := 32768)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (121369 - 1) / 3 = 40456 by norm_num]
      exact check_power_ne_one (p := 121369) (g := 7) (e := 40456) 16 (r := 113176)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (121369 - 1) / 2 = 60684 by norm_num]
    exact check_power_ne_one (p := 121369) (g := 7) (e := 60684) 16 (r := 121368)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_22366891 : Nat.Prime 22366891 := by
  refine lucas_primality 22366891 (3 : ZMod 22366891) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 22366891) (g := 3) (e := 22366890) 25
      (by decide +kernel) (by decide +kernel)
  · have hfac : 22366891 - 1 = 2 * 3^2 * 5 * 7 * 13 * 2731 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_2731).mp hlast
      subst q
      rw [show (22366891 - 1) / 2731 = 8190 by norm_num]
      exact check_power_ne_one (p := 22366891) (g := 3) (e := 8190) 13 (r := 10132425)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (22366891 - 1) / 13 = 1720530 by norm_num]
      exact check_power_ne_one (p := 22366891) (g := 3) (e := 1720530) 21 (r := 20269739)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (22366891 - 1) / 7 = 3195270 by norm_num]
      exact check_power_ne_one (p := 22366891) (g := 3) (e := 3195270) 22 (r := 13852865)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (22366891 - 1) / 5 = 4473378 by norm_num]
      exact check_power_ne_one (p := 22366891) (g := 3) (e := 4473378) 23 (r := 22157401)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (22366891 - 1) / 3 = 7455630 by norm_num]
      exact check_power_ne_one (p := 22366891) (g := 3) (e := 7455630) 23 (r := 8191)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (22366891 - 1) / 2 = 11183445 by norm_num]
    exact check_power_ne_one (p := 22366891) (g := 3) (e := 11183445) 24 (r := 22366890)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime_201487636602438195784363 : Nat.Prime 201487636602438195784363 := by
  refine lucas_primality 201487636602438195784363 (3 : ZMod 201487636602438195784363) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 201487636602438195784363) (g := 3) (e := 201487636602438195784362) 78
      (by decide +kernel) (by decide +kernel)
  · have hfac : 201487636602438195784363 - 1 = 2 * 3 * 7 * 79 * 2731 * 8191 * 121369 * 22366891 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_22366891).mp hlast
      subst q
      rw [show (201487636602438195784363 - 1) / 22366891 = 9008298766352382 by norm_num]
      exact check_power_ne_one (p := 201487636602438195784363) (g := 3) (e := 9008298766352382) 54 (r := 59199625598676820678420)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_121369).mp hlast
      subst q
      rw [show (201487636602438195784363 - 1) / 121369 = 1660124385983555898 by norm_num]
      exact check_power_ne_one (p := 201487636602438195784363) (g := 3) (e := 1660124385983555898) 61 (r := 34935602779351748259168)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_8191).mp hlast
      subst q
      rw [show (201487636602438195784363 - 1) / 8191 = 24598661531246269782 by norm_num]
      exact check_power_ne_one (p := 201487636602438195784363) (g := 3) (e := 24598661531246269782) 65 (r := 14751952106037037567816)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_2731).mp hlast
      subst q
      rw [show (201487636602438195784363 - 1) / 2731 = 73777970194960891902 by norm_num]
      exact check_power_ne_one (p := 201487636602438195784363) (g := 3) (e := 73777970194960891902) 66 (r := 201259714364220629927590)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (201487636602438195784363 - 1) / 79 = 2550476412689091085878 by norm_num]
      exact check_power_ne_one (p := 201487636602438195784363) (g := 3) (e := 2550476412689091085878) 72 (r := 201487636602438195783851)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (201487636602438195784363 - 1) / 7 = 28783948086062599397766 by norm_num]
      exact check_power_ne_one (p := 201487636602438195784363) (g := 3) (e := 28783948086062599397766) 75 (r := 29273057550190743161093)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (201487636602438195784363 - 1) / 3 = 67162545534146065261454 by norm_num]
      exact check_power_ne_one (p := 201487636602438195784363) (g := 3) (e := 67162545534146065261454) 76 (r := 174764665359156168207072)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (201487636602438195784363 - 1) / 2 = 100743818301219097892181 by norm_num]
    exact check_power_ne_one (p := 201487636602438195784363) (g := 3) (e := 100743818301219097892181) 77 (r := 201487636602438195784362)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_3557 : Nat.Prime 3557 := by
  refine lucas_primality 3557 (2 : ZMod 3557) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 3557) (g := 2) (e := 3556) 12
      (by decide +kernel) (by decide +kernel)
  · have hfac : 3557 - 1 = 2^2 * 7 * 127 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (3557 - 1) / 127 = 28 by norm_num]
      exact check_power_ne_one (p := 3557) (g := 2) (e := 28) 5 (r := 2894)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (3557 - 1) / 7 = 508 by norm_num]
      exact check_power_ne_one (p := 3557) (g := 2) (e := 508) 9 (r := 1974)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (3557 - 1) / 2 = 1778 by norm_num]
    exact check_power_ne_one (p := 3557) (g := 2) (e := 1778) 11 (r := 3556)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_21427369 : Nat.Prime 21427369 := by
  refine lucas_primality 21427369 (7 : ZMod 21427369) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 21427369) (g := 7) (e := 21427368) 25
      (by decide +kernel) (by decide +kernel)
  · have hfac : 21427369 - 1 = 2^3 * 3 * 251 * 3557 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_3557).mp hlast
      subst q
      rw [show (21427369 - 1) / 3557 = 6024 by norm_num]
      exact check_power_ne_one (p := 21427369) (g := 7) (e := 6024) 13 (r := 9303299)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (21427369 - 1) / 251 = 85368 by norm_num]
      exact check_power_ne_one (p := 21427369) (g := 7) (e := 85368) 17 (r := 13715354)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (21427369 - 1) / 3 = 7142456 by norm_num]
      exact check_power_ne_one (p := 21427369) (g := 7) (e := 7142456) 23 (r := 10932167)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (21427369 - 1) / 2 = 10713684 by norm_num]
    exact check_power_ne_one (p := 21427369) (g := 7) (e := 10713684) 24 (r := 21427368)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_1787 : Nat.Prime 1787 := by
  refine lucas_primality 1787 (2 : ZMod 1787) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 1787) (g := 2) (e := 1786) 11
      (by decide +kernel) (by decide +kernel)
  · have hfac : 1787 - 1 = 2 * 19 * 47 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1787 - 1) / 47 = 38 by norm_num]
      exact check_power_ne_one (p := 1787) (g := 2) (e := 38) 6 (r := 1532)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1787 - 1) / 19 = 94 by norm_num]
      exact check_power_ne_one (p := 1787) (g := 2) (e := 94) 7 (r := 1159)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (1787 - 1) / 2 = 893 by norm_num]
    exact check_power_ne_one (p := 1787) (g := 2) (e := 893) 10 (r := 1786)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_33268033 : Nat.Prime 33268033 := by
  refine lucas_primality 33268033 (5 : ZMod 33268033) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 33268033) (g := 5) (e := 33268032) 25
      (by decide +kernel) (by decide +kernel)
  · have hfac : 33268033 - 1 = 2^6 * 3^2 * 7 * 37 * 223 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (33268033 - 1) / 223 = 149184 by norm_num]
      exact check_power_ne_one (p := 33268033) (g := 5) (e := 149184) 18 (r := 6506942)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (33268033 - 1) / 37 = 899136 by norm_num]
      exact check_power_ne_one (p := 33268033) (g := 5) (e := 899136) 20 (r := 31224130)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (33268033 - 1) / 7 = 4752576 by norm_num]
      exact check_power_ne_one (p := 33268033) (g := 5) (e := 4752576) 23 (r := 23705293)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (33268033 - 1) / 3 = 11089344 by norm_num]
      exact check_power_ne_one (p := 33268033) (g := 5) (e := 11089344) 24 (r := 27718008)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (33268033 - 1) / 2 = 16634016 by norm_num]
    exact check_power_ne_one (p := 33268033) (g := 5) (e := 16634016) 24 (r := 33268032)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_5112697847507 : Nat.Prime 5112697847507 := by
  refine lucas_primality 5112697847507 (2 : ZMod 5112697847507) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 5112697847507) (g := 2) (e := 5112697847506) 43
      (by decide +kernel) (by decide +kernel)
  · have hfac : 5112697847507 - 1 = 2 * 43 * 1787 * 33268033 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_33268033).mp hlast
      subst q
      rw [show (5112697847507 - 1) / 33268033 = 153682 by norm_num]
      exact check_power_ne_one (p := 5112697847507) (g := 2) (e := 153682) 18 (r := 4867038784827)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_1787).mp hlast
      subst q
      rw [show (5112697847507 - 1) / 1787 = 2861050838 by norm_num]
      exact check_power_ne_one (p := 5112697847507) (g := 2) (e := 2861050838) 32 (r := 1253734929473)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (5112697847507 - 1) / 43 = 118899949942 by norm_num]
      exact check_power_ne_one (p := 5112697847507) (g := 2) (e := 118899949942) 37 (r := 2816541157106)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (5112697847507 - 1) / 2 = 2556348923753 by norm_num]
    exact check_power_ne_one (p := 5112697847507) (g := 2) (e := 2556348923753) 42 (r := 5112697847506)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime_2077756847362348863128179 : Nat.Prime 2077756847362348863128179 := by
  refine lucas_primality 2077756847362348863128179 (3 : ZMod 2077756847362348863128179) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 2077756847362348863128179) (g := 3) (e := 2077756847362348863128178) 81
      (by decide +kernel) (by decide +kernel)
  · have hfac : 2077756847362348863128179 - 1 = 2 * 3 * 29 * 109 * 21427369 * 5112697847507 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_5112697847507).mp hlast
      subst q
      rw [show (2077756847362348863128179 - 1) / 5112697847507 = 406391480454 by norm_num]
      exact check_power_ne_one (p := 2077756847362348863128179) (g := 3) (e := 406391480454) 39 (r := 1861432253787850871976588)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_21427369).mp hlast
      subst q
      rw [show (2077756847362348863128179 - 1) / 21427369 = 96967427375817762 by norm_num]
      exact check_power_ne_one (p := 2077756847362348863128179) (g := 3) (e := 96967427375817762) 57 (r := 2037140917493705024738394)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (2077756847362348863128179 - 1) / 109 = 19061989425342650120442 by norm_num]
      exact check_power_ne_one (p := 2077756847362348863128179) (g := 3) (e := 19061989425342650120442) 75 (r := 1216167490613093603356887)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (2077756847362348863128179 - 1) / 29 = 71646787840080995280282 by norm_num]
      exact check_power_ne_one (p := 2077756847362348863128179) (g := 3) (e := 71646787840080995280282) 76 (r := 2035318590943729402801831)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (2077756847362348863128179 - 1) / 3 = 692585615787449621042726 by norm_num]
      exact check_power_ne_one (p := 2077756847362348863128179) (g := 3) (e := 692585615787449621042726) 80 (r := 374247406802317175965431)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (2077756847362348863128179 - 1) / 2 = 1038878423681174431564089 by norm_num]
    exact check_power_ne_one (p := 2077756847362348863128179) (g := 3) (e := 1038878423681174431564089) 80 (r := 2077756847362348863128178)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_1031 : Nat.Prime 1031 := by
  refine lucas_primality 1031 (14 : ZMod 1031) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 1031) (g := 14) (e := 1030) 11
      (by decide +kernel) (by decide +kernel)
  · have hfac : 1031 - 1 = 2 * 5 * 103 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1031 - 1) / 103 = 10 by norm_num]
      exact check_power_ne_one (p := 1031) (g := 14) (e := 10) 4 (r := 320)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1031 - 1) / 5 = 206 by norm_num]
      exact check_power_ne_one (p := 1031) (g := 14) (e := 206) 8 (r := 264)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (1031 - 1) / 2 = 515 by norm_num]
    exact check_power_ne_one (p := 1031) (g := 14) (e := 515) 10 (r := 1030)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_2063 : Nat.Prime 2063 := by
  refine lucas_primality 2063 (5 : ZMod 2063) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 2063) (g := 5) (e := 2062) 12
      (by decide +kernel) (by decide +kernel)
  · have hfac : 2063 - 1 = 2 * 1031 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_1031).mp hlast
      subst q
      rw [show (2063 - 1) / 1031 = 2 by norm_num]
      exact check_power_ne_one (p := 2063) (g := 5) (e := 2) 2 (r := 25)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (2063 - 1) / 2 = 1031 by norm_num]
    exact check_power_ne_one (p := 2063) (g := 5) (e := 1031) 11 (r := 2062)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_1523 : Nat.Prime 1523 := by
  refine lucas_primality 1523 (2 : ZMod 1523) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 1523) (g := 2) (e := 1522) 11
      (by decide +kernel) (by decide +kernel)
  · have hfac : 1523 - 1 = 2 * 761 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1523 - 1) / 761 = 2 by norm_num]
      exact check_power_ne_one (p := 1523) (g := 2) (e := 2) 2 (r := 4)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (1523 - 1) / 2 = 761 by norm_num]
    exact check_power_ne_one (p := 1523) (g := 2) (e := 761) 10 (r := 1522)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_1619 : Nat.Prime 1619 := by
  refine lucas_primality 1619 (2 : ZMod 1619) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 1619) (g := 2) (e := 1618) 11
      (by decide +kernel) (by decide +kernel)
  · have hfac : 1619 - 1 = 2 * 809 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1619 - 1) / 809 = 2 by norm_num]
      exact check_power_ne_one (p := 1619) (g := 2) (e := 2) 2 (r := 4)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (1619 - 1) / 2 = 809 by norm_num]
    exact check_power_ne_one (p := 1619) (g := 2) (e := 809) 10 (r := 1618)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_34270993 : Nat.Prime 34270993 := by
  refine lucas_primality 34270993 (5 : ZMod 34270993) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 34270993) (g := 5) (e := 34270992) 26
      (by decide +kernel) (by decide +kernel)
  · have hfac : 34270993 - 1 = 2^4 * 3^3 * 7^2 * 1619 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_1619).mp hlast
      subst q
      rw [show (34270993 - 1) / 1619 = 21168 by norm_num]
      exact check_power_ne_one (p := 34270993) (g := 5) (e := 21168) 15 (r := 5481894)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (34270993 - 1) / 7 = 4895856 by norm_num]
      exact check_power_ne_one (p := 34270993) (g := 5) (e := 4895856) 23 (r := 11592909)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (34270993 - 1) / 3 = 11423664 by norm_num]
      exact check_power_ne_one (p := 34270993) (g := 5) (e := 11423664) 24 (r := 33457730)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (34270993 - 1) / 2 = 17135496 by norm_num]
    exact check_power_ne_one (p := 34270993) (g := 5) (e := 17135496) 25 (r := 34270992)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_5653 : Nat.Prime 5653 := by
  refine lucas_primality 5653 (5 : ZMod 5653) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 5653) (g := 5) (e := 5652) 13
      (by decide +kernel) (by decide +kernel)
  · have hfac : 5653 - 1 = 2^2 * 3^2 * 157 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (5653 - 1) / 157 = 36 by norm_num]
      exact check_power_ne_one (p := 5653) (g := 5) (e := 36) 6 (r := 357)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (5653 - 1) / 3 = 1884 by norm_num]
      exact check_power_ne_one (p := 5653) (g := 5) (e := 1884) 11 (r := 4912)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (5653 - 1) / 2 = 2826 by norm_num]
    exact check_power_ne_one (p := 5653) (g := 5) (e := 2826) 12 (r := 5652)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_557272741 : Nat.Prime 557272741 := by
  refine lucas_primality 557272741 (6 : ZMod 557272741) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 557272741) (g := 6) (e := 557272740) 30
      (by decide +kernel) (by decide +kernel)
  · have hfac : 557272741 - 1 = 2^2 * 3 * 5 * 31 * 53 * 5653 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_5653).mp hlast
      subst q
      rw [show (557272741 - 1) / 5653 = 98580 by norm_num]
      exact check_power_ne_one (p := 557272741) (g := 6) (e := 98580) 17 (r := 483877389)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (557272741 - 1) / 53 = 10514580 by norm_num]
      exact check_power_ne_one (p := 557272741) (g := 6) (e := 10514580) 24 (r := 344586399)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (557272741 - 1) / 31 = 17976540 by norm_num]
      exact check_power_ne_one (p := 557272741) (g := 6) (e := 17976540) 25 (r := 152515951)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (557272741 - 1) / 5 = 111454548 by norm_num]
      exact check_power_ne_one (p := 557272741) (g := 6) (e := 111454548) 27 (r := 514088453)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (557272741 - 1) / 3 = 185757580 by norm_num]
      exact check_power_ne_one (p := 557272741) (g := 6) (e := 185757580) 28 (r := 300932846)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (557272741 - 1) / 2 = 278636370 by norm_num]
    exact check_power_ne_one (p := 557272741) (g := 6) (e := 278636370) 29 (r := 557272740)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime_34033153146917030767 : Nat.Prime 34033153146917030767 := by
  refine lucas_primality 34033153146917030767 (3 : ZMod 34033153146917030767) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 34033153146917030767) (g := 3) (e := 34033153146917030766) 65
      (by decide +kernel) (by decide +kernel)
  · have hfac : 34033153146917030767 - 1 = 2 * 3^4 * 11 * 34270993 * 557272741 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_557272741).mp hlast
      subst q
      rw [show (34033153146917030767 - 1) / 557272741 = 61070909526 by norm_num]
      exact check_power_ne_one (p := 34033153146917030767) (g := 3) (e := 61070909526) 36 (r := 2442573473260077311)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_34270993).mp hlast
      subst q
      rw [show (34033153146917030767 - 1) / 34270993 = 993060024462 by norm_num]
      exact check_power_ne_one (p := 34033153146917030767) (g := 3) (e := 993060024462) 40 (r := 7916242951858837885)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (34033153146917030767 - 1) / 11 = 3093923013356093706 by norm_num]
      exact check_power_ne_one (p := 34033153146917030767) (g := 3) (e := 3093923013356093706) 62 (r := 4503664138327037824)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (34033153146917030767 - 1) / 3 = 11344384382305676922 by norm_num]
      exact check_power_ne_one (p := 34033153146917030767) (g := 3) (e := 11344384382305676922) 64 (r := 2415022039490248754)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (34033153146917030767 - 1) / 2 = 17016576573458515383 by norm_num]
    exact check_power_ne_one (p := 34033153146917030767) (g := 3) (e := 17016576573458515383) 64 (r := 34033153146917030766)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime_389054686774116311763206347 : Nat.Prime 389054686774116311763206347 := by
  refine lucas_primality 389054686774116311763206347 (2 : ZMod 389054686774116311763206347) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 389054686774116311763206347) (g := 2) (e := 389054686774116311763206346) 89
      (by decide +kernel) (by decide +kernel)
  · have hfac : 389054686774116311763206347 - 1 = 2 * 3^3 * 139 * 1523 * 34033153146917030767 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_34033153146917030767).mp hlast
      subst q
      rw [show (389054686774116311763206347 - 1) / 34033153146917030767 = 11431638 by norm_num]
      exact check_power_ne_one (p := 389054686774116311763206347) (g := 2) (e := 11431638) 24 (r := 33707113382005143507261742)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_1523).mp hlast
      subst q
      rw [show (389054686774116311763206347 - 1) / 1523 = 255452847520759232937102 by norm_num]
      exact check_power_ne_one (p := 389054686774116311763206347) (g := 2) (e := 255452847520759232937102) 78 (r := 197337025319799270068725285)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (389054686774116311763206347 - 1) / 139 = 2798954581108750444339614 by norm_num]
      exact check_power_ne_one (p := 389054686774116311763206347) (g := 2) (e := 2798954581108750444339614) 82 (r := 208060140863638342382443458)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (389054686774116311763206347 - 1) / 3 = 129684895591372103921068782 by norm_num]
      exact check_power_ne_one (p := 389054686774116311763206347) (g := 2) (e := 129684895591372103921068782) 87 (r := 115448490482516310973945299)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (389054686774116311763206347 - 1) / 2 = 194527343387058155881603173 by norm_num]
    exact check_power_ne_one (p := 389054686774116311763206347) (g := 2) (e := 194527343387058155881603173) 88 (r := 389054686774116311763206346)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime_51542639524661795300074174250365699 : Nat.Prime 51542639524661795300074174250365699 := by
  refine lucas_primality 51542639524661795300074174250365699 (3 : ZMod 51542639524661795300074174250365699) ?_ (fun q hq hd => ?_)
  · exact check_power_one (p := 51542639524661795300074174250365699) (g := 3) (e := 51542639524661795300074174250365698) 116
      (by decide +kernel) (by decide +kernel)
  · have hfac : 51542639524661795300074174250365699 - 1 = 2 * 3 * 7 * 11 * 139 * 2063 * 389054686774116311763206347 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_389054686774116311763206347).mp hlast
      subst q
      rw [show (51542639524661795300074174250365699 - 1) / 389054686774116311763206347 = 132481734 by norm_num]
      exact check_power_ne_one (p := 51542639524661795300074174250365699) (g := 3) (e := 132481734) 27 (r := 9582198563674225369766819624681972)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_2063).mp hlast
      subst q
      rw [show (51542639524661795300074174250365699 - 1) / 2063 = 24984313875260201308809585191646 by norm_num]
      exact check_power_ne_one (p := 51542639524661795300074174250365699) (g := 3) (e := 24984313875260201308809585191646) 105 (r := 51237178829803828741074071628321050)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (51542639524661795300074174250365699 - 1) / 139 = 370810356292530901439382548563782 by norm_num]
      exact check_power_ne_one (p := 51542639524661795300074174250365699) (g := 3) (e := 370810356292530901439382548563782) 109 (r := 16777216)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (51542639524661795300074174250365699 - 1) / 11 = 4685694502241981390915834022760518 by norm_num]
      exact check_power_ne_one (p := 51542639524661795300074174250365699) (g := 3) (e := 4685694502241981390915834022760518) 112 (r := 31637297087196904559524464100811247)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (51542639524661795300074174250365699 - 1) / 7 = 7363234217808827900010596321480814 by norm_num]
      exact check_power_ne_one (p := 51542639524661795300074174250365699) (g := 3) (e := 7363234217808827900010596321480814) 113 (r := 1355414051740811765316185318072753)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (51542639524661795300074174250365699 - 1) / 3 = 17180879841553931766691391416788566 by norm_num]
      exact check_power_ne_one (p := 51542639524661795300074174250365699) (g := 3) (e := 17180879841553931766691391416788566) 114 (r := 50476494123668339682375312419729203)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (51542639524661795300074174250365699 - 1) / 2 = 25771319762330897650037087125182849 by norm_num]
    exact check_power_ne_one (p := 51542639524661795300074174250365699) (g := 3) (e := 25771319762330897650037087125182849) 115 (r := 51542639524661795300074174250365698)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)


private def Repeats (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n

private def SimpleResidues (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1

private theorem seed_divisor {n b p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 2 = 1) (hb : b ∣ padicValNat 2 n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hseed : p ∣ 2^b+1) : p ∣ n := by
  obtain ⟨t, ht⟩ := hb
  have htOdd : Odd t := Nat.odd_iff.mpr (by
    rw [ht, Nat.mul_mod] at ha
    have htCases : t%2 = 0 ∨ t%2 = 1 := by omega
    rcases htCases with htZero | htOne
    · simp [htZero] at ha
    · exact htOne)
  have h := Odd.nat_add_dvd_pow_add_pow (2^b) 1 htOdd
  rw [one_pow, ←pow_mul, ←ht] at h
  have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  exact (cop2 hp hp2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn htwo
    (by rw [fact2_eq,add_comm]; exact hseed.trans h))

private theorem force_residue_two {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : SimpleResidues n S) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (hmod : p%3 = 2) : p ∈ S := by
  by_contra hpOut
  have hm := hs p (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩) hp2 (by omega) hpOut
  omega

private theorem successor {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Prime) (hq2 : q ≠ 2) (hsrc : q ∣ p^n.factorization p+1) : q ∣ n :=
  (cop2 hq hq2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn
    (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩) (by simpa [add_comm] using hsrc))

private theorem required_repeat {n b p q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : Repeats n S) (hs : SimpleResidues n S)
    (ha : padicValNat 2 n % 2 = 1) (hb : b ∣ padicValNat 2 n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hseed : p ∣ 2^b+1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q%3=2) (hsrc : q ∣ p+1) : p ∈ S ∨ q ∈ S := by
  by_cases hpS : p ∈ S
  · exact Or.inl hpS
  have hpn := seed_divisor hn ha hb hp hp2 hseed
  have he := simple_factorization hn.2.ne' hS hp hp2 hpn hpS
  have hqn := successor hn hp hpn hq hq2 (by simpa [he] using hsrc)
  exact Or.inr (force_residue_two hn hs hq hq2 hqn hq3)

private theorem no_distinct_pair {S : Finset ℕ} (hc : S.card = 2) (h5 : 5 ∈ S)
    {p q : ℕ} (hp : p ∈ S) (hq : q ∈ S) (hp5 : p ≠ 5) (hq5 : q ≠ 5) : p = q := by
  by_contra hne
  have hsub : ({p,q,5} : Finset ℕ) ⊆ S :=
    Finset.insert_subset hp (Finset.insert_subset hq (Finset.singleton_subset_iff.mpr h5))
  have hcard := Finset.card_le_card hsub
  simp [hne,hp5,hq5,hc] at hcard

private theorem force_root {n b p q t : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : Repeats n S) (hs : SimpleResidues n S)
    (hc : S.card=2) (h5 : 5 ∈ S) (ha : padicValNat 2 n % 2 = 1) (hb : b ∣ padicValNat 2 n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hseed : p ∣ 2^b+1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q%3=2) (hsrc : q ∣ p+1)
    (ht : t.Prime) (ht2 : t ≠ 2) (ht3 : t%3=2) (hsrc' : t ∣ p+1)
    (hq5 : q ≠ 5) (ht5 : t ≠ 5) (hqt : q ≠ t) : p ∈ S := by
  by_contra hpOut
  have hqS := (required_repeat hn hS hs ha hb hp hp2 hseed hq hq2 hq3 hsrc).resolve_left hpOut
  have htS := (required_repeat hn hS hs ha hb hp hp2 hseed ht ht2 ht3 hsrc').resolve_left hpOut
  exact hqt (no_distinct_pair hc h5 hqS htS hq5 ht5)

private def indices : Finset ℕ := {7, 13, 19, 31, 37, 43, 67, 79, 109}

private def choices (b : ℕ) : Finset ℕ :=
  if b = 7 then {43,11} else
  if b = 13 then {2731,683} else
  if b = 19 then {174763,43691} else
  if b = 31 then {715827883,59} else
  if b = 37 then {25781083,920753} else
  if b = 43 then {2932031007403,83} else
  if b = 67 then {6713103182899,521} else
  if b = 79 then {201487636602438195784363,617} else
  if b = 109 then {2077756847362348863128179,17} else ∅

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem demand_at_index {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : Repeats n S) (hs : SimpleResidues n S)
    (ha : padicValNat 2 n % 2 = 1) :
    ∀ b ∈ indices, b ∣ padicValNat 2 n → ∃ p ∈ choices b, p ∈ S := by
  intro b hb hdiv
  simp only [indices, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases required_repeat hn hS hs ha hdiv (by norm_num : Nat.Prime 43) (by decide)
      (by decide +kernel : 43 ∣ 2^7+1) (by norm_num : Nat.Prime 11) (by decide) (by decide) (by decide +kernel : 11 ∣ 43+1) with hp | hq
    · exact ⟨43, by decide, hp⟩
    · exact ⟨11, by decide, hq⟩
  · rcases required_repeat hn hS hs ha hdiv prime_2731 (by decide)
      (by decide +kernel : 2731 ∣ 2^13+1) (by norm_num : Nat.Prime 683) (by decide) (by decide) (by decide +kernel : 683 ∣ 2731+1) with hp | hq
    · exact ⟨2731, by decide, hp⟩
    · exact ⟨683, by decide, hq⟩
  · rcases required_repeat hn hS hs ha hdiv prime_174763 (by decide)
      (by decide +kernel : 174763 ∣ 2^19+1) prime_43691 (by decide) (by decide) (by decide +kernel : 43691 ∣ 174763+1) with hp | hq
    · exact ⟨174763, by decide, hp⟩
    · exact ⟨43691, by decide, hq⟩
  · rcases required_repeat hn hS hs ha hdiv prime_715827883 (by decide)
      (by decide +kernel : 715827883 ∣ 2^31+1) (by norm_num : Nat.Prime 59) (by decide) (by decide) (by decide +kernel : 59 ∣ 715827883+1) with hp | hq
    · exact ⟨715827883, by decide, hp⟩
    · exact ⟨59, by decide, hq⟩
  · rcases required_repeat hn hS hs ha hdiv prime_25781083 (by decide)
      (by decide +kernel : 25781083 ∣ 2^37+1) prime_920753 (by decide) (by decide) (by decide +kernel : 920753 ∣ 25781083+1) with hp | hq
    · exact ⟨25781083, by decide, hp⟩
    · exact ⟨920753, by decide, hq⟩
  · rcases required_repeat hn hS hs ha hdiv prime_2932031007403 (by decide)
      (by decide +kernel : 2932031007403 ∣ 2^43+1) (by norm_num : Nat.Prime 83) (by decide) (by decide) (by decide +kernel : 83 ∣ 2932031007403+1) with hp | hq
    · exact ⟨2932031007403, by decide, hp⟩
    · exact ⟨83, by decide, hq⟩
  · rcases required_repeat hn hS hs ha hdiv prime_6713103182899 (by decide)
      (by decide +kernel : 6713103182899 ∣ 2^67+1) (by norm_num : Nat.Prime 521) (by decide) (by decide) (by decide +kernel : 521 ∣ 6713103182899+1) with hp | hq
    · exact ⟨6713103182899, by decide, hp⟩
    · exact ⟨521, by decide, hq⟩
  · rcases required_repeat hn hS hs ha hdiv prime_201487636602438195784363 (by decide)
      (by decide +kernel : 201487636602438195784363 ∣ 2^79+1) (by norm_num : Nat.Prime 617) (by decide) (by decide) (by decide +kernel : 617 ∣ 201487636602438195784363+1) with hp | hq
    · exact ⟨201487636602438195784363, by decide, hp⟩
    · exact ⟨617, by decide, hq⟩
  · rcases required_repeat hn hS hs ha hdiv prime_2077756847362348863128179 (by decide)
      (by decide +kernel : 2077756847362348863128179 ∣ 2^109+1) (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide +kernel : 17 ∣ 2077756847362348863128179+1) with hp | hq
    · exact ⟨2077756847362348863128179, by decide, hp⟩
    · exact ⟨17, by decide, hq⟩

private theorem conflict_at_139 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : Repeats n S) (hs : SimpleResidues n S)
    (hc : S.card = 2) (h5 : 5 ∈ S) (ha : padicValNat 2 n % 2 = 1) : ¬ 139 ∣ padicValNat 2 n := by
  intro h139
  have h4506937 := force_root hn hS hs hc h5 ha h139 prime_4506937 (by decide)
    (by decide +kernel : 4506937 ∣ 2^139+1) (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide +kernel : 17 ∣ 4506937+1)
    (by norm_num : Nat.Prime 71) (by decide) (by decide) (by decide +kernel : 71 ∣ 4506937+1) (by decide) (by decide) (by decide)
  have h51542639524661795300074174250365699 := force_root hn hS hs hc h5 ha h139 prime_51542639524661795300074174250365699 (by decide)
    (by decide +kernel : 51542639524661795300074174250365699 ∣ 2^139+1) (by norm_num : Nat.Prime 53) (by decide) (by decide) (by decide +kernel : 53 ∣ 51542639524661795300074174250365699+1)
    prime_5003 (by decide) (by decide) (by decide +kernel : 5003 ∣ 51542639524661795300074174250365699+1) (by decide) (by decide) (by decide)
  exact (by decide : (4506937 : ℕ) ≠ 51542639524661795300074174250365699)
    (no_distinct_pair hc h5 h4506937 h51542639524661795300074174250365699 (by decide) (by decide))

set_option maxRecDepth 4096 in
private theorem at_most_one_index {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : Repeats n S) (hs : SimpleResidues n S)
    (hc : S.card=2) (h5 : 5 ∈ S) (ha : padicValNat 2 n % 2 = 1) :
    ∀ b ∈ indices, ∀ c ∈ indices, b ∣ padicValNat 2 n → c ∣ padicValNat 2 n → b = c := by
  have hno5 : ∀ b ∈ indices, 5 ∉ choices b := by decide +kernel
  have hdisj : ∀ b ∈ indices, ∀ c ∈ indices, b ≠ c → Disjoint (choices b) (choices c) := by decide +kernel
  intro b hb c hc' hbd hcd
  by_contra hne
  obtain ⟨p,hpb,hp⟩ := demand_at_index hn hS hs ha b hb hbd
  obtain ⟨q,hqc,hq⟩ := demand_at_index hn hS hs ha c hc' hcd
  have he := no_distinct_pair hc h5 hp hq (fun h => hno5 b hb (h ▸ hpb)) (fun h => hno5 c hc' (h ▸ hqc))
  exact Finset.disjoint_left.mp (hdisj b hb c hc' hne) hpb (he.symm ▸ hqc)

private theorem when_seven {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : Repeats n S) (hs : SimpleResidues n S)
    (hc : S.card = 2) (h5 : 5 ∈ S) (ha : padicValNat 2 n % 2 = 1)
    (hseven : 7 ∣ padicValNat 2 n) (heven : ∀ z ∈ S, z%3=2 → Even (n.factorization z)) :
    (S = {5,11} ∧ Even (n.factorization 11)) ∨ (S = {5,43} ∧ Even (n.factorization 43)) := by
  obtain ⟨p,hchoice,hp⟩ := demand_at_index hn hS hs ha 7 (by decide) hseven
  have heq {q : ℕ} (hq : q ∈ S) (hne : 5 ≠ q) : S = {5,q} := by
    have hsub : ({5,q} : Finset ℕ) ⊆ S := Finset.insert_subset h5 (Finset.singleton_subset_iff.mpr hq)
    exact (Finset.eq_of_subset_of_card_le hsub (by simp [hc,hne])).symm
  simp [choices] at hchoice
  rcases hchoice with rfl | rfl
  · refine Or.inr ⟨heq hp (by decide),?_⟩
    by_contra ht
    have hOdd := Nat.not_even_iff_odd.mp ht
    have hsrc := Odd.nat_add_dvd_pow_add_pow 43 1 hOdd
    rw [one_pow] at hsrc
    have h11 := successor hn (by norm_num : Nat.Prime 43)
      (seed_divisor hn ha hseven (by norm_num : Nat.Prime 43) (by decide) (by decide +kernel))
      (by norm_num : Nat.Prime 11) (by decide) ((by decide : 11 ∣ 43+1).trans hsrc)
    have h11S := force_residue_two hn hs (by norm_num : Nat.Prime 11) (by decide) h11 (by decide)
    rw [heq hp (by decide)] at h11S
    norm_num at h11S
  · exact Or.inl ⟨heq hp (by decide),heven 11 hp (by decide)⟩

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    S.card = 2 → 5 ∈ S → n.factorization 5 % 4 = 2 →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 →
    (∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n → p % 3 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1) →
    (∀ z ∈ S, z % 3 = 2 → Even (n.factorization z)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ p : ℕ, p.Prime → p ≤ 100 → ¬ p ^ 2 ∣ padicValNat 2 n) →
    (∃ p : ℕ, p.Prime ∧ p ∣ padicValNat 2 n ∧ 100 < p) →
    ¬ 139 ∣ padicValNat 2 n →
    (∀ b ∈ ({7, 13, 19, 31, 37, 43, 67, 79, 109} : Finset ℕ), ∀ c ∈ ({7, 13, 19, 31, 37, 43, 67, 79, 109} : Finset ℕ),
      b ∣ padicValNat 2 n → c ∣ padicValNat 2 n → b = c) →
    7 ∣ padicValNat 2 n →
    ((S = {5,11} ∧ Even (n.factorization 11)) ∨ (S = {5,43} ∧ Even (n.factorization 43))) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    S.card = 2 → 5 ∈ S → n.factorization 5 % 4 = 2 →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 →
    (∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n → p % 3 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1) →
    (∀ z ∈ S, z % 3 = 2 → Even (n.factorization z)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ p : ℕ, p.Prime → p ≤ 100 → ¬ p ^ 2 ∣ padicValNat 2 n) →
    (∃ p : ℕ, p.Prime ∧ p ∣ padicValNat 2 n ∧ 100 < p) →
    ¬ 139 ∣ padicValNat 2 n →
    (∀ b ∈ ({7, 13, 19, 31, 37, 43, 67, 79, 109} : Finset ℕ), ∀ c ∈ ({7, 13, 19, 31, 37, 43, 67, 79, 109} : Finset ℕ),
      b ∣ padicValNat 2 n → c ∣ padicValNat 2 n → b = c) →
    ¬ 7 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1.H1 := by
  rintro ⟨A1,b1⟩ ⟨A2,b2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn S hS hc h5 he5 h3 ha hi hs heven hsupply hsq hlarge
  have hodd : padicValNat 2 n % 2 = 1 := by omega
  have hno139 := conflict_at_139 hn hS hs hc h5 hodd
  have hcount := at_most_one_index hn hS hs hc h5 hodd
  by_cases h7 : 7 ∣ padicValNat 2 n
  · exact (b1 n hn S hS hc h5 he5 h3 ha hi hs heven hsupply hsq hlarge hno139 hcount h7
      (when_seven hn hS hs hc h5 hodd h7 heven)).trans (le_max_left _ _)
  · exact (b2 n hn S hS hc h5 he5 h3 ha hi hs heven hsupply hsq hlarge hno139 hcount h7).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1
