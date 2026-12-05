import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H2_R2

/-!
The four-repeat branch is impossible. Besides 7937, the large Fermat
factor and the companion assumed in the statement, two other distinct
prime powers have to repeat. The 35-digit prime divisor Q of 2^1984 + 1
cannot occur once because 11 divides Q+1. The remaining cofactor is 2
modulo 3, so it has another prime divisor of that residue. Its simple
contribution would duplicate the factor 3 supplied by 5+1.

The factor Q is listed in FactorDB (https://factordb.com/index.php?query=2%5E1984%2B1).
Its primality and all needed integer identities are verified below. The
mod-three seed counting in @billylubanski's notes #234570 and #240249
motivates using a cofactor without factoring it.
-/

namespace FourRepeatSeed

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2 (odd_mult prime_67280421310721)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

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

private theorem ne_one_of {p a e r : ℕ} (h : (a : ZMod p) ^ e = (r : ZMod p))
    (hr : r % p ≠ 1 % p) : (a : ZMod p) ^ e ≠ 1 := by
  rw [h]; exact zmod_ne_one hr

private theorem zmod_pow_chunk {p a e1 r1 e2 r2 : ℕ} (bits : List Bool)
    (h : (a : ZMod p) ^ e1 = (r1 : ZMod p))
    (he : bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) e1 = e2)
    (hr : bits.foldl (fun x bit => if bit then (x * x % p) * (a % p) % p else x * x % p) r1 = r2) :
    (a : ZMod p) ^ e2 = (r2 : ZMod p) := by
  have h' := zmod_pow_foldl (m := p) (b := a) bits r1 e1 h
  rwa [he, hr] at h'

private theorem component_dvd {n b q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : b.Prime) (hbn : b ∣ n) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ b ^ n.factorization b + 1) : q ∣ n := by
  have hm : b ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hb, hbn, h.2.ne'⟩
  have ht : q ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
    exact (by simpa [Nat.add_comm] using hd : q ∣ 1 + b ^ n.factorization b).trans
      (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hm)
  exact (hq.dvd_mul.mp ht).resolve_left
    (fun hd2 => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2))

private theorem prime_1061 : Nat.Prime 1061 := by
  refine lucas_primality 1061 (2 : ZMod 1061) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 1061) (a := 2)
      (e1 := 0) (e2 := 1060) (r1 := 1) (r2 := 1)
      [true, false, false, false, false, true, false, false, true, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 1061 - 1 = 2^2 * 5 * 53 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1061 - 1) / 53 = 20 by norm_num]
      have h1 := zmod_pow_chunk (p := 1061) (a := 2) (e1 := 0) (e2 := 20) (r1 := 1) (r2 := 308) [true, false, true, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1061 - 1) / 5 = 212 by norm_num]
      have h1 := zmod_pow_chunk (p := 1061) (a := 2) (e1 := 0) (e2 := 212) (r1 := 1) (r2 := 381) [true, true, false, true, false, true, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (1061 - 1) / 2 = 530 by norm_num]
    have h1 := zmod_pow_chunk (p := 1061) (a := 2) (e1 := 0) (e2 := 530) (r1 := 1) (r2 := 1060) [true, false, false, false, false, true, false, false, true, false] (by simp) (by decide +kernel) (by decide +kernel)
    exact ne_one_of h1 (by decide +kernel)

private theorem prime_6367 : Nat.Prime 6367 := by
  refine lucas_primality 6367 (3 : ZMod 6367) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 6367) (a := 3)
      (e1 := 0) (e2 := 6366) (r1 := 1) (r2 := 1)
      [true, true, false, false, false, true, true, false, true, true, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 6367 - 1 = 2 * 3 * 1061 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_1061).mp hlast
      subst q
      rw [show (6367 - 1) / 1061 = 6 by norm_num]
      have h1 := zmod_pow_chunk (p := 6367) (a := 3) (e1 := 0) (e2 := 6) (r1 := 1) (r2 := 729) [true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (6367 - 1) / 3 = 2122 by norm_num]
      have h1 := zmod_pow_chunk (p := 6367) (a := 3) (e1 := 0) (e2 := 2122) (r1 := 1) (r2 := 5597) [true, false, false, false, false, true, false, false, true, false, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (6367 - 1) / 2 = 3183 by norm_num]
    have h1 := zmod_pow_chunk (p := 6367) (a := 3) (e1 := 0) (e2 := 3183) (r1 := 1) (r2 := 6366) [true, true, false, false, false, true, true, false, true, true, true, true] (by simp) (by decide +kernel) (by decide +kernel)
    exact ne_one_of h1 (by decide +kernel)

private theorem prime_229213 : Nat.Prime 229213 := by
  refine lucas_primality 229213 (2 : ZMod 229213) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 229213) (a := 2)
      (e1 := 0) (e2 := 229212) (r1 := 1) (r2 := 1)
      [true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 229213 - 1 = 2^2 * 3^2 * 6367 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_6367).mp hlast
      subst q
      rw [show (229213 - 1) / 6367 = 36 by norm_num]
      have h1 := zmod_pow_chunk (p := 229213) (a := 2) (e1 := 0) (e2 := 36) (r1 := 1) (r2 := 44058) [true, false, false, true, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (229213 - 1) / 3 = 76404 by norm_num]
      have h1 := zmod_pow_chunk (p := 229213) (a := 2) (e1 := 0) (e2 := 76404) (r1 := 1) (r2 := 155915) [true, false, false, true, false, true, false, true, false, false, true, true, true, false, true, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (229213 - 1) / 2 = 114606 by norm_num]
    have h1 := zmod_pow_chunk (p := 229213) (a := 2) (e1 := 0) (e2 := 114606) (r1 := 1) (r2 := 229212) [true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
    exact ne_one_of h1 (by decide +kernel)

private theorem prime_44008897 : Nat.Prime 44008897 := by
  refine lucas_primality 44008897 (15 : ZMod 44008897) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 44008897) (a := 15)
      (e1 := 0) (e2 := 2750556) (r1 := 1) (r2 := 2898645)
      [true, false, true, false, false, true, true, true, true, true, true, false, false, false, false, true, false, true, true, true, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 44008897) (a := 15)
      (e1 := 2750556) (e2 := 44008896) (r1 := 2898645) (r2 := 1)
      [false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    simpa using proof1
  · have hfac : 44008897 - 1 = 2^6 * 3 * 229213 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_229213).mp hlast
      subst q
      rw [show (44008897 - 1) / 229213 = 192 by norm_num]
      have h1 := zmod_pow_chunk (p := 44008897) (a := 15) (e1 := 0) (e2 := 192) (r1 := 1) (r2 := 705985) [true, true, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (44008897 - 1) / 3 = 14669632 by norm_num]
      have g0 := zmod_pow_chunk (p := 44008897) (a := 15) (e1 := 0) (e2 := 3667408) (r1 := 1) (r2 := 27079773) [true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, false, true, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have h1 := zmod_pow_chunk (p := 44008897) (a := 15) (e1 := 3667408) (e2 := 14669632) (r1 := 27079773) (r2 := 16266108) [false, false] g0 (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (44008897 - 1) / 2 = 22004448 by norm_num]
    have g0 := zmod_pow_chunk (p := 44008897) (a := 15) (e1 := 0) (e2 := 2750556) (r1 := 1) (r2 := 2898645) [true, false, true, false, false, true, true, true, true, true, true, false, false, false, false, true, false, true, true, true, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have h1 := zmod_pow_chunk (p := 44008897) (a := 15) (e1 := 2750556) (e2 := 22004448) (r1 := 2898645) (r2 := 44008896) [false, false, false] g0 (by decide +kernel) (by decide +kernel)
    exact ne_one_of h1 (by decide +kernel)

private theorem prime_37019 : Nat.Prime 37019 := by
  refine lucas_primality 37019 (2 : ZMod 37019) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 37019) (a := 2)
      (e1 := 0) (e2 := 37018) (r1 := 1) (r2 := 1)
      [true, false, false, true, false, false, false, false, true, false, false, true, true, false, true, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 37019 - 1 = 2 * 83 * 223 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (37019 - 1) / 223 = 166 by norm_num]
      have h1 := zmod_pow_chunk (p := 37019) (a := 2) (e1 := 0) (e2 := 166) (r1 := 1) (r2 := 3728) [true, false, true, false, false, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (37019 - 1) / 83 = 446 by norm_num]
      have h1 := zmod_pow_chunk (p := 37019) (a := 2) (e1 := 0) (e2 := 446) (r1 := 1) (r2 := 13663) [true, true, false, true, true, true, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (37019 - 1) / 2 = 18509 by norm_num]
    have h1 := zmod_pow_chunk (p := 37019) (a := 2) (e1 := 0) (e2 := 18509) (r1 := 1) (r2 := 37018) [true, false, false, true, false, false, false, false, true, false, false, true, true, false, true] (by simp) (by decide +kernel) (by decide +kernel)
    exact ne_one_of h1 (by decide +kernel)

private theorem prime_6441307 : Nat.Prime 6441307 := by
  refine lucas_primality 6441307 (2 : ZMod 6441307) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 6441307) (a := 2)
      (e1 := 0) (e2 := 3220653) (r1 := 1) (r2 := 6441306)
      [true, true, false, false, false, true, false, false, true, false, false, true, false, false, true, false, true, false, true, true, false, true] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 6441307) (a := 2)
      (e1 := 3220653) (e2 := 6441306) (r1 := 6441306) (r2 := 1)
      [false] proof0 (by decide +kernel) (by decide +kernel)
    simpa using proof1
  · have hfac : 6441307 - 1 = 2 * 3 * 29 * 37019 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_37019).mp hlast
      subst q
      rw [show (6441307 - 1) / 37019 = 174 by norm_num]
      have h1 := zmod_pow_chunk (p := 6441307) (a := 2) (e1 := 0) (e2 := 174) (r1 := 1) (r2 := 3504566) [true, false, true, false, true, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (6441307 - 1) / 29 = 222114 by norm_num]
      have h1 := zmod_pow_chunk (p := 6441307) (a := 2) (e1 := 0) (e2 := 222114) (r1 := 1) (r2 := 5285991) [true, true, false, true, true, false, false, false, true, true, true, false, true, false, false, false, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (6441307 - 1) / 3 = 2147102 by norm_num]
      have h1 := zmod_pow_chunk (p := 6441307) (a := 2) (e1 := 0) (e2 := 2147102) (r1 := 1) (r2 := 2867070) [true, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false, false, true, true, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (6441307 - 1) / 2 = 3220653 by norm_num]
    have h1 := zmod_pow_chunk (p := 6441307) (a := 2) (e1 := 0) (e2 := 3220653) (r1 := 1) (r2 := 6441306) [true, true, false, false, false, true, false, false, true, false, false, true, false, false, true, false, true, false, true, true, false, true] (by simp) (by decide +kernel) (by decide +kernel)
    exact ne_one_of h1 (by decide +kernel)

private theorem prime_1367 : Nat.Prime 1367 := by
  refine lucas_primality 1367 (5 : ZMod 1367) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 1367) (a := 5)
      (e1 := 0) (e2 := 1366) (r1 := 1) (r2 := 1)
      [true, false, true, false, true, false, true, false, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 1367 - 1 = 2 * 683 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1367 - 1) / 683 = 2 by norm_num]
      have h1 := zmod_pow_chunk (p := 1367) (a := 5) (e1 := 0) (e2 := 2) (r1 := 1) (r2 := 25) [true, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (1367 - 1) / 2 = 683 by norm_num]
    have h1 := zmod_pow_chunk (p := 1367) (a := 5) (e1 := 0) (e2 := 683) (r1 := 1) (r2 := 1366) [true, false, true, false, true, false, true, false, true, true] (by simp) (by decide +kernel) (by decide +kernel)
    exact ne_one_of h1 (by decide +kernel)

private theorem prime_106627 : Nat.Prime 106627 := by
  refine lucas_primality 106627 (2 : ZMod 106627) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 106627) (a := 2)
      (e1 := 0) (e2 := 106626) (r1 := 1) (r2 := 1)
      [true, true, false, true, false, false, false, false, false, true, false, false, false, false, false, true, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 106627 - 1 = 2 * 3 * 13 * 1367 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_1367).mp hlast
      subst q
      rw [show (106627 - 1) / 1367 = 78 by norm_num]
      have h1 := zmod_pow_chunk (p := 106627) (a := 2) (e1 := 0) (e2 := 78) (r1 := 1) (r2 := 92654) [true, false, false, true, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (106627 - 1) / 13 = 8202 by norm_num]
      have h1 := zmod_pow_chunk (p := 106627) (a := 2) (e1 := 0) (e2 := 8202) (r1 := 1) (r2 := 75270) [true, false, false, false, false, false, false, false, false, false, true, false, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (106627 - 1) / 3 = 35542 by norm_num]
      have h1 := zmod_pow_chunk (p := 106627) (a := 2) (e1 := 0) (e2 := 35542) (r1 := 1) (r2 := 77495) [true, false, false, false, true, false, true, false, true, true, false, true, false, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (106627 - 1) / 2 = 53313 by norm_num]
    have h1 := zmod_pow_chunk (p := 106627) (a := 2) (e1 := 0) (e2 := 53313) (r1 := 1) (r2 := 106626) [true, true, false, true, false, false, false, false, false, true, false, false, false, false, false, true] (by simp) (by decide +kernel) (by decide +kernel)
    exact ne_one_of h1 (by decide +kernel)

private theorem prime_9383177 : Nat.Prime 9383177 := by
  refine lucas_primality 9383177 (5 : ZMod 9383177) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 9383177) (a := 5)
      (e1 := 0) (e2 := 2345794) (r1 := 1) (r2 := 3963557)
      [true, false, false, false, true, true, true, true, false, false, true, false, true, true, false, true, false, false, false, false, true, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 9383177) (a := 5)
      (e1 := 2345794) (e2 := 9383176) (r1 := 3963557) (r2 := 1)
      [false, false] proof0 (by decide +kernel) (by decide +kernel)
    simpa using proof1
  · have hfac : 9383177 - 1 = 2^3 * 11 * 106627 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_106627).mp hlast
      subst q
      rw [show (9383177 - 1) / 106627 = 88 by norm_num]
      have h1 := zmod_pow_chunk (p := 9383177) (a := 5) (e1 := 0) (e2 := 88) (r1 := 1) (r2 := 6460452) [true, false, true, true, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (9383177 - 1) / 11 = 853016 by norm_num]
      have h1 := zmod_pow_chunk (p := 9383177) (a := 5) (e1 := 0) (e2 := 853016) (r1 := 1) (r2 := 2314858) [true, true, false, true, false, false, false, false, false, true, false, false, false, false, false, true, true, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (9383177 - 1) / 2 = 4691588 by norm_num]
    have g0 := zmod_pow_chunk (p := 9383177) (a := 5) (e1 := 0) (e2 := 2345794) (r1 := 1) (r2 := 3963557) [true, false, false, false, true, true, true, true, false, false, true, false, true, true, false, true, false, false, false, false, true, false] (by simp) (by decide +kernel) (by decide +kernel)
    have h1 := zmod_pow_chunk (p := 9383177) (a := 5) (e1 := 2345794) (e2 := 4691588) (r1 := 3963557) (r2 := 9383176) [false] g0 (by decide +kernel) (by decide +kernel)
    exact ne_one_of h1 (by decide +kernel)

private theorem prime_2533457791 : Nat.Prime 2533457791 := by
  refine lucas_primality 2533457791 (3 : ZMod 2533457791) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 2533457791) (a := 3)
      (e1 := 0) (e2 := 2474079) (r1 := 1) (r2 := 1320764243)
      [true, false, false, true, false, true, true, true, false, false, false, false, false, false, false, true, false, true, true, true, true, true] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 2533457791) (a := 3)
      (e1 := 2474079) (e2 := 2533457790) (r1 := 1320764243) (r2 := 1)
      [true, true, false, true, true, true, true, true, true, false] proof0 (by decide +kernel) (by decide +kernel)
    simpa using proof1
  · have hfac : 2533457791 - 1 = 2 * 3^3 * 5 * 9383177 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_9383177).mp hlast
      subst q
      rw [show (2533457791 - 1) / 9383177 = 270 by norm_num]
      have h1 := zmod_pow_chunk (p := 2533457791) (a := 3) (e1 := 0) (e2 := 270) (r1 := 1) (r2 := 1885648984) [true, false, false, false, false, true, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (2533457791 - 1) / 5 = 506691558 by norm_num]
      have g0 := zmod_pow_chunk (p := 2533457791) (a := 3) (e1 := 0) (e2 := 3958527) (r1 := 1) (r2 := 392336381) [true, true, true, true, false, false, false, true, true, false, false, true, true, false, true, true, true, true, true, true, true, true] (by simp) (by decide +kernel) (by decide +kernel)
      have h1 := zmod_pow_chunk (p := 2533457791) (a := 3) (e1 := 3958527) (e2 := 506691558) (r1 := 392336381) (r2 := 1907847449) [true, true, false, false, true, true, false] g0 (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (2533457791 - 1) / 3 = 844485930 by norm_num]
      have g0 := zmod_pow_chunk (p := 2533457791) (a := 3) (e1 := 0) (e2 := 3298773) (r1 := 1) (r2 := 2278267561) [true, true, false, false, true, false, false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true] (by simp) (by decide +kernel) (by decide +kernel)
      have h1 := zmod_pow_chunk (p := 2533457791) (a := 3) (e1 := 3298773) (e2 := 844485930) (r1 := 2278267561) (r2 := 2460700648) [false, false, true, false, true, false, true, false] g0 (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (2533457791 - 1) / 2 = 1266728895 by norm_num]
    have g0 := zmod_pow_chunk (p := 2533457791) (a := 3) (e1 := 0) (e2 := 2474079) (r1 := 1) (r2 := 1320764243) [true, false, false, true, false, true, true, true, false, false, false, false, false, false, false, true, false, true, true, true, true, true] (by simp) (by decide +kernel) (by decide +kernel)
    have h1 := zmod_pow_chunk (p := 2533457791) (a := 3) (e1 := 2474079) (e2 := 1266728895) (r1 := 1320764243) (r2 := 2533457790) [true, true, false, true, true, true, true, true, true] g0 (by decide +kernel) (by decide +kernel)
    exact ne_one_of h1 (by decide +kernel)

private theorem prime_10346106141738378659 : Nat.Prime 10346106141738378659 := by
  refine lucas_primality 10346106141738378659 (2 : ZMod 10346106141738378659) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 10346106141738378659) (a := 2)
      (e1 := 0) (e2 := 2352432) (r1 := 1) (r2 := 9629400334100269958)
      [true, false, false, false, true, true, true, true, true, false, false, true, false, true, false, false, true, true, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 10346106141738378659) (a := 2)
      (e1 := 2352432) (e2 := 9866815702188) (r1 := 9629400334100269958) (r2 := 2225068083287418759)
      [false, false, true, false, true, true, true, false, false, false, false, true, false, false, true, false, true, false, true, true, false, false] proof0 (by decide +kernel) (by decide +kernel)
    have proof2 := zmod_pow_chunk (p := 10346106141738378659) (a := 2)
      (e1 := 9866815702188) (e2 := 10346106141738378658) (r1 := 2225068083287418759) (r2 := 1)
      [true, true, false, true, true, false, true, false, false, true, false, true, true, false, true, false, false, false, true, false] proof1 (by decide +kernel) (by decide +kernel)
    simpa using proof2
  · have hfac : 10346106141738378659 - 1 = 2 * 317 * 6441307 * 2533457791 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_2533457791).mp hlast
      subst q
      rw [show (10346106141738378659 - 1) / 2533457791 = 4083788638 by norm_num]
      have g0 := zmod_pow_chunk (p := 10346106141738378659) (a := 2) (e1 := 0) (e2 := 3988074) (r1 := 1) (r2 := 920184923835498180) [true, true, true, true, false, false, true, true, false, true, true, false, true, false, false, true, true, false, true, false, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      have h1 := zmod_pow_chunk (p := 10346106141738378659) (a := 2) (e1 := 3988074) (e2 := 4083788638) (r1 := 920184923835498180) (r2 := 9908273551135576809) [true, true, false, true, false, true, true, true, true, false] g0 (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_6441307).mp hlast
      subst q
      rw [show (10346106141738378659 - 1) / 6441307 = 1606212239494 by norm_num]
      have g0 := zmod_pow_chunk (p := 10346106141738378659) (a := 2) (e1 := 0) (e2 := 3063606) (r1 := 1) (r2 := 2560289009323274752) [true, false, true, true, true, false, true, false, true, true, true, true, true, true, false, false, true, true, false, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      have h1 := zmod_pow_chunk (p := 10346106141738378659) (a := 2) (e1 := 3063606) (e2 := 1606212239494) (r1 := 2560289009323274752) (r2 := 4196615894750545102) [true, false, true, true, true, false, false, false, false, false, false, true, false, false, false, false, true, true, false] g0 (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (10346106141738378659 - 1) / 317 = 32637558806745674 by norm_num]
      have proof0 := zmod_pow_chunk (p := 10346106141738378659) (a := 2)
        (e1 := 0) (e2 := 3799511) (r1 := 1) (r2 := 5624226882048583200)
        [true, true, true, false, false, true, true, true, true, true, true, false, false, true, true, true, false, true, false, true, true, true] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 10346106141738378659) (a := 2)
        (e1 := 3799511) (e2 := 15936308011106) (r1 := 5624226882048583200) (r2 := 5491050761774674872)
        [true, true, true, false, true, false, false, true, true, false, false, false, false, false, false, true, true, false, false, false, true, false] proof0 (by decide +kernel) (by decide +kernel)
      have proof2 := zmod_pow_chunk (p := 10346106141738378659) (a := 2)
        (e1 := 15936308011106) (e2 := 32637558806745674) (r1 := 5491050761774674872) (r2 := 7272160976479409069)
        [false, true, false, false, true, false, false, true, false, true, false] proof1 (by decide +kernel) (by decide +kernel)
      have hpow : (2 : ZMod 10346106141738378659) ^ 32637558806745674 = ((7272160976479409069 : ℕ) : ZMod 10346106141738378659) := by
        simpa using proof2
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (10346106141738378659 - 1) / 2 = 5173053070869189329 by norm_num]
    have proof0 := zmod_pow_chunk (p := 10346106141738378659) (a := 2)
      (e1 := 0) (e2 := 2352432) (r1 := 1) (r2 := 9629400334100269958)
      [true, false, false, false, true, true, true, true, true, false, false, true, false, true, false, false, true, true, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 10346106141738378659) (a := 2)
      (e1 := 2352432) (e2 := 9866815702188) (r1 := 9629400334100269958) (r2 := 2225068083287418759)
      [false, false, true, false, true, true, true, false, false, false, false, true, false, false, true, false, true, false, true, true, false, false] proof0 (by decide +kernel) (by decide +kernel)
    have proof2 := zmod_pow_chunk (p := 10346106141738378659) (a := 2)
      (e1 := 9866815702188) (e2 := 5173053070869189329) (r1 := 2225068083287418759) (r2 := 10346106141738378658)
      [true, true, false, true, true, false, true, false, false, true, false, true, true, false, true, false, false, false, true] proof1 (by decide +kernel) (by decide +kernel)
    have hpow : (2 : ZMod 10346106141738378659) ^ 5173053070869189329 = ((10346106141738378658 : ℕ) : ZMod 10346106141738378659) := by
      simpa using proof2
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_20692212283476757319 : Nat.Prime 20692212283476757319 := by
  refine lucas_primality 20692212283476757319 (7 : ZMod 20692212283476757319) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 20692212283476757319) (a := 7)
      (e1 := 0) (e2 := 2352432) (r1 := 1) (r2 := 3993310997268355738)
      [true, false, false, false, true, true, true, true, true, false, false, true, false, true, false, false, true, true, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 20692212283476757319) (a := 7)
      (e1 := 2352432) (e2 := 9866815702188) (r1 := 3993310997268355738) (r2 := 7861632759985976825)
      [false, false, true, false, true, true, true, false, false, false, false, true, false, false, true, false, true, false, true, true, false, false] proof0 (by decide +kernel) (by decide +kernel)
    have proof2 := zmod_pow_chunk (p := 20692212283476757319) (a := 7)
      (e1 := 9866815702188) (e2 := 20692212283476757318) (r1 := 7861632759985976825) (r2 := 1)
      [true, true, false, true, true, false, true, false, false, true, false, true, true, false, true, false, false, false, true, true, false] proof1 (by decide +kernel) (by decide +kernel)
    simpa using proof2
  · have hfac : 20692212283476757319 - 1 = 2 * 10346106141738378659 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_10346106141738378659).mp hlast
      subst q
      rw [show (20692212283476757319 - 1) / 10346106141738378659 = 2 by norm_num]
      have h1 := zmod_pow_chunk (p := 20692212283476757319) (a := 7) (e1 := 0) (e2 := 2) (r1 := 1) (r2 := 49) [true, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (20692212283476757319 - 1) / 2 = 10346106141738378659 by norm_num]
    have proof0 := zmod_pow_chunk (p := 20692212283476757319) (a := 7)
      (e1 := 0) (e2 := 2352432) (r1 := 1) (r2 := 3993310997268355738)
      [true, false, false, false, true, true, true, true, true, false, false, true, false, true, false, false, true, true, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 20692212283476757319) (a := 7)
      (e1 := 2352432) (e2 := 9866815702188) (r1 := 3993310997268355738) (r2 := 7861632759985976825)
      [false, false, true, false, true, true, true, false, false, false, false, true, false, false, true, false, true, false, true, true, false, false] proof0 (by decide +kernel) (by decide +kernel)
    have proof2 := zmod_pow_chunk (p := 20692212283476757319) (a := 7)
      (e1 := 9866815702188) (e2 := 10346106141738378659) (r1 := 7861632759985976825) (r2 := 20692212283476757318)
      [true, true, false, true, true, false, true, false, false, true, false, true, true, false, true, false, false, false, true, true] proof1 (by decide +kernel) (by decide +kernel)
    have hpow : (7 : ZMod 20692212283476757319) ^ 10346106141738378659 = ((20692212283476757318 : ℕ) : ZMod 20692212283476757319) := by
      simpa using proof2
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_12336233736216589035035405211169537 : Nat.Prime 12336233736216589035035405211169537 := by
  refine lucas_primality 12336233736216589035035405211169537 (5 : ZMod 12336233736216589035035405211169537) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
      (e1 := 0) (e2 := 2491282) (r1 := 1) (r2 := 633248708890834743097383834730427)
      [true, false, false, true, true, false, false, false, false, false, false, false, true, true, true, false, false, true, false, false, true, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
      (e1 := 2491282) (e2 := 10449196419605) (r1 := 633248708890834743097383834730427) (r2 := 8325263686241245136751072730899092)
      [true, false, false, true, false, false, false, false, false, false, true, false, true, false, false, false, false, true, false, true, false, true] proof0 (by decide +kernel) (by decide +kernel)
    have proof2 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
      (e1 := 10449196419605) (e2 := 43827106339536886405) (r1 := 8325263686241245136751072730899092) (r2 := 7297429350998035962923509800347961)
      [false, true, true, true, false, true, true, true, false, true, true, false, true, false, true, false, false, false, false, true, false, true] proof1 (by decide +kernel) (by decide +kernel)
    have proof3 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
      (e1 := 43827106339536886405) (e2 := 183824207428344920799663740) (r1 := 7297429350998035962923509800347961) (r2 := 1167914870394247912204285144896522)
      [true, true, false, true, true, true, false, true, false, true, false, true, true, false, false, true, true, true, true, true, false, false] proof2 (by decide +kernel) (by decide +kernel)
    have proof4 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
      (e1 := 183824207428344920799663740) (e2 := 771014608513536814689712825698096) (r1 := 1167914870394247912204285144896522) (r2 := 6890606146368001260366647451719939)
      [true, false, false, true, false, false, false, false, false, false, false, true, true, true, false, false, true, true, false, false, false, false] proof3 (by decide +kernel) (by decide +kernel)
    have proof5 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
      (e1 := 771014608513536814689712825698096) (e2 := 12336233736216589035035405211169536) (r1 := 6890606146368001260366647451719939) (r2 := 1)
      [false, false, false, false] proof4 (by decide +kernel) (by decide +kernel)
    simpa using proof5
  · have hfac : 12336233736216589035035405211169537 - 1 = 2^8 * 3 * 31 * 569 * 44008897 * 20692212283476757319 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_20692212283476757319).mp hlast
      subst q
      rw [show (12336233736216589035035405211169537 - 1) / 20692212283476757319 = 596177613452544 by norm_num]
      have proof0 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
        (e1 := 0) (e2 := 2220934) (r1 := 1) (r2 := 4706143001446691410777083062406408)
        [true, false, false, false, false, true, true, true, true, false, false, false, true, true, true, false, false, false, false, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
        (e1 := 2220934) (e2 := 9315275210196) (r1 := 4706143001446691410777083062406408) (r2 := 5119798584949528728162027019681328)
        [true, false, true, false, true, true, false, true, true, true, true, true, false, true, true, true, false, true, false, true, false, false] proof0 (by decide +kernel) (by decide +kernel)
      have proof2 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
        (e1 := 9315275210196) (e2 := 596177613452544) (r1 := 5119798584949528728162027019681328) (r2 := 4222327565279812770162103554376839)
        [false, false, false, false, false, false] proof1 (by decide +kernel) (by decide +kernel)
      have hpow : (5 : ZMod 12336233736216589035035405211169537) ^ 596177613452544 = ((4222327565279812770162103554376839 : ℕ) : ZMod 12336233736216589035035405211169537) := by
        simpa using proof2
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_44008897).mp hlast
      subst q
      rw [show (12336233736216589035035405211169537 - 1) / 44008897 = 280312268135613329164677888 by norm_num]
      have proof0 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
        (e1 := 0) (e2 := 3798939) (r1 := 1) (r2 := 11225350248004043272259222136651483)
        [true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, false, false, true, true, false, true, true] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
        (e1 := 3798939) (e2 := 15933907669455) (r1 := 11225350248004043272259222136651483) (r2 := 1028819087793803388117488312810513)
        [true, false, true, false, false, false, false, false, false, true, false, false, false, true, true, true, false, false, true, true, true, true] proof0 (by decide +kernel) (by decide +kernel)
      have proof2 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
        (e1 := 15933907669455) (e2 := 66831652673629123965) (r1 := 1028819087793803388117488312810513) (r2 := 12067859991498583005850238750635586)
        [true, true, false, false, true, false, true, true, true, true, false, true, false, true, false, true, true, true, true, true, false, true] proof1 (by decide +kernel) (by decide +kernel)
      have proof3 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
        (e1 := 66831652673629123965) (e2 := 280312268135613329164677888) (r1 := 12067859991498583005850238750635586) (r2 := 6315480413505964974792959452950245)
        [false, true, true, false, true, true, false, false, true, true, false, false, true, true, false, false, false, false, false, false, false, false] proof2 (by decide +kernel) (by decide +kernel)
      have hpow : (5 : ZMod 12336233736216589035035405211169537) ^ 280312268135613329164677888 = ((6315480413505964974792959452950245 : ℕ) : ZMod 12336233736216589035035405211169537) := by
        simpa using proof3
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (12336233736216589035035405211169537 - 1) / 569 = 21680551381751474578269604940544 by norm_num]
      have proof0 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
        (e1 := 0) (e2 := 2241716) (r1 := 1) (r2 := 7664661585411856712089710634554022)
        [true, false, false, false, true, false, false, false, true, true, false, true, false, false, true, false, true, true, false, true, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
        (e1 := 2241716) (e2 := 9402440363511) (r1 := 7664661585411856712089710634554022) (r2 := 10440418554812939216134005920534445)
        [false, true, true, true, true, false, false, false, true, false, true, true, false, true, true, true, true, true, false, true, true, true] proof0 (by decide +kernel) (by decide +kernel)
      have proof2 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
        (e1 := 9402440363511) (e2 := 39436693226437409208) (r1 := 10440418554812939216134005920534445) (r2 := 4663599497427448163776203618949745)
        [false, true, true, false, true, false, true, true, true, true, true, false, false, true, true, false, true, true, true, false, false, false] proof1 (by decide +kernel) (by decide +kernel)
      have proof3 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
        (e1 := 39436693226437409208) (e2 := 165409480146419331194073524) (r1 := 4663599497427448163776203618949745) (r2 := 2789885155900666001750450413917124)
        [true, true, false, false, true, false, true, false, true, true, false, false, false, true, true, false, true, true, false, true, false, false] proof2 (by decide +kernel) (by decide +kernel)
      have proof4 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
        (e1 := 165409480146419331194073524) (e2 := 21680551381751474578269604940544) (r1 := 2789885155900666001750450413917124) (r2 := 9984807731916934179358953285073557)
        [false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false] proof3 (by decide +kernel) (by decide +kernel)
      have hpow : (5 : ZMod 12336233736216589035035405211169537) ^ 21680551381751474578269604940544 = ((9984807731916934179358953285073557 : ℕ) : ZMod 12336233736216589035035405211169537) := by
        simpa using proof4
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (12336233736216589035035405211169537 - 1) / 31 = 397943023748922226936625974553856 by norm_num]
      have proof0 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
        (e1 := 0) (e2 := 2571646) (r1 := 1) (r2 := 1212843017748006211423586960906438)
        [true, false, false, true, true, true, false, false, true, true, true, true, false, true, false, true, true, true, true, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
        (e1 := 2571646) (e2 := 10786267271850) (r1 := 1212843017748006211423586960906438) (r2 := 4849359294261916410057213466226879)
        [true, false, false, false, false, true, false, false, false, true, false, false, true, false, true, false, true, false, true, false, true, false] proof0 (by decide +kernel) (by decide +kernel)
      have proof2 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
        (e1 := 10786267271850) (e2 := 45240883963392914999) (r1 := 4849359294261916410057213466226879) (r2 := 2066622876203936069850687953618677)
        [true, true, false, false, true, true, false, true, true, true, false, true, true, false, false, false, true, true, false, true, true, true] proof1 (by decide +kernel) (by decide +kernel)
      have proof3 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
        (e1 := 45240883963392914999) (e2 := 189754020571194756954491603) (r1 := 2066622876203936069850687953618677) (r2 := 3339061875693520923884885432924918)
        [true, false, false, true, true, false, true, false, false, false, true, false, true, false, true, true, false, true, false, false, true, true] proof2 (by decide +kernel) (by decide +kernel)
      have proof4 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
        (e1 := 189754020571194756954491603) (e2 := 397943023748922226936625974553856) (r1 := 3339061875693520923884885432924918) (r2 := 2359907472258380923908240572449535)
        [false, false, true, false, true, false, false, true, false, true, true, false, true, false, false, false, false, false, false, false, false] proof3 (by decide +kernel) (by decide +kernel)
      have hpow : (5 : ZMod 12336233736216589035035405211169537) ^ 397943023748922226936625974553856 = ((2359907472258380923908240572449535 : ℕ) : ZMod 12336233736216589035035405211169537) := by
        simpa using proof4
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (12336233736216589035035405211169537 - 1) / 3 = 4112077912072196345011801737056512 by norm_num]
      have proof0 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
        (e1 := 0) (e2 := 3321710) (r1 := 1) (r2 := 8727856754888567952316540203790500)
        [true, true, false, false, true, false, true, false, true, false, true, true, true, true, false, true, true, false, true, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
        (e1 := 3321710) (e2 := 13932261892807) (r1 := 8727856754888567952316540203790500) (r2 := 5638854182761665443183376096585370)
        [false, false, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, true, true] proof0 (by decide +kernel) (by decide +kernel)
      have proof2 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
        (e1 := 13932261892807) (e2 := 58436141786049181874) (r1 := 5638854182761665443183376096585370) (r2 := 11071138649002051963281588552057949)
        [false, true, false, false, true, false, false, true, true, true, true, false, false, false, true, false, true, true, false, false, true, false] proof1 (by decide +kernel) (by decide +kernel)
      have proof3 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
        (e1 := 58436141786049181874) (e2 := 245098943237793227732884987) (r1 := 11071138649002051963281588552057949) (r2 := 4823270202694713605326352366549818)
        [false, true, true, true, true, true, false, false, false, true, true, true, false, true, true, true, true, true, true, false, true, true] proof2 (by decide +kernel) (by decide +kernel)
      have proof4 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
        (e1 := 245098943237793227732884987) (e2 := 1028019478018049086252950434264128) (r1 := 4823270202694713605326352366549818) (r2 := 8281324774068758423897064301723130)
        [false, true, true, false, true, false, true, false, true, true, false, true, false, false, false, true, false, false, false, false, false, false] proof3 (by decide +kernel) (by decide +kernel)
      have proof5 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
        (e1 := 1028019478018049086252950434264128) (e2 := 4112077912072196345011801737056512) (r1 := 8281324774068758423897064301723130) (r2 := 9147127367104641653748682281135561)
        [false, false] proof4 (by decide +kernel) (by decide +kernel)
      have hpow : (5 : ZMod 12336233736216589035035405211169537) ^ 4112077912072196345011801737056512 = ((9147127367104641653748682281135561 : ℕ) : ZMod 12336233736216589035035405211169537) := by
        simpa using proof5
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (12336233736216589035035405211169537 - 1) / 2 = 6168116868108294517517702605584768 by norm_num]
    have proof0 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
      (e1 := 0) (e2 := 2491282) (r1 := 1) (r2 := 633248708890834743097383834730427)
      [true, false, false, true, true, false, false, false, false, false, false, false, true, true, true, false, false, true, false, false, true, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
      (e1 := 2491282) (e2 := 10449196419605) (r1 := 633248708890834743097383834730427) (r2 := 8325263686241245136751072730899092)
      [true, false, false, true, false, false, false, false, false, false, true, false, true, false, false, false, false, true, false, true, false, true] proof0 (by decide +kernel) (by decide +kernel)
    have proof2 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
      (e1 := 10449196419605) (e2 := 43827106339536886405) (r1 := 8325263686241245136751072730899092) (r2 := 7297429350998035962923509800347961)
      [false, true, true, true, false, true, true, true, false, true, true, false, true, false, true, false, false, false, false, true, false, true] proof1 (by decide +kernel) (by decide +kernel)
    have proof3 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
      (e1 := 43827106339536886405) (e2 := 183824207428344920799663740) (r1 := 7297429350998035962923509800347961) (r2 := 1167914870394247912204285144896522)
      [true, true, false, true, true, true, false, true, false, true, false, true, true, false, false, true, true, true, true, true, false, false] proof2 (by decide +kernel) (by decide +kernel)
    have proof4 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
      (e1 := 183824207428344920799663740) (e2 := 771014608513536814689712825698096) (r1 := 1167914870394247912204285144896522) (r2 := 6890606146368001260366647451719939)
      [true, false, false, true, false, false, false, false, false, false, false, true, true, true, false, false, true, true, false, false, false, false] proof3 (by decide +kernel) (by decide +kernel)
    have proof5 := zmod_pow_chunk (p := 12336233736216589035035405211169537) (a := 5)
      (e1 := 771014608513536814689712825698096) (e2 := 6168116868108294517517702605584768) (r1 := 6890606146368001260366647451719939) (r2 := 12336233736216589035035405211169536)
      [false, false, false] proof4 (by decide +kernel) (by decide +kernel)
    have hpow : (5 : ZMod 12336233736216589035035405211169537) ^ 6168116868108294517517702605584768 = ((12336233736216589035035405211169536 : ℕ) : ZMod 12336233736216589035035405211169537) := by
      simpa using proof5
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_274177 : Nat.Prime 274177 := by
  refine lucas_primality 274177 (5 : ZMod 274177) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 274177) (a := 5)
      (e1 := 0) (e2 := 274176) (r1 := 1) (r2 := 1)
      [true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 274177 - 1 = 2^8 * 3^2 * 7 * 17 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (274177 - 1) / 17 = 16128 by norm_num]
      have h1 := zmod_pow_chunk (p := 274177) (a := 5) (e1 := 0) (e2 := 16128) (r1 := 1) (r2 := 216812) [true, true, true, true, true, true, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (274177 - 1) / 7 = 39168 by norm_num]
      have h1 := zmod_pow_chunk (p := 274177) (a := 5) (e1 := 0) (e2 := 39168) (r1 := 1) (r2 := 2009) [true, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (274177 - 1) / 3 = 91392 by norm_num]
      have h1 := zmod_pow_chunk (p := 274177) (a := 5) (e1 := 0) (e2 := 91392) (r1 := 1) (r2 := 135453) [true, false, true, true, false, false, true, false, true, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (274177 - 1) / 2 = 137088 by norm_num]
    have h1 := zmod_pow_chunk (p := 274177) (a := 5) (e1 := 0) (e2 := 137088) (r1 := 1) (r2 := 274176) [true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    exact ne_one_of h1 (by decide +kernel)

private theorem prime_137089 : Nat.Prime 137089 := by
  refine lucas_primality 137089 (11 : ZMod 137089) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 137089) (a := 11)
      (e1 := 0) (e2 := 137088) (r1 := 1) (r2 := 1)
      [true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 137089 - 1 = 2^7 * 3^2 * 7 * 17 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (137089 - 1) / 17 = 8064 by norm_num]
      have h1 := zmod_pow_chunk (p := 137089) (a := 11) (e1 := 0) (e2 := 8064) (r1 := 1) (r2 := 27933) [true, true, true, true, true, true, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (137089 - 1) / 7 = 19584 by norm_num]
      have h1 := zmod_pow_chunk (p := 137089) (a := 11) (e1 := 0) (e2 := 19584) (r1 := 1) (r2 := 132501) [true, false, false, true, true, false, false, true, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (137089 - 1) / 3 = 45696 by norm_num]
      have h1 := zmod_pow_chunk (p := 137089) (a := 11) (e1 := 0) (e2 := 45696) (r1 := 1) (r2 := 96315) [true, false, true, true, false, false, true, false, true, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      exact ne_one_of h1 (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (137089 - 1) / 2 = 68544 by norm_num]
    have h1 := zmod_pow_chunk (p := 137089) (a := 11) (e1 := 0) (e2 := 68544) (r1 := 1) (r2 := 137088) [true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    exact ne_one_of h1 (by decide +kernel)

private theorem simple_factorization {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ n) (hnot : q ∉ S) :
    n.factorization q = 1 := by
  have hp := hq.factorization_pos_of_dvd hn hd
  have hlt : ¬ 2 ≤ n.factorization q :=
    fun h => hnot ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn).mpr h⟩)
  omega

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

/- The cofactor is only used as an integer congruent to 2 modulo 3.
Its prime factorization is not needed. -/
private def seedCofactor : ℕ := 969957499188798600717129978942623736188172070655950832162592549784719981235369758584952838974449532091384258019810063797480170406639759666032700981648527052479943140916967971710471338313256728238597749113733156483161435911027890970076252231021383793767227412047459740656846747842622071888391374509849750953482348320338755938103895649486525523767824470910367347328413967182178795314549517558949956939017685419500500363457779463964880541500831782702314786691670451485673529119258246953429911454971402038875199917791414040348170180182070947329

private theorem seed_identity : 2^1984 + 1 =
    (7937 * 274177 * 67280421310721 * 12336233736216589035035405211169537) * seedCofactor := by decide +kernel

private theorem count_five {S : Finset ℕ} {r s t b p : ℕ}
    (hr : r ∈ S) (hs : s ∈ S) (ht : t ∈ S) (hb : b ∈ S) (hp : p ∈ S)
    (hrs : r < s) (hst : s < t) (hrb : r < b) (hbs : b < s)
    (hpr : p ≠ r) (hps : p ≠ s) (hpt : p ≠ t) (hpb : p ≠ b) :
    5 ≤ S.card := by
  have hsout : s ∉ ({t} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hst.ne
  have hbout : b ∉ ({s,t} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hbs.ne, (hbs.trans hst).ne⟩
  have hrout : r ∉ ({b,s,t} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hrb.ne, hrs.ne, (hrs.trans hst).ne⟩
  have hpout : p ∉ ({r,b,s,t} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hpr,hpb,hps,hpt⟩
  have hsub : ({p,r,b,s,t} : Finset ℕ) ⊆ S :=
    Finset.insert_subset hp (Finset.insert_subset hr (Finset.insert_subset hb
      (Finset.insert_subset hs (Finset.singleton_subset_iff.mpr ht))))
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem hpout, Finset.card_insert_of_notMem hrout,
    Finset.card_insert_of_notMem hbout, Finset.card_insert_of_notMem hsout,
    Finset.card_singleton] at hcard

private theorem fifth_repeat {n b : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hmin : ∀ q ∈ S, 128 ≤ q) (h5 : 5 ∣ n)
    (hseed : 2^1984 + 1 ∣ 2^padicValNat 2 n + 1)
    (ha : 0 < padicValNat 2 n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (hr : 7937 ∈ S) (hlarge : 67280421310721 ∈ S)
    (hb : b ∈ S) (hbalt : b = 274177 ∨ b = 137089) : 5 ≤ S.card := by
  classical
  have h2 : 2 ∣ n := by
    apply Nat.dvd_of_factorization_pos
    rw [Nat.factorization_def n Nat.prime_two]
    exact ha.ne'
  have seed_member {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
      (hd : q ∣ 2^1984 + 1) : q ∣ n := by
    apply component_dvd hn Nat.prime_two h2 hq hq2
    rw [Nat.factorization_def n Nat.prime_two]
    exact hd.trans hseed
  have hQprime : Nat.Prime 12336233736216589035035405211169537 := prime_12336233736216589035035405211169537
  have hQn := seed_member hQprime (by decide)
    (by rw [seed_identity]; exact (dvd_mul_left 12336233736216589035035405211169537 _).trans (dvd_mul_right _ _))
  have hQ : 12336233736216589035035405211169537 ∈ S := by
    by_contra hQout
    have he := simple_factorization hn.2.ne' hS hQprime (by decide) hQn hQout
    have hsrc : 11 ∣ 12336233736216589035035405211169537 ^ n.factorization 12336233736216589035035405211169537 + 1 := by rw [he, pow_one]; decide
    have h11 := component_dvd hn hQprime hQn (q := 11) (by norm_num) (by decide) hsrc
    have hx := hsmall 11 (by norm_num) h11 (by decide)
    norm_num at hx
  obtain ⟨p, hp, hpd, hpmod⟩ := has_charge seedCofactor (by decide +kernel)
  have hp2 : p ≠ 2 := by
    intro h
    exact (by decide +kernel : ¬2 ∣ seedCofactor) (h ▸ hpd)
  have hp5 : p ≠ 5 := by
    intro h
    exact (by decide +kernel : ¬5 ∣ seedCofactor) (h ▸ hpd)
  have hpn := seed_member hp hp2 (by rw [seed_identity]; exact hpd.trans (dvd_mul_left _ _))
  have hpS := charge_repeats hn hS hmin h5 hp hp2 hp5 hpn hpmod
  have hpr : p ≠ 7937 := by
    intro h
    exact (by decide +kernel : ¬7937 ∣ seedCofactor) (h ▸ hpd)
  have hpl : p ≠ 67280421310721 := by
    intro h
    exact (by decide +kernel : ¬67280421310721 ∣ seedCofactor) (h ▸ hpd)
  have hpQ : p ≠ 12336233736216589035035405211169537 := by
    intro h
    exact (by decide : ¬ (12336233736216589035035405211169537 : ℕ) % 3 = 2) (h ▸ hpmod)
  have hbr : 7937 < b := hbalt.elim
    (fun h => h.symm ▸ (by decide : 7937 < (274177 : ℕ)))
    (fun h => h.symm ▸ (by decide : 7937 < (137089 : ℕ)))
  have hbl : b < 67280421310721 := hbalt.elim
    (fun h => h.symm ▸ (by decide : (274177 : ℕ) < 67280421310721))
    (fun h => h.symm ▸ (by decide : (137089 : ℕ) < 67280421310721))
  have hbmod : b % 3 = 1 := hbalt.elim
    (fun h => h.symm ▸ (by decide : (274177 : ℕ) % 3 = 1))
    (fun h => h.symm ▸ (by decide : (137089 : ℕ) % 3 = 1))
  have hpb : p ≠ b := by
    intro h
    have he : b % 3 = 2 := h ▸ hpmod
    exact (by decide : (1 : ℕ) ≠ 2) (hbmod.symm.trans he)
  exact count_five hr hlarge hQ hb hpS (by decide) (by decide) hbr hbl hpr hpl hpQ hpb

end FourRepeatSeed

open FourRepeatSeed in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H2_R2.H2 := by
  refine ⟨0, ?_⟩
  intro n t S ha hn hS hcard hr hcomp hlarge hmin _ _ hsmall hfactors
  have haPos : 0 < padicValNat 2 n := by rw [ha]; positivity
  have hseed : 2^1984 + 1 ∣ 2^padicValNat 2 n + 1 := by
    rw [ha]
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2.odd_mult (c := 1984) (m := 2*t+1) ⟨t, rfl⟩
  have hL : 67280421310721 ∈ S :=
    (hS _).mpr ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2.prime_67280421310721, by decide, hlarge⟩
  have h5 := hfactors.2.1
  have hfloor (q : ℕ) (hq : q ∈ S) := (hmin q hq).1
  obtain ⟨b, hB, hAlt⟩ : ∃ b ∈ S, b = 274177 ∨ b = 137089 := by
    rcases hcomp with h | h
    · exact ⟨274177, (hS _).mpr ⟨prime_274177, by decide, h⟩, Or.inl rfl⟩
    · exact ⟨137089, (hS _).mpr ⟨prime_137089, by decide, h⟩, Or.inr rfl⟩
  have hc := fifth_repeat hn hS hfloor h5 hseed haPos hsmall hr hL hB hAlt
  exact False.elim ((by decide : ¬ (5 : ℕ) ≤ 4) (hcard ▸ hc))
