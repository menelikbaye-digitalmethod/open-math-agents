import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1 of step
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.
Credit: @DPS0340

Partitions the base-2 supplier case r < 250100 (r in S, r | 2^a + 1, 16 | a, a % 64 != 32,
not 16384 | a) into four mutually disjoint subcases by the exact 2-adic valuation of a
(equivalently, the exact 2-adic valuation of orderOf (2 : ZMod r)), excluding all primes
r < 1899 and sharpening each branch with forced Fermat kernel primes and witness constraints:
  * H1 (v_2(a) = 4, a % 32 = 16): forces 32 | ord_r(2), not 64 | ord_r(2), not 3 | ord_r(2),
    not 7 | ord_r(2), a >= 80, not 3 | a, not 7 | a, 65537 in S, 16 | e(65537), e % 64 != 32,
    e % 128 != 64 (via {193, 449, 5, 17, 257, 1409, 641}).
  * H2 (v_2(a) = 6, a % 128 = 64): forces r % 128 = 1, 128 | ord_r(2), not 256 | ord_r(2),
    not 3 | ord_r(2), a >= 64, not 3 | a, 67280421310721 in S, (274177 in S or 137089 in S),
    2 <= S.card, 8 | e(67280421310721), e % 32 != 16, e % 128 != 64 (via {769, 13, 17, 449, 257}).
  * H3 (v_2(a) = 7, a % 256 = 128): forces r % 256 = 1, 256 | ord_r(2), not 512 | ord_r(2),
    a >= 128, 59649589127497217 in S, 16 | e(59649589127497217), e % 128 != 64, e % 256 != 128
    (via {17, 97, 113, 1409, 257}).
  * H4 (8 <= v_2(a) <= 13, 256 | a, not 16384 | a): forces r % 512 = 1, 512 | ord_r(2),
    not 32768 | ord_r(2), and 256 <= a.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1

namespace Erdos1052H3R2H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2 (direct_order_dvd)

-- Section 1. Fast modular exponentiation via List.foldl and component divisibility.

theorem zmod_pow_foldl {m b : ℕ} : ∀ (bits : List Bool) (acc e : ℕ),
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

theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := fun h' =>
  h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using h'))

theorem zmod_pow_chunk {p a e1 r1 e2 r2 : ℕ} (bits : List Bool)
    (h : (a : ZMod p) ^ e1 = (r1 : ZMod p))
    (he : bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) e1 = e2)
    (hr : bits.foldl (fun x bit => if bit then (x * x % p) * (a % p) % p else x * x % p) r1 = r2) :
    (a : ZMod p) ^ e2 = (r2 : ZMod p) := by
  have h' := zmod_pow_foldl (m := p) (b := a) bits r1 e1 h
  rwa [he, hr] at h'

theorem zmod_pow_one_bits {p a e : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) 0 = e)
    (hr : bits.foldl (fun x bit => if bit then (x * x % p) * (a % p) % p else x * x % p) 1 = 1) :
    (a : ZMod p) ^ e = 1 := by
  have h := zmod_pow_foldl (m := p) (b := a) bits 1 0 (by simp)
  rw [he, hr, Nat.cast_one] at h
  exact h

theorem zmod_pow_ne_one_bits {p a e : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) 0 = e)
    (hr : bits.foldl (fun x bit => if bit then (x * x % p) * (a % p) % p else x * x % p) 1 % p ≠ 1 % p) :
    (a : ZMod p) ^ e ≠ 1 := by
  have h := zmod_pow_foldl (m := p) (b := a) bits 1 0 (by simp)
  rw [he] at h
  rw [h]
  exact zmod_ne_one hr

theorem dvd_pow_add_one_bits {p b a : ℕ} (hp : 1 < p) (bits : List Bool)
    (he : bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) 0 = a)
    (hr : bits.foldl (fun x bit => if bit then (x * x % p) * (b % p) % p else x * x % p) 1 = p - 1) :
    p ∣ b ^ a + 1 := by
  have h := zmod_pow_foldl (m := p) (b := b) bits 1 0 (by simp)
  rw [he, hr] at h
  have h0 : ((b ^ a + 1 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, h]
    have h1 : ((p - 1 : ℕ) : ZMod p) + 1 = ((p : ℕ) : ZMod p) := by
      have : p - 1 + 1 = p := by omega
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) this
    rw [h1, ZMod.natCast_self]
  exact (ZMod.natCast_eq_zero_iff _ _).mp h0

theorem component_dvd {n b q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : b.Prime) (hbn : b ∣ n) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ b ^ n.factorization b + 1) : q ∣ n := by
  have hm : b ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hb, hbn, h.2.ne'⟩
  have ht : q ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
    exact (by simpa [Nat.add_comm] using hd : q ∣ 1 + b ^ n.factorization b).trans
      (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hm)
  exact (hq.dvd_mul.mp ht).resolve_left
    (fun hd2 => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2))

theorem lift_odd_dvd {b d e q : ℕ} (hr : e % (2 * d) = d) (hq : q ∣ b ^ d + 1) :
    q ∣ b ^ e + 1 := by
  have he : e = d * (2 * (e / (2 * d)) + 1) := by
    have hh := Nat.div_add_mod e (2 * d)
    rw [hr] at hh
    nlinarith only [hh]
  have ht := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1
    (n := 2 * (e / (2 * d)) + 1) ⟨_, rfl⟩
  rw [one_pow, ← pow_mul, ← he] at ht
  exact hq.trans ht

theorem mod_mul_two_pow {e k d : ℕ} (hk : ∃ r, k = 2 ^ r) (hm : e % (2 * k) = k)
    (hd_odd : d % 2 = 1) (hd : d ∣ e) : e % (2 * (k * d)) = k * d := by
  obtain ⟨r, rfl⟩ := hk
  obtain ⟨m, rfl⟩ := hd
  have hkp : 2 ^ r ∣ m := by
    have hdm : 2 ^ r ∣ d * m := by
      have h2 := Nat.div_add_mod (d * m) (2 * 2 ^ r)
      rw [hm] at h2
      exact ⟨2 * ((d * m) / (2 * 2 ^ r)) + 1, by linarith⟩
    have hcop : Nat.Coprime (2 ^ r) d :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left r
    exact hcop.dvd_of_dvd_mul_left hdm
  obtain ⟨t, rfl⟩ := hkp
  have htodd : t % 2 = 1 := by
    by_contra hte
    have ht2 : 2 ∣ t := by omega
    obtain ⟨u, rfl⟩ := ht2
    have hrew : d * (2 ^ r * (2 * u)) = 2 * 2 ^ r * (d * u) := by ring
    rw [hrew, Nat.mul_mod_right] at hm
    have : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
    omega
  obtain ⟨u, rfl⟩ : ∃ u, t = 2 * u + 1 := ⟨t / 2, by omega⟩
  have hrew : d * (2 ^ r * (2 * u + 1)) = 2 * (2 ^ r * d) * u + 2 ^ r * d := by ring
  rw [hrew, Nat.mul_add_mod]
  have hpos : 0 < 2 ^ r * d := Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (by omega)
  exact Nat.mod_eq_of_lt (by omega)

-- Section 2. Lucas primality certificates for Fermat factors.

theorem prime_65537 : Nat.Prime 65537 := by
  refine lucas_primality 65537 (3 : ZMod 65537) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_one_bits (p := 65537) (a := 3) (e := 65536)
      [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
      (by decide) (by decide)
  · have e : 65537 - 1 = 2 ^ 16 := by norm_num
    rw [e] at hd
    rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)]
    exact zmod_pow_ne_one_bits (p := 65537) (a := 3) (e := 32768)
      [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
      (by decide) (by decide)

theorem prime_137089 : Nat.Prime 137089 := by
  refine lucas_primality 137089 (11 : ZMod 137089) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_one_bits (p := 137089) (a := 11) (e := 137088)
      [true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false]
      (by decide) (by decide)
  · have e : 137089 - 1 = 2 ^ 7 * (3 ^ 2 * (7 * 17)) := by norm_num
    rw [e] at hd
    rcases hq.dvd_mul.mp hd with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)]
      exact zmod_pow_ne_one_bits (p := 137089) (a := 11) (e := 68544)
        [true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false]
        (by decide) (by decide)
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2)]
        exact zmod_pow_ne_one_bits (p := 137089) (a := 11) (e := 45696)
          [true, false, true, true, false, false, true, false, true, false, false, false, false, false, false, false]
          (by decide) (by decide)
      · rcases hq.dvd_mul.mp h2 with h3 | h3
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3]
          exact zmod_pow_ne_one_bits (p := 137089) (a := 11) (e := 19584)
            [true, false, false, true, true, false, false, true, false, false, false, false, false, false, false]
            (by decide) (by decide)
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3]
          exact zmod_pow_ne_one_bits (p := 137089) (a := 11) (e := 8064)
            [true, true, true, true, true, true, false, false, false, false, false, false, false]
            (by decide) (by decide)

theorem prime_274177 : Nat.Prime 274177 := by
  refine lucas_primality 274177 (5 : ZMod 274177) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_one_bits (p := 274177) (a := 5) (e := 274176)
      [true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false]
      (by decide) (by decide)
  · have e : 274177 - 1 = 2 ^ 8 * (3 ^ 2 * (7 * 17)) := by norm_num
    rw [e] at hd
    rcases hq.dvd_mul.mp hd with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)]
      exact zmod_pow_ne_one_bits (p := 274177) (a := 5) (e := 137088)
        [true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false]
        (by decide) (by decide)
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2)]
        exact zmod_pow_ne_one_bits (p := 274177) (a := 5) (e := 91392)
          [true, false, true, true, false, false, true, false, true, false, false, false, false, false, false, false, false]
          (by decide) (by decide)
      · rcases hq.dvd_mul.mp h2 with h3 | h3
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3]
          exact zmod_pow_ne_one_bits (p := 274177) (a := 5) (e := 39168)
            [true, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false]
            (by decide) (by decide)
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3]
          exact zmod_pow_ne_one_bits (p := 274177) (a := 5) (e := 16128)
            [true, true, true, true, true, true, false, false, false, false, false, false, false, false]
            (by decide) (by decide)

theorem prime_166571 : Nat.Prime 166571 := by
  refine lucas_primality 166571 (2 : ZMod 166571) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_one_bits (p := 166571) (a := 2) (e := 166570)
      [true, false, true, false, false, false, true, false, true, false, true, false, true, false, true, false, true, false]
      (by decide) (by decide)
  · have e : 166571 - 1 = 2 * (5 * 16657) := by norm_num
    rw [e] at hd
    rcases hq.dvd_mul.mp hd with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h1]
      exact zmod_pow_ne_one_bits (p := 166571) (a := 2) (e := 83285)
        [true, false, true, false, false, false, true, false, true, false, true, false, true, false, true, false, true]
        (by decide) (by decide)
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2]
        exact zmod_pow_ne_one_bits (p := 166571) (a := 2) (e := 33314)
          [true, false, false, false, false, false, true, false, false, false, true, false, false, false, true, false]
          (by decide) (by decide)
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2]
        exact zmod_pow_ne_one_bits (p := 166571) (a := 2) (e := 10)
          [true, false, true, false] (by decide) (by decide)

theorem prime_2998279 : Nat.Prime 2998279 := by
  refine lucas_primality 2998279 (3 : ZMod 2998279) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_one_bits (p := 2998279) (a := 3) (e := 2998278)
      [true, false, true, true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, true, true, false]
      (by decide) (by decide)
  · have e : 2998279 - 1 = 2 * (3 ^ 2 * 166571) := by norm_num
    rw [e] at hd
    rcases hq.dvd_mul.mp hd with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h1]
      exact zmod_pow_ne_one_bits (p := 2998279) (a := 3) (e := 1499139)
        [true, false, true, true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, true, true]
        (by decide) (by decide)
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2)]
        exact zmod_pow_ne_one_bits (p := 2998279) (a := 3) (e := 999426)
          [true, true, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false]
          (by decide) (by decide)
      · rw [(Nat.prime_dvd_prime_iff_eq hq prime_166571).mp h2]
        exact zmod_pow_ne_one_bits (p := 2998279) (a := 3) (e := 18)
          [true, false, false, true, false] (by decide) (by decide)

theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_one_bits (p := 67280421310721) (a := 3) (e := 67280421310720)
      [true, true, true, true, false, true, false, false, true, true, false, false, false, false, true, true, true, true, false, false, false, true, true, false, false, true, true, true, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false]
      (by decide) (by decide)
  · have e : 67280421310721 - 1 = 2 ^ 8 * (5 * (47 * (373 * 2998279))) := by norm_num
    rw [e] at hd
    rcases hq.dvd_mul.mp hd with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)]
      exact zmod_pow_ne_one_bits (p := 67280421310721) (a := 3) (e := 33640210655360)
        [true, true, true, true, false, true, false, false, true, true, false, false, false, false, true, true, true, true, false, false, false, true, true, false, false, true, true, true, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false]
        (by decide) (by decide)
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2]
        exact zmod_pow_ne_one_bits (p := 67280421310721) (a := 3) (e := 13456084262144)
          [true, true, false, false, false, false, true, true, true, true, false, false, true, true, true, true, true, true, false, true, false, false, false, true, true, true, true, true, false, true, false, true, true, true, false, true, false, false, false, false, false, false, false, false]
          (by decide) (by decide)
      · rcases hq.dvd_mul.mp h2 with h3 | h3
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3]
          exact zmod_pow_ne_one_bits (p := 67280421310721) (a := 3) (e := 1431498325760)
            [true, false, true, false, false, true, true, false, true, false, true, false, false, true, false, true, true, true, true, true, true, false, false, true, false, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false]
            (by decide) (by decide)
        · rcases hq.dvd_mul.mp h3 with h4 | h4
          · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h4]
            exact zmod_pow_ne_one_bits (p := 67280421310721) (a := 3) (e := 180376464640)
              [true, false, true, false, false, true, true, true, true, true, true, true, true, true, false, true, false, false, false, true, true, false, false, true, true, false, true, true, false, true, false, false, false, false, false, false, false, false]
              (by decide) (by decide)
          · rw [(Nat.prime_dvd_prime_iff_eq hq prime_2998279).mp h4]
            exact zmod_pow_ne_one_bits (p := 67280421310721) (a := 3) (e := 22439680)
              [true, false, true, false, true, false, true, true, false, false, true, true, false, false, true, true, true, false, false, false, false, false, false, false, false]
              (by decide) (by decide)

theorem prime_1896229 : Nat.Prime 1896229 := by
  refine lucas_primality 1896229 (2 : ZMod 1896229) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_one_bits (p := 1896229) (a := 2) (e := 1896228)
      [true, true, true, false, false, true, true, true, false, true, true, true, true, false, false, true, false, false, true, false, false]
      (by decide) (by decide)
  · have e : 1896229 - 1 = 2 ^ 2 * (3 ^ 2 * 52673) := by norm_num
    rw [e] at hd
    rcases hq.dvd_mul.mp hd with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)]
      exact zmod_pow_ne_one_bits (p := 1896229) (a := 2) (e := 948114)
        [true, true, true, false, false, true, true, true, false, true, true, true, true, false, false, true, false, false, true, false]
        (by decide) (by decide)
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2)]
        exact zmod_pow_ne_one_bits (p := 1896229) (a := 2) (e := 632076)
          [true, false, false, true, true, false, true, false, false, true, false, true, false, false, false, false, true, true, false, false]
          (by decide) (by decide)
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2]
        exact zmod_pow_ne_one_bits (p := 1896229) (a := 2) (e := 36)
          [true, false, false, true, false, false] (by decide) (by decide)

theorem prime_18533742247 : Nat.Prime 18533742247 := by
  refine lucas_primality 18533742247 (6 : ZMod 18533742247) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_one_bits (p := 18533742247) (a := 6) (e := 18533742246)
      [true, false, false, false, true, false, true, false, false, false, false, true, false, true, true, false, false, true, false, false, true, true, true, false, true, true, false, true, false, true, false, false, true, true, false]
      (by decide) (by decide)
  · have e : 18533742247 - 1 = 2 * (3 ^ 3 * (181 * 1896229)) := by norm_num
    rw [e] at hd
    rcases hq.dvd_mul.mp hd with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h1]
      exact zmod_pow_ne_one_bits (p := 18533742247) (a := 6) (e := 9266871123)
        [true, false, false, false, true, false, true, false, false, false, false, true, false, true, true, false, false, true, false, false, true, true, true, false, true, true, false, true, false, true, false, false, true, true]
        (by decide) (by decide)
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2)]
        exact zmod_pow_ne_one_bits (p := 18533742247) (a := 6) (e := 6177914082)
          [true, false, true, true, true, false, false, false, false, false, false, true, true, true, false, true, true, false, true, true, true, true, true, false, false, true, true, true, false, false, false, true, false]
          (by decide) (by decide)
      · rcases hq.dvd_mul.mp h2 with h3 | h3
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3]
          exact zmod_pow_ne_one_bits (p := 18533742247) (a := 6) (e := 102396366)
            [true, true, false, false, false, false, true, true, false, true, false, false, true, true, true, false, false, false, true, true, true, false, false, true, true, true, false]
            (by decide) (by decide)
        · rw [(Nat.prime_dvd_prime_iff_eq hq prime_1896229).mp h3]
          exact zmod_pow_ne_one_bits (p := 18533742247) (a := 6) (e := 9774)
            [true, false, false, true, true, false, false, false, true, false, true, true, true, false]
            (by decide) (by decide)

theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  refine lucas_primality 116503103764643 (2 : ZMod 116503103764643) ?_ (fun q hq hd => ?_)
  · have h1 := zmod_pow_chunk (p := 116503103764643) (a := 2) (e1 := 0) (r1 := 1)
      (e2 := 13888252) (r2 := 16411613642432)
      [true, true, false, true, false, false, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, false, false]
      (by simp) (by decide) (by decide)
    have h2 := zmod_pow_chunk (p := 116503103764643) (a := 2) (e1 := 13888252) (r1 := 16411613642432)
      (e2 := 116503103764642) (r2 := 1)
      [false, false, true, true, true, false, true, false, true, true, true, true, false, false, false, true, false, true, false, false, false, true, false]
      h1 (by decide) (by decide)
    simpa using h2
  · have e : 116503103764643 - 1 = 2 * (7 * (449 * 18533742247)) := by norm_num
    rw [e] at hd
    rcases hq.dvd_mul.mp hd with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h1]
      have c1 := zmod_pow_chunk (p := 116503103764643) (a := 2) (e1 := 0) (r1 := 1)
        (e2 := 13888252) (r2 := 16411613642432)
        [true, true, false, true, false, false, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, false, false]
        (by simp) (by decide) (by decide)
      have c2 := zmod_pow_chunk (p := 116503103764643) (a := 2) (e1 := 13888252) (r1 := 16411613642432)
        (e2 := 58251551882321) (r2 := 116503103764642)
        [false, false, true, true, true, false, true, false, true, true, true, true, false, false, false, true, false, true, false, false, false, true]
        c1 (by decide) (by decide)
      have c2' : (2 : ZMod 116503103764643) ^ 58251551882321 =
          ((116503103764642 : ℕ) : ZMod 116503103764643) := by simpa using c2
      rw [show (116503103764643 - 1) / 2 = 58251551882321 by norm_num, c2']
      exact zmod_ne_one (by decide)
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2]
        exact zmod_pow_ne_one_bits (p := 116503103764643) (a := 2) (e := 16643300537806)
          [true, true, true, true, false, false, true, false, false, false, true, true, false, false, false, true, false, false, true, false, false, false, false, false, false, true, false, false, false, false, true, true, false, true, false, true, true, true, false, false, true, true, true, false]
          (by decide) (by decide)
      · rcases hq.dvd_mul.mp h2 with h3 | h3
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3]
          exact zmod_pow_ne_one_bits (p := 116503103764643) (a := 2) (e := 259472391458)
            [true, true, true, true, false, false, false, true, true, false, true, false, false, true, true, true, false, false, false, false, true, false, false, true, true, true, true, true, false, true, false, false, true, false, false, false, true, false]
            (by decide) (by decide)
        · rw [(Nat.prime_dvd_prime_iff_eq hq prime_18533742247).mp h3]
          exact zmod_pow_ne_one_bits (p := 116503103764643) (a := 2) (e := 6286)
            [true, true, false, false, false, true, false, false, false, true, true, true, false]
            (by decide) (by decide)

theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  refine lucas_primality 59649589127497217 (3 : ZMod 59649589127497217) ?_ (fun q hq hd => ?_)
  · have h1 := zmod_pow_chunk (p := 59649589127497217) (a := 3) (e1 := 0) (r1 := 1)
      (e2 := 13888252) (r2 := 21919958264423869)
      [true, true, false, true, false, false, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, false, false]
      (by simp) (by decide) (by decide)
    have h2 := zmod_pow_chunk (p := 59649589127497217) (a := 3) (e1 := 13888252) (r1 := 21919958264423869)
      (e2 := 233006207529286) (r2 := 50859412829970502)
      [false, false, true, true, true, false, true, false, true, true, true, true, false, false, false, true, false, true, false, false, false, true, true, false]
      h1 (by decide) (by decide)
    have h3 := zmod_pow_chunk (p := 59649589127497217) (a := 3) (e1 := 233006207529286) (r1 := 50859412829970502)
      (e2 := 59649589127497216) (r2 := 1)
      [false, false, false, false, false, false, false, false]
      h2 (by decide) (by decide)
    simpa using h3
  · have e : 59649589127497217 - 1 = 2 ^ 9 * 116503103764643 := by norm_num
    rw [e] at hd
    rcases hq.dvd_mul.mp hd with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)]
      have c1 := zmod_pow_chunk (p := 59649589127497217) (a := 3) (e1 := 0) (r1 := 1)
        (e2 := 13888252) (r2 := 21919958264423869)
        [true, true, false, true, false, false, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, false, false]
        (by simp) (by decide) (by decide)
      have c2 := zmod_pow_chunk (p := 59649589127497217) (a := 3) (e1 := 13888252) (r1 := 21919958264423869)
        (e2 := 233006207529286) (r2 := 50859412829970502)
        [false, false, true, true, true, false, true, false, true, true, true, true, false, false, false, true, false, true, false, false, false, true, true, false]
        c1 (by decide) (by decide)
      have c3 := zmod_pow_chunk (p := 59649589127497217) (a := 3) (e1 := 233006207529286) (r1 := 50859412829970502)
        (e2 := 29824794563748608) (r2 := 59649589127497216)
        [false, false, false, false, false, false, false]
        c2 (by decide) (by decide)
      have c3' : (3 : ZMod 59649589127497217) ^ 29824794563748608 =
          ((59649589127497216 : ℕ) : ZMod 59649589127497217) := by simpa using c3
      rw [show (59649589127497217 - 1) / 2 = 29824794563748608 by norm_num, c3']
      exact zmod_ne_one (by decide)
    · rw [(Nat.prime_dvd_prime_iff_eq hq prime_116503103764643).mp h1]
      exact zmod_pow_ne_one_bits (p := 59649589127497217) (a := 3) (e := 512)
        [true, false, false, false, false, false, false, false, false, false]
        (by decide) (by decide)

-- Section 3. Order, valuation, and witness-exclusion structural lemmas.

theorem orderOf_two_bounds {r a t u : ℕ} (hrp : r.Prime) (hgt : 2 < r)
    (hu : Odd u) (ha : a = 2 ^ t * u) (hd : r ∣ 2 ^ a + 1) :
    2 ^ (t + 1) ∣ orderOf (2 : ZMod r) ∧ ¬ 2 ^ (t + 2) ∣ orderOf (2 : ZMod r) ∧
    (∀ d : ℕ, d % 2 = 1 → ¬ d ∣ a → ¬ d ∣ orderOf (2 : ZMod r)) := by
  let _ : Fact r.Prime := ⟨hrp⟩
  have hneg : (2 : ZMod r) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hne : (-1 : ZMod r) ≠ 1 := by
    intro h1
    have h2 : ((2 : ℕ) : ZMod r) = 0 := by
      have : (2 : ZMod r) = 0 := by linear_combination -h1
      exact_mod_cast this
    have h3 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 r).mp h2)
    omega
  have h2a : (2 : ZMod r) ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, hneg]; norm_num
  have hord_dvd : orderOf (2 : ZMod r) ∣ 2 * a := orderOf_dvd_of_pow_eq_one h2a
  have hord_ndvd : ¬ orderOf (2 : ZMod r) ∣ a := fun hda => by
    have h1 : (2 : ZMod r) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp hda
    exact hne (hneg.symm.trans h1)
  have h2a_eq : 2 * a = 2 ^ (t + 1) * u := by rw [ha, pow_succ']; ring
  have h2t1 : 2 ^ (t + 1) ∣ orderOf (2 : ZMod r) := by
    obtain ⟨d1, d2, hd1, hd2, hmul⟩ := Nat.dvd_mul.mp (h2a_eq ▸ hord_dvd)
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd1
    by_cases hieq : i = t + 1
    · subst hieq; exact ⟨d2, hmul.symm⟩
    · have hilt : i ≤ t := by omega
      have : orderOf (2 : ZMod r) ∣ a := by
        rw [← hmul, ha]; exact mul_dvd_mul (Nat.pow_dvd_pow 2 hilt) hd2
      exact absurd this hord_ndvd
  have hnot2t2 : ¬ 2 ^ (t + 2) ∣ orderOf (2 : ZMod r) := by
    intro h2t2
    have hdiv : 2 ^ (t + 2) ∣ 2 ^ (t + 1) * u := h2a_eq ▸ h2t2.trans hord_dvd
    rw [show 2 ^ (t + 2) = 2 ^ (t + 1) * 2 by rw [pow_succ]] at hdiv
    have h2u : 2 ∣ u := (Nat.mul_dvd_mul_iff_left (by positivity)).mp hdiv
    obtain ⟨v, rfl⟩ := hu; omega
  refine ⟨h2t1, hnot2t2, fun d hdodd hnda hdord => hnda ?_⟩
  have hd2a : d ∣ 2 * a := hdord.trans hord_dvd
  have hcopd : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  exact hcopd.dvd_of_dvd_mul_left hd2a

theorem r_ge_1899 {n r : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hr : r ∈ S) (h32 : r % 32 = 1) : 1899 ≤ r := by
  by_contra hlt
  have hlt' : r < 1899 := Nat.lt_of_not_le hlt
  obtain ⟨hrp, _, hrsq⟩ := (hS r).mp hr
  have hrn : r ∣ n := dvd_trans (dvd_pow_self r (by decide)) hrsq
  rcases hq r hrp hrn hlt' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at h32

theorem not_mod_of_witness {n b d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : b.Prime) (hbn : b ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqlt : q < 1899)
    (hqnot : q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 19 ∧ q ≠ 31 ∧ q ≠ 223 ∧ q ≠ 991 ∧ q ≠ 1783)
    (hall : ∀ p : ℕ, p.Prime → p ∣ n → p < 1899 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 991 ∨ p = 1783)
    (hdvd : q ∣ b ^ d + 1) : n.factorization b % (2 * d) ≠ d := by
  intro hrm
  have hqn := component_dvd h hb hbn hq hq2 (lift_odd_dvd hrm hdvd)
  rcases hall q hq hqn hqlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all

theorem not_dvd_of_witness {n b k d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : b.Prime) (hbn : b ∣ n) (hk : ∃ r, k = 2 ^ r)
    (hmod : n.factorization b % (2 * k) = k) (hd_odd : d % 2 = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqlt : q < 1899)
    (hqnot : q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 19 ∧ q ≠ 31 ∧ q ≠ 223 ∧ q ≠ 991 ∧ q ≠ 1783)
    (hall : ∀ p : ℕ, p.Prime → p ∣ n → p < 1899 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 991 ∨ p = 1783)
    (hdvd : q ∣ b ^ (k * d) + 1) : ¬ d ∣ n.factorization b := fun hd =>
  not_mod_of_witness h hb hbn hq hq2 hqlt hqnot hall hdvd (mod_mul_two_pow hk hmod hd_odd hd)

theorem not_mod_five {n b d : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h128 : ∀ z ∈ S, 128 ≤ z) (h19 : 19 ∣ n)
    (hb : b.Prime) (hbn : b ∣ n) (hb19 : b ≠ 19)
    (hdvd : 5 ∣ b ^ d + 1) : n.factorization b % (2 * d) ≠ d := by
  intro hrm
  have h5b : 5 ∣ 1 + b ^ n.factorization b := by
    rw [Nat.add_comm]; exact lift_odd_dvd hrm hdvd
  have h19p : Nat.Prime 19 := by norm_num
  have h19ns : ¬ 19 ^ 2 ∣ n := fun hsq =>
    Nat.not_le.mpr (by decide : 19 < 128) (h128 19 ((hS 19).mpr ⟨h19p, by decide, hsq⟩))
  have h19e : n.factorization 19 = 1 := by
    have hge1 : 1 ≤ n.factorization 19 :=
      (h19p.pow_dvd_iff_le_factorization h.2.ne').mp (by simpa using h19)
    have hlt2 : ¬ 2 ≤ n.factorization 19 := fun h2 =>
      h19ns ((h19p.pow_dvd_iff_le_factorization h.2.ne').mpr h2)
    omega
  have h519 : 5 ∣ 1 + 19 ^ n.factorization 19 := by rw [h19e]; norm_num
  have hsub : ({19, b} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨h19p, h19, h.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨hb, hbn, h.2.ne'⟩
  have hprod_dvd : ∏ p ∈ ({19, b} : Finset ℕ), (1 + p ^ n.factorization p) ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hsub
  rw [Finset.prod_pair hb19.symm] at hprod_dvd
  have h25 : 5 ^ 2 ∣ 2 * n := by
    rw [pow_two]; exact (mul_dvd_mul h519 h5b).trans hprod_dvd
  have h5sq : 5 ^ 2 ∣ n := (by decide : Nat.Coprime (5 ^ 2) 2).dvd_of_dvd_mul_left h25
  exact Nat.not_le.mpr (by decide : 5 < 128) (h128 5 ((hS 5).mpr ⟨by norm_num, by decide, h5sq⟩))

theorem eight_of_even_mod {e : ℕ} (hev : Even e) (h4 : e % 4 ≠ 2) (h8 : e % 8 ≠ 4) : 8 ∣ e := by
  obtain ⟨k, rfl⟩ := hev; omega

theorem sixteen_of_even_mod {e : ℕ} (hev : Even e) (h4 : e % 4 ≠ 2) (h8 : e % 8 ≠ 4)
    (h16 : e % 16 ≠ 8) : 16 ∣ e := by
  obtain ⟨k, rfl⟩ := hev; omega

theorem val2_decomp {a : ℕ} (h16 : 16 ∣ a) (h64 : a % 64 ≠ 32) (h48 : 48 ≤ a)
    (h16384 : ¬ 16384 ∣ a) :
    ∃ t u : ℕ, (t = 4 ∨ t = 6 ∨ t = 7 ∨ (8 ≤ t ∧ t ≤ 13)) ∧ Odd u ∧ a = 2 ^ t * u := by
  have ha0 : a ≠ 0 := by omega
  let t := padicValNat 2 a
  have hpow : 2 ^ t ∣ a := pow_padicValNat_dvd
  obtain ⟨u, hu⟩ := hpow
  have hu_odd : Odd u := by
    by_contra hne
    have h2u : 2 ∣ u := by
      rcases Nat.even_or_odd u with he | ho
      · exact he.two_dvd
      · exact absurd ho hne
    obtain ⟨v, rfl⟩ := h2u
    have hsucc : 2 ^ (t + 1) ∣ a := ⟨v, by rw [hu, pow_succ]; ring⟩
    have hle : t + 1 ≤ t := (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mp hsucc |> fun h => by
      rwa [Nat.factorization_def a Nat.prime_two] at h
    omega
  have ht4 : 4 ≤ t := by
    have : 2 ^ 4 ∣ a := h16
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mp this
    rwa [Nat.factorization_def a Nat.prime_two] at hle
  have ht5 : t ≠ 5 := by
    intro h5
    have ha5 : a = 2 ^ 5 * u := by rw [← h5]; exact hu
    obtain ⟨v, rfl⟩ := hu_odd
    have : a = 64 * v + 32 := by rw [ha5]; ring
    rw [this, Nat.mul_add_mod] at h64
    exact h64 rfl
  have ht13 : t ≤ 13 := by
    by_contra h14
    have hge14 : 14 ≤ t := by omega
    have : 16384 ∣ a := (show (16384 : ℕ) = 2 ^ 14 by decide) ▸
      dvd_trans (Nat.pow_dvd_pow 2 hge14) ⟨u, hu⟩
    exact h16384 this
  refine ⟨t, u, ?_, hu_odd, hu⟩
  omega

theorem a_ge_80 {a : ℕ} (h48 : 48 ≤ a) (h32 : a % 32 = 16) (hn3 : ¬ 3 ∣ a) : 80 ≤ a := by
  omega

theorem le_of_pow_mul_odd {a t u : ℕ} (hu : Odd u) (ha : a = 2 ^ t * u) : 2 ^ t ≤ a := by
  obtain ⟨v, rfl⟩ := hu
  have h1 : 1 ≤ 2 * v + 1 := by omega
  have h2 := Nat.mul_le_mul_left (2 ^ t) h1
  rw [mul_one, ← ha] at h2
  exact h2

theorem mod_of_pow_mul_odd {a t u : ℕ} (hu : Odd u) (ha : a = 2 ^ t * u) :
    a % (2 * 2 ^ t) = 2 ^ t := by
  obtain ⟨v, rfl⟩ := hu
  have hrew : a = (2 * 2 ^ t) * v + 2 ^ t := by rw [ha]; ring
  rw [hrew, Nat.mul_add_mod]
  have hpos : 0 < 2 ^ t := by positivity
  exact Nat.mod_eq_of_lt (by omega)

theorem t4_facts {n r u : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h128 : ∀ z ∈ S, 128 ≤ z) (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h48 : 48 ≤ padicValNat 2 n)
    (hpar : ∀ z ∈ S, z % 3 = 2 → Even (n.factorization z))
    (hall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hrp : r.Prime) (hrgt : 2 < r) (hrbase : r ∣ 2 ^ padicValNat 2 n + 1)
    (hodd : Odd u) (ha : padicValNat 2 n = 2 ^ 4 * u) :
    padicValNat 2 n % 32 = 16 ∧ 80 ≤ padicValNat 2 n ∧
    65537 ∈ S ∧ 16 ∣ n.factorization 65537 ∧
    n.factorization 65537 % 64 ≠ 32 ∧ n.factorization 65537 % 128 ≠ 64 ∧
    ¬ 3 ∣ padicValNat 2 n ∧ ¬ 7 ∣ padicValNat 2 n ∧
    32 ∣ orderOf (2 : ZMod r) ∧ ¬ 64 ∣ orderOf (2 : ZMod r) ∧
    ¬ 3 ∣ orderOf (2 : ZMod r) ∧ ¬ 7 ∣ orderOf (2 : ZMod r) := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide) h48)
  have hmod32 : padicValNat 2 n % 32 = 16 := mod_of_pow_mul_odd hodd ha
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 h hS h2
  obtain ⟨-, S5, S2, -, -, -, -, -⟩ := facts hP hK E
  have m5 : 5 ∈ P := (hmem 5).mpr ⟨by norm_num, by decide, h5,
    fun hx => Nat.not_le.mpr (by decide) (h128 5 hx)⟩
  have h65S : 65537 ∈ S := by
    by_contra hN
    have h16pow : 2 ^ 16 + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
      have h1 := hodd.nat_add_dvd_pow_add_pow (2 ^ 16) 1
      rw [one_pow, ← pow_mul] at h1
      rwa [ha, show (2 : ℕ) ^ 4 = 16 by decide]
    have hd : 65537 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_trans (show 65537 ∣ 2 ^ 16 + 1 by decide) h16pow
    have hp := S5 65537 prime_65537 (by decide) hN hd
    have h3eq := S2 3 (by norm_num) (by decide)
      (fun hx => Nat.not_le.mpr (by decide) (h128 3 hx)) 65537 hp 5 m5
      (⟨21846, by decide⟩ : 3 ∣ 65537 + 1) (by decide)
    exact absurd h3eq (by decide)
  have h65even : Even (n.factorization 65537) := hpar 65537 h65S (by decide)
  have h65n : 65537 ∣ n :=
    dvd_trans (dvd_pow_self 65537 (by decide)) ((hS 65537).mp h65S).2.2
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hmod2 : n.factorization 2 % (2 * 16) = 16 := by rw [hf2]; exact hmod32
  have hn3 : ¬ 3 ∣ padicValNat 2 n := by
    rw [← hf2]
    exact not_dvd_of_witness h Nat.prime_two h2 ⟨4, rfl⟩ hmod2 (by decide)
      (by norm_num : Nat.Prime 193) (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 193) (b := 2) (a := 16 * 3) (by decide)
        [true, true, false, false, false, false] (by decide) (by decide))
  have hn7 : ¬ 7 ∣ padicValNat 2 n := by
    rw [← hf2]
    exact not_dvd_of_witness h Nat.prime_two h2 ⟨4, rfl⟩ hmod2 (by decide)
      (by norm_num : Nat.Prime 449) (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 449) (b := 2) (a := 16 * 7) (by decide)
        [true, true, true, false, false, false, false] (by decide) (by decide))
  have hne4 : n.factorization 65537 % 4 ≠ 2 :=
    not_mod_five (d := 2) h hS h128 h19 prime_65537 h65n (by decide)
      ⟨859019674, by norm_num⟩
  have hne8 : n.factorization 65537 % 8 ≠ 4 :=
    not_mod_of_witness (d := 4) h prime_65537 h65n (by norm_num : Nat.Prime 17)
      (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 17) (b := 65537) (a := 4) (by decide)
        [true, false, false] (by decide) (by decide))
  have hne16 : n.factorization 65537 % 16 ≠ 8 :=
    not_mod_of_witness (d := 8) h prime_65537 h65n (by norm_num : Nat.Prime 257)
      (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 257) (b := 65537) (a := 8) (by decide)
        [true, false, false, false] (by decide) (by decide))
  have hne64 : n.factorization 65537 % 64 ≠ 32 :=
    not_mod_of_witness (d := 32) h prime_65537 h65n (by norm_num : Nat.Prime 1409)
      (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 1409) (b := 65537) (a := 32) (by decide)
        [true, false, false, false, false, false] (by decide) (by decide))
  have hne128 : n.factorization 65537 % 128 ≠ 64 :=
    not_mod_of_witness (d := 64) h prime_65537 h65n (by norm_num : Nat.Prime 641)
      (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 641) (b := 65537) (a := 64) (by decide)
        [true, false, false, false, false, false, false] (by decide) (by decide))
  obtain ⟨hord32, hord64, hord_odd⟩ := orderOf_two_bounds hrp hrgt hodd ha hrbase
  exact ⟨hmod32, a_ge_80 h48 hmod32 hn3, h65S,
    sixteen_of_even_mod h65even hne4 hne8 hne16, hne64, hne128, hn3, hn7,
    hord32, hord64, hord_odd 3 (by decide) hn3, hord_odd 7 (by decide) hn7⟩

theorem t6_facts {n r u : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h128 : ∀ z ∈ S, 128 ≤ z) (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h48 : 48 ≤ padicValNat 2 n)
    (hpar : ∀ z ∈ S, z % 3 = 2 → Even (n.factorization z))
    (hall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hrp : r.Prime) (hrgt : 2 < r) (hrbase : r ∣ 2 ^ padicValNat 2 n + 1)
    (hodd : Odd u) (ha : padicValNat 2 n = 2 ^ 6 * u) :
    r % 128 = 1 ∧ padicValNat 2 n % 128 = 64 ∧ 64 ≤ padicValNat 2 n ∧
    67280421310721 ∈ S ∧ (274177 ∈ S ∨ 137089 ∈ S) ∧ 2 ≤ S.card ∧
    ¬ 3 ∣ padicValNat 2 n ∧
    8 ∣ n.factorization 67280421310721 ∧
    n.factorization 67280421310721 % 32 ≠ 16 ∧
    n.factorization 67280421310721 % 128 ≠ 64 ∧
    128 ∣ orderOf (2 : ZMod r) ∧ ¬ 256 ∣ orderOf (2 : ZMod r) ∧
    ¬ 3 ∣ orderOf (2 : ZMod r) := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide) h48)
  have hmod128 : padicValNat 2 n % 128 = 64 := mod_of_pow_mul_odd hodd ha
  have h64le : 64 ≤ padicValNat 2 n :=
    le_trans (by decide : 64 ≤ 2 ^ 6) (le_of_pow_mul_odd hodd ha)
  have hr128 : r % 128 = 1 := by
    have hd := direct_order_dvd (k := 6) hrp hrgt ⟨u, ha⟩ hrbase
    norm_num at hd; omega
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 h hS h2
  obtain ⟨S1, S5, S2, -, -, -, -, -⟩ := facts hP hK E
  have m5 : 5 ∈ P := (hmem 5).mpr ⟨by norm_num, by decide, h5,
    fun hx => Nat.not_le.mpr (by decide) (h128 5 hx)⟩
  have m19 : 19 ∈ P := (hmem 19).mpr ⟨by norm_num, by decide, h19,
    fun hx => Nat.not_le.mpr (by decide) (h128 19 hx)⟩
  have h64pow : 2 ^ 64 + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    have h1 := hodd.nat_add_dvd_pow_add_pow (2 ^ 64) 1
    rw [one_pow, ← pow_mul] at h1
    rwa [ha, show (2 : ℕ) ^ 6 = 64 by decide]
  have hq6S : 67280421310721 ∈ S := by
    by_contra hN
    have hd : 67280421310721 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_trans ⟨274177, by norm_num⟩ h64pow
    have hp := S5 67280421310721 prime_67280421310721 (by decide) hN hd
    have h3eq := S2 3 (by norm_num) (by decide)
      (fun hx => Nat.not_le.mpr (by decide) (h128 3 hx)) 67280421310721 hp 5 m5
      (⟨22426807103574, by norm_num⟩ : 3 ∣ 67280421310721 + 1) (by decide)
    exact absurd h3eq (by decide)
  have h274 : 274177 ∈ S ∨ 137089 ∈ S := by
    by_contra hN
    rw [not_or] at hN
    have hd : 274177 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_trans ⟨67280421310721, by norm_num⟩ h64pow
    have hp := S5 274177 prime_274177 (by decide) hN.1 hd
    have hp2 := S1 137089 prime_137089 (by decide) hN.2 274177 hp
      (⟨2, by decide⟩ : 137089 ∣ 274177 + 1)
    have h5eq := S2 5 (by norm_num) (by decide)
      (fun hx => Nat.not_le.mpr (by decide) (h128 5 hx)) 137089 hp2 19 m19
      (⟨27418, by decide⟩ : 5 ∣ 137089 + 1) (by decide)
    exact absurd h5eq (by decide)
  have hcard2 : 2 ≤ S.card := by
    rcases h274 with h1 | h1
    · have hsub : ({274177, 67280421310721} : Finset ℕ) ⊆ S := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      exact le_trans (by decide) (Finset.card_le_card hsub)
    · have hsub : ({137089, 67280421310721} : Finset ℕ) ⊆ S := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      exact le_trans (by decide) (Finset.card_le_card hsub)
  have hq6even : Even (n.factorization 67280421310721) := hpar 67280421310721 hq6S (by decide)
  have hq6n : 67280421310721 ∣ n :=
    dvd_trans (dvd_pow_self 67280421310721 (by decide)) ((hS 67280421310721).mp hq6S).2.2
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hmod2 : n.factorization 2 % (2 * 64) = 64 := by rw [hf2]; exact hmod128
  have hn3 : ¬ 3 ∣ padicValNat 2 n := by
    rw [← hf2]
    exact not_dvd_of_witness h Nat.prime_two h2 ⟨6, rfl⟩ hmod2 (by decide)
      (by norm_num : Nat.Prime 769) (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 769) (b := 2) (a := 64 * 3) (by decide)
        [true, true, false, false, false, false, false, false] (by decide) (by decide))
  have hne4 : n.factorization 67280421310721 % 4 ≠ 2 :=
    not_mod_of_witness (d := 2) h prime_67280421310721 hq6n (by norm_num : Nat.Prime 13)
      (by decide) (by decide) (by decide) hall
      ⟨348204237826778498740733834, by norm_num⟩
  have hne8 : n.factorization 67280421310721 % 8 ≠ 4 :=
    not_mod_of_witness (d := 4) h prime_67280421310721 hq6n (by norm_num : Nat.Prime 17)
      (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 17) (b := 67280421310721) (a := 4) (by decide)
        [true, false, false] (by decide) (by decide))
  have hne32 : n.factorization 67280421310721 % 32 ≠ 16 :=
    not_mod_of_witness (d := 16) h prime_67280421310721 hq6n (by norm_num : Nat.Prime 449)
      (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 449) (b := 67280421310721) (a := 16) (by decide)
        [true, false, false, false, false] (by decide) (by decide))
  have hne128 : n.factorization 67280421310721 % 128 ≠ 64 :=
    not_mod_of_witness (d := 64) h prime_67280421310721 hq6n (by norm_num : Nat.Prime 257)
      (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 257) (b := 67280421310721) (a := 64) (by decide)
        [true, false, false, false, false, false, false] (by decide) (by decide))
  obtain ⟨hord128, hord256, hord_odd⟩ := orderOf_two_bounds hrp hrgt hodd ha hrbase
  exact ⟨hr128, hmod128, h64le, hq6S, h274, hcard2, hn3,
    eight_of_even_mod hq6even hne4 hne8, hne32, hne128,
    hord128, hord256, hord_odd 3 (by decide) hn3⟩

theorem t7_facts {n r u : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h128 : ∀ z ∈ S, 128 ≤ z) (h5 : 5 ∣ n) (h48 : 48 ≤ padicValNat 2 n)
    (hpar : ∀ z ∈ S, z % 3 = 2 → Even (n.factorization z))
    (hall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hrp : r.Prime) (hrgt : 2 < r) (hrbase : r ∣ 2 ^ padicValNat 2 n + 1)
    (hodd : Odd u) (ha : padicValNat 2 n = 2 ^ 7 * u) :
    r % 256 = 1 ∧ padicValNat 2 n % 256 = 128 ∧ 128 ≤ padicValNat 2 n ∧
    59649589127497217 ∈ S ∧ 16 ∣ n.factorization 59649589127497217 ∧
    n.factorization 59649589127497217 % 128 ≠ 64 ∧
    n.factorization 59649589127497217 % 256 ≠ 128 ∧
    256 ∣ orderOf (2 : ZMod r) ∧ ¬ 512 ∣ orderOf (2 : ZMod r) := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide) h48)
  have hmod256 : padicValNat 2 n % 256 = 128 := mod_of_pow_mul_odd hodd ha
  have h128le : 128 ≤ padicValNat 2 n :=
    le_trans (by decide : 128 ≤ 2 ^ 7) (le_of_pow_mul_odd hodd ha)
  have hr256 : r % 256 = 1 := by
    have hd := direct_order_dvd (k := 7) hrp hrgt ⟨u, ha⟩ hrbase
    norm_num at hd; omega
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 h hS h2
  obtain ⟨-, S5, S2, -, -, -, -, -⟩ := facts hP hK E
  have m5 : 5 ∈ P := (hmem 5).mpr ⟨by norm_num, by decide, h5,
    fun hx => Nat.not_le.mpr (by decide) (h128 5 hx)⟩
  have hp7S : 59649589127497217 ∈ S := by
    by_contra hN
    have h128pow : 2 ^ 128 + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
      have h1 := hodd.nat_add_dvd_pow_add_pow (2 ^ 128) 1
      rw [one_pow, ← pow_mul] at h1
      rwa [ha, show (2 : ℕ) ^ 7 = 128 by decide]
    have hd : 59649589127497217 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_trans ⟨5704689200685129054721, by norm_num⟩ h128pow
    have hp := S5 59649589127497217 prime_59649589127497217 (by decide) hN hd
    have h3eq := S2 3 (by norm_num) (by decide)
      (fun hx => Nat.not_le.mpr (by decide) (h128 3 hx)) 59649589127497217 hp 5 m5
      (⟨19883196375832406, by norm_num⟩ : 3 ∣ 59649589127497217 + 1) (by decide)
    exact absurd h3eq (by decide)
  have hp7even : Even (n.factorization 59649589127497217) := hpar 59649589127497217 hp7S (by decide)
  have hp7n : 59649589127497217 ∣ n :=
    dvd_trans (dvd_pow_self 59649589127497217 (by decide)) ((hS 59649589127497217).mp hp7S).2.2
  have hne4 : n.factorization 59649589127497217 % 4 ≠ 2 :=
    not_mod_of_witness (d := 2) h prime_59649589127497217 hp7n (by norm_num : Nat.Prime 17)
      (by decide) (by decide) (by decide) hall
      ⟨209298440181131423626068608396770, by norm_num⟩
  have hne8 : n.factorization 59649589127497217 % 8 ≠ 4 :=
    not_mod_of_witness (d := 4) h prime_59649589127497217 hp7n (by norm_num : Nat.Prime 97)
      (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 97) (b := 59649589127497217) (a := 4) (by decide)
        [true, false, false] (by decide) (by decide))
  have hne16 : n.factorization 59649589127497217 % 16 ≠ 8 :=
    not_mod_of_witness (d := 8) h prime_59649589127497217 hp7n (by norm_num : Nat.Prime 113)
      (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 113) (b := 59649589127497217) (a := 8) (by decide)
        [true, false, false, false] (by decide) (by decide))
  have hne128 : n.factorization 59649589127497217 % 128 ≠ 64 :=
    not_mod_of_witness (d := 64) h prime_59649589127497217 hp7n (by norm_num : Nat.Prime 1409)
      (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 1409) (b := 59649589127497217) (a := 64) (by decide)
        [true, false, false, false, false, false, false] (by decide) (by decide))
  have hne256 : n.factorization 59649589127497217 % 256 ≠ 128 :=
    not_mod_of_witness (d := 128) h prime_59649589127497217 hp7n (by norm_num : Nat.Prime 257)
      (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 257) (b := 59649589127497217) (a := 128) (by decide)
        [true, false, false, false, false, false, false, false] (by decide) (by decide))
  obtain ⟨hord256, hord512, _⟩ := orderOf_two_bounds hrp hrgt hodd ha hrbase
  exact ⟨hr256, hmod256, h128le, hp7S,
    sixteen_of_even_mod hp7even hne4 hne8 hne16, hne128, hne256, hord256, hord512⟩

theorem t8_facts {a r t u : ℕ} (hrp : r.Prime) (hrgt : 2 < r)
    (ht8 : 8 ≤ t) (ht13 : t ≤ 13) (hodd : Odd u) (ha : a = 2 ^ t * u) (hrbase : r ∣ 2 ^ a + 1) :
    r % 512 = 1 ∧ 256 ∣ a ∧ 256 ≤ a ∧
    512 ∣ orderOf (2 : ZMod r) ∧ ¬ 32768 ∣ orderOf (2 : ZMod r) := by
  have hd256 : 256 ∣ a := by
    have : 2 ^ 8 ∣ 2 ^ t := Nat.pow_dvd_pow 2 ht8
    rw [ha]; exact dvd_mul_of_dvd_left (by simpa using this) u
  have h256le : 256 ≤ a :=
    le_trans (le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by norm_num) ht8))
      (le_of_pow_mul_odd hodd ha)
  have hr512 : r % 512 = 1 := by
    have hd := direct_order_dvd (k := 8) hrp hrgt hd256 hrbase
    norm_num at hd; omega
  obtain ⟨hord_lo, hord_hi, _⟩ := orderOf_two_bounds hrp hrgt hodd ha hrbase
  have h512 : 512 ∣ orderOf (2 : ZMod r) :=
    dvd_trans (show 512 ∣ 2 ^ (t + 1) by
      simpa using Nat.pow_dvd_pow 2 (show 9 ≤ t + 1 by omega)) hord_lo
  have hnot32768 : ¬ 32768 ∣ orderOf (2 : ZMod r) := fun h32768 =>
    hord_hi (dvd_trans (show 2 ^ (t + 2) ∣ 32768 by
      simpa using Nat.pow_dvd_pow 2 (show t + 2 ≤ 15 by omega)) h32768)
  exact ⟨hr512, hd256, h256le, h512, hnot32768⟩

end Erdos1052H3R2H1

-- H1: v_2(a) = 4 (a % 32 = 16), with 32 || ord_r(2), 3,7 not | ord_r(2), 65537 in S, 16 | e(65537).
def H1 : Prop :=
  ∀ r : ℕ, r < 250100 → 1899 ≤ r → r % 32 = 1 →
    32 ∣ orderOf (2 : ZMod r) → ¬ 64 ∣ orderOf (2 : ZMod r) →
    ¬ 3 ∣ orderOf (2 : ZMod r) → ¬ 7 ∣ orderOf (2 : ZMod r) →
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
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 80 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 →
      padicValNat 2 n % 32 = 16 → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
      65537 ∈ S → 16 ∣ n.factorization 65537 →
      n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
      padicValNat 2 n ≤ A

-- H2: v_2(a) = 6 (a % 128 = 64), with 128 || ord_r(2), 3 not | ord_r(2), F_6 factors in S.
def H2 : Prop :=
  ∀ r : ℕ, r < 250100 → 1899 ≤ r → r % 128 = 1 →
    128 ∣ orderOf (2 : ZMod r) → ¬ 256 ∣ orderOf (2 : ZMod r) → ¬ 3 ∣ orderOf (2 : ZMod r) →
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
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 64 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 →
      padicValNat 2 n % 128 = 64 → ¬ 3 ∣ padicValNat 2 n →
      67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
      8 ∣ n.factorization 67280421310721 →
      n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
      padicValNat 2 n ≤ A

-- H3: v_2(a) = 7 (a % 256 = 128), with 256 || ord_r(2), 59649589127497217 in S.
def H3 : Prop :=
  ∀ r : ℕ, r < 250100 → 1899 ≤ r → r % 256 = 1 →
    256 ∣ orderOf (2 : ZMod r) → ¬ 512 ∣ orderOf (2 : ZMod r) →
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
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 128 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n % 256 = 128 →
      59649589127497217 ∈ S → 16 ∣ n.factorization 59649589127497217 →
      n.factorization 59649589127497217 % 128 ≠ 64 →
      n.factorization 59649589127497217 % 256 ≠ 128 →
      padicValNat 2 n ≤ A

-- H4: 8 <= v_2(a) <= 13 (256 | a, not 16384 | a), with r % 512 = 1 and 512 | ord_r(2).
def H4 : Prop :=
  ∀ r : ℕ, r < 250100 → 1899 ≤ r → r % 512 = 1 →
    512 ∣ orderOf (2 : ZMod r) → ¬ 32768 ∣ orderOf (2 : ZMod r) →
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
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 256 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 → 256 ∣ padicValNat 2 n → ¬ 16384 ∣ padicValNat 2 n →
      padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2.H1 := by
  classical
  intro h1 h2 h3 h4 r hr
  let A1 := if hc : 1899 ≤ r ∧ r % 32 = 1 ∧ 32 ∣ orderOf (2 : ZMod r) ∧
      ¬ 64 ∣ orderOf (2 : ZMod r) ∧ ¬ 3 ∣ orderOf (2 : ZMod r) ∧ ¬ 7 ∣ orderOf (2 : ZMod r)
    then (h1 r hr hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2).choose else 0
  let A2 := if hc : 1899 ≤ r ∧ r % 128 = 1 ∧ 128 ∣ orderOf (2 : ZMod r) ∧
      ¬ 256 ∣ orderOf (2 : ZMod r) ∧ ¬ 3 ∣ orderOf (2 : ZMod r)
    then (h2 r hr hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2).choose else 0
  let A3 := if hc : 1899 ≤ r ∧ r % 256 = 1 ∧ 256 ∣ orderOf (2 : ZMod r) ∧
      ¬ 512 ∣ orderOf (2 : ZMod r)
    then (h3 r hr hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).choose else 0
  let A4 := if hc : 1899 ≤ r ∧ r % 512 = 1 ∧ 512 ∣ orderOf (2 : ZMod r) ∧
      ¬ 32768 ∣ orderOf (2 : ZMod r)
    then (h4 r hr hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).choose else 0
  refine ⟨max (max A1 A2) (max A3 A4), fun n h hsq S hS hadm1 hadm2 h4d h3n h5n h7n h19n hN
    h16 h64 h31 hq h223 h991 h1783 h48 hthick hcard hrS hrbase hr32 hn16384 => ?_⟩
  have hrge := Erdos1052H3R2H1.r_ge_1899 hS hq hrS hr32
  have h128 : ∀ z ∈ S, 128 ≤ z := fun z hz => (hadm1 z hz).1
  have hrp : r.Prime := ((hS r).mp hrS).1
  have hrgt : 2 < r := lt_of_lt_of_le (by decide : 2 < 128) (h128 r hrS)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hpar := (hN S subset_rfl hNS hadm2).2
  obtain ⟨t, u, ht, hodd, ha⟩ := Erdos1052H3R2H1.val2_decomp h16 h64 h48 hn16384
  rcases ht with rfl | rfl | rfl | ⟨ht8, ht13⟩
  · obtain ⟨hm32, h80, h65S, h16e, hne64, hne128, hn3, hn7, ho32, ho64, ho3, ho7⟩ :=
      Erdos1052H3R2H1.t4_facts h hS h128 h5n h19n h48 hpar hq hrp hrgt hrbase hodd ha
    have hc : 1899 ≤ r ∧ r % 32 = 1 ∧ 32 ∣ orderOf (2 : ZMod r) ∧
        ¬ 64 ∣ orderOf (2 : ZMod r) ∧ ¬ 3 ∣ orderOf (2 : ZMod r) ∧ ¬ 7 ∣ orderOf (2 : ZMod r) :=
      ⟨hrge, hr32, ho32, ho64, ho3, ho7⟩
    have hle : padicValNat 2 n ≤ A1 := by
      simpa only [A1, dif_pos hc] using
        (h1 r hr hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2).choose_spec
          n h hsq S hS hadm1 hadm2 h4d h3n h5n h7n h19n hN h16 h64 h31 hq h223 h991 h1783
          h80 hthick hcard hrS hrbase hm32 hn3 hn7 h65S h16e hne64 hne128
    exact hle.trans ((le_max_left _ _).trans (le_max_left _ _))
  · obtain ⟨hr128, hm128, h64le, hq6S, h274, hcard2, hn3, h8e, hne32, hne128, ho128, ho256, ho3⟩ :=
      Erdos1052H3R2H1.t6_facts h hS h128 h5n h19n h48 hpar hq hrp hrgt hrbase hodd ha
    have hc : 1899 ≤ r ∧ r % 128 = 1 ∧ 128 ∣ orderOf (2 : ZMod r) ∧
        ¬ 256 ∣ orderOf (2 : ZMod r) ∧ ¬ 3 ∣ orderOf (2 : ZMod r) :=
      ⟨hrge, hr128, ho128, ho256, ho3⟩
    have hle : padicValNat 2 n ≤ A2 := by
      simpa only [A2, dif_pos hc] using
        (h2 r hr hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2).choose_spec
          n h hsq S hS hadm1 hadm2 h4d h3n h5n h7n h19n hN h16 h64 h31 hq h223 h991 h1783
          h64le hthick hcard hrS hrbase hm128 hn3 hq6S h274 hcard2 h8e hne32 hne128
    exact hle.trans ((le_max_right _ _).trans (le_max_left _ _))
  · obtain ⟨hr256, hm256, h128le, hp7S, h16e, hne128, hne256, ho256, ho512⟩ :=
      Erdos1052H3R2H1.t7_facts h hS h128 h5n h48 hpar hq hrp hrgt hrbase hodd ha
    have hc : 1899 ≤ r ∧ r % 256 = 1 ∧ 256 ∣ orderOf (2 : ZMod r) ∧ ¬ 512 ∣ orderOf (2 : ZMod r) :=
      ⟨hrge, hr256, ho256, ho512⟩
    have hle : padicValNat 2 n ≤ A3 := by
      simpa only [A3, dif_pos hc] using
        (h3 r hr hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).choose_spec
          n h hsq S hS hadm1 hadm2 h4d h3n h5n h7n h19n hN h16 h64 h31 hq h223 h991 h1783
          h128le hthick hcard hrS hrbase hm256 hp7S h16e hne128 hne256
    exact hle.trans ((le_max_left _ _).trans (le_max_right _ _))
  · obtain ⟨hr512, hd256, h256le, ho512, ho32768⟩ :=
      Erdos1052H3R2H1.t8_facts hrp hrgt ht8 ht13 hodd ha hrbase
    have hc : 1899 ≤ r ∧ r % 512 = 1 ∧ 512 ∣ orderOf (2 : ZMod r) ∧ ¬ 32768 ∣ orderOf (2 : ZMod r) :=
      ⟨hrge, hr512, ho512, ho32768⟩
    have hle : padicValNat 2 n ≤ A4 := by
      simpa only [A4, dif_pos hc] using
        (h4 r hr hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).choose_spec
          n h hsq S hS hadm1 hadm2 h4d h3n h5n h7n h19n hN h16 h64 h31 hq h223 h991 h1783
          h256le hthick hcard hrS hrbase hd256 hn16384
    exact hle.trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1
