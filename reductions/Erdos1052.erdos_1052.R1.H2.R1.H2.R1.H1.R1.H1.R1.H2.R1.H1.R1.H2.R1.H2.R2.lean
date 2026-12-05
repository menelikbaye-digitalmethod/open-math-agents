import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R2 of step
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.
Credit: @DPS0340

Strengthens the t >= 6 Fermat-factor branch (8191, 19423 | n, Y5 <= 5001/5000, z >= 25000)
and splits it into three cases by the 2-adic valuation t = v_2(a):
  * Unconditionally proves the all-prime exclusion q < 25000 and the 4-prime abundancy
    exclusion on {126943, 131071, 155383, 262111}.
  * H1 (t = 6, a = 64 mod 128): pins the F_6 kernel prime z = 67280421310721 in S, forces
    274177 in S or 137089 in S (hence 2 <= S.card), excludes odd prime divisors {3, 13, 23, 31}
    of a via {769, 3329, 11777, 7937}, and proves 8 | e(67280421310721), e % 32 != 16, and
    e % 128 != 64 via forbidden primes {13, 17, 449, 257}.
  * H2 (t = 7, a = 128 mod 256): proves 59649589127497217 in S (with even exponent), excludes
    odd prime divisors {7, 19} of a via {10753, 19457}, and proves 16 | e(59649589127497217)
    and e % 128 != 64 via forbidden primes {17, 97, 113, 1409}.
  * H3 (t >= 8, 256 | a): enforces 256 | a, 256 <= a, and z = 1025 mod 3072.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R2

namespace Erdos1052H2H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (S_abund K_pos facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)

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
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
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

-- Section 2. Lucas primality certificates.

theorem prime_126943 : Nat.Prime 126943 := by
  refine lucas_primality 126943 (6 : ZMod 126943) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_one_bits (p := 126943) (a := 6) (e := 126942)
      [true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, false]
      (by decide) (by decide)
  · have e : 126943 - 1 = 2 * (3 * 21157) := by norm_num
    rw [e] at hd
    rcases hq.dvd_mul.mp hd with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h1]
      exact zmod_pow_ne_one_bits (p := 126943) (a := 6) (e := 63471)
        [true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true]
        (by decide) (by decide)
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2]
        exact zmod_pow_ne_one_bits (p := 126943) (a := 6) (e := 42314)
          [true, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false]
          (by decide) (by decide)
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2]
        exact zmod_pow_ne_one_bits (p := 126943) (a := 6) (e := 6)
          [true, true, false] (by decide) (by decide)

theorem prime_131071 : Nat.Prime 131071 := by
  refine lucas_primality 131071 (3 : ZMod 131071) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_one_bits (p := 131071) (a := 3) (e := 131070)
      [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false]
      (by decide) (by decide)
  · have e : 131071 - 1 = 2 * (3 * (5 * (17 * 257))) := by norm_num
    rw [e] at hd
    rcases hq.dvd_mul.mp hd with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h1]
      exact zmod_pow_ne_one_bits (p := 131071) (a := 3) (e := 65535)
        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]
        (by decide) (by decide)
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2]
        exact zmod_pow_ne_one_bits (p := 131071) (a := 3) (e := 43690)
          [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false]
          (by decide) (by decide)
      · rcases hq.dvd_mul.mp h2 with h3 | h3
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3]
          exact zmod_pow_ne_one_bits (p := 131071) (a := 3) (e := 26214)
            [true, true, false, false, true, true, false, false, true, true, false, false, true, true, false]
            (by decide) (by decide)
        · rcases hq.dvd_mul.mp h3 with h4 | h4
          · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h4]
            exact zmod_pow_ne_one_bits (p := 131071) (a := 3) (e := 7710)
              [true, true, true, true, false, false, false, false, true, true, true, true, false]
              (by decide) (by decide)
          · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h4]
            exact zmod_pow_ne_one_bits (p := 131071) (a := 3) (e := 510)
              [true, true, true, true, true, true, true, true, false]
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

theorem prime_155383 : Nat.Prime 155383 := by
  refine lucas_primality 155383 (6 : ZMod 155383) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_one_bits (p := 155383) (a := 6) (e := 155382)
      [true, false, false, true, false, true, true, true, true, false, true, true, true, true, false, true, true, false]
      (by decide) (by decide)
  · have e : 155383 - 1 = 2 * (3 * (19 * (29 * 47))) := by norm_num
    rw [e] at hd
    rcases hq.dvd_mul.mp hd with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h1]
      exact zmod_pow_ne_one_bits (p := 155383) (a := 6) (e := 77691)
        [true, false, false, true, false, true, true, true, true, false, true, true, true, true, false, true, true]
        (by decide) (by decide)
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2]
        exact zmod_pow_ne_one_bits (p := 155383) (a := 6) (e := 51794)
          [true, true, false, false, true, false, true, false, false, true, false, true, false, false, true, false]
          (by decide) (by decide)
      · rcases hq.dvd_mul.mp h2 with h3 | h3
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3]
          exact zmod_pow_ne_one_bits (p := 155383) (a := 6) (e := 8178)
            [true, true, true, true, true, true, true, true, true, false, false, true, false]
            (by decide) (by decide)
        · rcases hq.dvd_mul.mp h3 with h4 | h4
          · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h4]
            exact zmod_pow_ne_one_bits (p := 155383) (a := 6) (e := 5358)
              [true, false, true, false, false, true, true, true, false, true, true, true, false]
              (by decide) (by decide)
          · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h4]
            exact zmod_pow_ne_one_bits (p := 155383) (a := 6) (e := 3306)
              [true, true, false, false, true, true, true, false, true, false, true, false]
              (by decide) (by decide)

theorem prime_262111 : Nat.Prime 262111 := by
  refine lucas_primality 262111 (13 : ZMod 262111) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_one_bits (p := 262111) (a := 13) (e := 262110)
      [true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false]
      (by decide) (by decide)
  · have e : 262111 - 1 = 2 * (3 * (5 * 8737)) := by norm_num
    rw [e] at hd
    rcases hq.dvd_mul.mp hd with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h1]
      exact zmod_pow_ne_one_bits (p := 262111) (a := 13) (e := 131055)
        [true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true]
        (by decide) (by decide)
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2]
        exact zmod_pow_ne_one_bits (p := 262111) (a := 13) (e := 87370)
          [true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false]
          (by decide) (by decide)
      · rcases hq.dvd_mul.mp h2 with h3 | h3
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3]
          exact zmod_pow_ne_one_bits (p := 262111) (a := 13) (e := 52422)
            [true, true, false, false, true, true, false, false, true, true, false, false, false, true, true, false]
            (by decide) (by decide)
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3]
          exact zmod_pow_ne_one_bits (p := 262111) (a := 13) (e := 30)
            [true, true, true, true, false] (by decide) (by decide)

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

-- Section 3. All-prime exclusion, abundancy exclusion, and F_6 / F_7 / t>=8 structural lemmas.

theorem all_prime_lt_25000 {n : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 25000 ≤ z)
    (hsimp : ∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) :
    ∀ q : ℕ, q.Prime → q ∣ n → q < 25000 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423 := by
  intro q hqp hqn hlt
  by_cases hq2 : q = 2
  · exact Or.inl hq2
  by_cases hsq : q ^ 2 ∣ n
  · exact absurd (hge q ((hS q).mpr ⟨hqp, hq2, hsq⟩)) (Nat.not_le.mpr hlt)
  · exact hsimp q hqp hqn hsq (lt_trans hlt (by decide))

theorem abundancy_four_excl {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (h48 : 48 ≤ padicValNat 2 n) (hge : ∀ z ∈ S, 25000 ≤ z)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (h223 : 223 ∣ n) (h607 : 607 ∣ n) (h3967 : 3967 ∣ n) (h8191 : 8191 ∣ n) (h19423 : 19423 ∣ n) :
    ¬ (126943 ∣ n ∧ ¬ 126943 ^ 2 ∣ n ∧ 131071 ∣ n ∧ ¬ 131071 ^ 2 ∣ n ∧
       155383 ∣ n ∧ ¬ 155383 ^ 2 ∣ n ∧ 262111 ∣ n ∧ ¬ 262111 ^ 2 ∣ n) := by
  rintro ⟨h126, h126n, h131, h131n, h155, h155n, h262, h262n⟩
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide) h48)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  obtain ⟨K, K', P, hP, hK, hKK, _, E, hmem⟩ := setup7 h hS h2
  have hK0 : 0 < K := K_pos hNS hK
  have memS : ∀ q, q.Prime → q ∣ n → q < 25000 → q ≠ 2 → q ∈ P := fun q hqp hqn hlt hq2 =>
    (hmem q).mpr ⟨hqp, hq2, hqn, fun hx => Nat.not_le.mpr hlt (hge q hx)⟩
  have m3 := memS 3 (by norm_num) h3 (by decide) (by decide)
  have m5 := memS 5 (by norm_num) h5 (by decide) (by decide)
  have m7 := memS 7 (by norm_num) h7 (by decide) (by decide)
  have m19 := memS 19 (by norm_num) h19 (by decide) (by decide)
  have m31 := memS 31 (by norm_num) h31 (by decide) (by decide)
  have m223 := memS 223 (by norm_num) h223 (by decide) (by decide)
  have m607 := memS 607 (by norm_num) h607 (by decide) (by decide)
  have m3967 := memS 3967 (by norm_num) h3967 (by decide) (by decide)
  have m8191 := memS 8191 (by norm_num) h8191 (by decide) (by decide)
  have m19423 := memS 19423 (by norm_num) h19423 (by decide) (by decide)
  have m126 : 126943 ∈ P := (hmem 126943).mpr ⟨prime_126943, by decide, h126,
    fun hx => h126n ((hS 126943).mp hx).2.2⟩
  have m131 : 131071 ∈ P := (hmem 131071).mpr ⟨prime_131071, by decide, h131,
    fun hx => h131n ((hS 131071).mp hx).2.2⟩
  have m155 : 155383 ∈ P := (hmem 155383).mpr ⟨prime_155383, by decide, h155,
    fun hx => h155n ((hS 155383).mp hx).2.2⟩
  have m262 : 262111 ∈ P := (hmem 262111).mpr ⟨prime_262111, by decide, h262,
    fun hx => h262n ((hS 262111).mp hx).2.2⟩
  have hsub : ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423,
      126943, 131071, 155383, 262111} : Finset ℕ) ⊆ P := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> assumption
  have hA := S_abund hP hK0 hKK E hsub
  repeat rw [Finset.prod_insert (by decide)] at hA
  rw [Finset.prod_singleton, Finset.prod_singleton] at hA
  norm_num at hA

theorem not_mod_of_witness {n b d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : b.Prime) (hbn : b ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqlt : q < 25000)
    (hqnot : q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 19 ∧ q ≠ 31 ∧ q ≠ 223 ∧ q ≠ 607 ∧
      q ≠ 3967 ∧ q ≠ 8191 ∧ q ≠ 19423)
    (hall : ∀ p : ℕ, p.Prime → p ∣ n → p < 25000 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607 ∨ p = 3967 ∨
        p = 8191 ∨ p = 19423)
    (hdvd : q ∣ b ^ d + 1) : n.factorization b % (2 * d) ≠ d := by
  intro hrm
  have hqn := component_dvd h hb hbn hq hq2 (lift_odd_dvd hrm hdvd)
  rcases hall q hq hqn hqlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all

theorem not_dvd_of_witness {n b k d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : b.Prime) (hbn : b ∣ n) (hk : ∃ r, k = 2 ^ r)
    (hmod : n.factorization b % (2 * k) = k) (hd_odd : d % 2 = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqlt : q < 25000)
    (hqnot : q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 19 ∧ q ≠ 31 ∧ q ≠ 223 ∧ q ≠ 607 ∧
      q ≠ 3967 ∧ q ≠ 8191 ∧ q ≠ 19423)
    (hall : ∀ p : ℕ, p.Prime → p ∣ n → p < 25000 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607 ∨ p = 3967 ∨
        p = 8191 ∨ p = 19423)
    (hdvd : q ∣ b ^ (k * d) + 1) : ¬ d ∣ n.factorization b := fun hd =>
  not_mod_of_witness h hb hbn hq hq2 hqlt hqnot hall hdvd (mod_mul_two_pow hk hmod hd_odd hd)

theorem eight_of_even_mod {e : ℕ} (hev : Even e) (h4 : e % 4 ≠ 2) (h8 : e % 8 ≠ 4) : 8 ∣ e := by
  obtain ⟨k, rfl⟩ := hev; omega

theorem sixteen_of_even_mod {e : ℕ} (hev : Even e) (h4 : e % 4 ≠ 2) (h8 : e % 8 ≠ 4)
    (h16 : e % 16 ≠ 8) : 16 ∣ e := by
  obtain ⟨k, rfl⟩ := hev; omega

theorem t6_facts {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h48 : 48 ≤ padicValNat 2 n) (hge : ∀ z ∈ S, 25000 ≤ z)
    (hall : ∀ p : ℕ, p.Prime → p ∣ n → p < 25000 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607 ∨ p = 3967 ∨
        p = 8191 ∨ p = 19423)
    (hodd : Odd u) (ha : padicValNat 2 n = 2 ^ 6 * u)
    (hzS : z ∈ S) (hzeven : Even (n.factorization z)) (hz3 : z % 3 = 2)
    (hzF : z ∣ Nat.fermatNumber 6) :
    padicValNat 2 n % 128 = 64 ∧ 67280421310721 ∈ S ∧ (274177 ∈ S ∨ 137089 ∈ S) ∧
    2 ≤ S.card ∧
    (∀ d ∈ ({3, 13, 23, 31} : Finset ℕ), ¬ d ∣ padicValNat 2 n) ∧
    8 ∣ n.factorization 67280421310721 ∧
    n.factorization 67280421310721 % 32 ≠ 16 ∧
    n.factorization 67280421310721 % 128 ≠ 64 := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide) h48)
  have hmod128 : padicValNat 2 n % 128 = 64 := by
    obtain ⟨v, rfl⟩ := hodd
    have : padicValNat 2 n = 128 * v + 64 := by rw [ha]; ring
    rw [this, Nat.mul_add_mod]
  have hzp : z.Prime := ((hS z).mp hzS).1
  have hF6 : Nat.fermatNumber 6 = 274177 * 67280421310721 := by
    change 2 ^ (2 ^ 6) + 1 = 274177 * 67280421310721; decide
  rw [hF6] at hzF
  have hz_eq : z = 67280421310721 := by
    rcases hzp.dvd_mul.mp hzF with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq hzp prime_274177).mp h1
      subst this; norm_num at hz3
    · exact (Nat.prime_dvd_prime_iff_eq hzp prime_67280421310721).mp h1
  subst hz_eq
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 h hS h2
  obtain ⟨S1, S5, S2, -, -, -, -, -⟩ := facts hP hK E
  have m19 : 19 ∈ P := (hmem 19).mpr ⟨by norm_num, by decide, h19,
    fun hx => Nat.not_le.mpr (by decide) (hge 19 hx)⟩
  have h274 : 274177 ∈ S ∨ 137089 ∈ S := by
    by_contra hN
    rw [not_or] at hN
    have h64pow : 2 ^ 64 + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
      have h1 := hodd.nat_add_dvd_pow_add_pow (2 ^ 64) 1
      rw [one_pow, ← pow_mul] at h1
      rwa [ha, show (2 : ℕ) ^ 6 = 64 by decide]
    have hd : 274177 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_trans ⟨67280421310721, by decide⟩ h64pow
    have hp := S5 274177 prime_274177 (by decide) hN.1 hd
    have hp2 := S1 137089 prime_137089 (by decide) hN.2 274177 hp
      (⟨2, by decide⟩ : 137089 ∣ 274177 + 1)
    have h5eq := S2 5 (by norm_num) (by decide)
      (fun hx => Nat.not_le.mpr (by decide) (hge 5 hx)) 137089 hp2 19 m19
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
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hmod2 : n.factorization 2 % (2 * 64) = 64 := by rw [hf2]; exact hmod128
  have hda : ∀ d ∈ ({3, 13, 23, 31} : Finset ℕ), ¬ d ∣ padicValNat 2 n := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [← hf2]
    rcases hd with rfl | rfl | rfl | rfl
    · exact not_dvd_of_witness h Nat.prime_two h2 ⟨6, rfl⟩ hmod2 (by decide)
        (by norm_num : Nat.Prime 769) (by decide) (by decide) (by decide) hall
        (dvd_pow_add_one_bits (p := 769) (b := 2) (a := 64 * 3) (by decide)
          [true, true, false, false, false, false, false, false] (by decide) (by decide))
    · exact not_dvd_of_witness h Nat.prime_two h2 ⟨6, rfl⟩ hmod2 (by decide)
        (by norm_num : Nat.Prime 3329) (by decide) (by decide) (by decide) hall
        (dvd_pow_add_one_bits (p := 3329) (b := 2) (a := 64 * 13) (by decide)
          [true, true, false, true, false, false, false, false, false, false] (by decide) (by decide))
    · exact not_dvd_of_witness h Nat.prime_two h2 ⟨6, rfl⟩ hmod2 (by decide)
        (by norm_num : Nat.Prime 11777) (by decide) (by decide) (by decide) hall
        (dvd_pow_add_one_bits (p := 11777) (b := 2) (a := 64 * 23) (by decide)
          [true, false, true, true, true, false, false, false, false, false, false] (by decide) (by decide))
    · exact not_dvd_of_witness h Nat.prime_two h2 ⟨6, rfl⟩ hmod2 (by decide)
        (by norm_num : Nat.Prime 7937) (by decide) (by decide) (by decide) hall
        (dvd_pow_add_one_bits (p := 7937) (b := 2) (a := 64 * 31) (by decide)
          [true, true, true, true, true, false, false, false, false, false, false] (by decide) (by decide))
  have hq6n : 67280421310721 ∣ n :=
    dvd_trans (dvd_pow_self 67280421310721 (by decide)) ((hS 67280421310721).mp hzS).2.2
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
  exact ⟨hmod128, hzS, h274, hcard2, hda, eight_of_even_mod hzeven hne4 hne8, hne32, hne128⟩

theorem t7_facts {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h5 : 5 ∣ n) (h48 : 48 ≤ padicValNat 2 n) (hge : ∀ z ∈ S, 25000 ≤ z)
    (hpar : ∀ z ∈ S, z % 3 = 2 → Even (n.factorization z))
    (hall : ∀ p : ℕ, p.Prime → p ∣ n → p < 25000 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607 ∨ p = 3967 ∨
        p = 8191 ∨ p = 19423)
    (hodd : Odd u) (ha : padicValNat 2 n = 2 ^ 7 * u) :
    padicValNat 2 n % 256 = 128 ∧ 59649589127497217 ∈ S ∧
    (∀ d ∈ ({7, 19} : Finset ℕ), ¬ d ∣ padicValNat 2 n) ∧
    16 ∣ n.factorization 59649589127497217 ∧
    n.factorization 59649589127497217 % 128 ≠ 64 := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide) h48)
  have hmod256 : padicValNat 2 n % 256 = 128 := by
    obtain ⟨v, rfl⟩ := hodd
    have : padicValNat 2 n = 256 * v + 128 := by rw [ha]; ring
    rw [this, Nat.mul_add_mod]
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 h hS h2
  obtain ⟨-, S5, S2, -, -, -, -, -⟩ := facts hP hK E
  have m5 : 5 ∈ P := (hmem 5).mpr ⟨by norm_num, by decide, h5,
    fun hx => Nat.not_le.mpr (by decide) (hge 5 hx)⟩
  have hp7S : 59649589127497217 ∈ S := by
    by_contra hN
    have h128pow : 2 ^ 128 + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
      have h1 := hodd.nat_add_dvd_pow_add_pow (2 ^ 128) 1
      rw [one_pow, ← pow_mul] at h1
      rwa [ha, show (2 : ℕ) ^ 7 = 128 by decide]
    have hd : 59649589127497217 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_trans ⟨5704689200685129054721, by decide⟩ h128pow
    have hp := S5 59649589127497217 prime_59649589127497217 (by decide) hN hd
    have h3eq := S2 3 (by norm_num) (by decide)
      (fun hx => Nat.not_le.mpr (by decide) (hge 3 hx)) 59649589127497217 hp 5 m5
      (⟨19883196375832406, by decide⟩ : 3 ∣ 59649589127497217 + 1) (by decide)
    exact absurd h3eq (by decide)
  have hp7even : Even (n.factorization 59649589127497217) := hpar 59649589127497217 hp7S (by decide)
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hmod2 : n.factorization 2 % (2 * 128) = 128 := by rw [hf2]; exact hmod256
  have hda : ∀ d ∈ ({7, 19} : Finset ℕ), ¬ d ∣ padicValNat 2 n := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [← hf2]
    rcases hd with rfl | rfl
    · exact not_dvd_of_witness h Nat.prime_two h2 ⟨7, rfl⟩ hmod2 (by decide)
        (by norm_num : Nat.Prime 10753) (by decide) (by decide) (by decide) hall
        (dvd_pow_add_one_bits (p := 10753) (b := 2) (a := 128 * 7) (by decide)
          [true, true, true, false, false, false, false, false, false, false] (by decide) (by decide))
    · exact not_dvd_of_witness h Nat.prime_two h2 ⟨7, rfl⟩ hmod2 (by decide)
        (by norm_num : Nat.Prime 19457) (by decide) (by decide) (by decide) hall
        (dvd_pow_add_one_bits (p := 19457) (b := 2) (a := 128 * 19) (by decide)
          [true, false, false, true, true, false, false, false, false, false, false, false]
          (by decide) (by decide))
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
  exact ⟨hmod256, hp7S, hda, sixteen_of_even_mod hp7even hne4 hne8 hne16, hne128⟩

theorem t8_arith {a t u z k : ℕ} (ht8 : 8 ≤ t) (hu : Odd u) (ha : a = 2 ^ t * u)
    (hz3 : z % 3 = 2) (hzk : z = k * 2 ^ (t + 2) + 1) :
    256 ∣ a ∧ 256 ≤ a ∧ z % 3072 = 1025 := by
  have hd256 : 256 ∣ 2 ^ t := by
    have : 2 ^ 8 ∣ 2 ^ t := Nat.pow_dvd_pow 2 ht8
    simpa using this
  have h256a : 256 ∣ a := by rw [ha]; exact dvd_mul_of_dvd_left hd256 u
  have hu1 : 1 ≤ u := by obtain ⟨v, rfl⟩ := hu; omega
  have h256le : 256 ≤ a := by
    have h2 : 256 ≤ 2 ^ t := by
      have : 2 ^ 8 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht8
      norm_num at this; exact this
    have := Nat.mul_le_mul h2 hu1
    omega
  have hd1024 : 1024 ∣ 2 ^ (t + 2) := by
    have : 2 ^ 10 ∣ 2 ^ (t + 2) := Nat.pow_dvd_pow 2 (by omega)
    simpa using this
  obtain ⟨m, hm⟩ := hd1024
  have hz1024 : z % 1024 = 1 := by
    rw [hzk, hm, show k * (1024 * m) + 1 = 1024 * (k * m) + 1 by ring, Nat.mul_add_mod]
  exact ⟨h256a, h256le, by omega⟩

theorem le_of_pow_mul_odd {a t u : ℕ} (hu : Odd u) (ha : a = 2 ^ t * u) : 2 ^ t ≤ a := by
  obtain ⟨v, rfl⟩ := hu
  have h1 : 1 ≤ 2 * v + 1 := by omega
  have h2 := Nat.mul_le_mul_left (2 ^ t) h1
  rw [mul_one, ← ha] at h2
  exact h2

theorem ge_eight_of_ge_six {t : ℕ} (h6 : 6 ≤ t) (hne6 : t ≠ 6) (hne7 : t ≠ 7) : 8 ≤ t := by
  omega

end Erdos1052H2H2

-- H1: t = 6 (a = 64 mod 128), with 67280421310721 in S, (274177 in S or 137089 in S),
-- 2 <= S.card, odd divisors {3, 13, 23, 31} excluded from a, and 8 | e(67280421310721),
-- e % 32 != 16, e % 128 != 64.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 25000 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    ¬ (126943 ∣ n ∧ ¬ 126943 ^ 2 ∣ n ∧ 131071 ∣ n ∧ ¬ 131071 ^ 2 ∣ n ∧
       155383 ∣ n ∧ ¬ 155383 ^ 2 ∣ n ∧ 262111 ∣ n ∧ ¬ 262111 ^ 2 ∣ n) →
    padicValNat 2 n % 128 = 64 →
    67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
    (∀ d ∈ ({3, 13, 23, 31} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    8 ∣ n.factorization 67280421310721 →
    n.factorization 67280421310721 % 32 ≠ 16 →
    n.factorization 67280421310721 % 128 ≠ 64 →
    padicValNat 2 n ≤ A

-- H2: t = 7 (a = 128 mod 256), with 59649589127497217 in S, odd divisors {7, 19} excluded
-- from a, and 16 | e(59649589127497217), e % 128 != 64.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 128 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 25000 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    ¬ (126943 ∣ n ∧ ¬ 126943 ^ 2 ∣ n ∧ 131071 ∣ n ∧ ¬ 131071 ^ 2 ∣ n ∧
       155383 ∣ n ∧ ¬ 155383 ^ 2 ∣ n ∧ 262111 ∣ n ∧ ¬ 262111 ^ 2 ∣ n) →
    padicValNat 2 n % 256 = 128 →
    59649589127497217 ∈ S →
    (∀ d ∈ ({7, 19} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    16 ∣ n.factorization 59649589127497217 →
    n.factorization 59649589127497217 % 128 ≠ 64 →
    padicValNat 2 n ≤ A

-- H3: t >= 8 (256 | a, a >= 256), with Fermat kernel witness z = 1025 mod 3072.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 256 ≤ padicValNat 2 n → 256 ∣ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 25000 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    ¬ (126943 ∣ n ∧ ¬ 126943 ^ 2 ∣ n ∧ 131071 ∣ n ∧ ¬ 131071 ^ 2 ∣ n ∧
       155383 ∣ n ∧ ¬ 155383 ^ 2 ∣ n ∧ 262111 ∣ n ∧ ¬ 262111 ^ 2 ∣ n) →
    (∃ t u z k : ℕ, 8 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      z ∈ S ∧ Even (n.factorization z) ∧ z % 3072 = 1025 ∧
      z ∣ Nat.fermatNumber t ∧ z = k * 2 ^ (t + 2) + 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), fun n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres
    h16 h64 h31 h223 h607 h3967 h48 hthin hge h8191 hn7933 hn16381 h19423 hsimp hwit => ?_⟩
  have hall := Erdos1052H2H2.all_prime_lt_25000 hS hge hsimp
  have hab4 := Erdos1052H2H2.abundancy_four_excl h hS hadm1 h48 hge h3 h5 h7 h19 h31
    h223 h607 h3967 h8191 h19423
  obtain ⟨t, u, z, k, ht6, hu, ha, hzS, hzeven, hz3, hzF, hzk⟩ := hwit
  have hNS : ∀ w ∈ S, w.Prime ∧ 128 ≤ w ∧ S.card + 3 ≤ w := fun w hw =>
    ⟨((hS w).mp hw).1, hadm1 w hw⟩
  have hpar := (hres S subset_rfl hNS hadm2).2
  by_cases ht_eq6 : t = 6
  · subst ht_eq6
    obtain ⟨hmod128, hq6S, h274, hcard2, hda, h8e, hne32, hne128⟩ :=
      Erdos1052H2H2.t6_facts h hS h5 h19 h48 hge hall hu ha hzS hzeven hz3 hzF
    have h64le : 64 ≤ padicValNat 2 n :=
      le_trans (by decide : 64 ≤ 2 ^ 6) (Erdos1052H2H2.le_of_pow_mul_odd hu ha)
    exact (hA1 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h64le
      hthin hge h8191 hn7933 hn16381 h19423 hall hsimp hab4 hmod128 hq6S h274 hcard2 hda
      h8e hne32 hne128).trans (le_max_left _ _)
  · by_cases ht_eq7 : t = 7
    · subst ht_eq7
      obtain ⟨hmod256, hp7S, hda, h16e, hne128⟩ :=
        Erdos1052H2H2.t7_facts h hS h5 h48 hge hpar hall hu ha
      have h128le : 128 ≤ padicValNat 2 n :=
        le_trans (by decide : 128 ≤ 2 ^ 7) (Erdos1052H2H2.le_of_pow_mul_odd hu ha)
      exact (hA2 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h128le
        hthin hge h8191 hn7933 hn16381 h19423 hall hsimp hab4 hmod256 hp7S hda h16e hne128).trans
        (le_trans (le_max_left _ _) (le_max_right _ _))
    · have ht8 : 8 ≤ t := Erdos1052H2H2.ge_eight_of_ge_six ht6 ht_eq6 ht_eq7
      obtain ⟨h256d, h256le, hz3072⟩ := Erdos1052H2H2.t8_arith ht8 hu ha hz3 hzk
      exact (hA3 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967
        h256le h256d hthin hge h8191 hn7933 hn16381 h19423 hall hsimp hab4
        ⟨t, u, z, k, ht8, hu, ha, hzS, hzeven, hz3072, hzF, hzk⟩).trans
        (le_trans (le_max_right _ _) (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R2
