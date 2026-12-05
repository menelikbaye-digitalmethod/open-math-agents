import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1 of step
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.
Credit: @DPS0340

Strengthens the 65537-kernel branch (8191, 19423 | n, a = 16 mod 32, Y5 <= 5001/5000) and
splits it into four disjoint cases by the 2-adic valuation of e = n.factorization 65537:
  (1) Because 65537 in S and prod_{z in S} (1 + 5/z) <= 5001/5000, every other kernel prime
      z in S \ {65537} satisfies 40422 <= z. Combined with the simple-prime gap q < 41348,
      this boosts the all-prime exclusion from 25000 to q < 40422.
  (2) Proves 80 <= a and rules out five more odd prime divisors {41, 43, 73, 83, 109} of a
      via forbidden prime factors {7873, 2753, 4673, 15937, 6977} < 40422 of 2^(16*d) + 1.
  (3) Proves by abundancy that 126943, 131071, 155383, 262111 cannot all be simple primes of n.
  (4) Splits e = n.factorization 65537 (given 16 | e, e % 64 != 32, e % 128 != 64) into:
      * H1: e % 32 = 16, ruling out nine odd prime divisors {3, 11, 13, 29, 43, 53, 61, 83, 101};
      * H2: e % 256 = 128, ruling out {7, 13, 41} via {23297, 3329, 31489} < 40422;
      * H3: e % 512 = 256, ruling out {3, 5, 23, 71} via {12289, 7681, 11777, 36353} < 40422;
      * H4: 512 | e (512 <= e).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

namespace Erdos1052H2H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (S_abund K_pos)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)

-- Section 1. Fast modular exponentiation via List.foldl, Lucas primality, and component sieve.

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
      have : 2 ^ r ∣ 2 * 2 ^ r := ⟨2, by ring⟩
      have h1 : (d * m) % (2 * 2 ^ r) = 2 ^ r := hm
      have h2 := Nat.div_add_mod (d * m) (2 * 2 ^ r)
      rw [h1] at h2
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

-- Section 2. Primality certificates for 126943, 131071, 155383, 262111.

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

-- Section 3. Kernel lower bound 40422, abundancy exclusion, and exponent sieves.

theorem kernel_other_ge_40422 {S : Finset ℕ} (h65 : 65537 ∈ S) (hge : ∀ z ∈ S, 25000 ≤ z)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000) :
    ∀ z ∈ S, z = 65537 ∨ 40422 ≤ z := by
  intro z hz
  by_cases hzeq : z = 65537
  · exact Or.inl hzeq
  right
  have hsub : ({z, 65537} : Finset ℕ) ⊆ S := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have hle : ∏ y ∈ ({z, 65537} : Finset ℕ), (1 + 5 / (y : ℚ)) ≤ ∏ y ∈ S, (1 + 5 / (y : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le hsub (fun _ _ => by positivity)
      (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  have hpair : (1 + 5 / (z : ℚ)) * (1 + 5 / (65537 : ℚ)) ≤ 5001 / 5000 := by
    have h2 := hle.trans hthin
    rw [Finset.prod_insert (by simp [hzeq]), Finset.prod_singleton] at h2
    exact h2
  by_contra hlt
  have hzpos : (0 : ℚ) < z := by
    have : 25000 ≤ z := hge z hz
    have : (25000 : ℚ) ≤ z := by exact_mod_cast this
    linarith
  have hzle : (z : ℚ) ≤ 40421 := by exact_mod_cast (by omega : z ≤ 40421)
  have hdiv : (5 : ℚ) / 40421 ≤ 5 / (z : ℚ) :=
    div_le_div_of_nonneg_left (by norm_num) hzpos hzle
  have hmul : (1 + 5 / (40421 : ℚ)) * (1 + 5 / (65537 : ℚ)) ≤
      (1 + 5 / (z : ℚ)) * (1 + 5 / (65537 : ℚ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  linarith [hmul.trans hpair]

theorem all_prime_lt_40422 {n : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h40 : ∀ z ∈ S, z = 65537 ∨ 40422 ≤ z)
    (hsimp : ∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) :
    ∀ q : ℕ, q.Prime → q ∣ n → q < 40422 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423 := by
  intro q hqp hqn hlt
  by_cases hq2 : q = 2
  · exact Or.inl hq2
  by_cases hsq : q ^ 2 ∣ n
  · have hqS : q ∈ S := (hS q).mpr ⟨hqp, hq2, hsq⟩
    rcases h40 q hqS with rfl | hge <;> omega
  · exact hsimp q hqp hqn hsq (lt_trans hlt (by decide))

theorem not_dvd_of_witness {n b k d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : b.Prime) (hbn : b ∣ n) (hk : ∃ r, k = 2 ^ r)
    (hmod : n.factorization b % (2 * k) = k) (hd_odd : d % 2 = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqlt : q < 40422)
    (hqnot : q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 19 ∧ q ≠ 31 ∧ q ≠ 223 ∧ q ≠ 607 ∧
      q ≠ 3967 ∧ q ≠ 8191 ∧ q ≠ 19423)
    (hall : ∀ p : ℕ, p.Prime → p ∣ n → p < 40422 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607 ∨ p = 3967 ∨
        p = 8191 ∨ p = 19423)
    (hdvd : q ∣ b ^ (k * d) + 1) : ¬ d ∣ n.factorization b := by
  intro hd
  have hrm := mod_mul_two_pow hk hmod hd_odd hd
  have hqn := component_dvd h hb hbn hq hq2 (lift_odd_dvd hrm hdvd)
  rcases hall q hq hqn hqlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all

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

theorem a_ge_80 {a : ℕ} (h48 : 48 ≤ a) (h32 : a % 32 = 16) (hn3 : ¬ 3 ∣ a) : 80 ≤ a := by
  have : a ≠ 48 := fun h => hn3 ⟨16, h⟩
  omega

theorem e65_cases {e : ℕ} (h16 : 16 ∣ e) (h64 : e % 64 ≠ 32) (h128 : e % 128 ≠ 64)
    (he0 : 1 ≤ e) :
    e % 32 = 16 ∨ e % 256 = 128 ∨ e % 512 = 256 ∨ (512 ∣ e ∧ 512 ≤ e) := by
  obtain ⟨k, rfl⟩ := h16
  omega

theorem excl_a_nine {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h48 : 48 ≤ padicValNat 2 n) (h32 : padicValNat 2 n % 32 = 16)
    (hprev : ∀ d ∈ ({3, 7, 17, 31} : Finset ℕ), ¬ d ∣ padicValNat 2 n)
    (hall : ∀ q : ℕ, q.Prime → q ∣ n → q < 40422 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) :
    ∀ d ∈ ({3, 7, 17, 31, 41, 43, 73, 83, 109} : Finset ℕ), ¬ d ∣ padicValNat 2 n := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide) h48)
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hmod2 : n.factorization 2 % (2 * 16) = 16 := by rw [hf2]; exact h32
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hprev 3 (by decide)
  · exact hprev 7 (by decide)
  · exact hprev 17 (by decide)
  · exact hprev 31 (by decide)
  · rw [← hf2]
    exact not_dvd_of_witness h Nat.prime_two h2 ⟨4, rfl⟩ hmod2 (by decide)
      (by norm_num : Nat.Prime 7873) (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 7873) (b := 2) (a := 656) (by decide)
        [true, false, true, false, false, true, false, false, false, false] (by decide) (by decide))
  · rw [← hf2]
    exact not_dvd_of_witness h Nat.prime_two h2 ⟨4, rfl⟩ hmod2 (by decide)
      (by norm_num : Nat.Prime 2753) (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 2753) (b := 2) (a := 688) (by decide)
        [true, false, true, false, true, true, false, false, false, false] (by decide) (by decide))
  · rw [← hf2]
    exact not_dvd_of_witness h Nat.prime_two h2 ⟨4, rfl⟩ hmod2 (by decide)
      (by norm_num : Nat.Prime 4673) (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 4673) (b := 2) (a := 1168) (by decide)
        [true, false, false, true, false, false, true, false, false, false, false] (by decide) (by decide))
  · rw [← hf2]
    exact not_dvd_of_witness h Nat.prime_two h2 ⟨4, rfl⟩ hmod2 (by decide)
      (by norm_num : Nat.Prime 15937) (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 15937) (b := 2) (a := 1328) (by decide)
        [true, false, true, false, false, true, true, false, false, false, false] (by decide) (by decide))
  · rw [← hf2]
    exact not_dvd_of_witness h Nat.prime_two h2 ⟨4, rfl⟩ hmod2 (by decide)
      (by norm_num : Nat.Prime 6977) (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 6977) (b := 2) (a := 1744) (by decide)
        [true, true, false, true, true, false, true, false, false, false, false] (by decide) (by decide))

theorem excl_e16_nine {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp65 : Nat.Prime 65537) (h65n : 65537 ∣ n)
    (he : n.factorization 65537 % 32 = 16)
    (hall : ∀ q : ℕ, q.Prime → q ∣ n → q < 40422 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) :
    ∀ d ∈ ({3, 11, 13, 29, 43, 53, 61, 83, 101} : Finset ℕ), ¬ d ∣ n.factorization 65537 := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_dvd_of_witness h hp65 h65n ⟨4, rfl⟩ he (by decide)
      (by norm_num : Nat.Prime 193) (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 193) (b := 65537) (a := 48) (by decide)
        [true, true, false, false, false, false] (by decide) (by decide))
  · exact not_dvd_of_witness h hp65 h65n ⟨4, rfl⟩ he (by decide)
      (by norm_num : Nat.Prime 14081) (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 14081) (b := 65537) (a := 176) (by decide)
        [true, false, true, true, false, false, false, false] (by decide) (by decide))
  · exact not_dvd_of_witness h hp65 h65n ⟨4, rfl⟩ he (by decide)
      (by norm_num : Nat.Prime 1249) (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 1249) (b := 65537) (a := 208) (by decide)
        [true, true, false, true, false, false, false, false] (by decide) (by decide))
  · exact not_dvd_of_witness h hp65 h65n ⟨4, rfl⟩ he (by decide)
      (by norm_num : Nat.Prime 929) (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 929) (b := 65537) (a := 464) (by decide)
        [true, true, true, false, true, false, false, false, false] (by decide) (by decide))
  · exact not_dvd_of_witness h hp65 h65n ⟨4, rfl⟩ he (by decide)
      (by norm_num : Nat.Prime 4129) (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 4129) (b := 65537) (a := 688) (by decide)
        [true, false, true, false, true, true, false, false, false, false] (by decide) (by decide))
  · exact not_dvd_of_witness h hp65 h65n ⟨4, rfl⟩ he (by decide)
      (by norm_num : Nat.Prime 1697) (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 1697) (b := 65537) (a := 848) (by decide)
        [true, true, false, true, false, true, false, false, false, false] (by decide) (by decide))
  · exact not_dvd_of_witness h hp65 h65n ⟨4, rfl⟩ he (by decide)
      (by norm_num : Nat.Prime 5857) (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 5857) (b := 65537) (a := 976) (by decide)
        [true, true, true, true, false, true, false, false, false, false] (by decide) (by decide))
  · exact not_dvd_of_witness h hp65 h65n ⟨4, rfl⟩ he (by decide)
      (by norm_num : Nat.Prime 2657) (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 2657) (b := 65537) (a := 1328) (by decide)
        [true, false, true, false, false, true, true, false, false, false, false] (by decide) (by decide))
  · exact not_dvd_of_witness h hp65 h65n ⟨4, rfl⟩ he (by decide)
      (by norm_num : Nat.Prime 9697) (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 9697) (b := 65537) (a := 1616) (by decide)
        [true, true, false, false, true, false, true, false, false, false, false] (by decide) (by decide))

theorem excl_e128_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp65 : Nat.Prime 65537) (h65n : 65537 ∣ n)
    (he : n.factorization 65537 % 256 = 128)
    (hall : ∀ q : ℕ, q.Prime → q ∣ n → q < 40422 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) :
    ∀ d ∈ ({7, 13, 41} : Finset ℕ), ¬ d ∣ n.factorization 65537 := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · exact not_dvd_of_witness h hp65 h65n ⟨7, rfl⟩ he (by decide)
      (by norm_num : Nat.Prime 23297) (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 23297) (b := 65537) (a := 896) (by decide)
        [true, true, true, false, false, false, false, false, false, false] (by decide) (by decide))
  · exact not_dvd_of_witness h hp65 h65n ⟨7, rfl⟩ he (by decide)
      (by norm_num : Nat.Prime 3329) (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 3329) (b := 65537) (a := 1664) (by decide)
        [true, true, false, true, false, false, false, false, false, false, false] (by decide) (by decide))
  · exact not_dvd_of_witness h hp65 h65n ⟨7, rfl⟩ he (by decide)
      (by norm_num : Nat.Prime 31489) (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 31489) (b := 65537) (a := 5248) (by decide)
        [true, false, true, false, false, true, false, false, false, false, false, false, false]
        (by decide) (by decide))

theorem excl_e256_four {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp65 : Nat.Prime 65537) (h65n : 65537 ∣ n)
    (he : n.factorization 65537 % 512 = 256)
    (hall : ∀ q : ℕ, q.Prime → q ∣ n → q < 40422 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) :
    ∀ d ∈ ({3, 5, 23, 71} : Finset ℕ), ¬ d ∣ n.factorization 65537 := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact not_dvd_of_witness h hp65 h65n ⟨8, rfl⟩ he (by decide)
      (by norm_num : Nat.Prime 12289) (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 12289) (b := 65537) (a := 768) (by decide)
        [true, true, false, false, false, false, false, false, false, false] (by decide) (by decide))
  · exact not_dvd_of_witness h hp65 h65n ⟨8, rfl⟩ he (by decide)
      (by norm_num : Nat.Prime 7681) (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 7681) (b := 65537) (a := 1280) (by decide)
        [true, false, true, false, false, false, false, false, false, false, false] (by decide) (by decide))
  · exact not_dvd_of_witness h hp65 h65n ⟨8, rfl⟩ he (by decide)
      (by norm_num : Nat.Prime 11777) (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 11777) (b := 65537) (a := 5888) (by decide)
        [true, false, true, true, true, false, false, false, false, false, false, false, false]
        (by decide) (by decide))
  · exact not_dvd_of_witness h hp65 h65n ⟨8, rfl⟩ he (by decide)
      (by norm_num : Nat.Prime 36353) (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 36353) (b := 65537) (a := 18176) (by decide)
        [true, false, false, false, true, true, true, false, false, false, false, false, false, false, false]
        (by decide) (by decide))

end Erdos1052H2H1

-- H1: e(65537) = 16 mod 32, with 9 forbidden odd prime divisors of e(65537), 9 of a,
-- a >= 80, all-prime exclusion q < 40422, other kernel primes >= 40422, and 4-prime abundancy.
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
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, z = 65537 ∨ 40422 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 40422 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    ¬ (126943 ∣ n ∧ ¬ 126943 ^ 2 ∣ n ∧ 131071 ∣ n ∧ ¬ 131071 ^ 2 ∣ n ∧
       155383 ∣ n ∧ ¬ 155383 ^ 2 ∣ n ∧ 262111 ∣ n ∧ ¬ 262111 ^ 2 ∣ n) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    (∀ d ∈ ({3, 7, 17, 31, 41, 43, 73, 83, 109} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    n.factorization 65537 % 32 = 16 →
    (∀ d ∈ ({3, 11, 13, 29, 43, 53, 61, 83, 101} : Finset ℕ), ¬ d ∣ n.factorization 65537) →
    padicValNat 2 n ≤ A

-- H2: e(65537) = 128 mod 256, with forbidden odd prime divisors {7, 13, 41} of e(65537).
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
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, z = 65537 ∨ 40422 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 40422 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    ¬ (126943 ∣ n ∧ ¬ 126943 ^ 2 ∣ n ∧ 131071 ∣ n ∧ ¬ 131071 ^ 2 ∣ n ∧
       155383 ∣ n ∧ ¬ 155383 ^ 2 ∣ n ∧ 262111 ∣ n ∧ ¬ 262111 ^ 2 ∣ n) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    (∀ d ∈ ({3, 7, 17, 31, 41, 43, 73, 83, 109} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    n.factorization 65537 % 256 = 128 →
    (∀ d ∈ ({7, 13, 41} : Finset ℕ), ¬ d ∣ n.factorization 65537) →
    padicValNat 2 n ≤ A

-- H3: e(65537) = 256 mod 512, with forbidden odd prime divisors {3, 5, 23, 71} of e(65537).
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
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, z = 65537 ∨ 40422 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 40422 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    ¬ (126943 ∣ n ∧ ¬ 126943 ^ 2 ∣ n ∧ 131071 ∣ n ∧ ¬ 131071 ^ 2 ∣ n ∧
       155383 ∣ n ∧ ¬ 155383 ^ 2 ∣ n ∧ 262111 ∣ n ∧ ¬ 262111 ^ 2 ∣ n) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    (∀ d ∈ ({3, 7, 17, 31, 41, 43, 73, 83, 109} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    n.factorization 65537 % 512 = 256 →
    (∀ d ∈ ({3, 5, 23, 71} : Finset ℕ), ¬ d ∣ n.factorization 65537) →
    padicValNat 2 n ≤ A

-- H4: 512 | e(65537) (hence 512 <= e(65537)).
def H4 : Prop :=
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
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, z = 65537 ∨ 40422 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 40422 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    ¬ (126943 ∣ n ∧ ¬ 126943 ^ 2 ∣ n ∧ 131071 ∣ n ∧ ¬ 131071 ^ 2 ∣ n ∧
       155383 ∣ n ∧ ¬ 155383 ^ 2 ∣ n ∧ 262111 ∣ n ∧ ¬ 262111 ^ 2 ∣ n) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    (∀ d ∈ ({3, 7, 17, 31, 41, 43, 73, 83, 109} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    512 ∣ n.factorization 65537 → 512 ≤ n.factorization 65537 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩
  refine ⟨max A1 (max A2 (max A3 A4)), fun n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres
    h16 h64 h31 h223 h607 h3967 h48 hthin hge h8191 hn7933 hn16381 h19423 hsimp h32 h65S
    he16 he64 he128 hda => ?_⟩
  have h40 := Erdos1052H2H1.kernel_other_ge_40422 h65S hge hthin
  have hall := Erdos1052H2H1.all_prime_lt_40422 hS h40 hsimp
  have hda9 := Erdos1052H2H1.excl_a_nine h h48 h32 hda hall
  have h80 := Erdos1052H2H1.a_ge_80 h48 h32 (hda 3 (by decide))
  have hab4 := Erdos1052H2H1.abundancy_four_excl h hS hadm1 h48 hge h3 h5 h7 h19 h31
    h223 h607 h3967 h8191 h19423
  obtain ⟨hp65, _, h65sq⟩ := (hS 65537).mp h65S
  have h65n : 65537 ∣ n := dvd_trans (dvd_pow_self 65537 (by decide)) h65sq
  have hepos : 1 ≤ n.factorization 65537 := hp65.factorization_pos_of_dvd h.2.ne' h65n
  rcases Erdos1052H2H1.e65_cases he16 he64 he128 hepos with he32 | he256 | he512 | ⟨h512d, h512le⟩
  · have hde := Erdos1052H2H1.excl_e16_nine h hp65 h65n he32 hall
    exact (hA1 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h80
      hthin h40 h8191 hn7933 hn16381 h19423 hall hsimp hab4 h32 h65S hda9 he32 hde).trans
      (le_max_left _ _)
  · have hde := Erdos1052H2H1.excl_e128_three h hp65 h65n he256 hall
    exact (hA2 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h80
      hthin h40 h8191 hn7933 hn16381 h19423 hall hsimp hab4 h32 h65S hda9 he256 hde).trans
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · have hde := Erdos1052H2H1.excl_e256_four h hp65 h65n he512 hall
    exact (hA3 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h80
      hthin h40 h8191 hn7933 hn16381 h19423 hall hsimp hab4 h32 h65S hda9 he512 hde).trans
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  · exact (hA4 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h80
      hthin h40 h8191 hn7933 hn16381 h19423 hall hsimp hab4 h32 h65S hda9 h512d h512le).trans
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
