import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1

/-!
# All-prime cutoff, mod-3 exclusion, and 4-way e(3967) split in the 3967-in-S family

Splits `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2` (`3967 ∈ S`, `S.card ≤ 4`)
into four branches according to the 2-adic valuation of `e(3967) = n.factorization 3967`:
- Proves unconditionally via admissibility and abundancy that:
  (1) every `z ∈ S \ {3967}` satisfies `7756 ≤ z`;
  (2) every simple prime outside `{3, 5, 7, 19, 31, 223, 607}` satisfies `2224 ≤ q`, boosting the
      all-prime exclusion from `q < 152` to `q < 2224`;
  (3) every prime `q ∣ n` with `q % 3 = 2` outside `{2, 5}` lies in `S \ {3967}` with even
      exponent and therefore satisfies `7756 ≤ q`.
- Derives forbidden odd divisors of `a = padicValNat 2 n`:
  - `a % 32 = 16` rules out `3, 7, 17 ∣ a` (via `193, 449, 5441`);
  - `a % 128 = 64` rules out `3, 13 ∣ a` (via `769, 3329`).
- Proves 15 forbidden residues on `e(3967)` (`d ∈ {3, 5, 6, 8, 9, 11, 13, 14, 17, 21, 22, 23, 26, 28, 29}`)
  and splits 4-way on `e(3967)`:
  - `H1`: `Odd (e(3967))`, forcing `7 ≤ e(3967)` and ruling out `3, 5, 11, 13, 17, 23, 29 ∣ e(3967)`;
  - `H2`: `e(3967) % 4 = 2`, forcing Lucas-certified `1573709 ∈ S ∧ Even (e(1573709))` and ruling
    out `3, 7, 11, 13 ∣ e(3967)`;
  - `H3`: `e(3967) % 8 = 4`, forcing Lucas-certified `123827985096961 ∣ n` and ruling out `7 ∣ e(3967)`;
  - `H4`: `16 ∣ e(3967)` (since `e(3967) % 16 ≠ 8` via `17 ∣ 3967^8 + 1`).
-/

namespace Erdos1052H3H1H2R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

theorem one_add_pow_dvd_of_odd_mul {b d e : ℕ} (hmod : e % (2 * d) = d) :
    1 + b ^ d ∣ 1 + b ^ e := by
  have he : e = d * (2 * (e / (2 * d)) + 1) := by
    have hh := Nat.div_add_mod e (2 * d)
    rw [hmod] at hh
    nlinarith only [hh]
  have ht := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 (n := 2 * (e / (2 * d)) + 1) ⟨_, rfl⟩
  rw [one_pow, ← pow_mul, ← he, add_comm, add_comm (b ^ e)] at ht
  exact ht

theorem two_dvd_of_three_five {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h3n : 3 ∣ n) (h5n : 5 ∣ n) : 2 ∣ n := by
  have hn : n ≠ 0 := h.2.ne'
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn⟩
  have h5pf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5n, hn⟩
  have h2_3 : 2 ∣ 1 + 3 ^ n.factorization 3 := by
    have : 3 ^ n.factorization 3 % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    omega
  have h2_5 : 2 ∣ 1 + 5 ^ n.factorization 5 := by
    have : 5 ^ n.factorization 5 % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    omega
  have h4 : 2 * 2 ∣ 2 * n := by
    rw [← prod_eq_two_mul h, ← Finset.mul_prod_erase _ _ h3pf,
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨by decide, h5pf⟩), ← mul_assoc]
    exact Dvd.dvd.mul_right (mul_dvd_mul h2_3 h2_5) _
  exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp h4

theorem zmod_pow_foldl {m a : ℕ} : ∀ (bits : List Bool) (acc e : ℕ),
    (a : ZMod m) ^ e = (acc : ZMod m) →
    (a : ZMod m) ^ (bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) e) =
      ((bits.foldl (fun x b => if b then (x * x % m) * a % m else x * x % m) acc : ℕ) : ZMod m)
  | [], _, _, h => h
  | false :: bs, acc, e, h => by
    simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
    refine zmod_pow_foldl bs (acc * acc % m) (2 * e) ?_
    rw [show 2 * e = e + e by omega, pow_add, h, ZMod.natCast_mod, Nat.cast_mul]
  | true :: bs, acc, e, h => by
    simp only [List.foldl_cons, ↓reduceIte]
    refine zmod_pow_foldl bs ((acc * acc % m) * a % m) (2 * e + 1) ?_
    rw [show 2 * e + 1 = e + e + 1 by omega, pow_succ, pow_add, h]
    simp only [ZMod.natCast_mod, Nat.cast_mul]

theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := fun h' =>
  h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using h'))

theorem zmod_pow_val_bits {p a e r : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) 0 = e)
    (hr : bits.foldl (fun x b => if b then (x * x % p) * a % p else x * x % p) 1 = r) :
    (a : ZMod p) ^ e = ((r : ℕ) : ZMod p) := by
  have h := zmod_pow_foldl (m := p) (a := a) bits 1 0 (by simp)
  rw [he, hr] at h
  exact h

theorem zmod_pow_one_bits {p a e : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) 0 = e)
    (hr : bits.foldl (fun x b => if b then (x * x % p) * a % p else x * x % p) 1 = 1) :
    (a : ZMod p) ^ e = 1 := by
  simpa using zmod_pow_val_bits (p := p) (a := a) (e := e) (r := 1) bits he hr

theorem zmod_pow_ne_one_bits {p a e : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) 0 = e)
    (hr : bits.foldl (fun x b => if b then (x * x % p) * a % p else x * x % p) 1 % p ≠ 1 % p) :
    (a : ZMod p) ^ e ≠ 1 := by
  have h := zmod_pow_foldl (m := p) (a := a) bits 1 0 (by simp)
  rw [he] at h
  rw [h]
  exact zmod_ne_one hr

theorem zmod_pow_chunk {p a b q r e c1 c2 c3 : ℕ}
    (he : e = q * b + r)
    (h1 : (a : ZMod p) ^ b = ((c1 : ℕ) : ZMod p))
    (h2 : ((c1 : ℕ) : ZMod p) ^ q = ((c2 : ℕ) : ZMod p))
    (h3 : (a : ZMod p) ^ r = ((c3 : ℕ) : ZMod p)) :
    (a : ZMod p) ^ e = (((c2 * c3 % p : ℕ) : ZMod p)) := by
  rw [he, pow_add, mul_comm q b, pow_mul, h1, h2, h3, ← Nat.cast_mul, ZMod.natCast_mod]

theorem dvd_pow_add_one_bits {b p d : ℕ} (hp : 1 < p) (bits : List Bool)
    (he : bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) 0 = d)
    (hr : bits.foldl (fun x bit => if bit then (x * x % p) * b % p else x * x % p) 1 = p - 1) :
    p ∣ b ^ d + 1 := by
  have h := zmod_pow_val_bits (p := p) (a := b) (e := d) (r := p - 1) bits he hr
  have h0 : ((b ^ d + 1 : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [h]
    have h1 : ((p - 1 : ℕ) : ZMod p) + 1 = ((p : ℕ) : ZMod p) := by
      have : p - 1 + 1 = p := by omega
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) this
    rw [h1, ZMod.natCast_self]
  exact (ZMod.natCast_eq_zero_iff _ _).mp h0

theorem prime_1573709 : Nat.Prime 1573709 := by
  refine lucas_primality 1573709 (2 : ZMod 1573709) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_one_bits (p := 1573709) (a := 2) (e := 1573708)
      [true, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true, true, false, false]
      (by decide) (by decide)
  · have e : 1573709 - 1 = 2 ^ 2 * (397 * 991) := by norm_num
    rw [e] at hd
    rcases hq.dvd_mul.mp hd with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)]
      exact zmod_pow_ne_one_bits (p := 1573709) (a := 2) (e := 786854)
        [true, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true, true, false]
        (by decide) (by decide)
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2]
        exact zmod_pow_ne_one_bits (p := 1573709) (a := 2) (e := 3964)
          [true, true, true, true, false, true, true, true, true, true, false, false]
          (by decide) (by decide)
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2]
        exact zmod_pow_ne_one_bits (p := 1573709) (a := 2) (e := 1588)
          [true, true, false, false, false, true, true, false, true, false, false]
          (by decide) (by decide)

theorem prime_123827985096961 : Nat.Prime 123827985096961 := by
  have hbase : (7 : ZMod 123827985096961) ^ 16777216 = ((33035646980234 : ℕ) : ZMod 123827985096961) :=
    zmod_pow_val_bits (p := 123827985096961) (a := 7) (e := 16777216) (r := 33035646980234)
      [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
      (by decide) (by decide)
  refine lucas_primality 123827985096961 (7 : ZMod 123827985096961) ?_ (fun q hq hd => ?_)
  · have hq0 : ((33035646980234 : ℕ) : ZMod 123827985096961) ^ 7380723 =
        ((72066979103118 : ℕ) : ZMod 123827985096961) :=
      zmod_pow_val_bits (p := 123827985096961) (a := 33035646980234) (e := 7380723) (r := 72066979103118)
        [true, true, true, false, false, false, false, true, false, false, true, true, true, true, false, true, true, true, true, false, false, true, true]
        (by decide) (by decide)
    have hr0 : (7 : ZMod 123827985096961) ^ 1089792 = ((33199374141113 : ℕ) : ZMod 123827985096961) :=
      zmod_pow_val_bits (p := 123827985096961) (a := 7) (e := 1089792) (r := 33199374141113)
        [true, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false]
        (by decide) (by decide)
    have hc := zmod_pow_chunk (b := 16777216) (q := 7380723) (r := 1089792) (e := 123827985096960) (by norm_num) hbase hq0 hr0
    simpa [Nat.cast_ofNat, show 72066979103118 * 33199374141113 % 123827985096961 = 1 by decide] using hc
  · have e : 123827985096961 - 1 = 2 ^ 8 * (3 * (5 * (31 * (661 * 1573709)))) := by norm_num
    rw [e] at hd
    rcases hq.dvd_mul.mp hd with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)]
      have hq0 : ((33035646980234 : ℕ) : ZMod 123827985096961) ^ 3690361 =
          ((161888236636 : ℕ) : ZMod 123827985096961) :=
        zmod_pow_val_bits (p := 123827985096961) (a := 33035646980234) (e := 3690361) (r := 161888236636)
          [true, true, true, false, false, false, false, true, false, false, true, true, true, true, false, true, true, true, true, false, false, true]
          (by decide) (by decide)
      have hr0 : (7 : ZMod 123827985096961) ^ 8933504 = ((26398325606688 : ℕ) : ZMod 123827985096961) :=
        zmod_pow_val_bits (p := 123827985096961) (a := 7) (e := 8933504) (r := 26398325606688)
          [true, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false]
          (by decide) (by decide)
      have hc := zmod_pow_chunk (b := 16777216) (q := 3690361) (r := 8933504) (e := 61913992548480) (by norm_num) hbase hq0 hr0
      simp only [Nat.cast_ofNat] at hc
      rw [show (123827985096961 - 1) / 2 = 61913992548480 by norm_num, hc]
      exact zmod_ne_one (by decide)
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2]
        have hq0 : ((33035646980234 : ℕ) : ZMod 123827985096961) ^ 2460241 =
            ((35564406464672 : ℕ) : ZMod 123827985096961) :=
          zmod_pow_val_bits (p := 123827985096961) (a := 33035646980234) (e := 2460241) (r := 35564406464672)
            [true, false, false, true, false, true, true, false, false, false, true, false, true, false, false, true, false, true, false, false, false, true]
            (by decide) (by decide)
        have hr0 : (7 : ZMod 123827985096961) ^ 363264 = ((53960464568237 : ℕ) : ZMod 123827985096961) :=
          zmod_pow_val_bits (p := 123827985096961) (a := 7) (e := 363264) (r := 53960464568237)
            [true, false, true, true, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false]
            (by decide) (by decide)
        have hc := zmod_pow_chunk (b := 16777216) (q := 2460241) (r := 363264) (e := 41275995032320) (by norm_num) hbase hq0 hr0
        simp only [Nat.cast_ofNat] at hc
        rw [show (123827985096961 - 1) / 3 = 41275995032320 by norm_num, hc]
        exact zmod_ne_one (by decide)
      · rcases hq.dvd_mul.mp h2 with h3 | h3
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3]
          have hq0 : ((33035646980234 : ℕ) : ZMod 123827985096961) ^ 1476144 =
              ((34892473890946 : ℕ) : ZMod 123827985096961) :=
            zmod_pow_val_bits (p := 123827985096961) (a := 33035646980234) (e := 1476144) (r := 34892473890946)
              [true, false, true, true, false, true, false, false, false, false, true, true, false, false, false, true, true, false, false, false, false]
              (by decide) (by decide)
          have hr0 : (7 : ZMod 123827985096961) ^ 10284288 = ((107508527468873 : ℕ) : ZMod 123827985096961) :=
            zmod_pow_val_bits (p := 123827985096961) (a := 7) (e := 10284288) (r := 107508527468873)
              [true, false, false, true, true, true, false, false, true, true, true, false, true, true, false, true, false, false, false, false, false, false, false, false]
              (by decide) (by decide)
          have hc := zmod_pow_chunk (b := 16777216) (q := 1476144) (r := 10284288) (e := 24765597019392) (by norm_num) hbase hq0 hr0
          simp only [Nat.cast_ofNat] at hc
          rw [show (123827985096961 - 1) / 5 = 24765597019392 by norm_num, hc]
          exact zmod_ne_one (by decide)
        · rcases hq.dvd_mul.mp h3 with h4 | h4
          · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h4]
            have hq0 : ((33035646980234 : ℕ) : ZMod 123827985096961) ^ 238087 =
                ((45335273301101 : ℕ) : ZMod 123827985096961) :=
              zmod_pow_val_bits (p := 123827985096961) (a := 33035646980234) (e := 238087) (r := 45335273301101)
                [true, true, true, false, true, false, false, false, true, false, false, false, false, false, false, true, true, true]
                (by decide) (by decide)
            have hr0 : (7 : ZMod 123827985096961) ^ 14106368 = ((65449881153186 : ℕ) : ZMod 123827985096961) :=
              zmod_pow_val_bits (p := 123827985096961) (a := 7) (e := 14106368) (r := 65449881153186)
                [true, true, false, true, false, true, true, true, false, false, true, true, true, true, true, true, false, false, false, false, false, false, false, false]
                (by decide) (by decide)
            have hc := zmod_pow_chunk (b := 16777216) (q := 238087) (r := 14106368) (e := 3994451132160) (by norm_num) hbase hq0 hr0
            simp only [Nat.cast_ofNat] at hc
            rw [show (123827985096961 - 1) / 31 = 3994451132160 by norm_num, hc]
            exact zmod_ne_one (by decide)
          · rcases hq.dvd_mul.mp h4 with h5 | h5
            · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5]
              have hq0 : ((33035646980234 : ℕ) : ZMod 123827985096961) ^ 11165 =
                  ((12756316059170 : ℕ) : ZMod 123827985096961) :=
                zmod_pow_val_bits (p := 123827985096961) (a := 33035646980234) (e := 11165) (r := 12756316059170)
                  [true, false, true, false, true, true, true, false, false, true, true, true, false, true]
                  (by decide) (by decide)
              have hr0 : (7 : ZMod 123827985096961) ^ 16702720 = ((49418977801687 : ℕ) : ZMod 123827985096961) :=
                zmod_pow_val_bits (p := 123827985096961) (a := 7) (e := 16702720) (r := 49418977801687)
                  [true, true, true, true, true, true, true, false, true, true, false, true, true, true, false, true, false, false, false, false, false, false, false, false]
                  (by decide) (by decide)
              have hc := zmod_pow_chunk (b := 16777216) (q := 11165) (r := 16702720) (e := 187334319360) (by norm_num) hbase hq0 hr0
              simp only [Nat.cast_ofNat] at hc
              rw [show (123827985096961 - 1) / 661 = 187334319360 by norm_num, hc]
              exact zmod_ne_one (by decide)
            · rw [(Nat.prime_dvd_prime_iff_eq hq prime_1573709).mp h5]
              have hq0 : ((33035646980234 : ℕ) : ZMod 123827985096961) ^ 4 =
                  ((38665008728232 : ℕ) : ZMod 123827985096961) :=
                zmod_pow_val_bits (p := 123827985096961) (a := 33035646980234) (e := 4) (r := 38665008728232)
                  [true, false, false] (by decide) (by decide)
              have hr0 : (7 : ZMod 123827985096961) ^ 11576576 = ((69513196016238 : ℕ) : ZMod 123827985096961) :=
                zmod_pow_val_bits (p := 123827985096961) (a := 7) (e := 11576576) (r := 69513196016238)
                  [true, false, true, true, false, false, false, false, true, false, true, false, false, true, false, true, false, false, false, false, false, false, false, false]
                  (by decide) (by decide)
              have hc := zmod_pow_chunk (b := 16777216) (q := 4) (r := 11576576) (e := 78685440) (by norm_num) hbase hq0 hr0
              simp only [Nat.cast_ofNat] at hc
              rw [show (123827985096961 - 1) / 1573709 = 78685440 by norm_num, hc]
              exact zmod_ne_one (by decide)

theorem mem_S_ge_2100 {S : Finset ℕ}
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {z : ℕ} (hz : z ∈ S) : 2100 ≤ z := by
  have h1 : ∀ w ∈ S, (1 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    intro w hw
    have hw' : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast (hadm w hw).2
    rw [one_le_div (by linarith)]
    linarith
  have hsingle : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤
      ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) := by
    have := Finset.prod_le_prod_of_subset_of_one_le (s := {z}) (t := S)
      (Finset.singleton_subset_iff.mpr hz)
      (fun w hw => zero_le_one.trans (h1 w (Finset.singleton_subset_iff.mpr hz hw)))
      (fun w hw _ => h1 w hw)
    simpa using this
  have hle := hsingle.trans hprod
  have hcard1 : (1 : ℚ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr ⟨z, hz⟩
  have hzc : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm z hz).2
  have hden : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
  rw [div_le_div_iff₀ hden (by norm_num)] at hle
  have hz2100 : (2100 : ℚ) ≤ z := by linarith
  exact_mod_cast hz2100

theorem mem_S_ne_3967_ge_7756 {S : Finset ℕ}
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3967 : 3967 ∈ S) {z : ℕ} (hz : z ∈ S) (hne : z ≠ 3967) : 7756 ≤ z := by
  have h1 : ∀ w ∈ S, (1 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    intro w hw
    have hw' : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast (hadm w hw).2
    rw [one_le_div (by linarith)]
    linarith
  have hsub : ({3967, z} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard2 : 2 ≤ S.card := by
    have : ({3967, z} : Finset ℕ).card = 2 := Finset.card_pair hne.symm
    exact this ▸ Finset.card_le_card hsub
  have hpair : (((3967 : ℚ) + 1) / ((3967 : ℚ) - 2 - (S.card : ℚ))) *
      (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤
      ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) := by
    have hle := Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun w hw => zero_le_one.trans (h1 w (hsub hw))) (fun w hw _ => h1 w hw)
    rw [Finset.prod_pair hne.symm] at hle
    exact hle
  have hle := hpair.trans hprod
  have hc2 : (2 : ℚ) ≤ S.card := by exact_mod_cast hcard2
  have hzc : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm z hz).2
  have h3c : (S.card : ℚ) + 3 ≤ 3967 := by exact_mod_cast (hadm 3967 h3967).2
  have hdenz : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
  have hden3 : (0 : ℚ) < (3967 : ℚ) - 2 - (S.card : ℚ) := by linarith
  have hmon3 : (3968 / 3963 : ℚ) ≤ ((3967 : ℚ) + 1) / ((3967 : ℚ) - 2 - (S.card : ℚ)) := by
    rw [div_le_div_iff₀ (by norm_num) hden3]; linarith
  have hmonz : ((z : ℚ) + 1) / ((z : ℚ) - 4) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    rw [div_le_div_iff₀ (by linarith) hdenz]; nlinarith
  have hcomb : (3968 / 3963 : ℚ) * (((z : ℚ) + 1) / ((z : ℚ) - 4)) ≤ 2101 / 2097 :=
    (mul_le_mul hmon3 hmonz (div_nonneg (by linarith) (by linarith))
      (div_nonneg (by norm_num) (by linarith))).trans hle
  have hdiv : ((z : ℚ) + 1) / ((z : ℚ) - 4) ≤ 2775421 / 2773632 := by
    have hstep : ((z : ℚ) + 1) / ((z : ℚ) - 4) ≤ (2101 / 2097) / (3968 / 3963) := by
      rw [le_div_iff₀ (by norm_num)]; linarith
    exact hstep.trans (by norm_num)
  rw [div_le_iff₀ (by linarith : (0 : ℚ) < (z : ℚ) - 4)] at hdiv
  by_contra! hlt
  have hz' : (z : ℚ) ≤ 7755 := by exact_mod_cast (show z ≤ 7755 by omega)
  linarith only [hdiv, hz']

theorem abundancy_subset {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (E : Finset ℕ)
    (hs : E ⊆ n.primeFactors) (he : ∀ z ∈ E, n.factorization z = 1) :
    (∏ z ∈ E, ((z : ℚ) + 1) / z) ≤ 2 := by
  let f (r : ℕ) : ℚ := (1 + ((r ^ n.factorization r : ℕ) : ℚ)) / (r ^ n.factorization r : ℕ)
  have hf (r : ℕ) (hr : r ∈ n.primeFactors) : 1 ≤ f r := by
    have hr' : 0 < r := (Nat.prime_of_mem_primeFactors hr).pos
    dsimp [f]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hall : (∏ r ∈ n.primeFactors, f r) = 2 := by
    dsimp only [f]
    rw [Finset.prod_div_distrib]
    have h₁ : (∏ r ∈ n.primeFactors, (1 + ((r ^ n.factorization r : ℕ) : ℚ))) = 2 * (n : ℚ) := by
      exact_mod_cast prod_eq_two_mul h
    have h₂ : (∏ r ∈ n.primeFactors, ((r ^ n.factorization r : ℕ) : ℚ)) = n := by
      exact_mod_cast prod_primeFactors_pow_self h.2.ne'
    rw [h₁, h₂]
    have hn : (n : ℚ) ≠ 0 := by exact_mod_cast h.2.ne'
    field_simp
  rw [← hall]
  calc
    _ = ∏ r ∈ E, f r := Finset.prod_congr rfl fun r hr => by simp [f, he r hr, add_comm]
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hs
      (fun r hr => zero_le_one.trans (hf r (hs hr))) (fun r hr _ => hf r hr)

theorem simple_ge_2224 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hcore : ∀ z ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), n.factorization z = 1)
    {q : ℕ} (hq : q.Prime) (he : n.factorization q = 1)
    (hnew : q ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) : 2224 ≤ q := by
  let E : Finset ℕ := {3, 5, 7, 19, 31, 223, 607}
  have exp1 (z : ℕ) (hz : z ∈ insert q E) : n.factorization z = 1 := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact he
    · exact hcore z hz
  have hs : insert q E ⊆ n.primeFactors := by
    intro z hz
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (by rw [exp1 z hz]; decide)
  have H := abundancy_subset h (insert q E) hs exp1
  rw [Finset.prod_insert (show q ∉ E from hnew)] at H
  have hh : (∏ z ∈ E, ((z : ℚ) + 1) / z) = 8388608 / 4196191 := by
    norm_num [E, Finset.prod_insert]
  rw [hh] at H
  have hqp : 0 < (q : ℚ) := by exact_mod_cast hq.pos
  have H' := (div_le_iff₀ hqp).mp (show ((q : ℚ) + 1) / q ≤ 2 / (8388608 / 4196191) by
    apply (le_div_iff₀ (by norm_num)).mpr
    exact H)
  have h2223 : 2223 ≤ q := by
    by_contra hlt
    have hq' : (q : ℚ) ≤ 2222 := by exact_mod_cast (show q ≤ 2222 by omega)
    linarith
  have hne : q ≠ 2223 := by
    rintro rfl
    norm_num at hq
  omega

theorem all_prime_lt_2224 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3n : 3 ∣ n) (h5n : 5 ∣ n) (h7n : 7 ∣ n) (h19n : 19 ∣ n) (h31n : 31 ∣ n)
    (h223n : 223 ∣ n) (h607n : 607 ∣ n) (h3967S : 3967 ∈ S)
    {q : ℕ} (hq : q.Prime) (hqn : q ∣ n) (hlt : q < 2224) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 := by
  have hn : n ≠ 0 := h.2.ne'
  have hsimp_lt : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n → p < 2100 → n.factorization p = 1 := by
    intro p hp hp2 hpn hplt
    have hnotS : p ∉ S := fun hpS => Nat.not_le_of_lt hplt (mem_S_ge_2100 hadm hprod hpS)
    have hpos := hp.factorization_pos_of_dvd hn hpn
    by_contra hne
    have hge2 : 2 ≤ n.factorization p := by
      rcases Nat.lt_or_gt_of_ne hne with hlt1 | hgt1
      · exact False.elim (Nat.lt_irrefl 0 (Nat.lt_one_iff.mp hlt1 ▸ hpos))
      · exact hgt1
    exact hnotS ((hS p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn).mpr hge2⟩)
  have hcore : ∀ z ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), n.factorization z = 1 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsimp_lt 3 (by norm_num) (by decide) h3n (by norm_num)
    · exact hsimp_lt 5 (by norm_num) (by decide) h5n (by norm_num)
    · exact hsimp_lt 7 (by norm_num) (by decide) h7n (by norm_num)
    · exact hsimp_lt 19 (by norm_num) (by decide) h19n (by norm_num)
    · exact hsimp_lt 31 (by norm_num) (by decide) h31n (by norm_num)
    · exact hsimp_lt 223 (by norm_num) (by decide) h223n (by norm_num)
    · exact hsimp_lt 607 (by norm_num) (by decide) h607n (by norm_num)
  by_cases hq2 : q = 2
  · exact Or.inl hq2
  right
  have hnotS : q ∉ S := fun hqS =>
    Nat.not_le_of_lt (lt_trans hlt (by norm_num : 2224 < 7756))
      (mem_S_ne_3967_ge_7756 hadm hprod h3967S hqS
        (Nat.ne_of_lt (lt_trans hlt (by norm_num : 2224 < 3967))))
  have hpos := hq.factorization_pos_of_dvd hn hqn
  have hfeq : n.factorization q = 1 := by
    by_contra hne
    have hge2 : 2 ≤ n.factorization q := by
      rcases Nat.lt_or_gt_of_ne hne with hlt1 | hgt1
      · exact False.elim (Nat.lt_irrefl 0 (Nat.lt_one_iff.mp hlt1 ▸ hpos))
      · exact hgt1
    exact hnotS ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn).mpr hge2⟩)
  by_contra hnot
  have hmem : q ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) := by
    intro hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnot (Or.inl rfl)
    · exact hnot (Or.inr (Or.inl rfl))
    · exact hnot (Or.inr (Or.inr (Or.inl rfl)))
    · exact hnot (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  exact Nat.not_le_of_lt hlt (simple_ge_2224 h hcore hq hfeq hmem)

theorem mod3_two_ge_7756 {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3n : 3 ∣ n) (h5n : 5 ∣ n) (h3967S : 3967 ∈ S)
    (hN : ∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z))
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hq3 : q % 3 = 2) (hqn : q ∣ n) :
    q ∈ S ∧ Even (n.factorization q) ∧ 7756 ≤ q := by
  have hn : n ≠ 0 := h.2.ne'
  have h3notS : 3 ∉ S := fun h3S => by have := (hadm 3 h3S).1; omega
  have h5notS : 5 ∉ S := fun h5S => by have := (hadm 5 h5S).1; omega
  have hf3 : n.factorization 3 = 1 := by
    have hp := Nat.prime_three.factorization_pos_of_dvd hn h3n
    by_contra hne
    exact h3notS ((hS 3).mpr ⟨Nat.prime_three, by decide,
      (Nat.prime_three.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩)
  have hf5 : n.factorization 5 = 1 := by
    have hp := (show Nat.Prime 5 by norm_num).factorization_pos_of_dvd hn h5n
    by_contra hne
    exact h5notS ((hS 5).mpr ⟨by norm_num, by decide,
      ((show Nat.Prime 5 by norm_num).pow_dvd_iff_le_factorization hn).mpr (by omega)⟩)
  have hqpf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn⟩
  have h5pf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5n, hn⟩
  have hq_not_simple : n.factorization q ≠ 1 := by
    intro hq1
    have h3_5 : 3 ∣ 1 + 5 ^ n.factorization 5 := by rw [hf5]; norm_num
    have h3_q : 3 ∣ 1 + q ^ n.factorization q := by rw [hq1, pow_one]; omega
    have h9 : 3 * 3 ∣ 2 * n := by
      rw [← prod_eq_two_mul h, ← Finset.mul_prod_erase _ _ h5pf,
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hq5, hqpf⟩), ← mul_assoc]
      exact Dvd.dvd.mul_right (mul_dvd_mul h3_5 h3_q) _
    have hcop : Nat.Coprime (3 * 3) 2 := by norm_num
    have h3sq : 3 ^ 2 ∣ n := by rw [sq]; exact hcop.dvd_of_dvd_mul_left h9
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hn).mp h3sq
    omega
  have hpos := hq.factorization_pos_of_dvd hn hqn
  have hqS : q ∈ S := (hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩
  have hSinfo := hN S (Finset.Subset.refl S) (fun z hz => ⟨((hS z).mp hz).1, (hadm z hz).1, (hadm z hz).2⟩) hprod
  have hne : q ≠ 3967 := by intro heq; rw [heq] at hq3; norm_num at hq3
  exact ⟨hqS, hSinfo.2 q hqS hq3, mem_S_ne_3967_ge_7756 hadm hprod h3967S hqS hne⟩

theorem dvd_n_of_pow_add_one {n p r d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hr : r.Prime) (hr2 : r ≠ 2)
    (hmod : n.factorization p % (2 * d) = d) (hrd : r ∣ p ^ d + 1) : r ∣ n := by
  have hppf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, h.2.ne'⟩
  have hd1 : r ∣ 1 + p ^ n.factorization p :=
    (by rwa [add_comm] : r ∣ 1 + p ^ d).trans (one_add_pow_dvd_of_odd_mul hmod)
  have h2n_dvd : r ∣ 2 * n := by
    rw [← prod_eq_two_mul h]
    exact hd1.trans (Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hppf)
  exact (hr.dvd_mul.mp h2n_dvd).resolve_left
    (fun hd => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd))

theorem forbidden_e3967 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3967n : 3967 ∣ n)
    (hall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hmod2 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → 7756 ≤ q) :
    ∀ d ∈ ({3, 5, 6, 8, 9, 11, 13, 14, 17, 21, 22, 23, 26, 28, 29} : Finset ℕ),
      n.factorization 3967 % (2 * d) ≠ d := by
  have hp3967 : Nat.Prime 3967 := by norm_num
  have kill_lt : ∀ d r : ℕ, r.Prime → r ≠ 2 → r < 2224 →
      r ≠ 3 → r ≠ 5 → r ≠ 7 → r ≠ 19 → r ≠ 31 → r ≠ 223 → r ≠ 607 →
      r ∣ 3967 ^ d + 1 → n.factorization 3967 % (2 * d) ≠ d := by
    intro d r hr hr2 hlt h3 h5 h7 h19 h31 h223 h607 hrd hmod
    have hrn := dvd_n_of_pow_add_one h hp3967 h3967n hr hr2 hmod hrd
    rcases hall r hr hrn hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr2 rfl
    · exact h3 rfl
    · exact h5 rfl
    · exact h7 rfl
    · exact h19 rfl
    · exact h31 rfl
    · exact h223 rfl
    · exact h607 rfl
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact kill_lt 3 619 (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (dvd_pow_add_one_bits (b := 3967) (p := 619) (d := 3) (by decide) [true, true] (by decide) (by decide))
  · exact kill_lt 5 11 (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (dvd_pow_add_one_bits (b := 3967) (p := 11) (d := 5) (by decide) [true, false, true] (by decide) (by decide))
  · exact kill_lt 6 13 (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (dvd_pow_add_one_bits (b := 3967) (p := 13) (d := 6) (by decide) [true, true, false] (by decide) (by decide))
  · exact kill_lt 8 17 (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (dvd_pow_add_one_bits (b := 3967) (p := 17) (d := 8) (by decide) [true, false, false, false] (by decide) (by decide))
  · exact kill_lt 9 109 (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (dvd_pow_add_one_bits (b := 3967) (p := 109) (d := 9) (by decide) [true, false, false, true] (by decide) (by decide))
  · exact kill_lt 11 23 (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (dvd_pow_add_one_bits (b := 3967) (p := 23) (d := 11) (by decide) [true, false, true, true] (by decide) (by decide))
  · exact kill_lt 13 79 (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (dvd_pow_add_one_bits (b := 3967) (p := 79) (d := 13) (by decide) [true, true, false, true] (by decide) (by decide))
  · exact kill_lt 14 701 (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (dvd_pow_add_one_bits (b := 3967) (p := 701) (d := 14) (by decide) [true, true, true, false] (by decide) (by decide))
  · exact kill_lt 17 307 (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (dvd_pow_add_one_bits (b := 3967) (p := 307) (d := 17) (by decide) [true, false, false, false, true] (by decide) (by decide))
  · exact kill_lt 21 421 (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (dvd_pow_add_one_bits (b := 3967) (p := 421) (d := 21) (by decide) [true, false, true, false, true] (by decide) (by decide))
  · exact kill_lt 22 617 (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (dvd_pow_add_one_bits (b := 3967) (p := 617) (d := 22) (by decide) [true, false, true, true, false] (by decide) (by decide))
  · exact kill_lt 23 47 (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (dvd_pow_add_one_bits (b := 3967) (p := 47) (d := 23) (by decide) [true, false, true, true, true] (by decide) (by decide))
  · exact kill_lt 26 53 (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (dvd_pow_add_one_bits (b := 3967) (p := 53) (d := 26) (by decide) [true, true, false, true, false] (by decide) (by decide))
  · intro hmod
    have hrn := dvd_n_of_pow_add_one h hp3967 h3967n (by norm_num : Nat.Prime 2969) (by decide) hmod
      (dvd_pow_add_one_bits (b := 3967) (p := 2969) (d := 28) (by decide) [true, true, true, false, false] (by decide) (by decide))
    have := hmod2 2969 (by norm_num) (by decide) (by decide) (by decide) hrn
    omega
  · exact kill_lt 29 59 (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (dvd_pow_add_one_bits (b := 3967) (p := 59) (d := 29) (by decide) [true, true, true, false, true] (by decide) (by decide))

theorem a_exclusions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3n : 3 ∣ n) (h5n : 5 ∣ n)
    (hall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hmod2 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → 7756 ≤ q) :
    (padicValNat 2 n % 32 = 16 → ¬ 3 ∣ padicValNat 2 n ∧ ¬ 7 ∣ padicValNat 2 n ∧ ¬ 17 ∣ padicValNat 2 n) ∧
    (padicValNat 2 n % 128 = 64 → ¬ 3 ∣ padicValNat 2 n ∧ ¬ 13 ∣ padicValNat 2 n) := by
  have h2n : 2 ∣ n := two_dvd_of_three_five h h3n h5n
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  constructor
  · intro ha16
    refine ⟨?_, ?_, ?_⟩
    · intro h3
      have hmod : n.factorization 2 % (2 * 48) = 48 := by rw [hf2]; omega
      have h193n := dvd_n_of_pow_add_one h Nat.prime_two h2n (by norm_num : Nat.Prime 193) (by decide) hmod
        (dvd_pow_add_one_bits (b := 2) (p := 193) (d := 48) (by decide) [true, true, false, false, false, false] (by decide) (by decide))
      rcases hall 193 (by norm_num) h193n (by norm_num) with h | h | h | h | h | h | h | h <;> norm_num at h
    · intro h7
      have hmod : n.factorization 2 % (2 * 112) = 112 := by rw [hf2]; omega
      have h449n := dvd_n_of_pow_add_one h Nat.prime_two h2n (by norm_num : Nat.Prime 449) (by decide) hmod
        (dvd_pow_add_one_bits (b := 2) (p := 449) (d := 112) (by decide) [true, true, true, false, false, false, false] (by decide) (by decide))
      rcases hall 449 (by norm_num) h449n (by norm_num) with h | h | h | h | h | h | h | h <;> norm_num at h
    · intro h17
      have hmod : n.factorization 2 % (2 * 272) = 272 := by rw [hf2]; omega
      have h5441n := dvd_n_of_pow_add_one h Nat.prime_two h2n (by norm_num : Nat.Prime 5441) (by decide) hmod
        (dvd_pow_add_one_bits (b := 2) (p := 5441) (d := 272) (by decide) [true, false, false, false, true, false, false, false, false] (by decide) (by decide))
      have := hmod2 5441 (by norm_num) (by decide) (by decide) (by decide) h5441n
      omega
  · intro ha64
    refine ⟨?_, ?_⟩
    · intro h3
      have hmod : n.factorization 2 % (2 * 192) = 192 := by rw [hf2]; omega
      have h769n := dvd_n_of_pow_add_one h Nat.prime_two h2n (by norm_num : Nat.Prime 769) (by decide) hmod
        (dvd_pow_add_one_bits (b := 2) (p := 769) (d := 192) (by decide) [true, true, false, false, false, false, false, false] (by decide) (by decide))
      rcases hall 769 (by norm_num) h769n (by norm_num) with h | h | h | h | h | h | h | h <;> norm_num at h
    · intro h13
      have hmod : n.factorization 2 % (2 * 832) = 832 := by rw [hf2]; omega
      have h3329n := dvd_n_of_pow_add_one h Nat.prime_two h2n (by norm_num : Nat.Prime 3329) (by decide) hmod
        (dvd_pow_add_one_bits (b := 2) (p := 3329) (d := 832) (by decide) [true, true, false, true, false, false, false, false, false, false] (by decide) (by decide))
      have := hmod2 3329 (by norm_num) (by decide) (by decide) (by decide) h3329n
      omega

theorem split_e3967 {e : ℕ} (h8 : e % 16 ≠ 8) :
    e % 2 = 1 ∨ e % 4 = 2 ∨ e % 8 = 4 ∨ 16 ∣ e := by omega

theorem odd_ge_7 {e : ℕ} (h2 : 2 ≤ e) (hodd : e % 2 = 1) (h3 : e % 6 ≠ 3) (h5 : e % 10 ≠ 5) :
    7 ≤ e := by omega

theorem not_dvd_of_mod {e b d : ℕ} (hmod : e % (2 * b) = b) (hdodd : d % 2 = 1)
    (hforb : e % (2 * (b * d)) ≠ b * d) (hcop : Nat.Coprime b d) (hb : 0 < b) : ¬ d ∣ e := by
  intro hde
  apply hforb
  have hba : b ∣ e := by
    have hdiv := Nat.div_add_mod e (2 * b)
    rw [hmod] at hdiv
    exact ⟨2 * (e / (2 * b)) + 1, by linarith⟩
  have hbd : b * d ∣ e := hcop.mul_dvd_of_dvd_of_dvd hba hde
  obtain ⟨k, hk⟩ := hbd
  have hkodd : k % 2 = 1 := by
    by_contra hkev
    obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
    have h0 : e % (2 * b) = 0 := by
      rw [hk, show b * d * (2 * r) = (2 * b) * (d * r) by ring, Nat.mul_mod_right]
    omega
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
  have hbdpos : 0 < b * d := Nat.mul_pos hb (by omega)
  rw [hk, show b * d * (2 * j + 1) = b * d + 2 * (b * d) * j by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

end Erdos1052H3H1H2R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, z ≠ 3967 → 7756 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∈ S → S.card ≤ 4 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ 7756 ≤ q) →
    (64 ∣ padicValNat 2 n ∨
      (padicValNat 2 n % 32 = 16 ∧ 65537 ∣ n ∧ 0 < n.factorization 65537 ∧ 128 ∣ n.factorization 65537)) →
    (padicValNat 2 n % 32 = 16 → ¬ 3 ∣ padicValNat 2 n ∧ ¬ 7 ∣ padicValNat 2 n ∧ ¬ 17 ∣ padicValNat 2 n) →
    (padicValNat 2 n % 128 = 64 → ¬ 3 ∣ padicValNat 2 n ∧ ¬ 13 ∣ padicValNat 2 n) →
    n.factorization 3967 % 2 = 1 → 7 ≤ n.factorization 3967 →
    (∀ d ∈ ({3, 5, 11, 13, 17, 23, 29} : Finset ℕ), ¬ d ∣ n.factorization 3967) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, z ≠ 3967 → 7756 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∈ S → S.card ≤ 4 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ 7756 ≤ q) →
    (64 ∣ padicValNat 2 n ∨
      (padicValNat 2 n % 32 = 16 ∧ 65537 ∣ n ∧ 0 < n.factorization 65537 ∧ 128 ∣ n.factorization 65537)) →
    (padicValNat 2 n % 32 = 16 → ¬ 3 ∣ padicValNat 2 n ∧ ¬ 7 ∣ padicValNat 2 n ∧ ¬ 17 ∣ padicValNat 2 n) →
    (padicValNat 2 n % 128 = 64 → ¬ 3 ∣ padicValNat 2 n ∧ ¬ 13 ∣ padicValNat 2 n) →
    n.factorization 3967 % 4 = 2 →
    1573709 ∈ S → Even (n.factorization 1573709) →
    (∀ d ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ d ∣ n.factorization 3967) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, z ≠ 3967 → 7756 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∈ S → S.card ≤ 4 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ 7756 ≤ q) →
    (64 ∣ padicValNat 2 n ∨
      (padicValNat 2 n % 32 = 16 ∧ 65537 ∣ n ∧ 0 < n.factorization 65537 ∧ 128 ∣ n.factorization 65537)) →
    (padicValNat 2 n % 32 = 16 → ¬ 3 ∣ padicValNat 2 n ∧ ¬ 7 ∣ padicValNat 2 n ∧ ¬ 17 ∣ padicValNat 2 n) →
    (padicValNat 2 n % 128 = 64 → ¬ 3 ∣ padicValNat 2 n ∧ ¬ 13 ∣ padicValNat 2 n) →
    n.factorization 3967 % 8 = 4 →
    123827985096961 ∣ n → ¬ 7 ∣ n.factorization 3967 →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, z ≠ 3967 → 7756 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∈ S → S.card ≤ 4 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ 7756 ≤ q) →
    (64 ∣ padicValNat 2 n ∨
      (padicValNat 2 n % 32 = 16 ∧ 65537 ∣ n ∧ 0 < n.factorization 65537 ∧ 128 ∣ n.factorization 65537)) →
    (padicValNat 2 n % 32 = 16 → ¬ 3 ∣ padicValNat 2 n ∧ ¬ 7 ∣ padicValNat 2 n ∧ ¬ 17 ∣ padicValNat 2 n) →
    (padicValNat 2 n % 128 = 64 → ¬ 3 ∣ padicValNat 2 n ∧ ¬ 13 ∣ padicValNat 2 n) →
    16 ∣ n.factorization 3967 →
    padicValNat 2 n % 4096 ≠ 2048 → padicValNat 2 n % 8192 ≠ 4096 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4),
    fun n h hsq S hS hadm hprod _ h3n h5n h7n h19n hN _ _ h31n _ h607n h223n _ _ _ _ h3967n hcase h3967S hcard4 hf11 hf12 => ?_⟩
  have hn : n ≠ 0 := h.2.ne'
  have hz7756 : ∀ z ∈ S, z ≠ 3967 → 7756 ≤ z := fun z hz hne =>
    Erdos1052H3H1H2R1.mem_S_ne_3967_ge_7756 hadm hprod h3967S hz hne
  have hall2224 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 :=
    fun q hq hqn hlt =>
      Erdos1052H3H1H2R1.all_prime_lt_2224 h hS hadm hprod h3n h5n h7n h19n h31n h223n h607n h3967S hq hqn hlt
  have hmod2 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ 7756 ≤ q :=
    fun q hq hq2 hq5 hq3 hqn =>
      Erdos1052H3H1H2R1.mod3_two_ge_7756 h hS hadm hprod h3n h5n h3967S hN hq hq2 hq5 hq3 hqn
  have hmod2_ge : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → 7756 ≤ q :=
    fun q hq hq2 hq5 hq3 hqn => (hmod2 q hq hq2 hq5 hq3 hqn).2.2
  have hforb := Erdos1052H3H1H2R1.forbidden_e3967 h h3967n hall2224 hmod2_ge
  obtain ⟨ha16ex, ha64ex⟩ := Erdos1052H3H1H2R1.a_exclusions h h3n h5n hall2224 hmod2_ge
  have hp3967 : Nat.Prime 3967 := by norm_num
  have he2 : 2 ≤ n.factorization 3967 :=
    (hp3967.pow_dvd_iff_le_factorization hn).mp ((hS 3967).mp h3967S).2.2
  rcases Erdos1052H3H1H2R1.split_e3967 (hforb 8 (by decide)) with hodd | hm4 | hm8 | h16
  · have hge7 := Erdos1052H3H1H2R1.odd_ge_7 he2 hodd (hforb 3 (by decide)) (hforb 5 (by decide))
    have hnd : ∀ d ∈ ({3, 5, 11, 13, 17, 23, 29} : Finset ℕ), ¬ d ∣ n.factorization 3967 := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Erdos1052H3H1H2R1.not_dvd_of_mod (b := 1) (d := 3) hodd (by decide) (hforb 3 (by decide)) (by decide) (by decide)
      · exact Erdos1052H3H1H2R1.not_dvd_of_mod (b := 1) (d := 5) hodd (by decide) (hforb 5 (by decide)) (by decide) (by decide)
      · exact Erdos1052H3H1H2R1.not_dvd_of_mod (b := 1) (d := 11) hodd (by decide) (hforb 11 (by decide)) (by decide) (by decide)
      · exact Erdos1052H3H1H2R1.not_dvd_of_mod (b := 1) (d := 13) hodd (by decide) (hforb 13 (by decide)) (by decide) (by decide)
      · exact Erdos1052H3H1H2R1.not_dvd_of_mod (b := 1) (d := 17) hodd (by decide) (hforb 17 (by decide)) (by decide) (by decide)
      · exact Erdos1052H3H1H2R1.not_dvd_of_mod (b := 1) (d := 23) hodd (by decide) (hforb 23 (by decide)) (by decide) (by decide)
      · exact Erdos1052H3H1H2R1.not_dvd_of_mod (b := 1) (d := 29) hodd (by decide) (hforb 29 (by decide)) (by decide) (by decide)
    exact (h1 n h hsq S hS hz7756 hprod h3n h5n h7n h19n h31n h223n h607n h3967S hcard4
      hall2224 hmod2 hcase ha16ex ha64ex hodd hge7 hnd).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · have h157n : 1573709 ∣ n := Erdos1052H3H1H2R1.dvd_n_of_pow_add_one (d := 2) h hp3967 h3967n
      Erdos1052H3H1H2R1.prime_1573709 (by decide) hm4 (by norm_num)
    obtain ⟨h157S, h157ev, _⟩ := hmod2 1573709 Erdos1052H3H1H2R1.prime_1573709
      (by decide) (by decide) (by decide) h157n
    have hnd : ∀ d ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ d ∣ n.factorization 3967 := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact Erdos1052H3H1H2R1.not_dvd_of_mod (b := 2) (d := 3) hm4 (by decide) (hforb 6 (by decide)) (by decide) (by decide)
      · exact Erdos1052H3H1H2R1.not_dvd_of_mod (b := 2) (d := 7) hm4 (by decide) (hforb 14 (by decide)) (by decide) (by decide)
      · exact Erdos1052H3H1H2R1.not_dvd_of_mod (b := 2) (d := 11) hm4 (by decide) (hforb 22 (by decide)) (by decide) (by decide)
      · exact Erdos1052H3H1H2R1.not_dvd_of_mod (b := 2) (d := 13) hm4 (by decide) (hforb 26 (by decide)) (by decide) (by decide)
    exact (h2 n h hsq S hS hz7756 hprod h3n h5n h7n h19n h31n h223n h607n h3967S hcard4
      hall2224 hmod2 hcase ha16ex ha64ex hm4 h157S h157ev hnd).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · have h123n : 123827985096961 ∣ n := Erdos1052H3H1H2R1.dvd_n_of_pow_add_one (d := 4) h hp3967 h3967n
      Erdos1052H3H1H2R1.prime_123827985096961 (by decide) hm8 (by norm_num)
    have hn7 := Erdos1052H3H1H2R1.not_dvd_of_mod (b := 4) (d := 7) hm8 (by decide) (hforb 28 (by decide)) (by decide) (by decide)
    exact (h3 n h hsq S hS hz7756 hprod h3n h5n h7n h19n h31n h223n h607n h3967S hcard4
      hall2224 hmod2 hcase ha16ex ha64ex hm8 h123n hn7).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h4 n h hsq S hS hz7756 hprod h3n h5n h7n h19n h31n h223n h607n h3967S hcard4
      hall2224 hmod2 hcase ha16ex ha64ex h16 hf11 hf12).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
