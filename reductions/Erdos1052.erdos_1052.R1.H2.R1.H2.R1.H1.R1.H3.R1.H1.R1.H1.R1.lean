import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib.NumberTheory.Fermat

/-!
# All-prime cutoff and 4-way Fermat-kernel split in the simple-3967 family

Splits `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1` (where `3967` is simple and
every simple prime outside `{3, 5, 7, 19, 31, 223, 607, 3967}` is at least `5057`) into four cases:
- First proves unconditionally that every `z ∈ S` satisfies `2100 ≤ z`, boosting the all-prime
  exclusion from `q < 152` to `q < 2100`, and proving every prime `q ∣ n` with `q % 3 = 2`
  outside `{2, 5}` lies in `S` with even exponent.
- Proves forbidden odd divisors of `a = padicValNat 2 n`: `a % 32 = 16` rules out `3 ∣ a` (via `193`)
  and `7 ∣ a` (via `449`), and `a % 128 = 64` rules out `3 ∣ a` (via `769`) while forcing
  `274177 ∣ n` and `67280421310721 ∈ S` with even exponent (Lucas-certified prime factors of `F_6`).
- Splits 4-way into:
  - `H1`: `a % 32 = 16`, `65537 ∈ S`, `128 ∣ e(65537)`, `¬ 3 ∣ a`, `¬ 7 ∣ a`;
  - `H2`: `a % 32 = 16`, `65537 ∈ S`, `e(65537) % 32 = 16`, `4365089, 38899171806337, 731762088686190817 ∈ S`, `4 ≤ S.card`;
  - `H3`: `a % 128 = 64`, `274177 ∣ n`, `67280421310721 ∈ S`, `Even (e(67280421310721))`, `¬ 3 ∣ a`;
  - `H4`: `128 ∣ a`, with a Fermat kernel witness `z ∈ S`, `z % 3 = 2`, `z ∣ F_t`, `z = k * 2^(t+2) + 1`, `7 ≤ t`.
-/

namespace Erdos1052H3H1H1R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul exists_prime_mod3)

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

theorem zmod_pow_one_bits {p a e : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) 0 = e)
    (hr : bits.foldl (fun x b => if b then (x * x % p) * a % p else x * x % p) 1 = 1) :
    (a : ZMod p) ^ e = 1 := by
  have h := zmod_pow_foldl (m := p) (a := a) bits 1 0 (by simp)
  rw [he, hr, Nat.cast_one] at h
  exact h

theorem zmod_pow_ne_one_bits {p a e : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) 0 = e)
    (hr : bits.foldl (fun x b => if b then (x * x % p) * a % p else x * x % p) 1 % p ≠ 1 % p) :
    (a : ZMod p) ^ e ≠ 1 := by
  have h := zmod_pow_foldl (m := p) (a := a) bits 1 0 (by simp)
  rw [he] at h
  rw [h]
  exact zmod_ne_one hr

theorem dvd_two_pow_add_one_bits {p a : ℕ} (hp : 1 < p) (bits : List Bool)
    (he : bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) 0 = a)
    (hr : bits.foldl (fun x b => if b then (x * x % p) * 2 % p else x * x % p) 1 = p - 1) :
    p ∣ 2 ^ a + 1 := by
  have h := zmod_pow_foldl (m := p) (a := 2) bits 1 0 (by simp)
  rw [he, hr] at h
  simp only [Nat.cast_ofNat] at h
  have h0 : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [h]
    have h1 : ((p - 1 : ℕ) : ZMod p) + 1 = ((p : ℕ) : ZMod p) := by
      have : p - 1 + 1 = p := by omega
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) this
    rw [h1, ZMod.natCast_self]
  exact (ZMod.natCast_eq_zero_iff _ _).mp h0

theorem dvd_193_48 : 193 ∣ 2 ^ 48 + 1 :=
  dvd_two_pow_add_one_bits (p := 193) (a := 48) (by decide)
    [true, true, false, false, false, false] (by decide) (by decide)

theorem dvd_449_112 : 449 ∣ 2 ^ 112 + 1 :=
  dvd_two_pow_add_one_bits (p := 449) (a := 112) (by decide)
    [true, true, true, false, false, false, false] (by decide) (by decide)

theorem dvd_769_192 : 769 ∣ 2 ^ 192 + 1 :=
  dvd_two_pow_add_one_bits (p := 769) (a := 192) (by decide)
    [true, true, false, false, false, false, false, false] (by decide) (by decide)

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

theorem all_prime_lt_2100 {n : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hcut : ∀ q : ℕ, q.Prime → n.factorization q = 1 →
      q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) → 5057 ≤ q)
    (hn : n ≠ 0) {q : ℕ} (hq : q.Prime) (hqn : q ∣ n) (hlt : q < 2100) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 := by
  by_cases hq2 : q = 2
  · exact Or.inl hq2
  right
  have hnotS : q ∉ S := fun hqS => by
    have := mem_S_ge_2100 hadm hprod hqS
    omega
  have hpos : 0 < n.factorization q := hq.factorization_pos_of_dvd hn hqn
  have hfeq : n.factorization q = 1 := by
    by_contra hne
    have hge2 : 2 ≤ n.factorization q := by omega
    exact hnotS ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn).mpr hge2⟩)
  by_contra hnot
  have hmem : q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have := hcut q hq hfeq hmem
  omega

theorem dvd_n_of_two_pow {n p d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h2n : 2 ∣ n) (hp : p.Prime) (hp2 : p ≠ 2) (hmod : padicValNat 2 n % (2 * d) = d)
    (hpd : p ∣ 2 ^ d + 1) : p ∣ n := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn⟩
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hd1 : p ∣ 1 + 2 ^ n.factorization 2 := by
    rw [hf2]
    exact (by rwa [add_comm] : p ∣ 1 + 2 ^ d).trans (one_add_pow_dvd_of_odd_mul hmod)
  have h2n_dvd : p ∣ 2 * n := by
    rw [← prod_eq_two_mul h]
    exact hd1.trans (Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) h2pf)
  exact (hp.dvd_mul.mp h2n_dvd).resolve_left
    (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))

theorem mod3_two_mem_S {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (h3n : 3 ∣ n) (h5n : 5 ∣ n)
    (hN : ∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z))
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hq3 : q % 3 = 2) (hqn : q ∣ n) :
    q ∈ S ∧ Even (n.factorization q) := by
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
  exact ⟨hqS, hSinfo.2 q hqS hq3⟩

theorem fermat_witness_ge7 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3n : 3 ∣ n) (h5n : 5 ∣ n)
    (hN : ∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z))
    (h128 : 128 ∣ padicValNat 2 n) :
    ∃ t u z k : ℕ, 7 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      z ∈ S ∧ z % 3 = 2 ∧ Even (n.factorization z) ∧ z ∣ Nat.fermatNumber t ∧
      z = k * 2 ^ (t + 2) + 1 ∧ z ∣ 2 ^ padicValNat 2 n + 1 := by
  have hn : n ≠ 0 := h.2.ne'
  have h2n : 2 ∣ n := two_dvd_of_three_five h h3n h5n
  have ha0 : padicValNat 2 n ≠ 0 := by
    rw [← Nat.factorization_def n Nat.prime_two]
    exact (Nat.prime_two.factorization_pos_of_dvd hn h2n).ne'
  obtain ⟨t, u, hu, htu⟩ := Nat.exists_eq_two_pow_mul_odd ha0
  have ht7 : 7 ≤ t := by
    by_contra hlt
    obtain ⟨v, hv⟩ := hu
    rw [htu, hv] at h128
    have hlt' : t < 7 := by omega
    interval_cases t <;> omega
  have hmod : Nat.fermatNumber t % 3 = 2 := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    have hpow := h4.pow (2 ^ s)
    change (2 ^ (2 ^ (s + 1)) + 1) % 3 = 2
    rw [pow_succ', pow_mul]
    change (4 ^ (2 ^ s) + 1) % 3 = 2
    change 4 ^ (2 ^ s) + 1 ≡ 2 [MOD 3]
    simpa using hpow.add_right 1
  obtain ⟨z, hz, hzd, hz3⟩ := exists_prime_mod3 _ hmod
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt t z (by omega) hz hzd
  have hza : z ∣ 2 ^ padicValNat 2 n + 1 := hzd.trans (by
    simpa [Nat.fermatNumber, htu, pow_mul] using hu.nat_add_dvd_pow_add_pow (2 ^ 2 ^ t) 1)
  have hzgt : 5 < z := by
    have hkpos : 0 < k := by
      by_contra hk0
      have : k = 0 := by omega
      rw [this, zero_mul, zero_add] at hk
      exact hz.ne_one hk
    have hpow : 512 ≤ 2 ^ (t + 2) :=
      Nat.le_of_dvd (by positivity) ((show (512 : ℕ) = 2 ^ 9 by norm_num) ▸ pow_dvd_pow 2 (by omega))
    have : 512 ≤ k * 2 ^ (t + 2) := by nlinarith
    omega
  have hzn : z ∣ n := by
    have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn⟩
    have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    have hd : z ∣ 2 * n := by
      rw [← prod_eq_two_mul h]
      exact (by rwa [add_comm, hf2] : z ∣ 1 + 2 ^ n.factorization 2).trans
        (Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) h2pf)
    exact (hz.dvd_mul.mp hd).resolve_left
      (fun h2d => by have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp h2d; omega)
  obtain ⟨hzS, hzev⟩ := mod3_two_mem_S h hS hadm h3n h5n hN hprod hz (by omega) (by omega) hz3 hzn
  exact ⟨t, u, z, k, ht7, hu, htu, hzS, hz3, hzev, hzd, hk, hza⟩

theorem mod96_of_16_3 {a : ℕ} (h16 : a % 32 = 16) (h3 : 3 ∣ a) : a % 96 = 48 := by omega
theorem mod224_of_16_7 {a : ℕ} (h16 : a % 32 = 16) (h7 : 7 ∣ a) : a % 224 = 112 := by omega
theorem mod384_of_64_3 {a : ℕ} (h64 : a % 128 = 64) (h3 : 3 ∣ a) : a % 384 = 192 := by omega

theorem split_64 {a : ℕ} (h64 : 64 ∣ a) : a % 128 = 64 ∨ 128 ∣ a := by omega

theorem two_le_of_dvd128 {e : ℕ} (h0 : 0 < e) (h128 : 128 ∣ e) : 2 ≤ e := by omega

theorem two_le_of_mod32 {e : ℕ} (h : e % 32 = 16) : 2 ≤ e := by omega

theorem card_ge_4_of_mem4 {S : Finset ℕ}
    (h1 : 65537 ∈ S) (h2 : 4365089 ∈ S) (h3 : 38899171806337 ∈ S) (h4 : 731762088686190817 ∈ S) :
    4 ≤ S.card := by
  have hsub : ({65537, 4365089, 38899171806337, 731762088686190817} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hc : ({65537, 4365089, 38899171806337, 731762088686190817} : Finset ℕ).card = 4 := by decide
  exact hc ▸ Finset.card_le_card hsub

end Erdos1052H3H1H1R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    n.factorization 3967 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → n.factorization q = 1 →
      q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) → 5057 ≤ q) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → q ∈ S ∧ Even (n.factorization q)) →
    padicValNat 2 n % 32 = 16 → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    65537 ∈ S → 128 ∣ n.factorization 65537 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    n.factorization 3967 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → n.factorization q = 1 →
      q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) → 5057 ≤ q) →
    padicValNat 2 n % 32 = 16 → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    65537 ∈ S → n.factorization 65537 % 32 = 16 →
    4365089 ∈ S → Even (n.factorization 4365089) →
    38899171806337 ∈ S → 731762088686190817 ∈ S → 4 ≤ S.card →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    n.factorization 3967 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → n.factorization q = 1 →
      q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) → 5057 ≤ q) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → q ∈ S ∧ Even (n.factorization q)) →
    padicValNat 2 n % 128 = 64 → ¬ 3 ∣ padicValNat 2 n →
    274177 ∣ n → 67280421310721 ∈ S → Even (n.factorization 67280421310721) →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    n.factorization 3967 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → n.factorization q = 1 →
      q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) → 5057 ≤ q) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → q ∈ S ∧ Even (n.factorization q)) →
    128 ∣ padicValNat 2 n →
    (∃ t u z k : ℕ, 7 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      z ∈ S ∧ z % 3 = 2 ∧ Even (n.factorization z) ∧ z ∣ Nat.fermatNumber t ∧
      z = k * 2 ^ (t + 2) + 1 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4),
    fun n h hsq S hS hadm hprod _ h3n h5n h7n h19n hN _ _ h31n _ h607n h223n _ _ _ _ h3967n hcase hf3967 hcut => ?_⟩
  have hn : n ≠ 0 := h.2.ne'
  have h2n : 2 ∣ n := Erdos1052H3H1H1R1.two_dvd_of_three_five h h3n h5n
  have hadm2100 : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨Erdos1052H3H1H1R1.mem_S_ge_2100 hadm hprod hz, (hadm z hz).2⟩
  have hall2100 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 :=
    fun q hq hqn hlt => Erdos1052H3H1H1R1.all_prime_lt_2100 hS hadm hprod hcut hn hq hqn hlt
  have hmod2 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) :=
    fun q hq hq2 hq5 hq3 hqn => Erdos1052H3H1H1R1.mod3_two_mem_S h hS hadm h3n h5n hN hprod hq hq2 hq5 hq3 hqn
  rcases hcase with h64 | ⟨ha16, h65537n, h65537pos, h65537case⟩
  · rcases Erdos1052H3H1H1R1.split_64 h64 with ha64 | h128
    · have hn3a : ¬ 3 ∣ padicValNat 2 n := fun h3a => by
        have h769n := Erdos1052H3H1H1R1.dvd_n_of_two_pow (d := 192) h h2n (by norm_num) (by decide)
          (Erdos1052H3H1H1R1.mod384_of_64_3 ha64 h3a) Erdos1052H3H1H1R1.dvd_769_192
        rcases hall2100 769 (by norm_num) h769n (by norm_num) with h | h | h | h | h | h | h | h <;> norm_num at h
      have h274 : 274177 ∣ n := Erdos1052H3H1H1R1.dvd_n_of_two_pow (d := 64) h h2n
        Erdos1052H3H1H1R1.prime_274177 (by decide) ha64 (by norm_num)
      have h672n : 67280421310721 ∣ n := Erdos1052H3H1H1R1.dvd_n_of_two_pow (d := 64) h h2n
        Erdos1052H3H1H1R1.prime_67280421310721 (by decide) ha64 (by norm_num)
      obtain ⟨h672S, h672ev⟩ := hmod2 67280421310721 Erdos1052H3H1H1R1.prime_67280421310721
        (by decide) (by decide) (by decide) h672n
      exact (h3 n h hsq S hS hadm2100 hprod h3n h5n h7n h19n h31n h223n h607n h3967n
        hf3967 hall2100 hcut hmod2 ha64 hn3a h274 h672S h672ev).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have hfw := Erdos1052H3H1H1R1.fermat_witness_ge7 h hS hadm hprod h3n h5n hN h128
      exact (h4 n h hsq S hS hadm2100 hprod h3n h5n h7n h19n h31n h223n h607n h3967n
        hf3967 hall2100 hcut hmod2 h128 hfw).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  · have hn3a : ¬ 3 ∣ padicValNat 2 n := fun h3a => by
      have h193n := Erdos1052H3H1H1R1.dvd_n_of_two_pow (d := 48) h h2n (by norm_num) (by decide)
        (Erdos1052H3H1H1R1.mod96_of_16_3 ha16 h3a) Erdos1052H3H1H1R1.dvd_193_48
      rcases hall2100 193 (by norm_num) h193n (by norm_num) with h | h | h | h | h | h | h | h <;> norm_num at h
    have hn7a : ¬ 7 ∣ padicValNat 2 n := fun h7a => by
      have h449n := Erdos1052H3H1H1R1.dvd_n_of_two_pow (d := 112) h h2n (by norm_num) (by decide)
        (Erdos1052H3H1H1R1.mod224_of_16_7 ha16 h7a) Erdos1052H3H1H1R1.dvd_449_112
      rcases hall2100 449 (by norm_num) h449n (by norm_num) with h | h | h | h | h | h | h | h <;> norm_num at h
    have hp65537 : Nat.Prime 65537 := by norm_num
    rcases h65537case with h128e | ⟨hm32, h436, h436ev, h388, h731⟩
    · have h65537S : 65537 ∈ S := (hS 65537).mpr ⟨hp65537, by decide,
        (hp65537.pow_dvd_iff_le_factorization hn).mpr (Erdos1052H3H1H1R1.two_le_of_dvd128 h65537pos h128e)⟩
      exact (h1 n h hsq S hS hadm2100 hprod h3n h5n h7n h19n h31n h223n h607n h3967n
        hf3967 hall2100 hcut hmod2 ha16 hn3a hn7a h65537S h128e).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · have h65537S : 65537 ∈ S := (hS 65537).mpr ⟨hp65537, by decide,
        (hp65537.pow_dvd_iff_le_factorization hn).mpr (Erdos1052H3H1H1R1.two_le_of_mod32 hm32)⟩
      have hc4 := Erdos1052H3H1H1R1.card_ge_4_of_mem4 h65537S h436 h388 h731
      exact (h2 n h hsq S hS hadm2100 hprod h3n h5n h7n h19n h31n h223n h607n h3967n
        hf3967 hall2100 hcut ha16 hn3a hn7a h65537S hm32 h436 h436ev h388 h731 hc4).trans
        ((le_max_right _ _).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
