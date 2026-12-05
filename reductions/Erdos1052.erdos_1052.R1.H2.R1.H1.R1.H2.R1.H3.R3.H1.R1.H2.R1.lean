import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.LucasPrimality

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H1.R1.H2
-- Credit: @douglascalhoun

/-!
# Structural obstructions on odd `a = v₂(n)` and dyadic layers up to `2^22 ∣ v₅(n)`

For a unitary perfect number `n` whose sole repeated odd prime is `5` with odd `a = v₂(n)` and
even `e = v₅(n)`:

1. **Prime divisors of `a`:** Since `3 ∣ 2^a + 1` and `9 ∤ LHS`, `3 ∈ P` and no prime `r ∈ P`
   satisfies `r % 3 = 2`. For any prime `p ∣ a` with `p % 6 = 5`, `(2^p + 1) / 3 ≡ 2 (mod 3)`
   forces a prime `q ∈ P` with `q % 3 = 2`, impossible. Hence every prime `p ∣ a` satisfies
   `p % 6 = 1`, and `3 ∈ P` plus `2 ∣ 1 + 5^e` gives `8 ∣ 2^(a + 1)`, so `1 < a`.
2. **2-5 parity law on `P \ {3}`:** For every `q ∈ P` with `q ≠ 3`, `q % 3 = 1` so `(q + 1) % 3 = 2`,
   while every prime factor `r ≠ 2, 5` of `q + 1` lies in `P \ {3}` and is `1 (mod 3)`. Since
   `2 ≡ 5 ≡ 2 (mod 3)`, `v₂(q + 1) + v₅(q + 1)` must be odd.
3. **19-mod-120 obstruction and composite Wagstaff numbers:** For every `d > 1` dividing `a`,
   `(2^d + 1) / 3 ≡ 3 (mod 8)` has a prime factor `q ≡ 3 (mod 4)`. Because `d` is odd and
   `q ∣ 2^d + 1`, `-2` is a square modulo `q`, forcing `q ≡ 3 (mod 8)` (`v₂(q + 1) = 2` even).
   By the 2-5 parity law, `5 ∣ q + 1`, so `q ≡ 19 (mod 120)`. Since `(2^d + 1) / 3 ≡ 1 or 3 (mod 5)`,
   `(2^d + 1) / 3` can never be prime. Combined with concrete factors at `37, 67, 73, 97` and
   Lucas primality certificates for the Wagstaff primes at `31, 43, 61, 79`, no prime `< 100`
   divides `a`, hence every prime `p ∣ a` satisfies `p % 6 = 1 ∧ 103 ≤ p` and `103 ≤ a`.
4. **Dyadic layers of `e`:** Known factors of `5^(2^k) + 1` (Wilfrid Keller GFN5 table) eliminate
   `k ∈ {10, 12, 14, 20, 25, 26, 27, 28, 33, 36, 41}` via `FiveDyadic.excludeSeed`, `k = 18` via
   `14155777 ∣ 5^(2^18) + 1` and `13^2 ∣ 14155778`, and `k = 21` via `19988838858438475777 ∣ 5^(2^21) + 1`
   followed by `73009 ∣ p + 1` and `149 ∣ 73010` (`149 ≡ 2 (mod 3)`). Together with the existing
   exclusions for `k < 22`, this forces `2^22 ∣ e`.

`H1` and `H2` split the remaining problem into prime `a` versus composite `a`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H1_R1 hiding H1 H2 main

section GeneralHelpers

private theorem exists_prime_mod_four (M : ℕ) (hM : M % 4 = 3) :
    ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ q % 4 = 3 := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    have hq := Nat.minFac_prime (show M ≠ 1 by omega)
    have hqd := Nat.minFac_dvd M
    have h2 : M.minFac % 2 ≠ 0 := by
      intro h
      have : 2 ∣ M := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h3 : M.minFac % 4 = 3
    · exact ⟨_, hq, hqd, h3⟩
    · have h1 : M.minFac % 4 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk3 : k % 4 = 3 := by
        have h : (M.minFac * k) % 4 = 3 := hk ▸ hM
        rw [Nat.mul_mod, h1] at h
        omega
      have hklt : k < M := by
        have := hq.two_le
        have : 0 < k := by omega
        nlinarith
      obtain ⟨q, hq, hd, hq4⟩ := ih k hklt hk3
      exact ⟨q, hq, hk ▸ hd.trans (dvd_mul_left _ _), hq4⟩

private theorem mod_three_eq_two_pow_val (m : ℕ) (hm : 0 < m)
    (h : ∀ r : ℕ, r.Prime → r ∣ m → r ≠ 2 → r ≠ 5 → r % 3 = 1) :
    m % 3 = 2 ^ (padicValNat 2 m + padicValNat 5 m) % 3 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      simp
    · have hr := Nat.minFac_prime hm1
      have hrd := Nat.minFac_dvd m
      obtain ⟨k, hk⟩ := hrd
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hk; omega
        · exact hpos
      have hklt : k < m := by
        have := hr.two_le
        nlinarith
      have hk_hyp : ∀ r : ℕ, r.Prime → r ∣ k → r ≠ 2 → r ≠ 5 → r % 3 = 1 :=
        fun r hr' hrk => h r hr' (hk ▸ hrk.trans (dvd_mul_left _ _))
      have ihk := ih k hklt hk0 hk_hyp
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      have hr0 : m.minFac ≠ 0 := hr.ne_zero
      have h2m : padicValNat 2 (m.minFac * k) = padicValNat 2 m.minFac + padicValNat 2 k :=
        padicValNat.mul hr0 hk0.ne'
      have h5m : padicValNat 5 (m.minFac * k) = padicValNat 5 m.minFac + padicValNat 5 k :=
        padicValNat.mul hr0 hk0.ne'
      by_cases hr2 : m.minFac = 2
      · have h52 : padicValNat 5 2 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
        rw [hk, h2m, h5m, hr2, padicValNat.self (by decide), h52]
        rw [show 1 + padicValNat 2 k + (0 + padicValNat 5 k) = (padicValNat 2 k + padicValNat 5 k) + 1 by omega]
        rw [pow_succ, Nat.mul_mod, ihk, ← Nat.mul_mod, mul_comm 2]
      · by_cases hr5 : m.minFac = 5
        · have h25 : padicValNat 2 5 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
          rw [hk, h2m, h5m, hr5, h25, padicValNat.self (by decide)]
          rw [show 0 + padicValNat 2 k + (1 + padicValNat 5 k) = (padicValNat 2 k + padicValNat 5 k) + 1 by omega]
          rw [pow_succ, Nat.mul_mod, ihk]
          have : 5 % 3 = 2 := by decide
          rw [this, Nat.mul_mod_mod, mul_comm 2]
        · have h2r : padicValNat 2 m.minFac = 0 := by
            apply padicValNat.eq_zero_of_not_dvd
            intro h2d
            exact hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h2d).symm
          have h5r : padicValNat 5 m.minFac = 0 := by
            apply padicValNat.eq_zero_of_not_dvd
            intro h5d
            exact hr5 ((Nat.prime_dvd_prime_iff_eq (by decide) hr).mp h5d).symm
          have hr3 : m.minFac % 3 = 1 := h m.minFac hr (Nat.minFac_dvd m) hr2 hr5
          rw [hk, h2m, h5m, h2r, h5r, zero_add, zero_add, Nat.mul_mod, hr3, ihk, one_mul, Nat.mod_mod]

private theorem odd_of_two_pow_mod_three {k : ℕ} (h : 2 ^ k % 3 = 2) : Odd k := by
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ho
  · exfalso
    have h1 : 2 ^ (j + j) % 3 = 1 := by
      rw [← two_mul, pow_mul, Nat.pow_mod]
      norm_num
    omega
  · exact ho

private theorem two_pow_add_one_not_dvd_five {d : ℕ} (hd : Odd d) : ¬ 5 ∣ 2 ^ d + 1 := by
  obtain ⟨k, rfl⟩ := hd
  intro h5
  have hm := Nat.mod_eq_zero_of_dvd h5
  have h4 : 2 ^ (2 * k) % 5 = 1 ∨ 2 ^ (2 * k) % 5 = 4 := by
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · left
      rw [show 2 * (j + j) = 4 * j by omega, pow_mul, Nat.pow_mod]
      norm_num
    · right
      rw [show 2 * (2 * j + 1) = 4 * j + 2 by omega, pow_add, Nat.mul_mod, pow_mul, Nat.pow_mod]
      norm_num
  rw [Nat.add_mod, pow_succ, Nat.mul_mod] at hm
  rcases h4 with h4 | h4 <;> simp [h4] at hm

private theorem two_pow_add_one_dvd_of_odd_dvd {d a : ℕ} (ha : Odd a) (hd : d ∣ a) :
    2 ^ d + 1 ∣ 2 ^ a + 1 := by
  obtain ⟨t, rfl⟩ := hd
  have ht : Odd t := by
    rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ho
    · exfalso
      exact ha.not_two_dvd_nat ⟨d * k, by ring⟩
    · exact ho
  have h := ht.nat_add_dvd_pow_add_pow (2 ^ d) 1
  simpa only [one_pow, pow_mul] using h

private theorem mod_eight_of_dvd_two_pow_add_one {q d : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : Odd d) (hdvd : q ∣ 2 ^ d + 1) : q % 8 = 1 ∨ q % 8 = 3 := by
  have : Fact q.Prime := ⟨hq⟩
  rw [← ZMod.exists_sq_eq_neg_two_iff (p := q) hq2]
  obtain ⟨k, rfl⟩ := hd
  refine ⟨(2 : ZMod q) ^ (k + 1), ?_⟩
  have h0 : ((2 ^ (2 * k + 1) + 1 : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
  push_cast at h0
  have h2d : (2 : ZMod q) ^ (2 * k + 1) = -1 := eq_neg_of_add_eq_zero_left h0
  calc (-2 : ZMod q) = 2 * (-1) := by ring
    _ = 2 * (2 : ZMod q) ^ (2 * k + 1) := by rw [h2d]
    _ = (2 : ZMod q) ^ (k + 1) * (2 : ZMod q) ^ (k + 1) := by
      rw [← pow_add]
      ring_nf

private theorem zmod_pow_eq_of_cert (p a e v : ℕ)
    (h : Nat.binaryRec (1 % p) (fun b _ r =>
      let s := (r * r) % p
      if b then (s * a) % p else s) e = v % p) :
    ((a : ZMod p) ^ e) = (v : ZMod p) := by
  have hcast : ∀ n : ℕ, ((Nat.binaryRec (1 % p) (fun b _ r =>
      let s := (r * r) % p
      if b then (s * a) % p else s) n : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
    intro n
    induction n using Nat.binaryRec with
    | zero => simp
    | bit b k ih =>
      rw [Nat.binaryRec_eq b k (by simp)]
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.bit_false]
        push_cast [ZMod.natCast_mod]
        rw [ih, ← pow_add, two_mul]
      | true =>
        simp only [↓reduceIte, Nat.bit_true]
        push_cast [ZMod.natCast_mod]
        rw [ih, ← pow_add, ← pow_succ, two_mul]
  rw [← hcast e, h, ZMod.natCast_mod]

private theorem zmod_pow_ne_one_of_cert (p a e r : ℕ) (hp : 1 < p) (hr : r % p ≠ 1)
    (h : Nat.binaryRec (1 % p) (fun b _ x =>
      let s := (x * x) % p
      if b then (s * a) % p else s) e = r % p) :
    ((a : ZMod p) ^ e) ≠ 1 := by
  rw [zmod_pow_eq_of_cert p a e r h]
  intro h1
  have h1' : (r : ZMod p).val = (1 : ZMod p).val := congrArg ZMod.val h1
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨hp⟩
  rw [ZMod.val_natCast, ZMod.val_one] at h1'
  exact hr h1'

private theorem prime_1639391317 : Nat.Prime 1639391317 := by
  apply lucas_primality 1639391317 2
  · exact zmod_pow_eq_of_cert 1639391317 2 1639391316 1 (by decide +kernel)
  · intro q hq hqd
    have hfac : (1639391317 - 1 : ℕ) = 2 ^ 2 * 3 * 4259 * 32077 := by norm_num
    rw [hfac] at hqd
    have hq_cases : q = 2 ∨ q = 3 ∨ q = 4259 ∨ q = 32077 := by
      rcases hq.dvd_mul.mp hqd with h1 | h4
      · rcases hq.dvd_mul.mp h1 with h2 | h3
        · rcases hq.dvd_mul.mp h2 with h2a | h2b
          · left; exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2a)
          · right; left; exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h2b
        · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3
      · right; right; right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h4
    rcases hq_cases with rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_cert 1639391317 2 819695658 1639391316 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 1639391317 2 546463772 825156438 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 1639391317 2 384924 387869054 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 1639391317 2 51108 1183627944 (by decide) (by decide) (by decide +kernel)

private theorem prime_19988838858438475777 : Nat.Prime 19988838858438475777 := by
  apply lucas_primality 19988838858438475777 10
  · exact zmod_pow_eq_of_cert 19988838858438475777 10 19988838858438475776 1 (by decide +kernel)
  · intro q hq hqd
    have hfac : (19988838858438475777 - 1 : ℕ) = 2 ^ 22 * 3 ^ 2 * 17 * 19 * 1639391317 := by norm_num
    rw [hfac] at hqd
    have hq_cases : q = 2 ∨ q = 3 ∨ q = 17 ∨ q = 19 ∨ q = 1639391317 := by
      rcases hq.dvd_mul.mp hqd with h1 | h5
      · rcases hq.dvd_mul.mp h1 with h2 | h4
        · rcases hq.dvd_mul.mp h2 with h3 | h3b
          · rcases hq.dvd_mul.mp h3 with h3a | h3a'
            · left; exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h3a)
            · right; left; exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3a')
          · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3b
        · right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h4
      · right; right; right; right; exact (Nat.prime_dvd_prime_iff_eq hq prime_1639391317).mp h5
    rcases hq_cases with rfl | rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_cert 19988838858438475777 10 9994419429219237888 19988838858438475776 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 19988838858438475777 10 6662946286146158592 11616525207791739419 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 19988838858438475777 10 1175814050496380928 10001334335952382376 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 19988838858438475777 10 1052044150444130304 15459605083607811790 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 19988838858438475777 10 12192841728 15548744749978548977 (by decide) (by decide) (by decide +kernel)

private theorem prime_715827883 : Nat.Prime 715827883 := by
  apply lucas_primality 715827883 5
  · exact zmod_pow_eq_of_cert 715827883 5 715827882 1 (by decide +kernel)
  · intro q hq hqd
    have hfac : (715827883 - 1 : ℕ) = 2 * 3 * 7 * 11 * 31 * 151 * 331 := by norm_num
    rw [hfac] at hqd
    have hq_cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 11 ∨ q = 31 ∨ q = 151 ∨ q = 331 := by
      rcases hq.dvd_mul.mp hqd with h | h7
      · rcases hq.dvd_mul.mp h with h | h6
        · rcases hq.dvd_mul.mp h with h | h5
          · rcases hq.dvd_mul.mp h with h | h4
            · rcases hq.dvd_mul.mp h with h | h3
              · rcases hq.dvd_mul.mp h with h1 | h2
                · left; exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h1
                · right; left; exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h2
              · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3
            · right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h4
          · right; right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h5
        · right; right; right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h6
      · right; right; right; right; right; right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h7
    rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_cert 715827883 5 357913941 715827882 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 715827883 5 238609294 151888732 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 715827883 5 102261126 131416656 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 715827883 5 65075262 423957234 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 715827883 5 23091222 4096 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 715827883 5 4740582 451339760 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 715827883 5 2162622 446444286 (by decide) (by decide) (by decide +kernel)

private theorem prime_2932031007403 : Nat.Prime 2932031007403 := by
  apply lucas_primality 2932031007403 3
  · exact zmod_pow_eq_of_cert 2932031007403 3 2932031007402 1 (by decide +kernel)
  · intro q hq hqd
    have hfac : (2932031007403 - 1 : ℕ) = 2 * 3 * 7 ^ 2 * 43 * 127 * 337 * 5419 := by norm_num
    rw [hfac] at hqd
    have hq_cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 43 ∨ q = 127 ∨ q = 337 ∨ q = 5419 := by
      rcases hq.dvd_mul.mp hqd with h | h7
      · rcases hq.dvd_mul.mp h with h | h6
        · rcases hq.dvd_mul.mp h with h | h5
          · rcases hq.dvd_mul.mp h with h | h4
            · rcases hq.dvd_mul.mp h with h | h3
              · rcases hq.dvd_mul.mp h with h1 | h2
                · left; exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h1
                · right; left; exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h2
              · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h3)
            · right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h4
          · right; right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5
        · right; right; right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h6
      · right; right; right; right; right; right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h7
    rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_cert 2932031007403 3 1466015503701 2932031007402 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 2932031007403 3 977343669134 1616581872411 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 2932031007403 3 418861572486 622869028911 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 2932031007403 3 68186767614 2931494136491 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 2932031007403 3 23086858326 1610672779439 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 2932031007403 3 8700388746 1777987394008 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 2932031007403 3 541064958 2145654789947 (by decide) (by decide) (by decide +kernel)

private theorem prime_768614336404564651 : Nat.Prime 768614336404564651 := by
  apply lucas_primality 768614336404564651 3
  · exact zmod_pow_eq_of_cert 768614336404564651 3 768614336404564650 1 (by decide +kernel)
  · intro q hq hqd
    have hfac : (768614336404564651 - 1 : ℕ) = 2 * 3 * 5 ^ 2 * 7 * 11 * 13 * 31 * 41 * 61 * 151 * 331 * 1321 := by norm_num
    rw [hfac] at hqd
    have hq_cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 31 ∨ q = 41 ∨ q = 61 ∨ q = 151 ∨ q = 331 ∨ q = 1321 := by
      rcases hq.dvd_mul.mp hqd with h | h12
      · rcases hq.dvd_mul.mp h with h | h11
        · rcases hq.dvd_mul.mp h with h | h10
          · rcases hq.dvd_mul.mp h with h | h9
            · rcases hq.dvd_mul.mp h with h | h8
              · rcases hq.dvd_mul.mp h with h | h7
                · rcases hq.dvd_mul.mp h with h | h6
                  · rcases hq.dvd_mul.mp h with h | h5
                    · rcases hq.dvd_mul.mp h with h | h4
                      · rcases hq.dvd_mul.mp h with h | h3
                        · rcases hq.dvd_mul.mp h with h1 | h2
                          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h1)
                          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h2))
                        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h3))))
                      · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h4))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h5)))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h6))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h7)))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h8))))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h9)))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h10))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h11)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h12)))))))))))
    rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_cert 768614336404564651 3 384307168202282325 768614336404564650 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 768614336404564651 3 256204778801521550 243065045915817725 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 768614336404564651 3 153722867280912930 754529885435533861 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 768614336404564651 3 109802048057794950 3782361620868430 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 768614336404564651 3 69874030582233150 258177292182522579 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 768614336404564651 3 59124179723428050 89030510150922805 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 768614336404564651 3 24794010851760150 478446363355159889 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 768614336404564651 3 18746691131818650 16212047901619696 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 768614336404564651 3 12600235023025650 759607137149823659 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 768614336404564651 3 5090161168242150 273041510166617890 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 768614336404564651 3 2322097693065150 106391769181428972 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 768614336404564651 3 581842798186650 348054768387184126 (by decide) (by decide) (by decide +kernel)

private theorem prime_22366891 : Nat.Prime 22366891 := by
  apply lucas_primality 22366891 3
  · exact zmod_pow_eq_of_cert 22366891 3 22366890 1 (by decide +kernel)
  · intro q hq hqd
    have hfac : (22366891 - 1 : ℕ) = 2 * 3 ^ 2 * 5 * 7 * 13 * 2731 := by norm_num
    rw [hfac] at hqd
    have hq_cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 13 ∨ q = 2731 := by
      rcases hq.dvd_mul.mp hqd with h | h6
      · rcases hq.dvd_mul.mp h with h | h5
        · rcases hq.dvd_mul.mp h with h | h4
          · rcases hq.dvd_mul.mp h with h | h3
            · rcases hq.dvd_mul.mp h with h1 | h2
              · left; exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h1
              · right; left; exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h2)
            · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3
          · right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h4
        · right; right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h5
      · right; right; right; right; right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h6
    rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_cert 22366891 3 11183445 22366890 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 22366891 3 7455630 8191 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 22366891 3 4473378 22157401 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 22366891 3 3195270 13852865 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 22366891 3 1720530 20269739 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 22366891 3 8190 10132425 (by decide) (by decide) (by decide +kernel)

private theorem prime_201487636602438195784363 : Nat.Prime 201487636602438195784363 := by
  apply lucas_primality 201487636602438195784363 3
  · exact zmod_pow_eq_of_cert 201487636602438195784363 3 201487636602438195784362 1 (by decide +kernel)
  · intro q hq hqd
    have hfac : (201487636602438195784363 - 1 : ℕ) = 2 * 3 * 7 * 79 * 2731 * 8191 * 121369 * 22366891 := by norm_num
    rw [hfac] at hqd
    have hq_cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 79 ∨ q = 2731 ∨ q = 8191 ∨ q = 121369 ∨ q = 22366891 := by
      rcases hq.dvd_mul.mp hqd with h | h8
      · rcases hq.dvd_mul.mp h with h | h7
        · rcases hq.dvd_mul.mp h with h | h6
          · rcases hq.dvd_mul.mp h with h | h5
            · rcases hq.dvd_mul.mp h with h | h4
              · rcases hq.dvd_mul.mp h with h | h3
                · rcases hq.dvd_mul.mp h with h1 | h2
                  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h1)
                  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h2))
                · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3)))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h4))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h6))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h7)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq prime_22366891).mp h8)))))))
    rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_cert 201487636602438195784363 3 100743818301219097892181 201487636602438195784362 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 201487636602438195784363 3 67162545534146065261454 174764665359156168207072 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 201487636602438195784363 3 28783948086062599397766 29273057550190743161093 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 201487636602438195784363 3 2550476412689091085878 201487636602438195783851 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 201487636602438195784363 3 73777970194960891902 201259714364220629927590 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 201487636602438195784363 3 24598661531246269782 14751952106037037567816 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 201487636602438195784363 3 1660124385983555898 34935602779351748259168 (by decide) (by decide) (by decide +kernel)
    · exact zmod_pow_ne_one_of_cert 201487636602438195784363 3 9008298766352382 59199625598676820678420 (by decide) (by decide) (by decide +kernel)

end GeneralHelpers

section OddABalance

variable {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
  (E : (2 ^ a + 1) * (1 + 5 ^ e) * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p)
include hP E

theorem two_pow_mem {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hd : q ∣ 2 ^ a + 1) :
    q ∈ P :=
  (FiveSupport.simple_prime (fun p hp => (hP p hp).1) hq hq2 hq5
    (F := 2 ^ a + 1) (G := (1 + 5 ^ e) * ∏ p ∈ P, (p + 1)) (by rw [← E]; ring) hd).1

theorem three_mem (ha : Odd a) : 3 ∈ P := by
  have h3 : 3 ∣ 2 ^ a + 1 := by
    have h := ha.nat_add_dvd_pow_add_pow 2 1
    simpa using (show 3 ∣ 2 + 1 by decide).trans h
  exact two_pow_mem hP E Nat.prime_three (by decide) (by decide) h3

theorem one_lt_a (ha : Odd a) (he : Even e) : 1 < a := by
  have h3P : 3 ∈ P := three_mem hP E ha
  have h4 : 4 ∣ ∏ p ∈ P, (p + 1) := Finset.dvd_prod_of_mem (fun p : ℕ => p + 1) h3P
  have h2 : 2 ∣ 1 + 5 ^ e := by
    obtain ⟨b, rfl⟩ := he
    have : (1 + 5 ^ (b + b)) % 2 = 0 := by
      rw [Nat.add_mod, Nat.pow_mod]
      norm_num
    exact Nat.dvd_of_mod_eq_zero this
  have h8 : 8 ∣ 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p := by
    rw [← E, mul_assoc, show (8 : ℕ) = 2 * 4 by norm_num]
    exact (mul_dvd_mul h2 h4).mul_left (2 ^ a + 1)
  have hcop : Nat.Coprime 8 (5 ^ e * ∏ p ∈ P, p) := by
    refine Nat.Coprime.mul_right (Nat.Coprime.pow_right e (by decide)) ?_
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hodd : p % 2 = 1 := ((hP p hp).1.eq_two_or_odd).resolve_left (hP p hp).2
    have h2p : Nat.Coprime 2 p := by
      rw [Nat.coprime_two_left]
      exact Nat.odd_iff.mpr hodd
    simpa only [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2p.pow_left 3
  have h8a : 2 ^ 3 ∣ 2 ^ (a + 1) := by
    rw [mul_assoc] at h8
    exact hcop.dvd_of_dvd_mul_right h8
  have hle : 3 ≤ a + 1 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h8a
  omega

theorem prime_dvd_a_mod_six (ha : Odd a) {p : ℕ} (hp : p.Prime) (hpa : p ∣ a) : p % 6 = 1 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact ha.not_two_dvd_nat hpa
  have hp3 : p ≠ 3 := by
    rintro rfl
    have h9 : 9 ∣ 2 ^ a + 1 :=
      (show 9 ∣ 2 ^ 3 + 1 by decide).trans (two_pow_add_one_dvd_of_odd_dvd ha hpa)
    exact FiveSupport.no_nine (fun r hr => (hP r hr).1) E
      ((h9.mul_right (1 + 5 ^ e)).mul_right _)
  by_contra hne
  have hp5 : p % 6 = 5 := by
    have h2 : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
    have h3 : p % 3 ≠ 0 := fun h0 =>
      hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    omega
  have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
  have hmod9 : (2 ^ p + 1) % 9 = 6 := by
    have hpk : p = 6 * (p / 6) + 5 := by omega
    rw [hpk, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h3dvd : 3 ∣ 2 ^ p + 1 := by omega
  have hM3 : ((2 ^ p + 1) / 3) % 3 = 2 := by omega
  obtain ⟨q, hq, hqM, hq3⟩ := FiveExponent.prime_mod_three ((2 ^ p + 1) / 3) hM3
  have hqp : q ∣ 2 ^ p + 1 := hqM.trans (Nat.div_dvd_of_dvd h3dvd)
  have hqa : q ∣ 2 ^ a + 1 := hqp.trans (two_pow_add_one_dvd_of_odd_dvd ha hpa)
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2p : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne_zero
    omega
  have hq5 : q ≠ 5 := by
    rintro rfl
    exact two_pow_add_one_not_dvd_five hp_odd hqp
  exact odd_bad hP E ha (two_pow_mem hP E hq hq2 hq5 hqa) hq3

theorem parity_two_five_succ (ha : Odd a) {q : ℕ} (hqP : q ∈ P) (hq3 : q ≠ 3) :
    q % 3 = 1 ∧ Odd (padicValNat 2 (q + 1) + padicValNat 5 (q + 1)) := by
  have hq := (hP q hqP).1
  have hq_mod3 : q % 3 = 1 := by
    have hne2 : q % 3 ≠ 2 := fun h => odd_bad hP E ha hqP h
    have hne0 : q % 3 ≠ 0 := fun h =>
      hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h)).symm
    omega
  refine ⟨hq_mod3, ?_⟩
  have hsucc : ∀ r : ℕ, r.Prime → r ∣ q + 1 → r ≠ 2 → r ≠ 5 → r % 3 = 1 := by
    intro r hr hrd hr2 hr5
    have hrP : r ∈ P := succ_mem hP E hqP hr hr2 hr5 hrd
    have hrne2 : r % 3 ≠ 2 := fun h => odd_bad hP E ha hrP h
    have hrne0 : r % 3 ≠ 0 := by
      intro h0
      have : 3 ∣ q + 1 := (Nat.dvd_of_mod_eq_zero h0).trans hrd
      omega
    omega
  have hmod := mod_three_eq_two_pow_val (q + 1) (Nat.succ_pos q) hsucc
  have hq13 : (q + 1) % 3 = 2 := by omega
  rw [hq13] at hmod
  exact odd_of_two_pow_mod_three hmod.symm

theorem exists_prime_19_mod_120 (ha : Odd a) {d : ℕ} (hd1 : 1 < d) (hda : d ∣ a) :
    ∃ q : ℕ, q.Prime ∧ q ∣ (2 ^ d + 1) / 3 ∧ q % 120 = 19 := by
  have hd_odd : Odd d := by
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ho
    · exfalso; exact ha.not_two_dvd_nat (dvd_trans ⟨k, by omega⟩ hda)
    · exact ho
  have hd3 : 3 ≤ d := by obtain ⟨k, rfl⟩ := hd_odd; omega
  have h3dvd : 3 ∣ 2 ^ d + 1 := by
    have h := hd_odd.nat_add_dvd_pow_add_pow 2 1
    simpa using (show 3 ∣ 2 + 1 by decide).trans h
  have h8 : (2 ^ d + 1) % 8 = 1 := by
    have hpow : 8 ∣ 2 ^ d := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mpr hd3
    omega
  have hM4 : ((2 ^ d + 1) / 3) % 4 = 3 := by omega
  obtain ⟨q, hq, hqM, hq4⟩ := exists_prime_mod_four ((2 ^ d + 1) / 3) hM4
  have hqd : q ∣ 2 ^ d + 1 := hqM.trans (Nat.div_dvd_of_dvd h3dvd)
  have hqa : q ∣ 2 ^ a + 1 := hqd.trans (two_pow_add_one_dvd_of_odd_dvd ha hda)
  have hq2 : q ≠ 2 := by omega
  have hq3 : q ≠ 3 := by
    rintro rfl
    have h9 : 9 ∣ 2 ^ d + 1 := by
      have : 3 * 3 ∣ 3 * ((2 ^ d + 1) / 3) := Nat.mul_dvd_mul_left 3 hqM
      rwa [Nat.mul_div_cancel' h3dvd] at this
    exact FiveSupport.no_nine (fun r hr => (hP r hr).1) E
      (((h9.trans (two_pow_add_one_dvd_of_odd_dvd ha hda)).mul_right (1 + 5 ^ e)).mul_right _)
  have hq5 : q ≠ 5 := by
    rintro rfl
    exact two_pow_add_one_not_dvd_five hd_odd hqd
  have hqP : q ∈ P := two_pow_mem hP E hq hq2 hq5 hqa
  obtain ⟨hq_mod3, hpar⟩ := parity_two_five_succ hP E ha hqP hq3
  have hq8_or := mod_eight_of_dvd_two_pow_add_one hq hq2 hd_odd hqd
  have hq8 : q % 8 = 3 := by omega
  have hv2 : padicValNat 2 (q + 1) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h4dvd : 2 ^ 2 ∣ q + 1 := by omega
    have h8ndvd : ¬ 2 ^ 3 ∣ q + 1 := by omega
    have hle : 2 ≤ padicValNat 2 (q + 1) :=
      (padicValNat_dvd_iff_le (by omega : q + 1 ≠ 0)).mp h4dvd
    have hlt : padicValNat 2 (q + 1) < 3 := by
      by_contra hge
      exact h8ndvd ((padicValNat_dvd_iff_le (by omega : q + 1 ≠ 0)).mpr (by omega))
    omega
  rw [hv2] at hpar
  have hv5_pos : 0 < padicValNat 5 (q + 1) := by
    obtain ⟨m, hm⟩ := hpar
    omega
  have h5dvd : 5 ∣ q + 1 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have h1 : 5 ^ 1 ∣ q + 1 :=
      (padicValNat_dvd_iff_le (by omega : q + 1 ≠ 0)).mpr hv5_pos
    simpa using h1
  refine ⟨q, hq, hqM, by omega⟩

theorem not_prime_wagstaff (ha : Odd a) {d : ℕ} (hd1 : 1 < d) (hda : d ∣ a) :
    ¬ Nat.Prime ((2 ^ d + 1) / 3) := by
  intro hprime
  obtain ⟨q, hq, hqdvd, hq120⟩ := exists_prime_19_mod_120 hP E ha hd1 hda
  have hqm : q = (2 ^ d + 1) / 3 := (Nat.prime_dvd_prime_iff_eq hq hprime).mp hqdvd
  have hd_odd : Odd d := by
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ho
    · exfalso; exact ha.not_two_dvd_nat (dvd_trans ⟨k, by omega⟩ hda)
    · exact ho
  have h3dvd : 3 ∣ 2 ^ d + 1 := by
    have h := hd_odd.nat_add_dvd_pow_add_pow 2 1
    simpa using (show 3 ∣ 2 + 1 by decide).trans h
  have hmod5 : (2 ^ d + 1) % 5 = 3 ∨ (2 ^ d + 1) % 5 = 4 := by
    obtain ⟨k, rfl⟩ := hd_odd
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · left
      rw [show 2 * (j + j) + 1 = 4 * j + 1 by omega, Nat.add_mod, pow_add, Nat.mul_mod, pow_mul, Nat.pow_mod]
      norm_num
    · right
      rw [show 2 * (2 * j + 1) + 1 = 4 * j + 3 by omega, Nat.add_mod, pow_add, Nat.mul_mod, pow_mul, Nat.pow_mod]
      norm_num
  have hmul : 3 * ((2 ^ d + 1) / 3) = 2 ^ d + 1 := Nat.mul_div_cancel' h3dvd
  omega

theorem not_dvd_a_of_small_primes (ha : Odd a) {p : ℕ} (hp : p.Prime) (hpa : p ∣ a) :
    103 ≤ p := by
  have hp6 : p % 6 = 1 := prime_dvd_a_mod_six hP E ha hp hpa
  by_contra hlt
  have hcases : p = 7 ∨ p = 13 ∨ p = 19 ∨ p = 31 ∨ p = 37 ∨ p = 43 ∨ p = 61 ∨ p = 67 ∨ p = 73 ∨ p = 79 ∨ p = 97 := by
    have hle : p ≤ 102 := by omega
    have hprime_cases : p = 7 ∨ p = 13 ∨ p = 19 ∨ p = 25 ∨ p = 31 ∨ p = 37 ∨ p = 43 ∨
        p = 49 ∨ p = 55 ∨ p = 61 ∨ p = 67 ∨ p = 73 ∨ p = 79 ∨ p = 85 ∨ p = 91 ∨ p = 97 := by
      have hp2 : 2 ≤ p := hp.two_le
      omega
    rcases hprime_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd hp (by decide)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_prime_wagstaff hP E ha (by decide) hpa (by norm_num)
  · exact not_prime_wagstaff hP E ha (by decide) hpa (by norm_num)
  · exact not_prime_wagstaff hP E ha (by decide) hpa (by norm_num)
  · exact not_prime_wagstaff hP E ha (by decide) hpa (by simpa [show (2 ^ 31 + 1) / 3 = 715827883 by norm_num] using prime_715827883)
  · have hqP := two_pow_mem hP E (q := 25781083) (by norm_num) (by decide) (by decide)
      ((show 25781083 ∣ 2 ^ 37 + 1 by norm_num).trans (two_pow_add_one_dvd_of_odd_dvd ha hpa))
    have hrP := succ_mem hP E hqP (r := 920753) (by norm_num) (by decide) (by decide) (by norm_num)
    exact odd_bad hP E ha hrP (by decide)
  · exact not_prime_wagstaff hP E ha (by decide) hpa (by simpa [show (2 ^ 43 + 1) / 3 = 2932031007403 by norm_num] using prime_2932031007403)
  · exact not_prime_wagstaff hP E ha (by decide) hpa (by simpa [show (2 ^ 61 + 1) / 3 = 768614336404564651 by norm_num] using prime_768614336404564651)
  · have h1 := two_pow_mem hP E (q := 7327657) (by norm_num) (by decide) (by decide)
      ((show 7327657 ∣ 2 ^ 67 + 1 by norm_num).trans (two_pow_add_one_dvd_of_odd_dvd ha hpa))
    have h2 := succ_mem hP E h1 (r := 281833) (by norm_num) (by decide) (by decide) (by norm_num)
    have h3 := succ_mem hP E h2 (r := 41) (by decide) (by decide) (by decide) (by norm_num)
    exact odd_bad hP E ha h3 (by decide)
  · have h1 := two_pow_mem hP E (q := 1753) (by norm_num) (by decide) (by decide)
      ((show 1753 ∣ 2 ^ 73 + 1 by norm_num).trans (two_pow_add_one_dvd_of_odd_dvd ha hpa))
    have h2 := succ_mem hP E h1 (r := 877) (by norm_num) (by decide) (by decide) (by norm_num)
    have h3 := succ_mem hP E h2 (r := 439) (by norm_num) (by decide) (by decide) (by norm_num)
    have h4 := succ_mem hP E h3 (r := 11) (by decide) (by decide) (by decide) (by norm_num)
    exact odd_bad hP E ha h4 (by decide)
  · exact not_prime_wagstaff hP E ha (by decide) hpa (by simpa [show (2 ^ 79 + 1) / 3 = 201487636602438195784363 by norm_num] using prime_201487636602438195784363)
  · have h1 := two_pow_mem hP E (q := 971) (by norm_num) (by decide) (by decide)
      ((show 971 ∣ 2 ^ 97 + 1 by norm_num).trans (two_pow_add_one_dvd_of_odd_dvd ha hpa))
    exact odd_bad hP E ha h1 (by decide)

theorem layer18 {t : ℕ} (ht : Odd t) (he : e = 2 ^ 18 * t) : False := by
  subst he
  have h1 := seed_mem hP E (q := 14155777) (by norm_num) (by decide) (by decide)
    (lift (cert 14155777 18 (by decide +kernel)) ht)
  have h13sq : 13 ^ 2 ∣ ∏ p ∈ P, (p + 1) :=
    (show 13 ^ 2 ∣ 14155777 + 1 by norm_num).trans
      (Finset.dvd_prod_of_mem (fun p : ℕ => p + 1) h1)
  exact (FiveSupport.simple_prime (fun p hp => (hP p hp).1) (q := 13) (by decide) (by decide)
    (by decide) (F := ∏ p ∈ P, (p + 1)) (G := (2 ^ a + 1) * (1 + 5 ^ (2 ^ 18 * t)))
    (by rw [← E]; ring) ((dvd_pow_self 13 (by decide : 2 ≠ 0)).trans h13sq)).2 h13sq

theorem layer21 (ha : Odd a) {t : ℕ} (ht : Odd t) (he : e = 2 ^ 21 * t) : False := by
  subst he
  have h1 := seed_mem hP E (q := 19988838858438475777) prime_19988838858438475777
    (by decide) (by decide) (lift (cert 19988838858438475777 21 (by decide +kernel)) ht)
  have h2 := succ_mem hP E h1 (r := 73009) (by norm_num) (by decide) (by decide) (by norm_num)
  have h3 := succ_mem hP E h2 (r := 149) (by decide) (by decide) (by decide) (by norm_num)
  exact odd_bad hP E ha h3 (by decide)

end OddABalance

private theorem two_pow_22_dvd_of_excluded {e : ℕ} (he0 : e ≠ 0) (h8 : 8 ∣ e)
    (hsmall : ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      e % (2 * d) ≠ d)
    (h6 : ∀ t : ℕ, Odd t → e ≠ 2 ^ 6 * t)
    (hlay1 : ∀ k ∈ ({7, 8, 9, 11, 13, 15, 16, 17} : Finset ℕ), ∀ t : ℕ, Odd t → e ≠ 2 ^ k * t)
    (hlay2 : ∀ k ∈ ({19, 23, 24, 32} : Finset ℕ), ∀ t : ℕ, Odd t → e ≠ 2 ^ k * t)
    (hlay3 : ∀ k ∈ ({10, 12, 14, 18, 20, 21} : Finset ℕ), ∀ t : ℕ, Odd t → e ≠ 2 ^ k * t) :
    2 ^ 22 ∣ e := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValNat_dvd_iff_le he0]
  by_contra hlt
  set k := padicValNat 2 e
  have hk_lt : k < 22 := by omega
  have hk_ge3 : 3 ≤ k := (padicValNat_dvd_iff_le he0).mp h8
  have hkdvd : 2 ^ k ∣ e := pow_padicValNat_dvd
  obtain ⟨t, ht_eq⟩ := hkdvd
  have ht_odd : Odd t := by
    rcases Nat.even_or_odd t with ⟨u, rfl⟩ | ho
    · exfalso
      have hsucc : 2 ^ (k + 1) ∣ e := ⟨u, by rw [ht_eq, pow_succ]; ring⟩
      have := (padicValNat_dvd_iff_le he0).mp hsucc
      omega
    · exact ho
  have hk_ne_d : ∀ d ∈ ({8, 16, 32} : Finset ℕ), ∀ j : ℕ, d = 2 ^ j → k ≠ j := by
    intro d hd j hdj hkj
    subst hkj
    have hmem : d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd ⊢
      rcases hd with rfl | rfl | rfl <;> tauto
    have hneq := hsmall d hmem
    obtain ⟨u, rfl⟩ := ht_odd
    have hmod : e % (2 * d) = d := by
      rw [ht_eq, ← hdj]
      have : d * (2 * u + 1) = (2 * d) * u + d := by ring
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt]
      have : 0 < d := by rw [hdj]; positivity
      omega
    exact hneq hmod
  have hk3 : k ≠ 3 := hk_ne_d 8 (by decide) 3 (by decide)
  have hk4 : k ≠ 4 := hk_ne_d 16 (by decide) 4 (by decide)
  have hk5 : k ≠ 5 := hk_ne_d 32 (by decide) 5 (by decide)
  have hk6 : k ≠ 6 := fun h => h6 t ht_odd (h ▸ ht_eq)
  have hk19 : k ≠ 19 := fun h => hlay2 19 (by decide) t ht_odd (h ▸ ht_eq)
  have hk_cases : k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨
      k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 20 ∨ k = 21 := by omega
  rcases hk_cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact hlay1 7 (by decide) t ht_odd (h ▸ ht_eq)
  · exact hlay1 8 (by decide) t ht_odd (h ▸ ht_eq)
  · exact hlay1 9 (by decide) t ht_odd (h ▸ ht_eq)
  · exact hlay3 10 (by decide) t ht_odd (h ▸ ht_eq)
  · exact hlay1 11 (by decide) t ht_odd (h ▸ ht_eq)
  · exact hlay3 12 (by decide) t ht_odd (h ▸ ht_eq)
  · exact hlay1 13 (by decide) t ht_odd (h ▸ ht_eq)
  · exact hlay3 14 (by decide) t ht_odd (h ▸ ht_eq)
  · exact hlay1 15 (by decide) t ht_odd (h ▸ ht_eq)
  · exact hlay1 16 (by decide) t ht_odd (h ▸ ht_eq)
  · exact hlay1 17 (by decide) t ht_odd (h ▸ ht_eq)
  · exact hlay3 18 (by decide) t ht_odd (h ▸ ht_eq)
  · exact hlay3 20 (by decide) t ht_odd (h ▸ ht_eq)
  · exact hlay3 21 (by decide) t ht_odd (h ▸ ht_eq)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    2 ^ 22 ∣ n.factorization 5 →
    (∀ k ∈ ({23, 24, 25, 26, 27, 28, 32, 33, 36, 41} : Finset ℕ), ∀ t : ℕ, Odd t →
      n.factorization 5 ≠ 2 ^ k * t) →
    (∀ m : ℕ, Odd m → m ∣ n.factorization 5 → m.divisors.card ≤ padicValNat 2 n) →
    Odd (padicValNat 2 n) →
    103 ≤ padicValNat 2 n →
    (∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n → p % 6 = 1 ∧ 103 ≤ p) →
    (∀ d : ℕ, 1 < d → d ∣ padicValNat 2 n →
      ∃ q : ℕ, q.Prime ∧ q ∣ (2 ^ d + 1) / 3 ∧ q % 120 = 19) →
    (∀ d : ℕ, 1 < d → d ∣ padicValNat 2 n → ¬ Nat.Prime ((2 ^ d + 1) / 3)) →
    (padicValNat 2 n).Prime →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    2 ^ 22 ∣ n.factorization 5 →
    (∀ k ∈ ({23, 24, 25, 26, 27, 28, 32, 33, 36, 41} : Finset ℕ), ∀ t : ℕ, Odd t →
      n.factorization 5 ≠ 2 ^ k * t) →
    (∀ m : ℕ, Odd m → m ∣ n.factorization 5 → m.divisors.card ≤ padicValNat 2 n) →
    Odd (padicValNat 2 n) →
    103 ≤ padicValNat 2 n →
    (∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n → p % 6 = 1 ∧ 103 ≤ p) →
    (∀ d : ℕ, 1 < d → d ∣ padicValNat 2 n →
      ∃ q : ℕ, q.Prime ∧ q ∣ (2 ^ d + 1) / 3 ∧ q % 120 = 19) →
    (∀ d : ℕ, 1 < d → d ∣ padicValNat 2 n → ¬ Nat.Prime ((2 ^ d + 1) / 3)) →
    ¬ (padicValNat 2 n).Prime →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H1_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hu he41 _hoe hsmall _h6a _h6b _h10 _h14 _hdy h8 hk19 hcard ha hlay1 h6
  obtain ⟨support, -⟩ := FiveSupport.support_of_unitaryPerfect hn hu
  obtain ⟨P, hP, E⟩ := balance hn hu
  have hlay_new : ∀ k ∈ ({10, 12, 14, 18, 20, 21} : Finset ℕ), ∀ t : ℕ, Odd t →
      n.factorization 5 ≠ 2 ^ k * t := by
    intro k hk t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact FiveDyadic.excludeSeed support (m := 222098200322834700098885633) (by decide) (by decide)
        (cert _ 10 (by decide +kernel)) t ht
    · exact FiveDyadic.excludeSeed support (m := 125960554963956072449) (by decide) (by decide)
        (cert _ 12 (by decide +kernel)) t ht
    · exact FiveDyadic.excludeSeed support (m := 1367005311397627489855671697409) (by decide) (by decide)
        (cert _ 14 (by decide +kernel)) t ht
    · exact fun h => layer18 hP E ht h
    · exact FiveDyadic.excludeSeed support (m := 729938285969318871041) (by decide) (by decide)
        (cert _ 20 (by decide +kernel)) t ht
    · exact fun h => layer21 hP E ha ht h
  have h22 : 2 ^ 22 ∣ n.factorization 5 :=
    two_pow_22_dvd_of_excluded (by omega) h8 hsmall h6 hlay1 hk19 hlay_new
  have hhi : ∀ k ∈ ({23, 24, 25, 26, 27, 28, 32, 33, 36, 41} : Finset ℕ), ∀ t : ℕ, Odd t →
      n.factorization 5 ≠ 2 ^ k * t := by
    intro k hk t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hk19 23 (by decide) t ht
    · exact hk19 24 (by decide) t ht
    · exact FiveDyadic.excludeSeed support (m := 314999075504129) (by decide) (by decide)
        (cert _ 25 (by decide +kernel)) t ht
    · exact FiveDyadic.excludeSeed support (m := 2002828612599809) (by decide) (by decide)
        (cert _ 26 (by decide +kernel)) t ht
    · exact FiveDyadic.excludeSeed support (m := 7019508791246849) (by decide) (by decide)
        (cert _ 27 (by decide +kernel)) t ht
    · exact FiveDyadic.excludeSeed support (m := 77651902757601281) (by decide) (by decide)
        (cert _ 28 (by decide +kernel)) t ht
    · exact hk19 32 (by decide) t ht
    · exact FiveDyadic.excludeSeed support (m := 1060810742623633409) (by decide) (by decide)
        (cert _ 33 (by decide +kernel)) t ht
    · exact FiveDyadic.excludeSeed support (m := 2748779069441) (by decide) (by decide)
        (cert _ 36 (by decide +kernel)) t ht
    · exact FiveDyadic.excludeSeed support (m := 96757023244289) (by decide) (by decide)
        (cert _ 41 (by decide +kernel)) t ht
  have he_even : Even (n.factorization 5) := by
    obtain ⟨u, hu⟩ := h8
    exact ⟨4 * u, by omega⟩
  have ha1 : 1 < padicValNat 2 n := one_lt_a hP E ha he_even
  have hp_all : ∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n → p % 6 = 1 ∧ 103 ≤ p :=
    fun p hp hpa => ⟨prime_dvd_a_mod_six hP E ha hp hpa, not_dvd_a_of_small_primes hP E ha hp hpa⟩
  have ha103 : 103 ≤ padicValNat 2 n := by
    have hmf := Nat.minFac_prime (by omega : padicValNat 2 n ≠ 1)
    have hmd := Nat.minFac_dvd (padicValNat 2 n)
    have h103 := (hp_all _ hmf hmd).2
    exact le_trans h103 (Nat.le_of_dvd (by omega) hmd)
  have h19 : ∀ d : ℕ, 1 < d → d ∣ padicValNat 2 n →
      ∃ q : ℕ, q.Prime ∧ q ∣ (2 ^ d + 1) / 3 ∧ q % 120 = 19 :=
    fun _ hd1 hda => exists_prime_19_mod_120 hP E ha hd1 hda
  have hwag : ∀ d : ℕ, 1 < d → d ∣ padicValNat 2 n → ¬ Nat.Prime ((2 ^ d + 1) / 3) :=
    fun _ hd1 hda => not_prime_wagstaff hP E ha hd1 hda
  by_cases hap : (padicValNat 2 n).Prime
  · exact le_trans (hA n hn hu h22 hhi hcard ha ha103 hp_all h19 hwag hap) (le_max_left A B)
  · exact le_trans (hB n hn hu h22 hhi hcard ha ha103 hp_all h19 hwag hap) (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R1
