import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R15
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R15.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R15.H1

/-!
# Mod-8 Cyclotomic Trichotomy and Order-of-2 Prime Restrictions Outside Scale Two

Reduces `Erdos1052.erdos_1052.R2.H2.R15.H1` (finiteness of the binary exponents `a ≥ 5` outside
the scale-two class `a = 2 k` with `Odd k`, at a fixed odd powerful core `c`) by normalizing the
odd-part balance equation via `FixedCoreOddLayers.normalize` and splitting `a` into its three
disjoint congruence regimes modulo `8`:

1. **Odd binary exponent (`Odd a`, `5 ≤ a`, `H1`)**:
   - `(2 ^ a + 1) % 24 = 9`, so `3 ∣ 2 ^ a + 1`, `((2 ^ a + 1) / 3) % 8 = 3`,
     `11 ≤ (2 ^ a + 1) / 3`, and `3 ∣ c ∨ 3 ∈ S`;
   - carries the normalized odd-part equation
     `ordCompl[2] (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) * (2 ^ a + 1) * ∏ q ∈ S, ordCompl[2] (1 + q) = c * ∏ q ∈ S, q`
     and `∏ q ∈ S, (1 + 1 / (q : ℚ)) < 2`.
2. **Scale-four binary exponent (`a % 8 = 4`, `12 ≤ a`, `H2`)**:
   - `(2 ^ a + 1) % 240 = 17` (`¬ 3 ∣ 2 ^ a + 1`, `¬ 5 ∣ 2 ^ a + 1`) and `17 ∣ 2 ^ a + 1`,
     forcing `17 ∣ c ∨ 17 ∈ S`;
   - every prime divisor `p ∣ 2 ^ a + 1` has multiplicative order `8` for `2 ^ (a / 4)` in
     `(ZMod p)ˣ`, hence `p % 8 = 1` and `17 ≤ p`.
3. **Scale-eight binary exponent (`8 ∣ a`, `8 ≤ a`, `H3`)**:
   - `(2 ^ a + 1) % 240 = 17` and `(2 ^ a + 1) % 17 = 2` (`¬ 3 ∣`, `¬ 5 ∣`, `¬ 17 ∣ 2 ^ a + 1`);
   - every prime divisor `p ∣ 2 ^ a + 1` has multiplicative order `16` for `2 ^ (a / 8)` in
     `(ZMod p)ˣ`, forcing `p % 16 = 1`, `97 ≤ p`, and `p ∣ c ∨ p ∈ S`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H1_R1

open Finset
open scoped BigOperators

/-- Odd binary exponent regime (`Odd a`, `5 ≤ a`): `(2 ^ a + 1) % 24 = 9`, `3 ∣ 2 ^ a + 1`,
`3 ∣ c ∨ 3 ∈ S`, with the normalized odd-part balance equation and `∏ (1 + 1 / q) < 2`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             let C := ordCompl[2] (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q))
             Odd a ∧ 5 ≤ a ∧ (2 ^ a + 1) % 24 = 9 ∧ 3 ∣ 2 ^ a + 1 ∧
               ((2 ^ a + 1) / 3) % 8 = 3 ∧ 11 ≤ (2 ^ a + 1) / 3 ∧
               ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
                 (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ (3 ∣ c ∨ 3 ∈ S) ∧
                 (∏ q ∈ S, (1 + 1 / (q : ℚ))) < 2 ∧
                 C * (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) = c * ∏ q ∈ S, q ∧
                 u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Scale-four binary exponent regime (`a % 8 = 4`, `12 ≤ a`): `(2 ^ a + 1) % 240 = 17`,
`17 ∣ 2 ^ a + 1`, `17 ∣ c ∨ 17 ∈ S`, and every prime factor `p ∣ 2 ^ a + 1` satisfies
`p % 8 = 1 ∧ 17 ≤ p`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             let C := ordCompl[2] (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q))
             a % 8 = 4 ∧ 12 ≤ a ∧ (2 ^ a + 1) % 240 = 17 ∧ 17 ∣ 2 ^ a + 1 ∧
               (∀ p : ℕ, p.Prime → p ∣ 2 ^ a + 1 → p % 8 = 1 ∧ 17 ≤ p) ∧
               ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
                 (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ (17 ∣ c ∨ 17 ∈ S) ∧
                 (∏ q ∈ S, (1 + 1 / (q : ℚ))) < 2 ∧
                 C * (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) = c * ∏ q ∈ S, q ∧
                 u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Scale-eight binary exponent regime (`8 ∣ a`, `8 ≤ a`): `(2 ^ a + 1) % 240 = 17`,
`(2 ^ a + 1) % 17 = 2`, and every prime factor `p ∣ 2 ^ a + 1` satisfies
`p % 16 = 1 ∧ 97 ≤ p ∧ (p ∣ c ∨ p ∈ S)`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             let C := ordCompl[2] (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q))
             8 ∣ a ∧ 8 ≤ a ∧ (2 ^ a + 1) % 240 = 17 ∧ (2 ^ a + 1) % 17 = 2 ∧
               ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
                 (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
                 (∀ p : ℕ, p.Prime → p ∣ 2 ^ a + 1 → p % 16 = 1 ∧ 97 ≤ p ∧ (p ∣ c ∨ p ∈ S)) ∧
                 (∏ q ∈ S, (1 + 1 / (q : ℚ))) < 2 ∧
                 C * (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) = c * ∏ q ∈ S, q ∧
                 u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

lemma two_pow_even_mod_three (m : ℕ) : 2 ^ (2 * m) % 3 = 1 := by
  induction m with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add, Nat.mul_mod, ih]
    norm_num

lemma two_pow_odd_add_one_invariants {a : ℕ} (hodd : Odd a) (ha5 : 5 ≤ a) :
    (2 ^ a + 1) % 24 = 9 ∧ 3 ∣ 2 ^ a + 1 ∧ ((2 ^ a + 1) / 3) % 8 = 3 ∧
      11 ≤ (2 ^ a + 1) / 3 := by
  obtain ⟨m, rfl⟩ := hodd
  have hmod3 : 2 ^ (2 * m + 1) % 3 = 2 := by
    rw [pow_succ, Nat.mul_mod, two_pow_even_mod_three m]
  have h8 : 2 ^ (2 * m + 1) % 8 = 0 :=
    Nat.mod_eq_zero_of_dvd ((show (8 : ℕ) = 2 ^ 3 by norm_num) ▸ Nat.pow_dvd_pow 2 (by omega))
  have h32 : 32 ≤ 2 ^ (2 * m + 1) :=
    (show (32 : ℕ) = 2 ^ 5 by norm_num) ▸ Nat.pow_le_pow_right (by decide) ha5
  generalize 2 ^ (2 * m + 1) = x at hmod3 h8 h32 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

lemma sixteen_pow_mod_240 {m : ℕ} (hm : 1 ≤ m) : 16 ^ m % 240 = 16 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero => norm_num
  | succ j ih =>
    rw [show j + 1 + 1 = (j + 1) + 1 by omega, pow_succ, Nat.mul_mod, ih]
    norm_num

lemma two_pow_mul_four_add_one_mod_240 {m : ℕ} (hm : 1 ≤ m) :
    (2 ^ (4 * m) + 1) % 240 = 17 := by
  have h16 : 2 ^ (4 * m) = 16 ^ m := by
    rw [pow_mul]
    norm_num
  rw [h16]
  have := sixteen_pow_mod_240 hm
  omega

lemma two_pow_mul_eight_mod_17 (m : ℕ) : 2 ^ (8 * m) % 17 = 1 := by
  induction m with
  | zero => simp
  | succ j ih =>
    rw [show 8 * (j + 1) = 8 * j + 8 by omega, pow_add, Nat.mul_mod, ih]
    norm_num

lemma seventeen_dvd_two_pow_mod_eight_eq_four {a : ℕ} (ha : a % 8 = 4) :
    17 ∣ 2 ^ a + 1 := by
  have hdecomp : a = 8 * (a / 8) + 4 := by omega
  rw [hdecomp, pow_add]
  have hmod := two_pow_mul_eight_mod_17 (a / 8)
  have hpow : (2 ^ (8 * (a / 8)) * 2 ^ 4) % 17 = 16 := by
    rw [Nat.mul_mod, hmod]
    norm_num
  omega

lemma prime_mod_pow_two_of_dvd_two_pow_add_one {r m p : ℕ} (hm : 1 ≤ m)
    (hp : p.Prime) (hdvd : p ∣ 2 ^ (2 ^ r * m) + 1) :
    p % 2 ^ (r + 1) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have he_pos : 1 ≤ 2 ^ r * m := Nat.mul_pos (pow_pos (by decide) r) (by omega)
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ (2 ^ r * m) := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2).mp hdvd
    omega
  have hu_ne : ((2 ^ m : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have hp_pow : p ∣ 2 ^ m := (ZMod.natCast_eq_zero_iff (2 ^ m) p).mp h0
    have hp_dvd2 : p ∣ 2 := hp.dvd_of_dvd_pow hp_pow
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd2)
  let x : (ZMod p)ˣ := Units.mk0 ((2 ^ m : ℕ) : ZMod p) hu_ne
  have hx_val : ((x ^ 2 ^ r : (ZMod p)ˣ) : ZMod p) = -1 := by
    have hzero : ((2 ^ (2 ^ r * m) + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    have hpow_eq : ((x ^ 2 ^ r : (ZMod p)ˣ) : ZMod p) = ((2 ^ (2 ^ r * m) : ℕ) : ZMod p) := by
      simp only [Units.val_pow_eq_pow_val, x, Units.val_mk0]
      rw [← Nat.cast_pow, ← pow_mul, mul_comm]
    rw [hpow_eq]
    rw [Nat.cast_add, Nat.cast_one] at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  have hx_neg : x ^ 2 ^ r = (-1 : (ZMod p)ˣ) := Units.ext (by simpa using hx_val)
  have hx_one : x ^ 2 ^ (r + 1) = 1 := by
    rw [pow_succ, pow_mul, hx_neg]
    simp
  have hx_ne_one : x ^ 2 ^ r ≠ 1 := by
    intro h1
    rw [hx_neg] at h1
    have hval : (-1 : ZMod p) = 1 := congrArg Units.val h1
    have h2z : ((2 : ℕ) : ZMod p) = 0 := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, Nat.cast_add, Nat.cast_one]
      linear_combination -hval
    have hp_dvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd2)
  have hord_dvd : orderOf x ∣ 2 ^ (r + 1) := orderOf_dvd_of_pow_eq_one hx_one
  have hord_ndvd : ¬ orderOf x ∣ 2 ^ r := fun hd =>
    hx_ne_one (orderOf_dvd_iff_pow_eq_one.mp hd)
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hk_eq' : k = r + 1 := by
    by_contra hne
    have hle : k ≤ r := by omega
    exact hord_ndvd (hk_eq ▸ Nat.pow_dvd_pow 2 hle)
  have hord_eq : orderOf x = 2 ^ (r + 1) := by rw [hk_eq, hk_eq']
  have hlag : 2 ^ (r + 1) ∣ p - 1 := by
    rw [← hord_eq, ← ZMod.card_units p]
    exact orderOf_dvd_card
  obtain ⟨q, hq⟩ := hlag
  have hp_pos : 1 ≤ p := hp.one_le
  have hpow_gt1 : 1 < 2 ^ (r + 1) := by
    have : 2 ≤ 2 ^ (r + 1) := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hp_eq : p = 2 ^ (r + 1) * q + 1 := by omega
  rw [hp_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hpow_gt1]

lemma prime_dvd_core_or_mem_S {C a c : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (hbal : C * (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) = c * ∏ q ∈ S, q)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ 2 ^ a + 1) :
    p ∣ c ∨ p ∈ S := by
  have hdvd_rhs : p ∣ c * ∏ q ∈ S, q := by
    rw [← hbal]
    exact (hdvd.mul_left C).mul_right _
  rcases hp.dvd_mul.mp hdvd_rhs with hc | hprod
  · exact Or.inl hc
  · right
    obtain ⟨q, hqS, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hprod
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hS q hqS).1).mp hpq
    exact heq ▸ hqS

lemma prime_ge_17_of_mod_eight {p : ℕ} (hp : p.Prime) (hmod : p % 8 = 1) :
    17 ≤ p := by
  by_contra hlt
  have hcases : p = 1 ∨ p = 9 := by omega
  rcases hcases with rfl | rfl <;> norm_num at hp

lemma prime_ge_97_of_mod_sixteen_ne_17 {p : ℕ} (hp : p.Prime) (hmod : p % 16 = 1)
    (hne17 : p ≠ 17) : 97 ≤ p := by
  by_contra hlt
  have hcases : p = 1 ∨ p = 17 ∨ p = 33 ∨ p = 49 ∨ p = 65 ∨ p = 81 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num at hp
  · exact hne17 rfl
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R15.H1 := by
  intro h1 h2 h3 c hc hpow
  refine ((h1 c hc hpow).union ((h2 c hc hpow).union (h3 c hc hpow))).subset ?_
  intro a ha
  obtain ⟨hnot2, ha5, S, hScard, hSIcc, hSprime, hSeq⟩ := ha
  obtain ⟨hSodd, _hSndvd, hgain, hbal⟩ :=
    FixedCoreOddLayers.normalize (by omega : 0 < a) hc hc.pos.ne' hSprime hSeq
  by_cases ha_odd : Odd a
  · left
    obtain ⟨hmod24, h3dvd, hdiv8, hdiv11⟩ := two_pow_odd_add_one_invariants ha_odd ha5
    have h3mem := prime_dvd_core_or_mem_S hSodd hbal Nat.prime_three h3dvd
    exact ⟨ha_odd, ha5, hmod24, h3dvd, hdiv8, hdiv11,
      S, hScard, hSIcc, hSprime, h3mem, hgain, hbal, hSeq⟩
  · right
    have h4dvd : 4 ∣ a := by
      have ha_even : Even a := Nat.not_odd_iff_even.mp ha_odd
      by_contra hnot4
      have hmod4 : a % 4 = 2 := by
        obtain ⟨t, rfl⟩ := ha_even
        omega
      exact hnot2 ⟨a / 2, by rw [Nat.odd_iff]; omega, by omega⟩
    by_cases ha_mod8 : a % 8 = 4
    · left
      have ha12 : 12 ≤ a := by omega
      have hmod240 : (2 ^ a + 1) % 240 = 17 := by
        have hdecomp : a = 4 * (a / 4) := by omega
        rw [hdecomp]
        exact two_pow_mul_four_add_one_mod_240 (by omega)
      have h17dvd : 17 ∣ 2 ^ a + 1 := seventeen_dvd_two_pow_mod_eight_eq_four ha_mod8
      have h17prime : Nat.Prime 17 := by norm_num
      have h17mem := prime_dvd_core_or_mem_S hSodd hbal h17prime h17dvd
      have hprime_inv : ∀ p : ℕ, p.Prime → p ∣ 2 ^ a + 1 → p % 8 = 1 ∧ 17 ≤ p := by
        intro p hp hdvd
        have hdecomp : a = 2 ^ 2 * (a / 4) := by omega
        rw [hdecomp] at hdvd
        have hmod8 : p % 8 = 1 :=
          prime_mod_pow_two_of_dvd_two_pow_add_one (r := 2) (by omega) hp hdvd
        exact ⟨hmod8, prime_ge_17_of_mod_eight hp hmod8⟩
      exact ⟨ha_mod8, ha12, hmod240, h17dvd, hprime_inv,
        S, hScard, hSIcc, hSprime, h17mem, hgain, hbal, hSeq⟩
    · right
      have h8dvd : 8 ∣ a := by omega
      have ha8 : 8 ≤ a := by omega
      have hmod240 : (2 ^ a + 1) % 240 = 17 := by
        have hdecomp : a = 4 * (a / 4) := by omega
        rw [hdecomp]
        exact two_pow_mul_four_add_one_mod_240 (by omega)
      have hmod17 : (2 ^ a + 1) % 17 = 2 := by
        have hdecomp : a = 8 * (a / 8) := by omega
        rw [hdecomp]
        have := two_pow_mul_eight_mod_17 (a / 8)
        omega
      have hprime_inv : ∀ p : ℕ, p.Prime → p ∣ 2 ^ a + 1 →
          p % 16 = 1 ∧ 97 ≤ p ∧ (p ∣ c ∨ p ∈ S) := by
        intro p hp hdvd
        have hmem := prime_dvd_core_or_mem_S hSodd hbal hp hdvd
        have hdecomp : a = 2 ^ 3 * (a / 8) := by omega
        have hdvd' : p ∣ 2 ^ (2 ^ 3 * (a / 8)) + 1 := hdecomp ▸ hdvd
        have hmod16 : p % 16 = 1 :=
          prime_mod_pow_two_of_dvd_two_pow_add_one (r := 3) (by omega) hp hdvd'
        have hne17 : p ≠ 17 := by
          rintro rfl
          omega
        exact ⟨hmod16, prime_ge_97_of_mod_sixteen_ne_17 hp hmod16 hne17, hmem⟩
      exact ⟨h8dvd, ha8, hmod240, hmod17,
        S, hScard, hSIcc, hSprime, hprime_inv, hgain, hbal, hSeq⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H1_R1
