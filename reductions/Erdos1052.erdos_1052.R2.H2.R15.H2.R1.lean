import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R15
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R15.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R15.H2

/-!
# Scale-Two Prime vs Composite Exponent Decomposition and Order-of-2 Restrictions

Reduces `Erdos1052.erdos_1052.R2.H2.R15.H2` (finiteness of scale-two binary exponents `a = 2 * k`
with `Odd k` and bounded divisor count `k.divisors.card ≤ 2 * K + 1` at a fixed odd powerful core
`c`) by unconditionally eliminating the small exponents `k ∈ {3, 5}` (`a ∈ {6, 10}`), extracting
explicit `primeFactors` and exponent bounds on `k` from `k.divisors.card ≤ 2 * K + 1`, and
splitting `Odd k` (`7 ≤ k`) into prime vs composite exponents:

1. **Unconditional scale-two invariants for `a = 2 * k` (`Odd k`, `7 ≤ k`)**:
   - `2 ^ k.primeFactors.card ≤ 2 * K + 1` and `∀ p ∈ k.primeFactors, k.factorization p ≤ 2 * K`;
   - `(4 ^ k + 1) % 120 = 65`, so `5 ∣ 4 ^ k + 1`, `((4 ^ k + 1) / 5) % 24 = 13`, and
     `3277 ≤ (4 ^ k + 1) / 5`;
   - normalized odd-part balance `C * (4 ^ k + 1) * ∏ q ∈ S, ordCompl[2] (1 + q) = c * ∏ q ∈ S, q`,
     `∏ q ∈ S, (1 + 1 / (q : ℚ)) < 2`, and `5 ∣ c ∨ 5 ∈ S`.
2. **Prime scale-two exponent (`k.Prime`, `7 ≤ k`, `H1`)**:
   - `¬ 25 ∣ 4 ^ k + 1` (`¬ 5 ∣ (4 ^ k + 1) / 5`);
   - every prime divisor `q ∣ (4 ^ k + 1) / 5` has `orderOf (2 : (ZMod q)ˣ) = 4 * k`, forcing
     `q % (4 * k) = 1`, `4 * k + 1 ≤ q`, and `q ∣ c ∨ q ∈ S`.
3. **Composite scale-two exponent (`¬ k.Prime`, `9 ≤ k`, `H2`)**:
   - `k.minFac` is an odd prime with `3 ≤ k.minFac`, `k.minFac * k.minFac ≤ k`, `k.minFac < k`,
     `Odd (k / k.minFac)`, and `3 ≤ k / k.minFac`;
   - both proper cyclotomic factors `4 ^ k.minFac + 1` and `4 ^ (k / k.minFac) + 1` divide
     `4 ^ k + 1` (hence divide `c * ∏ q ∈ S, q`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R1

open Finset
open scoped BigOperators ArithmeticFunction.Omega

/-- Prime scale-two exponent regime (`a = 2 * k`, `k.Prime`, `7 ≤ k`): `(4 ^ k + 1) % 120 = 65`,
`¬ 25 ∣ 4 ^ k + 1`, `5 ∣ c ∨ 5 ∈ S`, and every prime factor `q ∣ (4 ^ k + 1) / 5` satisfies
`q % (4 * k) = 1 ∧ 4 * k + 1 ≤ q ∧ (q ∣ c ∨ q ∈ S)`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             let C := ordCompl[2] (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q))
             let K := Ω (c / c.gcd (5 * C)) + (if 7 ∣ c * C then 0 else 1)
             ∃ k : ℕ, k.Prime ∧ 7 ≤ k ∧ a = 2 * k ∧
               (4 ^ k + 1) % 120 = 65 ∧ ((4 ^ k + 1) / 5) % 24 = 13 ∧
               3277 ≤ (4 ^ k + 1) / 5 ∧ ¬ 25 ∣ 4 ^ k + 1 ∧
               2 ≤ 2 * K + 1 ∧
               ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
                 (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ (5 ∣ c ∨ 5 ∈ S) ∧
                 (∀ q : ℕ, q.Prime → q ∣ (4 ^ k + 1) / 5 →
                   q % (4 * k) = 1 ∧ 4 * k + 1 ≤ q ∧ (q ∣ c ∨ q ∈ S)) ∧
                 (∏ q ∈ S, (1 + 1 / (q : ℚ))) < 2 ∧
                 C * (4 ^ k + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) = c * ∏ q ∈ S, q ∧
                 u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Composite scale-two exponent regime (`a = 2 * k`, `Odd k`, `¬ k.Prime`, `9 ≤ k`): bounded
prime-factor count `2 ^ k.primeFactors.card ≤ 2 * K + 1`, bounded exponents
`∀ p ∈ k.primeFactors, k.factorization p ≤ 2 * K`, and proper cyclotomic factors
`4 ^ k.minFac + 1 ∣ 4 ^ k + 1` and `4 ^ (k / k.minFac) + 1 ∣ 4 ^ k + 1`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             let C := ordCompl[2] (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q))
             let K := Ω (c / c.gcd (5 * C)) + (if 7 ∣ c * C then 0 else 1)
             ∃ k : ℕ, Odd k ∧ ¬ k.Prime ∧ 9 ≤ k ∧ a = 2 * k ∧
               k.divisors.card ≤ 2 * K + 1 ∧
               2 ^ k.primeFactors.card ≤ 2 * K + 1 ∧
               (∀ p ∈ k.primeFactors, k.factorization p ≤ 2 * K) ∧
               k.minFac.Prime ∧ 3 ≤ k.minFac ∧ k.minFac * k.minFac ≤ k ∧
               Odd (k / k.minFac) ∧ 3 ≤ k / k.minFac ∧
               4 ^ k.minFac + 1 ∣ 4 ^ k + 1 ∧
               4 ^ (k / k.minFac) + 1 ∣ 4 ^ k + 1 ∧
               (4 ^ k + 1) % 120 = 65 ∧
               ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
                 (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ (5 ∣ c ∨ 5 ∈ S) ∧
                 (∏ q ∈ S, (1 + 1 / (q : ℚ))) < 2 ∧
                 C * (4 ^ k + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) = c * ∏ q ∈ S, q ∧
                 u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

lemma two_pow_primeFactors_card_le_divisors {k : ℕ} (hk : k ≠ 0) :
    2 ^ k.primeFactors.card ≤ k.divisors.card := by
  rw [Nat.card_divisors hk]
  calc 2 ^ k.primeFactors.card = ∏ _p ∈ k.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ k.primeFactors, (k.factorization p + 1) := by
      refine Finset.prod_le_prod' fun p hp => ?_
      have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hk
        (Nat.dvd_of_mem_primeFactors hp)
      omega

lemma factorization_add_one_le_divisors {k p : ℕ} (hk : k ≠ 0) (hp : p ∈ k.primeFactors) :
    k.factorization p + 1 ≤ k.divisors.card := by
  rw [Nat.card_divisors hk]
  exact Finset.single_le_prod' (fun _ _ => Nat.succ_le_succ (Nat.zero_le _)) hp

lemma four_pow_odd_add_one_invariants {k : ℕ} (hok : Odd k) (hk7 : 7 ≤ k) :
    (4 ^ k + 1) % 120 = 65 ∧ 5 ∣ 4 ^ k + 1 ∧ ((4 ^ k + 1) / 5) % 24 = 13 ∧
      3277 ≤ (4 ^ k + 1) / 5 := by
  obtain ⟨m, rfl⟩ := hok
  have h16_mod15 : ∀ j : ℕ, 4 ^ (2 * j) % 15 = 1 := by
    intro j
    induction j with
    | zero => simp
    | succ i ih =>
      rw [show 2 * (i + 1) = 2 * i + 2 by omega, pow_add, Nat.mul_mod, ih]
      norm_num
  have hmod15 : 4 ^ (2 * m + 1) % 15 = 4 := by
    rw [pow_succ, Nat.mul_mod, h16_mod15 m]
  have h8 : 4 ^ (2 * m + 1) % 8 = 0 := by
    have hd : 4 ^ 2 ∣ 4 ^ (2 * m + 1) := Nat.pow_dvd_pow 4 (by omega)
    have h8d : 8 ∣ 4 ^ (2 * m + 1) := dvd_trans (by decide : 8 ∣ 4 ^ 2) hd
    exact Nat.mod_eq_zero_of_dvd h8d
  have hge : 16384 ≤ 4 ^ (2 * m + 1) :=
    (show (16384 : ℕ) = 4 ^ 7 by norm_num) ▸ Nat.pow_le_pow_right (by decide) hk7
  generalize 4 ^ (2 * m + 1) = x at hmod15 h8 hge ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

lemma not_twentyfive_dvd_four_pow_add_one {k : ℕ} (hk : k.Prime) (hk7 : 7 ≤ k) :
    ¬ 25 ∣ 4 ^ k + 1 := by
  have h10 : ∀ m : ℕ, 4 ^ (10 * m) % 25 = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
      rw [show 10 * (j + 1) = 10 * j + 10 by omega, pow_add, Nat.mul_mod, ih]
      norm_num
  have hmod : 4 ^ k % 25 = 4 ^ (k % 10) % 25 := by
    conv_lhs => rw [show k = 10 * (k / 10) + k % 10 by omega]
    rw [pow_add, Nat.mul_mod, h10 (k / 10)]
    simp
  have hk2 : k % 2 = 1 := Nat.odd_iff.mp (hk.odd_of_ne_two (by omega))
  have hk5 : k % 5 ≠ 0 := by
    intro h0
    have h5k : 5 ∣ k := Nat.dvd_of_mod_eq_zero h0
    have heq : 5 = k := (Nat.prime_dvd_prime_iff_eq (by norm_num) hk).mp h5k
    omega
  have hrem : k % 10 = 1 ∨ k % 10 = 3 ∨ k % 10 = 7 ∨ k % 10 = 9 := by omega
  rcases hrem with h | h | h | h
  · rw [h] at hmod; norm_num at hmod; omega
  · rw [h] at hmod; norm_num at hmod; omega
  · rw [h] at hmod; norm_num at hmod; omega
  · rw [h] at hmod; norm_num at hmod; omega

lemma add_one_dvd_pow_add_one_of_odd {x m : ℕ} (hm : Odd m) :
    x + 1 ∣ x ^ m + 1 := by
  obtain ⟨j, rfl⟩ := hm
  cases x with
  | zero => simp
  | succ t =>
    induction j with
    | zero => simp
    | succ i ih =>
      have hstep : (t + 1) ^ (2 * (i + 1) + 1) + 1 =
          ((t + 1) ^ (2 * i + 1) + 1) + ((t + 1) + 1) * ((t + 1) ^ (2 * i + 1) * t) := by ring
      rw [hstep]
      exact dvd_add ih (dvd_mul_right _ _)

lemma four_pow_add_one_dvd_of_odd_dvd {d k : ℕ} (hd : d ∣ k) (hk : Odd k) :
    4 ^ d + 1 ∣ 4 ^ k + 1 := by
  obtain ⟨m, rfl⟩ := hd
  rw [pow_mul]
  exact add_one_dvd_pow_add_one_of_odd (Nat.odd_mul.mp hk).2

lemma prime_dvd_core_or_mem_S {C k c : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (hbal : C * (4 ^ k + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) = c * ∏ q ∈ S, q)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ 4 ^ k + 1) :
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

lemma prime_mod_four_mul_of_dvd_quot {k q : ℕ} (hk : k.Prime) (hk7 : 7 ≤ k)
    (hq : q.Prime) (hdvd : q ∣ (4 ^ k + 1) / 5) :
    q % (4 * k) = 1 ∧ 4 * k + 1 ≤ q := by
  have hok : Odd k := hk.odd_of_ne_two (by omega)
  obtain ⟨hmod120, h5dvd, _, _⟩ := four_pow_odd_add_one_invariants hok hk7
  have h5mul : 5 * ((4 ^ k + 1) / 5) = 4 ^ k + 1 := Nat.mul_div_cancel' h5dvd
  have hq_dvd_4k : q ∣ 4 ^ k + 1 := h5mul ▸ hdvd.mul_left 5
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    omega
  have hq_ne3 : q ≠ 3 := by
    rintro rfl
    omega
  have hq_ne5 : q ≠ 5 := by
    rintro rfl
    have h25 : 25 ∣ 4 ^ k + 1 := by
      rw [← h5mul]
      exact mul_dvd_mul_left 5 hdvd
    exact not_twentyfive_dvd_four_pow_add_one hk hk7 h25
  have : Fact q.Prime := ⟨hq⟩
  have h2_ne : ((2 : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    have hd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
    exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2)
  let x : (ZMod q)ˣ := Units.mk0 ((2 : ℕ) : ZMod q) h2_ne
  have hx_val : ((x ^ (2 * k) : (ZMod q)ˣ) : ZMod q) = -1 := by
    have h4eq : 2 ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
    have hzero : ((2 ^ (2 * k) + 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ q).mpr (h4eq ▸ hq_dvd_4k)
    have hpow_eq : ((x ^ (2 * k) : (ZMod q)ˣ) : ZMod q) = ((2 ^ (2 * k) : ℕ) : ZMod q) := by
      simp only [Units.val_pow_eq_pow_val, x, Units.val_mk0, Nat.cast_pow]
    rw [hpow_eq]
    rw [Nat.cast_add, Nat.cast_one] at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  have hx_neg : x ^ (2 * k) = (-1 : (ZMod q)ˣ) := Units.ext (by simpa using hx_val)
  have hx_one : x ^ (4 * k) = 1 := by
    rw [show 4 * k = 2 * k * 2 by omega, pow_mul, hx_neg]
    simp
  have hx_ne_one : x ^ (2 * k) ≠ 1 := by
    intro h1
    rw [hx_neg] at h1
    have hval : (-1 : ZMod q) = 1 := congrArg Units.val h1
    have h2z : ((2 : ℕ) : ZMod q) = 0 := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, Nat.cast_add, Nat.cast_one]
      linear_combination -hval
    have hd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2z
    exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2)
  have hord_dvd : orderOf x ∣ 4 * k := orderOf_dvd_of_pow_eq_one hx_one
  have hord_ndvd : ¬ orderOf x ∣ 2 * k := fun h =>
    hx_ne_one (orderOf_dvd_iff_pow_eq_one.mp h)
  have hk_dvd_ord : k ∣ orderOf x := by
    by_contra hnk
    have hcop : Nat.Coprime (orderOf x) k := (hk.coprime_iff_not_dvd.mpr hnk).symm
    have hord4 : orderOf x ∣ 4 := hcop.dvd_of_dvd_mul_right hord_dvd
    have hx4 : x ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp hord4
    have hval4 : ((16 : ℕ) : ZMod q) = 1 := by
      have hv := congrArg Units.val hx4
      simp only [Units.val_pow_eq_pow_val, Units.val_one, x, Units.val_mk0] at hv
      have h16 : ((2 : ℕ) : ZMod q) ^ 4 = ((16 : ℕ) : ZMod q) := by norm_num
      exact h16.symm.trans hv
    have h15z : ((15 : ℕ) : ZMod q) = 0 := by
      rw [show (16 : ℕ) = 15 + 1 by rfl, Nat.cast_add, Nat.cast_one] at hval4
      linear_combination hval4
    have hq15 : q ∣ 15 := (ZMod.natCast_eq_zero_iff 15 q).mp h15z
    rcases hq.dvd_mul.mp (show q ∣ 3 * 5 by simpa using hq15) with h3 | h5
    · exact hq_ne3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3)
    · exact hq_ne5 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5)
  obtain ⟨m, hm⟩ := hk_dvd_ord
  have hm4 : m ∣ 4 := by
    rw [hm, mul_comm 4 k] at hord_dvd
    exact Nat.dvd_of_mul_dvd_mul_left hk.pos hord_dvd
  have hnm2 : ¬ m ∣ 2 := by
    intro h2
    apply hord_ndvd
    rw [hm, mul_comm 2 k]
    exact mul_dvd_mul_left k h2
  have hm_eq : m = 4 := by
    have hle : m ≤ 4 := Nat.le_of_dvd (by decide) hm4
    have hm_ne0 : m ≠ 0 := by
      rintro rfl
      rw [zero_dvd_iff] at hm4
      omega
    have hm_ne1 : m ≠ 1 := fun h => hnm2 (h ▸ one_dvd 2)
    have hm_ne2 : m ≠ 2 := fun h => hnm2 (h ▸ dvd_rfl)
    have hm_ne3 : m ≠ 3 := by
      rintro rfl
      norm_num at hm4
    omega
  have hord_eq : orderOf x = 4 * k := by rw [hm, hm_eq, mul_comm]
  have hlag : 4 * k ∣ q - 1 := by
    rw [← hord_eq, ← ZMod.card_units q]
    exact orderOf_dvd_card
  obtain ⟨t, ht⟩ := hlag
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have ht1 : 1 ≤ t := by
    by_contra ht0
    have : t = 0 := by omega
    rw [this, mul_zero] at ht
    omega
  have hq_eq : q = 4 * k * t + 1 := by omega
  refine ⟨?_, ?_⟩
  · rw [hq_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · nlinarith

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R15.H2 := by
  intro h1 h2 c hc hpow
  have hfin_small : ({6, 10} : Set ℕ).Finite :=
    (Set.finite_singleton 6).union (Set.finite_singleton 10)
  refine (hfin_small.union ((h1 c hc hpow).union (h2 c hc hpow))).subset ?_
  intro a ha
  obtain ⟨⟨k, hok, hak, _hsq, _hlat, hdiv_le⟩, ha5, S, hScard, hSIcc, hSprime, hSeq⟩ := ha
  by_cases hk7 : 7 ≤ k
  · right
    have ha_pos : 0 < a := by omega
    obtain ⟨hSodd, _hSndvd, hgain, hbal⟩ :=
      FixedCoreOddLayers.normalize ha_pos hc hc.pos.ne' hSprime hSeq
    have h4pow : 2 ^ a = 4 ^ k := by rw [hak, pow_mul]; norm_num
    rw [h4pow] at hbal
    obtain ⟨hmod120, h5dvd, hq24, hq3277⟩ := four_pow_odd_add_one_invariants hok hk7
    have h5mem : 5 ∣ c ∨ 5 ∈ S := prime_dvd_core_or_mem_S hSodd hbal (by norm_num) h5dvd
    by_cases hkprime : k.Prime
    · left
      have hn25 : ¬ 25 ∣ 4 ^ k + 1 := not_twentyfive_dvd_four_pow_add_one hkprime hk7
      have hdiv2 : 2 ≤ 2 * (Ω (c / c.gcd (5 * ordCompl[2]
          (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)))) +
          (if 7 ∣ c * ordCompl[2]
            (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) then 0 else 1)) + 1 := by
        have h2le : 2 ≤ k.divisors.card := by
          rw [Nat.Prime.divisors hkprime, Finset.card_pair hkprime.one_lt.ne]
        omega
      have hq_inv : ∀ q : ℕ, q.Prime → q ∣ (4 ^ k + 1) / 5 →
          q % (4 * k) = 1 ∧ 4 * k + 1 ≤ q ∧ (q ∣ c ∨ q ∈ S) := by
        intro q hq hdvd
        obtain ⟨hm, hge⟩ := prime_mod_four_mul_of_dvd_quot hkprime hk7 hq hdvd
        have h5mul : 5 * ((4 ^ k + 1) / 5) = 4 ^ k + 1 := Nat.mul_div_cancel' h5dvd
        have hmem := prime_dvd_core_or_mem_S hSodd hbal hq (h5mul ▸ hdvd.mul_left 5)
        exact ⟨hm, hge, hmem⟩
      exact ⟨k, hkprime, hk7, hak, hmod120, hq24, hq3277, hn25, hdiv2,
        S, hScard, hSIcc, hSprime, h5mem, hq_inv, hgain, hbal, hSeq⟩
    · right
      have hk9 : 9 ≤ k := by
        by_contra hlt
        have hk_eq7 : k = 7 := by
          obtain ⟨t, rfl⟩ := hok
          omega
        rw [hk_eq7] at hkprime
        exact hkprime (by norm_num)
      have hk_ne0 : k ≠ 0 := by omega
      have h2pf : 2 ^ k.primeFactors.card ≤
          2 * (Ω (c / c.gcd (5 * ordCompl[2]
            (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)))) +
            (if 7 ∣ c * ordCompl[2]
              (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) then 0 else 1)) + 1 :=
        (two_pow_primeFactors_card_le_divisors hk_ne0).trans hdiv_le
      have hfac_le : ∀ p ∈ k.primeFactors, k.factorization p ≤
          2 * (Ω (c / c.gcd (5 * ordCompl[2]
            (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)))) +
            (if 7 ∣ c * ordCompl[2]
              (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) then 0 else 1)) := by
        intro p hp
        have := (factorization_add_one_le_divisors hk_ne0 hp).trans hdiv_le
        omega
      have hmf_prime : k.minFac.Prime := Nat.minFac_prime (by omega)
      have hmf_dvd : k.minFac ∣ k := Nat.minFac_dvd k
      have hmf_sq : k.minFac * k.minFac ≤ k := by
        simpa [sq] using Nat.minFac_sq_le_self (by omega) hkprime
      have hmf_ne2 : k.minFac ≠ 2 := by
        intro h2
        rw [h2] at hmf_dvd
        obtain ⟨t, ht⟩ := hok
        omega
      have hmf3 : 3 ≤ k.minFac := by
        have := hmf_prime.two_le
        omega
      have hquot_mul : k.minFac * (k / k.minFac) = k := Nat.mul_div_cancel' hmf_dvd
      have hquot_odd : Odd (k / k.minFac) := (Nat.odd_mul.mp (hquot_mul.symm ▸ hok)).2
      have hquot_ge3 : 3 ≤ k / k.minFac := by
        have : k.minFac ≤ k / k.minFac := (Nat.le_div_iff_mul_le hmf_prime.pos).mpr hmf_sq
        omega
      have hquot_dvd : k / k.minFac ∣ k := Nat.div_dvd_of_dvd hmf_dvd
      have hcyc1 : 4 ^ k.minFac + 1 ∣ 4 ^ k + 1 := four_pow_add_one_dvd_of_odd_dvd hmf_dvd hok
      have hcyc2 : 4 ^ (k / k.minFac) + 1 ∣ 4 ^ k + 1 :=
        four_pow_add_one_dvd_of_odd_dvd hquot_dvd hok
      exact ⟨k, hok, hkprime, hk9, hak, hdiv_le, h2pf, hfac_le, hmf_prime, hmf3, hmf_sq,
        hquot_odd, hquot_ge3, hcyc1, hcyc2, hmod120,
        S, hScard, hSIcc, hSprime, h5mem, hgain, hbal, hSeq⟩
  · left
    have hk_small : k = 3 ∨ k = 5 := by
      obtain ⟨t, rfl⟩ := hok
      omega
    rcases hk_small with rfl | rfl
    · left; change a = 6; omega
    · right; change a = 10; omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R1
