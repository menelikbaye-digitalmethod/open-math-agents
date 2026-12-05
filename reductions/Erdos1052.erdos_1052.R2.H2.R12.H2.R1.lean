import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R12
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R12.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R12.H2

/-!
# Odd Binary Exponent Prime vs Composite Decomposition and Wagstaff Order-of-2 Restrictions

Reduces `Erdos1052.erdos_1052.R2.H2.R12.H2` (finiteness of odd binary exponents `a ≥ 5` satisfying
the divisor-budget bound `a.divisors.card - 1 ≤ Ω (c / c.gcd (3 * C))` at a fixed odd powerful
core `c`) by extracting explicit prime-factor and exponent bounds from the divisor budget,
normalizing the odd-part unitary equation via `FixedCoreOddLayers.normalize`, and splitting `Odd a`
into prime vs composite exponents:

1. **Unconditional odd-exponent invariants (`Odd a`, `5 ≤ a`)**:
   - `2 ^ a.primeFactors.card ≤ Ω (c / c.gcd (3 * C)) + 1` and
     `∀ p ∈ a.primeFactors, a.factorization p ≤ Ω (c / c.gcd (3 * C))`;
   - `(2 ^ a + 1) % 24 = 9`, `3 ∣ 2 ^ a + 1`, `((2 ^ a + 1) / 3) % 8 = 3`,
     `11 ≤ (2 ^ a + 1) / 3`;
   - normalized odd-part balance `C * (2 ^ a + 1) * ∏ q ∈ S, ordCompl[2] (1 + q) = c * ∏ q ∈ S, q`,
     `∏ q ∈ S, (1 + 1 / (q : ℚ)) < 2`, and `3 ∣ c ∨ 3 ∈ S`.
2. **Prime odd binary exponent (`a.Prime`, `5 ≤ a`, `H1`)**:
   - `¬ 9 ∣ 2 ^ a + 1` (`¬ 3 ∣ (2 ^ a + 1) / 3`) and `1 ≤ Ω (c / c.gcd (3 * C))`;
   - every prime divisor `q ∣ (2 ^ a + 1) / 3` has `orderOf (2 : (ZMod q)ˣ) = 2 * a`, forcing
     `q % (2 * a) = 1`, `2 * a + 1 ≤ q`, and `q ∣ c ∨ q ∈ S`.
3. **Composite odd binary exponent (`¬ a.Prime`, `9 ≤ a`, `H2`)**:
   - `2 ≤ Ω (c / c.gcd (3 * C))`, `a.minFac.Prime`, `3 ≤ a.minFac`, `a.minFac * a.minFac ≤ a`,
     `Odd (a / a.minFac)`, and `3 ≤ a / a.minFac`;
   - both proper cyclotomic factors `2 ^ a.minFac + 1` and `2 ^ (a / a.minFac) + 1` divide
     `2 ^ a + 1` (hence divide `c * ∏ q ∈ S, q`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H2_R1

open Finset
open scoped BigOperators ArithmeticFunction.Omega

/-- Prime odd binary exponent regime (`a.Prime`, `5 ≤ a`): `(2 ^ a + 1) % 24 = 9`,
`¬ 9 ∣ 2 ^ a + 1`, `1 ≤ Ω (c / c.gcd (3 * C))`, `3 ∣ c ∨ 3 ∈ S`, and every prime factor
`q ∣ (2 ^ a + 1) / 3` satisfies `q % (2 * a) = 1 ∧ 2 * a + 1 ≤ q ∧ (q ∣ c ∨ q ∈ S)`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             let C := ordCompl[2] (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q))
             a.Prime ∧ 5 ≤ a ∧ 1 ≤ Ω (c / c.gcd (3 * C)) ∧
               (2 ^ a + 1) % 24 = 9 ∧ ((2 ^ a + 1) / 3) % 8 = 3 ∧
               11 ≤ (2 ^ a + 1) / 3 ∧ ¬ 9 ∣ 2 ^ a + 1 ∧
               ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
                 (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ (3 ∣ c ∨ 3 ∈ S) ∧
                 (∀ q : ℕ, q.Prime → q ∣ (2 ^ a + 1) / 3 →
                   q % (2 * a) = 1 ∧ 2 * a + 1 ≤ q ∧ (q ∣ c ∨ q ∈ S)) ∧
                 (∏ q ∈ S, (1 + 1 / (q : ℚ))) < 2 ∧
                 C * (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) = c * ∏ q ∈ S, q ∧
                 u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Composite odd binary exponent regime (`Odd a`, `¬ a.Prime`, `9 ≤ a`):
`2 ≤ Ω (c / c.gcd (3 * C))`, bounded prime-factor count and exponents from the divisor budget,
and proper cyclotomic factors `2 ^ a.minFac + 1 ∣ 2 ^ a + 1` and
`2 ^ (a / a.minFac) + 1 ∣ 2 ^ a + 1`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             let C := ordCompl[2] (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q))
             let B := Ω (c / c.gcd (3 * C))
             Odd a ∧ ¬ a.Prime ∧ 9 ≤ a ∧ 2 ≤ B ∧
               a.divisors.card - 1 ≤ B ∧
               2 ^ a.primeFactors.card ≤ B + 1 ∧
               (∀ p ∈ a.primeFactors, a.factorization p ≤ B) ∧
               a.minFac.Prime ∧ 3 ≤ a.minFac ∧ a.minFac * a.minFac ≤ a ∧
               Odd (a / a.minFac) ∧ 3 ≤ a / a.minFac ∧
               2 ^ a.minFac + 1 ∣ 2 ^ a + 1 ∧
               2 ^ (a / a.minFac) + 1 ∣ 2 ^ a + 1 ∧
               (2 ^ a + 1) % 24 = 9 ∧
               ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
                 (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ (3 ∣ c ∨ 3 ∈ S) ∧
                 (∏ q ∈ S, (1 + 1 / (q : ℚ))) < 2 ∧
                 C * (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) = c * ∏ q ∈ S, q ∧
                 u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

lemma two_pow_primeFactors_card_le_divisors {a : ℕ} (ha : a ≠ 0) :
    2 ^ a.primeFactors.card ≤ a.divisors.card := by
  rw [Nat.card_divisors ha]
  calc 2 ^ a.primeFactors.card = ∏ _p ∈ a.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ a.primeFactors, (a.factorization p + 1) := by
      refine Finset.prod_le_prod' fun p hp => ?_
      have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd ha
        (Nat.dvd_of_mem_primeFactors hp)
      omega

lemma factorization_add_one_le_divisors {a p : ℕ} (ha : a ≠ 0) (hp : p ∈ a.primeFactors) :
    a.factorization p + 1 ≤ a.divisors.card := by
  rw [Nat.card_divisors ha]
  exact Finset.single_le_prod' (fun _ _ => Nat.succ_le_succ (Nat.zero_le _)) hp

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

lemma not_nine_dvd_two_pow_add_one {a : ℕ} (ha : a.Prime) (ha5 : 5 ≤ a) :
    ¬ 9 ∣ 2 ^ a + 1 := by
  have h6 : ∀ m : ℕ, 2 ^ (6 * m) % 9 = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
      rw [show 6 * (j + 1) = 6 * j + 6 by omega, pow_add, Nat.mul_mod, ih]
      norm_num
  have hmod : 2 ^ a % 9 = 2 ^ (a % 6) % 9 := by
    conv_lhs => rw [show a = 6 * (a / 6) + a % 6 by omega]
    rw [pow_add, Nat.mul_mod, h6 (a / 6)]
    simp
  have ha2 : a % 2 = 1 := Nat.odd_iff.mp (ha.odd_of_ne_two (by omega))
  have ha3 : a % 3 ≠ 0 := by
    intro h0
    have h3a : 3 ∣ a := Nat.dvd_of_mod_eq_zero h0
    have heq : 3 = a := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ha).mp h3a
    omega
  have hrem : a % 6 = 1 ∨ a % 6 = 5 := by omega
  rcases hrem with h | h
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

lemma two_pow_add_one_dvd_of_odd_dvd {d a : ℕ} (hd : d ∣ a) (ha : Odd a) :
    2 ^ d + 1 ∣ 2 ^ a + 1 := by
  obtain ⟨m, rfl⟩ := hd
  rw [pow_mul]
  exact add_one_dvd_pow_add_one_of_odd (Nat.odd_mul.mp ha).2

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

lemma prime_mod_two_mul_of_dvd_quot {a q : ℕ} (ha : a.Prime) (ha5 : 5 ≤ a)
    (hq : q.Prime) (hdvd : q ∣ (2 ^ a + 1) / 3) :
    q % (2 * a) = 1 ∧ 2 * a + 1 ≤ q := by
  have hoa : Odd a := ha.odd_of_ne_two (by omega)
  obtain ⟨hmod24, h3dvd, _, _⟩ := two_pow_odd_add_one_invariants hoa ha5
  have h3mul : 3 * ((2 ^ a + 1) / 3) = 2 ^ a + 1 := Nat.mul_div_cancel' h3dvd
  have hq_dvd_2a : q ∣ 2 ^ a + 1 := h3mul ▸ hdvd.mul_left 3
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    omega
  have hq_ne3 : q ≠ 3 := by
    rintro rfl
    have h9 : 9 ∣ 2 ^ a + 1 := by
      rw [← h3mul]
      exact mul_dvd_mul_left 3 hdvd
    exact not_nine_dvd_two_pow_add_one ha ha5 h9
  have : Fact q.Prime := ⟨hq⟩
  have h2_ne : ((2 : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    have hd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
    exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2)
  let x : (ZMod q)ˣ := Units.mk0 ((2 : ℕ) : ZMod q) h2_ne
  have hx_val : ((x ^ a : (ZMod q)ˣ) : ZMod q) = -1 := by
    have hzero : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ q).mpr hq_dvd_2a
    have hpow_eq : ((x ^ a : (ZMod q)ˣ) : ZMod q) = ((2 ^ a : ℕ) : ZMod q) := by
      simp only [Units.val_pow_eq_pow_val, x, Units.val_mk0, Nat.cast_pow]
    rw [hpow_eq]
    rw [Nat.cast_add, Nat.cast_one] at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  have hx_neg : x ^ a = (-1 : (ZMod q)ˣ) := Units.ext (by simpa using hx_val)
  have hx_one : x ^ (2 * a) = 1 := by
    rw [show 2 * a = a * 2 by omega, pow_mul, hx_neg]
    simp
  have hx_ne_one : x ^ a ≠ 1 := by
    intro h1
    rw [hx_neg] at h1
    have hval : (-1 : ZMod q) = 1 := congrArg Units.val h1
    have h2z : ((2 : ℕ) : ZMod q) = 0 := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, Nat.cast_add, Nat.cast_one]
      linear_combination -hval
    have hd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2z
    exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2)
  have hord_dvd : orderOf x ∣ 2 * a := orderOf_dvd_of_pow_eq_one hx_one
  have hord_ndvd : ¬ orderOf x ∣ a := fun h =>
    hx_ne_one (orderOf_dvd_iff_pow_eq_one.mp h)
  have ha_dvd_ord : a ∣ orderOf x := by
    by_contra hna
    have hcop : Nat.Coprime (orderOf x) a := (ha.coprime_iff_not_dvd.mpr hna).symm
    have hord2 : orderOf x ∣ 2 := hcop.dvd_of_dvd_mul_right hord_dvd
    have hx2 : x ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hord2
    have hval2 : ((4 : ℕ) : ZMod q) = 1 := by
      have hv := congrArg Units.val hx2
      simp only [Units.val_pow_eq_pow_val, Units.val_one, x, Units.val_mk0] at hv
      have h4 : ((2 : ℕ) : ZMod q) ^ 2 = ((4 : ℕ) : ZMod q) := by norm_num
      exact h4.symm.trans hv
    have h3z : ((3 : ℕ) : ZMod q) = 0 := by
      rw [show (4 : ℕ) = 3 + 1 by rfl, Nat.cast_add, Nat.cast_one] at hval2
      linear_combination hval2
    have hq3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h3z
    exact hq_ne3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3)
  obtain ⟨m, hm⟩ := ha_dvd_ord
  have hm2 : m ∣ 2 := by
    rw [hm, mul_comm 2 a] at hord_dvd
    exact Nat.dvd_of_mul_dvd_mul_left ha.pos hord_dvd
  have hnm1 : m ≠ 1 := by
    rintro rfl
    rw [mul_one] at hm
    exact hord_ndvd (hm ▸ dvd_rfl)
  have hm_eq : m = 2 := by
    have hle : m ≤ 2 := Nat.le_of_dvd (by decide) hm2
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [zero_dvd_iff] at hm2
      omega
    omega
  have hord_eq : orderOf x = 2 * a := by rw [hm, hm_eq, mul_comm]
  have hlag : 2 * a ∣ q - 1 := by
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
  have hq_eq : q = 2 * a * t + 1 := by omega
  refine ⟨?_, ?_⟩
  · rw [hq_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · nlinarith

lemma three_le_divisors_card_of_composite {a : ℕ} (ha9 : 9 ≤ a) (hcomp : ¬ a.Prime) :
    3 ≤ a.divisors.card := by
  have hmf_prime : a.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_dvd : a.minFac ∣ a := Nat.minFac_dvd a
  have hmf_sq : a.minFac * a.minFac ≤ a := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hcomp
  have hmf_gt1 : 1 < a.minFac := hmf_prime.one_lt
  have hmf_lt : a.minFac < a := by nlinarith
  have hsub : ({1, a.minFac, a} : Finset ℕ) ⊆ a.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd a, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨hmf_dvd, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hcard : ({1, a.minFac, a} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact hmf_lt.ne
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hmf_gt1.ne, by omega⟩
  exact hcard ▸ Finset.card_le_card hsub

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R12.H2 := by
  intro h1 h2 c hc hpow
  refine ((h1 c hc hpow).union (h2 c hc hpow)).subset ?_
  intro a ha
  obtain ⟨hoa, hdiv_le, ha5, S, hScard, hSIcc, hSprime, hSeq⟩ := ha
  obtain ⟨hSodd, _hSndvd, hgain, hbal⟩ :=
    FixedCoreOddLayers.normalize (by omega : 0 < a) hc hc.pos.ne' hSprime hSeq
  obtain ⟨hmod24, h3dvd, hq8, hq11⟩ := two_pow_odd_add_one_invariants hoa ha5
  have h3mem : 3 ∣ c ∨ 3 ∈ S := prime_dvd_core_or_mem_S hSodd hbal Nat.prime_three h3dvd
  by_cases haprime : a.Prime
  · left
    have hn9 : ¬ 9 ∣ 2 ^ a + 1 := not_nine_dvd_two_pow_add_one haprime ha5
    have hB1 : 1 ≤ Ω (c / c.gcd (3 * ordCompl[2]
        (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)))) := by
      have h2le : 2 ≤ a.divisors.card := by
        rw [Nat.Prime.divisors haprime, Finset.card_pair haprime.one_lt.ne]
      omega
    have hq_inv : ∀ q : ℕ, q.Prime → q ∣ (2 ^ a + 1) / 3 →
        q % (2 * a) = 1 ∧ 2 * a + 1 ≤ q ∧ (q ∣ c ∨ q ∈ S) := by
      intro q hq hdvd
      obtain ⟨hm, hge⟩ := prime_mod_two_mul_of_dvd_quot haprime ha5 hq hdvd
      have h3mul : 3 * ((2 ^ a + 1) / 3) = 2 ^ a + 1 := Nat.mul_div_cancel' h3dvd
      have hmem := prime_dvd_core_or_mem_S hSodd hbal hq (h3mul ▸ hdvd.mul_left 3)
      exact ⟨hm, hge, hmem⟩
    exact ⟨haprime, ha5, hB1, hmod24, hq8, hq11, hn9,
      S, hScard, hSIcc, hSprime, h3mem, hq_inv, hgain, hbal, hSeq⟩
  · right
    have ha9 : 9 ≤ a := by
      by_contra hlt
      have ha_small : a = 5 ∨ a = 7 := by
        obtain ⟨t, rfl⟩ := hoa
        omega
      rcases ha_small with rfl | rfl
      · exact haprime (by norm_num)
      · exact haprime (by norm_num)
    have hdiv3 : 3 ≤ a.divisors.card := three_le_divisors_card_of_composite ha9 haprime
    have hB2 : 2 ≤ Ω (c / c.gcd (3 * ordCompl[2]
        (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)))) := by omega
    have ha_ne0 : a ≠ 0 := by omega
    have h2pf : 2 ^ a.primeFactors.card ≤
        Ω (c / c.gcd (3 * ordCompl[2]
          (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)))) + 1 := by
      have := two_pow_primeFactors_card_le_divisors ha_ne0
      omega
    have hfac_le : ∀ p ∈ a.primeFactors, a.factorization p ≤
        Ω (c / c.gcd (3 * ordCompl[2]
          (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)))) := by
      intro p hp
      have := factorization_add_one_le_divisors ha_ne0 hp
      omega
    have hmf_prime : a.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : a.minFac ∣ a := Nat.minFac_dvd a
    have hmf_sq : a.minFac * a.minFac ≤ a := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) haprime
    have hmf_ne2 : a.minFac ≠ 2 := by
      intro h2
      rw [h2] at hmf_dvd
      obtain ⟨t, ht⟩ := hoa
      omega
    have hmf3 : 3 ≤ a.minFac := by
      have := hmf_prime.two_le
      omega
    have hquot_mul : a.minFac * (a / a.minFac) = a := Nat.mul_div_cancel' hmf_dvd
    have hquot_odd : Odd (a / a.minFac) := (Nat.odd_mul.mp (hquot_mul.symm ▸ hoa)).2
    have hquot_ge3 : 3 ≤ a / a.minFac := by
      have : a.minFac ≤ a / a.minFac := (Nat.le_div_iff_mul_le hmf_prime.pos).mpr hmf_sq
      omega
    have hquot_dvd : a / a.minFac ∣ a := Nat.div_dvd_of_dvd hmf_dvd
    have hcyc1 : 2 ^ a.minFac + 1 ∣ 2 ^ a + 1 := two_pow_add_one_dvd_of_odd_dvd hmf_dvd hoa
    have hcyc2 : 2 ^ (a / a.minFac) + 1 ∣ 2 ^ a + 1 :=
      two_pow_add_one_dvd_of_odd_dvd hquot_dvd hoa
    exact ⟨hoa, haprime, ha9, hB2, hdiv_le, h2pf, hfac_le, hmf_prime, hmf3, hmf_sq,
      hquot_odd, hquot_ge3, hcyc1, hcyc2, hmod24,
      S, hScard, hSIcc, hSprime, h3mem, hgain, hbal, hSeq⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H2_R1
