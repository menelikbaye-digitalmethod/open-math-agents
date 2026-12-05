import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1
import Mathlib.Tactic

-- Reduction Erdos1052.erdos_1052.R6.H2.R1.H3.R1.H3.R1 of step Erdos1052.erdos_1052.R6.H2.R1.H3.R1.H3
-- Credit: @LiJiaHua1024

/-!
# 2-Adic Valuation Cutoff and Parity-Stratified 3-Adic Sharpening for `24 ∣ n`

Reduces `OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1.H3` (finiteness of unitary perfect numbers `n`
divisible by `24` equipped with Graham's 3-adic and 2-adic valuation balances) by separating the
global upper bound on `a = padicValNat 2 n` from fixed-`a` slice finiteness, stratified by the
parity of `a`.

Unconditionally proved below:
1. `one_add_two_pow_factorization_three_eq_zero_of_even`: when `Even a`, `2 ^ a ≡ 1 [MOD 3]`, so
   `¬ (3 ∣ 1 + 2 ^ a)` and `(1 + 2 ^ a).factorization 3 = 0`.
2. `one_le_one_add_pow_factorization_three_of_mod_three_eq_two`: whenever `p % 3 = 2` and `Odd e`,
   `3 ∣ 1 + p ^ e` and `1 ≤ (1 + p ^ e).factorization 3`; in particular, for `Odd a`,
   `1 ≤ (1 + 2 ^ a).factorization 3`.
3. `even_branch_three_adic_witness`: in the even-`a` branch (`a ≥ 4`), the 3-adic balance simplifies
   to `n.factorization 3 = ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3`,
   forcing at least one remainder prime `p ∈ (n.primeFactors.erase 2).erase 3` with
   `3 ∣ 1 + p ^ n.factorization p`.
4. `odd_branch_three_adic_card_bound`: in the odd-`a` branch (`a ≥ 3`), the `2`-primary contribution
   `1 ≤ (1 + 2 ^ a).factorization 3` strictly tightens the count of `p ≡ 2 (mod 3)` odd-exponent
   remainder primes to `card + 1 ≤ n.factorization 3`.

This splits `R6.H2.R1.H3.R1.H3` into three sub-hypotheses:
- `H1`: uniform upper bound `∃ A, ∀ n ∈ S, padicValNat 2 n ≤ A`.
- `H2`: finiteness of each fixed even-`a` slice (`4 ≤ a`, `Even a`) with simplified 3-adic balance
  and a forced `3 ∣ 1 + p ^ e` remainder prime.
- `H3`: finiteness of each fixed odd-`a` slice (`3 ≤ a`, `Odd a`) with `1 ≤ (1 + 2 ^ a).factorization 3`
  and the tightened cardinality bound `card + 1 ≤ n.factorization 3`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1_H3_R1

open scoped Classical BigOperators

/-- Uniform upper bound on the 2-adic valuation `padicValNat 2 n` across the `24 ∣ n` target set. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    3 ≤ padicValNat 2 n → 1 ≤ n.factorization 3 →
    n.factorization 3 =
      (1 + 2 ^ padicValNat 2 n).factorization 3 +
        ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 →
    (((n.primeFactors.erase 2).erase 3).filter
      (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ n.factorization 3 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      padicValNat 2 n + 1 →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    padicValNat 2 n ≤ A

/-- Fixed even-`a` slice (`4 ≤ a`, `Even a`): `(1 + 2 ^ a).factorization 3 = 0`, so the 3-adic
balance lives entirely on `(n.primeFactors.erase 2).erase 3` and forces a `3 ∣ 1 + p ^ e` prime. -/
def H2 : Prop :=
  ∀ a : ℕ, 4 ≤ a → Even a →
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 3 ∣ n ∧
      padicValNat 2 n = a ∧ 1 ≤ n.factorization 3 ∧
      (1 + 2 ^ a).factorization 3 = 0 ∧
      n.factorization 3 =
        ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 ∧
      (∃ p ∈ (n.primeFactors.erase 2).erase 3,
        3 ∣ 1 + p ^ n.factorization p ∧ 1 ≤ (1 + p ^ n.factorization p).factorization 3) ∧
      (((n.primeFactors.erase 2).erase 3).filter
        (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ n.factorization 3 ∧
      a + 1 =
        ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
      (n.primeFactors.erase 2).card +
        ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
        a + 1 ∧
      ((1 : ℚ) + ((2 : ℚ) ^ a)⁻¹) *
        ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
        (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2}.Finite

/-- Fixed odd-`a` slice (`3 ≤ a`, `Odd a`): `3 ∣ 1 + 2 ^ a` contributes at least `1` to
`n.factorization 3`, strictly tightening the `p ≡ 2 (mod 3)` odd-exponent prime count bound. -/
def H3 : Prop :=
  ∀ a : ℕ, 3 ≤ a → Odd a →
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 3 ∣ n ∧
      padicValNat 2 n = a ∧ 1 ≤ n.factorization 3 ∧
      1 ≤ (1 + 2 ^ a).factorization 3 ∧
      n.factorization 3 =
        (1 + 2 ^ a).factorization 3 +
          ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 ∧
      (((n.primeFactors.erase 2).erase 3).filter
        (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card + 1 ≤ n.factorization 3 ∧
      a + 1 =
        ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
      (n.primeFactors.erase 2).card +
        ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
        a + 1 ∧
      ((1 : ℚ) + ((2 : ℚ) ^ a)⁻¹) *
        ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
        (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2}.Finite

/-- For any even exponent `a`, `2 ^ a % 3 = 1`. -/
theorem two_pow_mod_three_of_even {a : ℕ} (ha : Even a) : 2 ^ a % 3 = 1 := by
  obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp ha
  clear ha
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (2 * (k + 1)) = 2 ^ (2 * k) * 4 := by ring
    rw [hpow, Nat.mul_mod, ih]

/-- When `Even a`, `3 ∤ 1 + 2 ^ a`, so `(1 + 2 ^ a).factorization 3 = 0`. -/
theorem one_add_two_pow_factorization_three_eq_zero_of_even {a : ℕ} (ha : Even a) :
    (1 + 2 ^ a).factorization 3 = 0 := by
  have hmod : (1 + 2 ^ a) % 3 = 2 := by
    rw [Nat.add_mod, two_pow_mod_three_of_even ha]
  have hndvd : ¬ (3 ∣ 1 + 2 ^ a) := by
    intro hdvd
    have hz : (1 + 2 ^ a) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    omega
  exact Nat.factorization_eq_zero_of_not_dvd hndvd

/-- Whenever `p % 3 = 2` and `Odd e`, `p ^ e % 3 = 2`. -/
theorem pow_mod_three_of_mod_three_eq_two_of_odd {p e : ℕ} (hp : p % 3 = 2) (he : Odd e) :
    p ^ e % 3 = 2 := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    have hpow : p ^ (2 * (k + 1) + 1) = p ^ (2 * k + 1) * (p * p) := by ring
    have hsq : (p * p) % 3 = 1 := by
      rw [Nat.mul_mod, hp]
    rw [hpow, Nat.mul_mod, ih, hsq]

/-- Whenever `p % 3 = 2` and `Odd e`, `3 ∣ 1 + p ^ e` and `1 ≤ (1 + p ^ e).factorization 3`. -/
theorem one_le_one_add_pow_factorization_three_of_mod_three_eq_two {p e : ℕ}
    (hp : p % 3 = 2) (he : Odd e) :
    1 ≤ (1 + p ^ e).factorization 3 := by
  have hmod : (1 + p ^ e) % 3 = 0 := by
    rw [Nat.add_mod, pow_mod_three_of_mod_three_eq_two_of_odd hp he]
  have hdvd : 3 ∣ 1 + p ^ e := Nat.dvd_of_mod_eq_zero hmod
  exact Nat.prime_three.factorization_pos_of_dvd (by omega) hdvd

/-- When `Odd a`, `1 ≤ (1 + 2 ^ a).factorization 3`. -/
theorem one_le_one_add_two_pow_factorization_three_of_odd {a : ℕ} (ha : Odd a) :
    1 ≤ (1 + 2 ^ a).factorization 3 :=
  one_le_one_add_pow_factorization_three_of_mod_three_eq_two (by decide) ha

/-- In the even-`a` branch, `1 ≤ n.factorization 3` forces a remainder prime `p` with
`3 ∣ 1 + p ^ n.factorization p` and `1 ≤ (1 + p ^ n.factorization p).factorization 3`. -/
theorem even_branch_three_adic_witness {n : ℕ} (hb1 : 1 ≤ n.factorization 3)
    (hsum : n.factorization 3 =
      ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3) :
    ∃ p ∈ (n.primeFactors.erase 2).erase 3,
      3 ∣ 1 + p ^ n.factorization p ∧ 1 ≤ (1 + p ^ n.factorization p).factorization 3 := by
  by_contra hnone
  push Not at hnone
  have hzero :
      ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    by_contra hpos
    have hge1 : 1 ≤ (1 + p ^ n.factorization p).factorization 3 := Nat.pos_of_ne_zero hpos
    have hdvd : 3 ∣ 1 + p ^ n.factorization p := by
      by_contra hndvd
      have hz := Nat.factorization_eq_zero_of_not_dvd hndvd
      omega
    exact absurd hge1 (not_le.mpr (hnone p hp hdvd))
  omega

/-- In the odd-`a` branch, the `1 ≤ (1 + 2 ^ a).factorization 3` contribution strictly tightens the
`p ≡ 2 (mod 3)` odd-exponent remainder prime count bound by `1`. -/
theorem odd_branch_three_adic_card_bound {n a : ℕ} (ha : Odd a)
    (hval3 : n.factorization 3 =
      (1 + 2 ^ a).factorization 3 +
        ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3) :
    (((n.primeFactors.erase 2).erase 3).filter
      (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card + 1 ≤ n.factorization 3 := by
  set R := (n.primeFactors.erase 2).erase 3
  set F := R.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
  have htwo : 1 ≤ (1 + 2 ^ a).factorization 3 :=
    one_le_one_add_two_pow_factorization_three_of_odd ha
  have hcard_le_F : F.card ≤ ∑ p ∈ F, (1 + p ^ n.factorization p).factorization 3 := by
    calc
      F.card = ∑ _p ∈ F, 1 := by simp
      _ ≤ ∑ p ∈ F, (1 + p ^ n.factorization p).factorization 3 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨_, hpmod, hpodd⟩ := Finset.mem_filter.mp hp
        exact one_le_one_add_pow_factorization_three_of_mod_three_eq_two hpmod hpodd
  have hF_le_R :
      ∑ p ∈ F, (1 + p ^ n.factorization p).factorization 3 ≤
        ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 3 :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ R)
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3
  obtain ⟨A, hA⟩ := h1
  let slice : ℕ → Set ℕ := fun a =>
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 3 ∣ n ∧
      padicValNat 2 n = a ∧ 1 ≤ n.factorization 3 ∧
      n.factorization 3 =
        (1 + 2 ^ a).factorization 3 +
          ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 ∧
      (((n.primeFactors.erase 2).erase 3).filter
        (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ n.factorization 3 ∧
      a + 1 =
        ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
      (n.primeFactors.erase 2).card +
        ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
        a + 1 ∧
      ((1 : ℚ) + ((2 : ℚ) ^ a)⁻¹) *
        ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
        (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2}
  have hslice_fin : ∀ a ∈ (Finset.Icc 3 A : Set ℕ), (slice a).Finite := by
    intro a haIcc
    have ha3 : 3 ≤ a := (Finset.mem_Icc.mp haIcc).1
    by_cases heven : Even a
    · have ha4 : 4 ≤ a := by
        obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp heven
        omega
      refine (h2 a ha4 heven).subset ?_
      rintro n ⟨hn, h3dvd, ha_eq, hb1, hval3, hcap3, hval2, hwt2, hrat⟩
      have h2zero : (1 + 2 ^ a).factorization 3 = 0 :=
        one_add_two_pow_factorization_three_eq_zero_of_even heven
      have hsum : n.factorization 3 =
          ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 := by
        simpa [h2zero] using hval3
      have hwit := even_branch_three_adic_witness hb1 hsum
      exact ⟨hn, h3dvd, ha_eq, hb1, h2zero, hsum, hwit, hcap3, hval2, hwt2, hrat⟩
    · have hodd : Odd a := Nat.not_even_iff_odd.mp heven
      refine (h3 a ha3 hodd).subset ?_
      rintro n ⟨hn, h3dvd, ha_eq, hb1, hval3, _, hval2, hwt2, hrat⟩
      have h2pos : 1 ≤ (1 + 2 ^ a).factorization 3 :=
        one_le_one_add_two_pow_factorization_three_of_odd hodd
      have hcap3' := odd_branch_three_adic_card_bound hodd hval3
      exact ⟨hn, h3dvd, ha_eq, hb1, h2pos, hval3, hcap3', hval2, hwt2, hrat⟩
  have hunion_fin : (⋃ a ∈ (Finset.Icc 3 A : Set ℕ), slice a).Finite :=
    (Finset.Icc 3 A).finite_toSet.biUnion hslice_fin
  refine hunion_fin.subset ?_
  rintro n ⟨hn, h3dvd, ha3, hb1, hval3, hcap3, hval2, hwt2, hrat⟩
  have ha_le : padicValNat 2 n ≤ A := hA n hn h3dvd ha3 hb1 hval3 hcap3 hval2 hwt2 hrat
  refine Set.mem_iUnion₂.mpr ⟨padicValNat 2 n, Finset.mem_Icc.mpr ⟨ha3, ha_le⟩, ?_⟩
  exact ⟨hn, h3dvd, rfl, hb1, hval3, hcap3, hval2, hwt2, hrat⟩

end OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1_H3_R1
