import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2
import Mathlib

/-!
# 3-Adic Lifting-the-Exponent (LTE) Decomposition for Repeated Odd-Exponent `2 (mod 3)` Primes

Reduces `OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2.H3` by proving unconditionally the exact
3-adic Lifting-the-Exponent identity (`lte_three_odd`):
for every prime `p` with `p % 3 = 2` and every odd `e ≥ 1`,
`(1 + p ^ e).factorization 3 = (1 + p).factorization 3 + e.factorization 3`.

Consequently, the repeated odd-exponent 3-adic supply splits additively into:
- `H1`: uniform bound on the base-shift contribution `∑_{p ∈ R₂} (1 + p).factorization 3`;
- `H2`: uniform bound on the exponent contribution `∑_{p ∈ R₂, 3 ∣ v_p(n)} (v_p(n)).factorization 3`,
  supported exclusively on primes `p ≡ 2 (mod 3)` whose exponent `v_p(n)` is an odd multiple of `3`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H3_R1

open Finset
open scoped BigOperators

/-- Uniform bound on the base-shift 3-adic valuation `∑ (1 + p).factorization 3` over repeated
odd-exponent primes `p ≡ 2 (mod 3)` dividing `n`. -/
def H1 : Prop :=
  ∃ E₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∑ p ∈ n.primeFactors.filter
        (fun p => p ≠ 2 ∧ 3 ≤ n.factorization p ∧ Odd (n.factorization p) ∧ p % 3 = 2 ∧
          1 + p ∣ 1 + p ^ n.factorization p),
      (1 + p).factorization 3 ≤ E₁

/-- Uniform bound on the exponent 3-adic valuation `∑ (v_p(n)).factorization 3` over primes
`p ≡ 2 (mod 3)` with odd exponent `v_p(n)` divisible by `3`. -/
def H2 : Prop :=
  ∃ E₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∑ p ∈ n.primeFactors.filter
        (fun p => p ≠ 2 ∧ 3 ≤ n.factorization p ∧ Odd (n.factorization p) ∧ p % 3 = 2 ∧
          3 ∣ n.factorization p),
      (n.factorization p).factorization 3 ≤ E₂

/-- If `a % 3 = 2` and `3 ∤ m` with `Odd m`, then `v₃(1 + a ^ m) = v₃(1 + a)`. -/
lemma val3_one_add_pow_of_not_dvd3 {a m : ℕ} (ha : a % 3 = 2) (hm_odd : Odd m) (hm3 : ¬ 3 ∣ m) :
    (1 + a ^ m).factorization 3 = (1 + a).factorization 3 := by
  have ha1 : 1 ≤ a := by omega
  have hfactor : ∀ k : ℕ, ∃ q : ℕ, 1 + a ^ (2 * k + 1) = (1 + a) * q ∧ q % 3 = (2 * k + 1) % 3 := by
    intro k
    induction k with
    | zero => exact ⟨1, by ring, by decide⟩
    | succ k ih =>
      obtain ⟨q, hq_eq, hq_mod⟩ := ih
      refine ⟨q + a ^ (2 * k + 1) * (a - 1), ?_, ?_⟩
      · have hstep : (1 + a) * (a - 1) + 1 = a ^ 2 := by zify [ha1]; ring
        calc
          1 + a ^ (2 * (k + 1) + 1) = 1 + a ^ (2 * k + 1) * a ^ 2 := by ring
          _ = 1 + a ^ (2 * k + 1) * ((1 + a) * (a - 1) + 1) := by rw [← hstep]
          _ = (1 + a ^ (2 * k + 1)) + (1 + a) * (a ^ (2 * k + 1) * (a - 1)) := by ring
          _ = (1 + a) * q + (1 + a) * (a ^ (2 * k + 1) * (a - 1)) := by rw [hq_eq]
          _ = (1 + a) * (q + a ^ (2 * k + 1) * (a - 1)) := by ring
      · have hapow : a ^ (2 * k + 1) % 3 = 2 := by
          have h2 : a ^ 2 % 3 = 1 := by rw [sq, Nat.mul_mod, ha]
          rw [pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod, h2, one_pow, ha]; decide
        have ham1 : (a - 1) % 3 = 1 := by omega
        have hterm : (a ^ (2 * k + 1) * (a - 1)) % 3 = 2 := by
          rw [Nat.mul_mod, hapow, ham1]
        rw [Nat.add_mod, hq_mod, hterm]
        omega
  obtain ⟨k, rfl⟩ := hm_odd
  obtain ⟨q, hq_eq, hq_mod⟩ := hfactor k
  have hq0 : q ≠ 0 := by
    rintro rfl; simp at hq_eq
  have hq3 : ¬ 3 ∣ q := by
    intro h3q
    have : q % 3 = 0 := Nat.mod_eq_zero_of_dvd h3q
    have : (2 * k + 1) % 3 = 0 := by omega
    exact hm3 (Nat.dvd_of_mod_eq_zero this)
  rw [hq_eq, Nat.factorization_mul (by omega) hq0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hq3, add_zero]

/-- Cube step for 3-adic LTE: if `a % 3 = 2`, then `v₃(1 + a ^ 3) = v₃(1 + a) + 1`. -/
lemma val3_one_add_cube {a : ℕ} (ha : a % 3 = 2) :
    (1 + a ^ 3).factorization 3 = (1 + a).factorization 3 + 1 := by
  have ha1 : 1 ≤ a := by omega
  have hfact : 1 + a ^ 3 = (1 + a) * (a ^ 2 - a + 1) := by
    have hle : a ≤ a ^ 2 := by nlinarith
    zify [hle]
    ring
  have hq_eq : a ^ 2 - a + 1 = (a + 1) ^ 2 - 3 * a := by
    have hle : a ≤ a ^ 2 := by nlinarith
    have hle2 : 3 * a ≤ (a + 1) ^ 2 := by nlinarith
    zify [hle, hle2]
    ring
  have h3a1 : 3 ∣ a + 1 := by omega
  obtain ⟨t, ht⟩ := h3a1
  have hq_mod9 : (a ^ 2 - a + 1) % 9 = 3 := by
    have hle : 3 * a ≤ (a + 1) ^ 2 := by nlinarith
    have h1 : (a + 1) ^ 2 = 9 * t ^ 2 := by rw [ht]; ring
    have ha_mod3 : a % 3 = 2 := ha
    have : (3 * a) % 9 = 6 := by omega
    rw [hq_eq]
    omega
  have hq0 : a ^ 2 - a + 1 ≠ 0 := by omega
  have hq3 : 3 ∣ a ^ 2 - a + 1 := by omega
  have hq9 : ¬ 3 ^ 2 ∣ a ^ 2 - a + 1 := by omega
  have hvq : (a ^ 2 - a + 1).factorization 3 = 1 := by
    have hge1 : 1 ≤ (a ^ 2 - a + 1).factorization 3 :=
      Nat.prime_three.factorization_pos_of_dvd hq0 hq3
    have hlt2 : ¬ 2 ≤ (a ^ 2 - a + 1).factorization 3 := fun h2 =>
      hq9 ((Nat.prime_three.pow_dvd_iff_le_factorization hq0).mpr h2)
    omega
  rw [hfact, Nat.factorization_mul (by omega) hq0, Finsupp.add_apply, hvq]

/-- Full 3-adic Lifting-the-Exponent identity for odd exponents: if `a % 3 = 2` and `Odd e`,
then `v₃(1 + a ^ e) = v₃(1 + a) + v₃(e)`. -/
lemma lte_three_odd :
    ∀ e : ℕ, ∀ {a : ℕ}, a % 3 = 2 → Odd e →
      (1 + a ^ e).factorization 3 = (1 + a).factorization 3 + e.factorization 3 := by
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro a ha he_odd
    by_cases h3 : 3 ∣ e
    · obtain ⟨m, rfl⟩ := h3
      have hm_pos : 0 < m := by
        obtain ⟨k, hk⟩ := he_odd; omega
      have hm_odd : Odd m := by
        obtain ⟨k, hk⟩ := he_odd
        refine ⟨(m - 1) / 2, ?_⟩
        omega
      have hm_lt : m < 3 * m := by omega
      have ha3 : (a ^ 3) % 3 = 2 := by
        rw [Nat.pow_mod, ha]
      have hpow : a ^ (3 * m) = (a ^ 3) ^ m := by rw [pow_mul]
      rw [hpow, ih m hm_lt ha3 hm_odd, val3_one_add_cube ha,
        Nat.factorization_mul (by decide) hm_pos.ne', Finsupp.add_apply,
        Nat.prime_three.factorization_self]
      omega
    · rw [val3_one_add_pow_of_not_dvd3 ha he_odd h3,
        Nat.factorization_eq_zero_of_not_dvd h3, add_zero]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2.H3 := by
  rintro ⟨E₁, h1⟩ ⟨E₂, h2⟩
  refine ⟨E₁ + E₂, fun n hn => ?_⟩
  let R₂ := n.primeFactors.filter
    (fun p => p ≠ 2 ∧ 3 ≤ n.factorization p ∧ Odd (n.factorization p) ∧ p % 3 = 2 ∧
      1 + p ∣ 1 + p ^ n.factorization p)
  let R₂' := n.primeFactors.filter
    (fun p => p ≠ 2 ∧ 3 ≤ n.factorization p ∧ Odd (n.factorization p) ∧ p % 3 = 2 ∧
      3 ∣ n.factorization p)
  have hsum_lte :
      ∑ p ∈ R₂, (1 + p ^ n.factorization p).factorization 3 =
        ∑ p ∈ R₂, (1 + p).factorization 3 + ∑ p ∈ R₂, (n.factorization p).factorization 3 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hcond := (Finset.mem_filter.mp hp).2
    exact lte_three_odd (n.factorization p) hcond.2.2.2.1 hcond.2.2.1
  have hpart2 :
      ∑ p ∈ R₂, (n.factorization p).factorization 3 ≤
        ∑ p ∈ R₂', (n.factorization p).factorization 3 := by
    have hsplit : ∑ p ∈ R₂, (n.factorization p).factorization 3 =
        ∑ p ∈ R₂.filter (fun p => 3 ∣ n.factorization p), (n.factorization p).factorization 3 := by
      symm
      refine Finset.sum_filter_of_ne fun p _ hne => ?_
      by_contra hnd
      exact hne (Nat.factorization_eq_zero_of_not_dvd hnd)
    rw [hsplit]
    refine Finset.sum_le_sum_of_subset fun p hp => ?_
    obtain ⟨hpR, h3p⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpmem, h2, h3e, hodd, hmod, _⟩ := Finset.mem_filter.mp hpR
    exact Finset.mem_filter.mpr ⟨hpmem, h2, h3e, hodd, hmod, h3p⟩
  have hb1 := h1 n hn
  have hb2 := h2 n hn
  change ∑ p ∈ R₂, (1 + p ^ n.factorization p).factorization 3 ≤ E₁ + E₂
  rw [hsum_lte]
  exact Nat.add_le_add hb1 (hpart2.trans hb2)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H3_R1
