import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R5
import Mathlib

/-!
# Mod-4 2-Adic Conservation and Three-Way Simple-Prime Split (`R4.H1.R5.H2.R1`)

Reduces `OMA.R_Erdos1052_erdos_1052_R4_H1_R5.H2` by partitioning the non-Mersenne simple odd
prime factors `S_Comp(n)` according to `p % 4`:
- `S_Comp_1(n) = {p ∈ S_Comp(n) | p % 4 = 1}`: `(1 + p) % 4 = 2`, so `(1 + p).factorization 2 = 1`
  and `(1 + p) / 2` is an odd integer `≥ 3` dividing `n / 2 ^ n.factorization 2`;
- `S_Comp_3(n) = {p ∈ S_Comp(n) | p % 4 = 3}`: `4 ∣ 1 + p`, so `2 ≤ (1 + p).factorization 2`
  (absorbing at least two factors of `2` from the unitary divisor 2-adic budget).

Unconditionally proved inside this reduction:
1. Exact three-way disjoint partition `S₁(n).card = S_Mers(n).card + S_Comp_1(n).card + S_Comp_3(n).card`.
2. Strengthened 2-adic valuation conservation from `∏ p ∈ n.primeFactors, (1 + p^{v_p(n)}) = 2 * n`:
   `(∑ p ∈ S_Mers(n), (1 + p).factorization 2) + S_Comp_1(n).card + 2 * S_Comp_3(n).card ≤ n.factorization 2 + 1`.
3. Exact valuation `1` on `S_Comp_1(n)` and `≥ 2` on `S_Comp_3(n)`.

This splits `R4.H1.R5.H2` cleanly into uniform bounds on `S_Mers.card` (`H1`), `S_Comp_1.card` (`H2`),
and `S_Comp_3.card` (`H3`), each equipped with the strengthened 2-adic conservation inequality.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R5_H2_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R4 (balance_eq)

/-- Uniform bound on simple Mersenne prime factors `S_Mers(n)` equipped with the quadratic
Mersenne cap and strengthened 2-adic budget. -/
def H1 : Prop :=
  ∃ K₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S_Mers := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p = 2 ^ (1 + p).factorization 2)
    let S_Comp1 := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p ≠ 2 ^ (1 + p).factorization 2 ∧ p % 4 = 1)
    let S_Comp3 := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p ≠ 2 ^ (1 + p).factorization 2 ∧ p % 4 = 3)
    1 ≤ n.factorization 2 →
    (∀ p ∈ S_Mers, 2 ≤ (1 + p).factorization 2 ∧ ((1 + p).factorization 2).Prime ∧
      p = 2 ^ (1 + p).factorization 2 - 1) →
    S_Mers.card * (S_Mers.card + 3) ≤ 2 * (n.factorization 2 + 1) →
    (∑ p ∈ S_Mers, (1 + p).factorization 2) + S_Comp1.card + 2 * S_Comp3.card ≤
      n.factorization 2 + 1 →
    S_Mers.card ≤ K₁

/-- Uniform bound on non-Mersenne simple odd primes `p ≡ 1 (mod 4)` (`v₂(1 + p) = 1`),
equipped with odd-half divisibility `(1 + p) / 2 ∣ n / 2 ^ v₂(n)` and the 2-adic budget. -/
def H2 : Prop :=
  ∃ K₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S_Mers := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p = 2 ^ (1 + p).factorization 2)
    let S_Comp1 := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p ≠ 2 ^ (1 + p).factorization 2 ∧ p % 4 = 1)
    let S_Comp3 := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p ≠ 2 ^ (1 + p).factorization 2 ∧ p % 4 = 3)
    1 ≤ n.factorization 2 →
    (∀ p ∈ S_Comp1, (1 + p).factorization 2 = 1 ∧ 3 ≤ (1 + p) / 2 ∧
      (1 + p) / 2 ∣ n / 2 ^ n.factorization 2) →
    (∑ p ∈ S_Mers, (1 + p).factorization 2) + S_Comp1.card + 2 * S_Comp3.card ≤
      n.factorization 2 + 1 →
    S_Comp1.card ≤ K₂

/-- Uniform bound on non-Mersenne simple odd primes `p ≡ 3 (mod 4)` (`2 ≤ v₂(1 + p)`),
equipped with the strengthened 2-adic budget and strict halving descent. -/
def H3 : Prop :=
  ∃ K₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S_Mers := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p = 2 ^ (1 + p).factorization 2)
    let S_Comp1 := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p ≠ 2 ^ (1 + p).factorization 2 ∧ p % 4 = 1)
    let S_Comp3 := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p ≠ 2 ^ (1 + p).factorization 2 ∧ p % 4 = 3)
    1 ≤ n.factorization 2 →
    (∀ p ∈ S_Comp3, 2 ≤ (1 + p).factorization 2 ∧
      3 ≤ (1 + p) / 2 ^ (1 + p).factorization 2 ∧
      ∃ r ∈ n.primeFactors.erase 2, 2 * r ≤ 1 + p ∧ r + 2 ≤ p ∧
        r ∣ (1 + p) / 2 ^ (1 + p).factorization 2) →
    (∑ p ∈ S_Mers, (1 + p).factorization 2) + S_Comp1.card + 2 * S_Comp3.card ≤
      n.factorization 2 + 1 →
    S_Comp3.card ≤ K₃

lemma val2_succ_of_mod4_eq_one {p : ℕ} (hp : p % 4 = 1) : (1 + p).factorization 2 = 1 := by
  have hd2 : 2 ∣ 1 + p := by omega
  have hnd4 : ¬ 2 ^ 2 ∣ 1 + p := by omega
  have hge1 : 1 ≤ (1 + p).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd (by omega) hd2
  have hlt2 : ¬ 2 ≤ (1 + p).factorization 2 := fun h2 =>
    hnd4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h2)
  omega

lemma two_le_val2_succ_of_mod4_eq_three {p : ℕ} (hp : p % 4 = 3) : 2 ≤ (1 + p).factorization 2 := by
  have hd4 : 2 ^ 2 ∣ 1 + p := by omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd4

lemma strengthened_two_adic_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S_Mers := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p = 2 ^ (1 + p).factorization 2)
    let S_Comp1 := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p ≠ 2 ^ (1 + p).factorization 2 ∧ p % 4 = 1)
    let S_Comp3 := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p ≠ 2 ^ (1 + p).factorization 2 ∧ p % 4 = 3)
    (∑ p ∈ S_Mers, (1 + p).factorization 2) + S_Comp1.card + 2 * S_Comp3.card ≤
      n.factorization 2 + 1 := by
  intro S_Mers S_Comp1 S_Comp3
  have hprod := balance_eq hn
  have hv2_total : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
    have h1 := congrArg (fun x => x.factorization 2) hprod
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, add_comm] at h1
    exact h1
  have hdisj12 : Disjoint S_Mers S_Comp1 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨_, _, _, h1⟩ := Finset.mem_filter.mp hp1
    obtain ⟨_, _, _, h2, _⟩ := Finset.mem_filter.mp hp2
    exact h2 h1
  have hdisj13 : Disjoint S_Mers S_Comp3 := by
    rw [Finset.disjoint_left]; intro p hp1 hp3
    obtain ⟨_, _, _, h1⟩ := Finset.mem_filter.mp hp1
    obtain ⟨_, _, _, h3, _⟩ := Finset.mem_filter.mp hp3
    exact h3 h1
  have hdisj23 : Disjoint S_Comp1 S_Comp3 := by
    rw [Finset.disjoint_left]; intro p hp2 hp3
    obtain ⟨_, _, _, _, h2⟩ := Finset.mem_filter.mp hp2
    obtain ⟨_, _, _, _, h3⟩ := Finset.mem_filter.mp hp3
    omega
  have hsub : S_Mers ∪ S_Comp1 ∪ S_Comp3 ⊆ n.primeFactors := by
    refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_ <;> exact Finset.filter_subset _ _
  have hsum_sub := Finset.sum_le_sum_of_subset
    (f := fun p => (1 + p ^ n.factorization p).factorization 2) hsub
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
      Finset.sum_union hdisj12, hv2_total] at hsum_sub
  have hM : ∑ p ∈ S_Mers, (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ S_Mers, (1 + p).factorization 2 :=
    Finset.sum_congr rfl fun p hp => by
      obtain ⟨_, _, hf, _⟩ := Finset.mem_filter.mp hp
      rw [hf, pow_one]
  have hC1 : S_Comp1.card ≤ ∑ p ∈ S_Comp1, (1 + p ^ n.factorization p).factorization 2 := by
    calc S_Comp1.card = ∑ _p ∈ S_Comp1, 1 := by simp
      _ ≤ ∑ p ∈ S_Comp1, (1 + p ^ n.factorization p).factorization 2 :=
        Finset.sum_le_sum fun p hp => by
          obtain ⟨_, _, hf, _, hmod⟩ := Finset.mem_filter.mp hp
          rw [hf, pow_one, val2_succ_of_mod4_eq_one hmod]
  have hC3 : 2 * S_Comp3.card ≤ ∑ p ∈ S_Comp3, (1 + p ^ n.factorization p).factorization 2 := by
    calc 2 * S_Comp3.card = ∑ _p ∈ S_Comp3, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ S_Comp3, (1 + p ^ n.factorization p).factorization 2 :=
        Finset.sum_le_sum fun p hp => by
          obtain ⟨_, _, hf, _, hmod⟩ := Finset.mem_filter.mp hp
          rw [hf, pow_one]
          exact two_le_val2_succ_of_mod4_eq_three hmod
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R5.H2 := by
  rintro ⟨K₁, h1⟩ ⟨K₂, h2⟩ ⟨K₃, h3⟩
  refine ⟨K₁ + K₂ + K₃, fun n hn hv2 hpart hdisj hMspec hMcap hCprod hC3 hCdesc _ => ?_⟩
  let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let S_Mers := n.primeFactors.filter
    (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p = 2 ^ (1 + p).factorization 2)
  let S_Comp := n.primeFactors.filter
    (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p ≠ 2 ^ (1 + p).factorization 2)
  let S_Comp1 := n.primeFactors.filter
    (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p ≠ 2 ^ (1 + p).factorization 2 ∧ p % 4 = 1)
  let S_Comp3 := n.primeFactors.filter
    (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p ≠ 2 ^ (1 + p).factorization 2 ∧ p % 4 = 3)
  have hbud := strengthened_two_adic_budget hn
  have hC_part : S_Comp = S_Comp1 ∪ S_Comp3 := by
    ext p; simp only [S_Comp, S_Comp1, S_Comp3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hp2, hf, hnm⟩
      have hodd := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2)
      rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h4 | h4
      · exact Or.inl ⟨hp, hp2, hf, hnm, h4⟩
      · exact Or.inr ⟨hp, hp2, hf, hnm, h4⟩
    · rintro (⟨hp, hp2, hf, hnm, _⟩ | ⟨hp, hp2, hf, hnm, _⟩) <;> exact ⟨hp, hp2, hf, hnm⟩
  have hC_disj : Disjoint S_Comp1 S_Comp3 := by
    rw [Finset.disjoint_left]; intro p hp1 hp3
    obtain ⟨_, _, _, _, h41⟩ := Finset.mem_filter.mp hp1
    obtain ⟨_, _, _, _, h43⟩ := Finset.mem_filter.mp hp3
    omega
  have hcard_eq : S₁.card = S_Mers.card + S_Comp1.card + S_Comp3.card := by
    have hpart' : S₁ = S_Mers ∪ S_Comp := hpart
    have hdisj' : Disjoint S_Mers S_Comp := hdisj
    have h1eq : S₁.card = S_Mers.card + S_Comp.card := by
      rw [hpart', Finset.card_union_of_disjoint hdisj']
    have h2eq : S_Comp.card = S_Comp1.card + S_Comp3.card := by
      rw [hC_part, Finset.card_union_of_disjoint hC_disj]
    omega
  have hb1 : S_Mers.card ≤ K₁ := h1 n hn hv2 hMspec hMcap hbud
  have hb2 : S_Comp1.card ≤ K₂ := by
    refine h2 n hn hv2 (fun p hp => ?_) hbud
    have hpC : p ∈ S_Comp := by rw [hC_part]; exact Finset.mem_union_left _ hp
    have hmod : p % 4 = 1 := (Finset.mem_filter.mp hp).2.2.2.2
    have hv1 := val2_succ_of_mod4_eq_one hmod
    have hge3 := (hCdesc p hpC).1
    rw [hv1, pow_one] at hge3
    have hdvd_p : (1 + p) / 2 ∣ n / 2 ^ n.factorization 2 := by
      have hd1 := Finset.dvd_prod_of_mem (fun q => (1 + q) / 2 ^ (1 + q).factorization 2) hpC
      rw [hv1, pow_one] at hd1
      exact hd1.trans hCprod
    exact ⟨hv1, hge3, hdvd_p⟩
  have hb3 : S_Comp3.card ≤ K₃ := by
    refine h3 n hn hv2 (fun p hp => ?_) hbud
    have hpC : p ∈ S_Comp := by rw [hC_part]; exact Finset.mem_union_right _ hp
    have hmod : p % 4 = 3 := (Finset.mem_filter.mp hp).2.2.2.2
    exact ⟨two_le_val2_succ_of_mod4_eq_three hmod, (hCdesc p hpC).1, (hCdesc p hpC).2⟩
  change S₁.card ≤ K₁ + K₂ + K₃
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R5_H2_R1
