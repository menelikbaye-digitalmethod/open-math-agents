import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1
import Mathlib

/-!
# Ternary Dichotomy (`3 ∤ n` vs Simple `3 ∈ S₁`) & Strengthened 2-Adic / Core Ceiling (`R2.H1.R5.H2.R1.H1.R1`)

Reduces `OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1.H1` (the `3 ∉ R₃`, `n.factorization 3 ≤ 1`
repeated-core regime) by proving unconditionally:

1. **Combined repeated-core convergent ceiling (`combined_core_bound`)**:
   multiplying `7 * σ*(c₁) ≤ 8 * c₁` and `7 * σ*(c₃) ≤ 8 * c₃` yields
   `49 * σ*(c₁) * σ*(c₃) ≤ 64 * c₁ * c₃`.
2. **Case `n.factorization 3 = 0` (`¬ 3 ∣ n`, `H1`)**:
   - Forces `Even (n.factorization 2)` and hence `4 ≤ n.factorization 2` (from `3 ≤ v₂(n)`).
   - Forces `¬ 3 ∣ 1 + p ^ n.factorization p` for every `p ∈ n.primeFactors`, which in turn forces
     `p % 3 = 1` for every simple odd prime `p ∈ S₁` and `Even (n.factorization p)` for every
     `p ∈ R₁ ∪ R₃` with `p % 3 = 2`.
3. **Case `n.factorization 3 = 1` (`3 ∈ S₁`, `H2`)**:
   - Because `3 ∈ S₁` contributes `(1 + 3 ^ 1).factorization 2 = 2` (an extra factor of `2` disjoint
     from `R₃_odd`), the 2-adic budget tightens strictly by `+ 1`:
     `S₁.card + R₁.card + R₃.card + R₃_odd.card ≤ n.factorization 2`.
   - Exact 3-adic conservation `∑ p ∈ n.primeFactors, (1 + p ^ v_p(n)).factorization 3 = 1` forces
     a unique 3-supplier prime dividing `2 * n`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H1_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H1_R5 (balance_eq)
open OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1 (four_dvd_one_add_pow_of_three_mod_four_odd)

/-- Ternary-free regime (`¬ 3 ∣ n`): forces `Even (v₂(n))`, `4 ≤ v₂(n)`, `p % 3 = 1` on all simple
odd primes `p ∈ S₁`, even exponents on all `p ∈ R₁ ∪ R₃` with `p % 3 = 2`, and `49 * σ*(c₁) * σ*(c₃) ≤ 64 * c₁ * c₃`. -/
def H1 : Prop :=
  ∃ B₁ B₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)
    let R₃ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)
    let R₃_odd := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3 ∧ Odd (n.factorization p))
    let c₁ := ∏ p ∈ R₁, p ^ n.factorization p
    let c₃ := ∏ p ∈ R₃, p ^ n.factorization p
    4 ≤ S₁.card → ¬ 3 ∣ n → 4 ≤ n.factorization 2 → Even (n.factorization 2) →
    S₁.card + R₁.card + R₃.card + R₃_odd.card ≤ n.factorization 2 + 1 →
    (∀ p ∈ S₁, p % 3 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p % 3 = 2 → Even (n.factorization p)) →
    49 * (∏ p ∈ R₁, (1 + p ^ n.factorization p)) * (∏ p ∈ R₃, (1 + p ^ n.factorization p)) ≤
      64 * (c₁ * c₃) →
    c₁ ≤ B₁ ∧ c₃ ≤ B₃

/-- Simple-ternary regime (`n.factorization 3 = 1`, `3 ∈ S₁`): tightens the 2-adic conservation
inequality by `+ 1` to `S₁.card + R₁.card + R₃.card + R₃_odd.card ≤ n.factorization 2`, enforces
`∑ (1 + p ^ v_p(n)).factorization 3 = 1`, and preserves `49 * σ*(c₁) * σ*(c₃) ≤ 64 * c₁ * c₃`. -/
def H2 : Prop :=
  ∃ B₁ B₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)
    let R₃ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)
    let R₃_odd := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3 ∧ Odd (n.factorization p))
    let c₁ := ∏ p ∈ R₁, p ^ n.factorization p
    let c₃ := ∏ p ∈ R₃, p ^ n.factorization p
    4 ≤ S₁.card → 3 ∈ S₁ → n.factorization 3 = 1 → 3 ≤ n.factorization 2 →
    S₁.card + R₁.card + R₃.card + R₃_odd.card ≤ n.factorization 2 →
    (∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3) = 1 →
    49 * (∏ p ∈ R₁, (1 + p ^ n.factorization p)) * (∏ p ∈ R₃, (1 + p ^ n.factorization p)) ≤
      64 * (c₁ * c₃) →
    c₁ ≤ B₁ ∧ c₃ ≤ B₃

lemma no_three_laws {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hno3 : ¬ 3 ∣ n) (ha3 : 3 ≤ n.factorization 2) :
    4 ≤ n.factorization 2 ∧ Even (n.factorization 2) ∧
    (∀ p ∈ n.primeFactors, ¬ 3 ∣ 1 + p ^ n.factorization p) ∧
    (∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p % 3 = 1) ∧
    (∀ p ∈ n.primeFactors, p ≠ 2 → p % 3 = 2 → Even (n.factorization p)) := by
  have hprod := balance_eq hn
  have hno3_fac : ∀ p ∈ n.primeFactors, ¬ 3 ∣ 1 + p ^ n.factorization p := by
    intro p hp h3p
    have hd_2n : 1 + p ^ n.factorization p ∣ 2 * n := by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    exact hno3 ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left (h3p.trans hd_2n))
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have ha_ev : Even (n.factorization 2) := by
    by_contra hnotEv
    have hodd := Nat.not_even_iff_odd.mp hnotEv
    have hd := Odd.nat_add_dvd_pow_add_pow 2 1 hodd
    have h32 : 3 ∣ 1 + 2 ^ n.factorization 2 := by simpa [add_comm, one_pow] using hd
    exact hno3_fac 2 h2mem h32
  have ha4 : 4 ≤ n.factorization 2 := by obtain ⟨m, hm⟩ := ha_ev; omega
  have hev_mod2 : ∀ p ∈ n.primeFactors, p ≠ 2 → p % 3 = 2 → Even (n.factorization p) := by
    intro p hp _ hmod
    by_contra hnotEv
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hnotEv
    have hsq : (p ^ 2) % 3 = 1 := by rw [sq, Nat.mul_mod, hmod]
    have hpow : (p ^ (2 * k + 1)) % 3 = 2 := by
      rw [pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hmod]; decide
    exact hno3_fac p hp (by rw [hk]; exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hpow]))
  have hsimp : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p % 3 = 1 := by
    intro p hp
    obtain ⟨hpmem, hp2, hpfac⟩ := Finset.mem_filter.mp hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have hp_ne3 : p ≠ 3 := fun h => hno3 (h ▸ Nat.dvd_of_mem_primeFactors hpmem)
    have hnd3 : ¬ 3 ∣ p := fun hd => hp_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpP).mp hd).symm
    have hne0 : p % 3 ≠ 0 := fun h => hnd3 (Nat.dvd_of_mod_eq_zero h)
    by_contra hne1
    have hmod2 : p % 3 = 2 := by omega
    have hev := hev_mod2 p hpmem hp2 hmod2
    rw [hpfac] at hev
    exact absurd hev (by decide)
  exact ⟨ha4, ha_ev, hno3_fac, hsimp, hev_mod2⟩

lemma simple_three_tight_two_adic {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3fac : n.factorization 3 = 1) :
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)
    let R₃ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)
    let R₃_odd := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3 ∧ Odd (n.factorization p))
    3 ∈ S₁ ∧
    S₁.card + R₁.card + R₃.card + R₃_odd.card ≤ n.factorization 2 ∧
    (∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3) = 1 := by
  have hprod := balance_eq hn
  have h3mem : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  set S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)
  set R₃ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)
  set R₃_odd := n.primeFactors.filter
    (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3 ∧ Odd (n.factorization p))
  have h3S1 : 3 ∈ S₁ := Finset.mem_filter.mpr ⟨h3mem, by decide, h3fac⟩
  have hsum3 : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3 = 1 := by
    have h1 := congrArg (fun m => m.factorization 3) hprod
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add, h3fac] at h1
    exact h1
  have hsum2 : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
    have h1 := congrArg (fun m => m.factorization 2) hprod
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self] at h1
    omega
  set OddP := n.primeFactors.filter (fun p => p ≠ 2)
  have hOdd_sub : OddP ⊆ n.primeFactors := Finset.filter_subset _ _
  have hpart_card : OddP.card = S₁.card + R₁.card + R₃.card := by
    have h1 : OddP = S₁ ∪ (R₁ ∪ R₃) := by
      ext p; simp only [OddP, S₁, R₁, R₃, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hm, hp2⟩
        by_cases hf : n.factorization p = 1
        · exact Or.inl ⟨hm, hp2, hf⟩
        · have hpP := Nat.prime_of_mem_primeFactors hm
          have hodd := hpP.odd_of_ne_two hp2
          obtain ⟨k, hk⟩ := hodd
          rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h4 | h4
          · exact Or.inr (Or.inl ⟨hm, hp2, hf, h4⟩)
          · exact Or.inr (Or.inr ⟨hm, hp2, hf, h4⟩)
      · rintro (⟨hm, hp2, _⟩ | ⟨hm, hp2, _, _⟩ | ⟨hm, hp2, _, _⟩) <;> exact ⟨hm, hp2⟩
    have hd1 : Disjoint S₁ (R₁ ∪ R₃) := by
      rw [Finset.disjoint_left]
      intro p hpS hpR
      have hf1 := (Finset.mem_filter.mp hpS).2.2
      rcases Finset.mem_union.mp hpR with hp1 | hp3
      · exact (Finset.mem_filter.mp hp1).2.2.1 hf1
      · exact (Finset.mem_filter.mp hp3).2.2.1 hf1
    have hd2 : Disjoint R₁ R₃ := by
      rw [Finset.disjoint_left]
      intro p hp1 hp3
      have h1' := (Finset.mem_filter.mp hp1).2.2.2
      have h3' := (Finset.mem_filter.mp hp3).2.2.2
      omega
    rw [h1, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, add_assoc]
  set Extra := insert 3 R₃_odd
  have h3_not_R3odd : 3 ∉ R₃_odd := fun h => (Finset.mem_filter.mp h).2.2.1 h3fac
  have hExtra_card : Extra.card = R₃_odd.card + 1 := by
    rw [Finset.card_insert_of_notMem h3_not_R3odd, add_comm]
  have hExtra_sub : Extra ⊆ OddP := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpR
    · exact Finset.mem_filter.mpr ⟨h3mem, by decide⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpR).1, (Finset.mem_filter.mp hpR).2.1⟩
  have hlow : ∀ p ∈ OddP, (if p ∈ Extra then 2 else 1) ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    obtain ⟨hpmem, hp2⟩ := Finset.mem_filter.mp hp
    split_ifs with hpE
    · rcases Finset.mem_insert.mp hpE with rfl | hpR
      · rw [h3fac]
        have : (1 + 3 ^ 1 : ℕ) = 2 ^ 2 := by decide
        rw [this, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
      · obtain ⟨_, _, _, hp4, hodd⟩ := Finset.mem_filter.mp hpR
        have h4 := four_dvd_one_add_pow_of_three_mod_four_odd hp4 hodd
        exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp (by simpa using h4)
    · have hp_odd : Odd (p ^ n.factorization p) :=
        ((Nat.prime_of_mem_primeFactors hpmem).odd_of_ne_two hp2).pow
      obtain ⟨t, ht⟩ := hp_odd
      exact Nat.prime_two.factorization_pos_of_dvd (by positivity) ⟨t + 1, by omega⟩
  have hsum_low : OddP.card + Extra.card = ∑ p ∈ OddP, (if p ∈ Extra then 2 else 1) := by
    have hrewrite : ∀ p ∈ OddP, (if p ∈ Extra then 2 else 1) = 1 + (if p ∈ Extra then 1 else 0) := by
      intro p _; split_ifs <;> rfl
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hExtra_sub]
  have hle_sum : ∑ p ∈ OddP, (if p ∈ Extra then 2 else 1) ≤
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
    (Finset.sum_le_sum hlow).trans (Finset.sum_le_sum_of_subset hOdd_sub)
  refine ⟨h3S1, ?_, hsum3⟩
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1.H1 := by
  rintro ⟨B₁a, B₃a, h1⟩ ⟨B₁b, B₃b, h2⟩
  refine ⟨max B₁a B₁b, max B₃a B₃b, fun n hn hS4 _h3R3 hv3le ha3 h2ad _hv2R1 _hhalf hab1 hab3 => ?_⟩
  have hcomb : 49 * (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1),
      (1 + p ^ n.factorization p)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3),
      (1 + p ^ n.factorization p)) ≤
      64 * ((∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1),
        p ^ n.factorization p) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3),
        p ^ n.factorization p)) := by
    have hmul := Nat.mul_le_mul hab1 hab3
    linarith
  by_cases h3eq1 : n.factorization 3 = 1
  · obtain ⟨h3S1, h2ad_tight, hsum3⟩ := simple_three_tight_two_adic hn h3eq1
    obtain ⟨hc1, hc3⟩ := h2 n hn hS4 h3S1 h3eq1 ha3 h2ad_tight hsum3 hcomb
    exact ⟨hc1.trans (le_max_right _ _), hc3.trans (le_max_right _ _)⟩
  · have hv3z : n.factorization 3 = 0 := by omega
    have hno3 : ¬ 3 ∣ n := fun h3d => by
      have hpos := Nat.prime_three.factorization_pos_of_dvd hn.2.ne' h3d
      omega
    obtain ⟨ha4, ha_ev, _, hsimp, hev_mod2⟩ := no_three_laws hn hno3 ha3
    obtain ⟨hc1, hc3⟩ := h1 n hn hS4 hno3 ha4 ha_ev h2ad hsimp hev_mod2 hcomb
    exact ⟨hc1.trans (le_max_left _ _), hc3.trans (le_max_left _ _)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H1_R1
