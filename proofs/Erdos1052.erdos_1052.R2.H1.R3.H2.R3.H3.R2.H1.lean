import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R2
import Mathlib

/-!
# Step Erdos1052.erdos_1052.R2.H1.R3.H2.R3.H3.R2.H1

* `3 ≤ a`: each simple odd prime `p` contributes the even factor `1 + p` to
  `∏ (1 + p ^ e) = 2 n`, so `2 ^ |S|` divides `2 n`, and `|S| ≥ 4` gives `2 ^ 3 ∣ n`.
* The identity: `∏ (1 + (p ^ e)⁻¹) = 2` over all prime powers exactly dividing `n`, split over
  `n.primeFactors = insert 2 (R ∪ S)`, with `e = 1` on `S`.
* `16 / 9`: `a ≥ 3` gives `1 + 2 ^ (-a) ≤ 9 / 8`.

The `H1` of this reduction is the same statement as the `H1` of
`Erdos1052.erdos_1052.R2.H1.R3.H1.R2.H3.R2`. This file is the merged proof
`proofs/Erdos1052.erdos_1052.R2.H1.R3.H1.R2.H3.R2.H1.lean` (by 596050) with only the reduction
name and the namespace changed.
-/

namespace OMAProofR2H1R3H2R3H3R2H1

open OMA.R_Erdos1052_erdos_1052_R2

theorem core (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : 4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card) :
    3 ≤ n.factorization 2 ∧
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (1 + (p : ℚ)⁻¹)) = 2 ∧
    (16 / 9 : ℚ) ≤
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (1 + (p : ℚ)⁻¹)) := by
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) with hSdef
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) with hRdef
  have hpos : 0 < n := (sum_udiv_of_isUnitaryPerfect hn).1
  have hn0 : n ≠ 0 := hpos.ne'
  have hprodN : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← sum_udiv_eq_prod hn0]
    exact (sum_udiv_of_isUnitaryPerfect hn).2
  -- Part 1: `3 ≤ a`.
  have ha3 : 3 ≤ n.factorization 2 := by
    have hsub : S ⊆ n.primeFactors := Finset.filter_subset _ _
    have h1 : ∏ p ∈ S, (1 + p ^ n.factorization p) ∣
        ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have h2 : ∏ _p ∈ S, (2 : ℕ) ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) := by
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
      obtain ⟨k, hk⟩ := (hpr.odd_of_ne_two hp'.2.1).pow (n := n.factorization p)
      show (2 : ℕ) ∣ 1 + p ^ n.factorization p
      exact ⟨k + 1, by omega⟩
    rw [Finset.prod_const] at h2
    have h3 : 2 ^ 4 ∣ 2 * n :=
      (pow_dvd_pow 2 hS).trans (h2.trans (h1.trans (dvd_of_eq hprodN)))
    have h4 : 2 ^ 3 ∣ n := by
      have h5 : 2 * 2 ^ 3 ∣ 2 * n := by
        rw [show (2 : ℕ) * 2 ^ 3 = 2 ^ 4 by norm_num]
        exact h3
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h5
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp h4
  -- Part 2: the identity.
  have hnum : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) = 2 * (n : ℚ) := by
    exact_mod_cast hprodN
  have hden : ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p = (n : ℚ) := by
    exact_mod_cast prod_primeFactors_pow_self hn0
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
  have hquot : ∀ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) =
      (1 + (p : ℚ) ^ n.factorization p) / ((p : ℚ) ^ n.factorization p) := by
    intro p hp
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hq0 : (p : ℚ) ^ n.factorization p ≠ 0 := pow_ne_zero _ hp0
    first
      | (rw [eq_div_iff hq0, add_mul, one_mul, inv_mul_cancel₀ hq0, add_comm]; done)
      | (field_simp; done)
      | (field_simp; ring)
  have hall : ∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) = 2 := by
    first
      | (rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib, hnum, hden, mul_div_assoc,
          div_self hnQ, mul_one]; done)
      | (rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib, hnum, hden]; field_simp)
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hdisjRS : Disjoint R S := by
    rw [Finset.disjoint_left]
    intro p hpR hpS
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have h2notin : 2 ∉ R ∪ S := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (Finset.mem_filter.mp h).2.1 rfl
    · exact (Finset.mem_filter.mp h).2.1 rfl
  have hset : n.primeFactors = insert 2 (R ∪ S) := by
    ext p
    constructor
    · intro hp
      rw [Finset.mem_insert, Finset.mem_union]
      by_cases h2 : p = 2
      · exact Or.inl h2
      · right
        by_cases he : n.factorization p = 1
        · exact Or.inr (Finset.mem_filter.mpr ⟨hp, h2, he⟩)
        · exact Or.inl (Finset.mem_filter.mpr ⟨hp, h2, he⟩)
    · intro hp
      rcases Finset.mem_insert.mp hp with h | h
      · rw [h]
        exact h2mem
      · rcases Finset.mem_union.mp h with h | h
        · exact (Finset.mem_filter.mp h).1
        · exact (Finset.mem_filter.mp h).1
  have hSone : ∏ p ∈ S, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) = ∏ p ∈ S, (1 + (p : ℚ)⁻¹) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hfa : (((2 : ℕ) : ℚ) ^ n.factorization 2) = (2 : ℚ) ^ n.factorization 2 := by
    first
      | (norm_cast; done)
      | (simp; done)
      | rfl
  have key : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      ((∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * ∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 := by
    rw [← hSone]
    have h := hall
    rw [hset, Finset.prod_insert h2notin, Finset.prod_union hdisjRS] at h
    first
      | (rw [hfa] at h; exact h)
      | (simpa only [Nat.cast_ofNat] using h)
      | (push_cast at h; exact h)
      | (simpa using h)
  refine ⟨ha3, ?_, ?_⟩
  · rw [← mul_assoc] at key
    exact key
  · have hX0 : (0 : ℚ) ≤ (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
        ∏ p ∈ S, (1 + (p : ℚ)⁻¹) := by
      apply mul_nonneg
      · exact Finset.prod_nonneg fun q _ => by positivity
      · exact Finset.prod_nonneg fun p _ => by positivity
    have h8n : 8 ≤ 2 ^ n.factorization 2 := by
      calc (8 : ℕ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) ha3
    have h8 : (8 : ℚ) ≤ (2 : ℚ) ^ n.factorization 2 := by exact_mod_cast h8n
    have hy0 : (2 : ℚ) ^ n.factorization 2 ≠ 0 := by positivity
    have hu0 : (0 : ℚ) ≤ ((2 : ℚ) ^ n.factorization 2)⁻¹ := by positivity
    have huy : ((2 : ℚ) ^ n.factorization 2)⁻¹ * (2 : ℚ) ^ n.factorization 2 = 1 :=
      inv_mul_cancel₀ hy0
    have hu : ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ 1 / 8 := by
      nlinarith [mul_le_mul_of_nonneg_left h8 hu0]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) hX0]

end OMAProofR2H1R3H2R3H3R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R2.H1 := by
  intro n hn
  exact OMAProofR2H1R3H2R3H3R2H1.core n hn
