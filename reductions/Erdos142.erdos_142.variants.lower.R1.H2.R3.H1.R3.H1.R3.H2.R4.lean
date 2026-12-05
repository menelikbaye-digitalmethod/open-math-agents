import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1.R3.H2.R4 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1.R3.H2
-- Credit: @drdedge

/-!
# Sparse 3-AP alteration and Kelley-Meka ternary dichotomy for r 4 (3 ^ m)

Reduces the ternary-scale stretched-exponential 4-AP-free upper bound r 4 (3 ^ m)
for m >= 2 by attaining r 4 (3 ^ m) on an extremal 4-AP-free subset S of Icc 1 (3 ^ m)
and splitting on whether its positive-step 3-AP count exceeds r 3 (3 ^ m):
1. H1 (provable alteration lemma): if S has at most r 3 M three-term APs, deleting one
   term from each yields a 3-AP-free remainder and hence |S| <= 2 * r 3 M.
2. H2 (Kelley-Meka ternary 3-AP bound): r 3 (3 ^ m) <= C3 * 3 ^ m * exp (-c3 * m ^ eps3).
3. H3 (3-AP-rich 4-AP-free core): the upper bound restricted to 4-AP-free S with strictly
   more than r 3 (3 ^ m) positive-step 3-term APs.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R4

open Erdos142 Real

private theorem exists_extremal_apFree (k N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = Erdos142.r k N := by
  let T : Set ℕ :=
    {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hne : T.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, Finset.card_empty⟩
    intro t ht hAP
    have hEmpty : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    by_cases hk0 : k = 0
    · simp [hk0]
    · have hkpos : (0 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      exact (Set.not_isAPOfLength_empty hkpos (hEmpty ▸ hAP)).elim
  have hbdd : BddAbove T := by
    refine ⟨N, ?_⟩
    rintro m ⟨S, hS, _, rfl⟩
    have hcard : S.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hS
    simpa [Nat.card_Icc] using hcard
  have hmem : sSup T ∈ T := Nat.sSup_mem hne hbdd
  rcases hmem with ⟨S, hS, hFree, hcard⟩
  exact ⟨S, hS, hFree, hcard⟩

def H1 : Prop :=
  ∀ (M : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 M →
    ((S ×ˢ Finset.Icc 1 M).filter fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S).card ≤
      Erdos142.r 3 M → S.card ≤ 2 * Erdos142.r 3 M

def H2 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ m : ℕ, 2 ≤ m →
      (Erdos142.r 3 (3 ^ m) : ℝ) ≤ C * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)

def H3 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ m : ℕ, 2 ≤ m → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (3 ^ m) →
      (S : Set ℕ).IsAPOfLengthFree 4 →
      Erdos142.r 3 (3 ^ m) <
        ((S ×ˢ Finset.Icc 1 (3 ^ m)).filter fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S).card →
      (S.card : ℝ) ≤ C * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3.H2 := by
  intro halt hkm hrich
  obtain ⟨C₃, c₃, ε₃, hC₃, hc₃, hε₃, h3⟩ := hkm
  obtain ⟨C₄, c₄, ε₄, hC₄, hc₄, hε₄, h4⟩ := hrich
  let C : ℝ := max (2 * C₃) C₄
  let c : ℝ := min c₃ c₄
  let ε : ℝ := min ε₃ ε₄
  have hC : 0 < C := lt_of_lt_of_le hC₄ (le_max_right _ _)
  have hc : 0 < c := lt_min hc₃ hc₄
  have hε : 0 < ε := lt_min hε₃ hε₄
  refine ⟨C, c, ε, hC, hc, hε, ?_⟩
  intro m hm
  obtain ⟨S, hSsub, hSfree, hScard⟩ := exists_extremal_apFree 4 (3 ^ m)
  have hScardR : (Erdos142.r 4 (3 ^ m) : ℝ) = (S.card : ℝ) := by exact_mod_cast hScard.symm
  rw [hScardR]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hpow3 : (m : ℝ) ^ ε ≤ (m : ℝ) ^ ε₃ :=
    Real.rpow_le_rpow_of_exponent_le hm1 (min_le_left ε₃ ε₄)
  have hpow4 : (m : ℝ) ^ ε ≤ (m : ℝ) ^ ε₄ :=
    Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right ε₃ ε₄)
  have hexp3 : Real.exp (-c₃ * (m : ℝ) ^ ε₃) ≤ Real.exp (-c * (m : ℝ) ^ ε) := by
    apply Real.exp_le_exp.mpr
    have hmul : c * (m : ℝ) ^ ε ≤ c₃ * (m : ℝ) ^ ε₃ :=
      mul_le_mul (min_le_left c₃ c₄) hpow3 (Real.rpow_nonneg hm_nn ε) hc₃.le
    linarith
  have hexp4 : Real.exp (-c₄ * (m : ℝ) ^ ε₄) ≤ Real.exp (-c * (m : ℝ) ^ ε) := by
    apply Real.exp_le_exp.mpr
    have hmul : c * (m : ℝ) ^ ε ≤ c₄ * (m : ℝ) ^ ε₄ :=
      mul_le_mul (min_le_right c₃ c₄) hpow4 (Real.rpow_nonneg hm_nn ε) hc₄.le
    linarith
  have h3m_nn : (0 : ℝ) ≤ (3 : ℝ) ^ m := pow_nonneg (by norm_num) m
  by_cases htri :
      ((S ×ˢ Finset.Icc 1 (3 ^ m)).filter fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S).card ≤
        Erdos142.r 3 (3 ^ m)
  · have hnat : S.card ≤ 2 * Erdos142.r 3 (3 ^ m) := halt (3 ^ m) S hSsub htri
    have hreal : (S.card : ℝ) ≤ 2 * (Erdos142.r 3 (3 ^ m) : ℝ) := by exact_mod_cast hnat
    have hkmm := h3 m hm
    calc
      (S.card : ℝ) ≤ 2 * (C₃ * (3 : ℝ) ^ m * Real.exp (-c₃ * (m : ℝ) ^ ε₃)) := by linarith
      _ = (2 * C₃) * (3 : ℝ) ^ m * Real.exp (-c₃ * (m : ℝ) ^ ε₃) := by ring
      _ ≤ C * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) h3m_nn)
            hexp3 (Real.exp_pos _).le (mul_nonneg hC.le h3m_nn)
  · have hstrict := lt_of_not_ge htri
    have hS4 := h4 m hm S hSsub hSfree hstrict
    calc
      (S.card : ℝ) ≤ C₄ * (3 : ℝ) ^ m * Real.exp (-c₄ * (m : ℝ) ^ ε₄) := hS4
      _ ≤ C * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) h3m_nn)
            hexp4 (Real.exp_pos _).le (mul_nonneg hC.le h3m_nn)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R4
