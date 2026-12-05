import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4
import Mathlib

/-!
# Three-way non-admissibility decomposition for Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2

A set S of non-simple odd prime factors of a unitary perfect number n fails admissibility for
one of three mutually exclusive structural reasons:
- H1: some non-simple odd prime z in S satisfies z < 128 (finitely many small odd primes).
- H2: every z in S satisfies 128 <= z, yet some z in S satisfies z < S.card + 3, forcing
  126 <= S.card (an exceptionally large non-simple prime support).
- H3: every z in S satisfies 128 <= z and S.card + 3 <= z, yet the rational product
  prod_{z in S} (z + 1) / (z - 2 - S.card) strictly exceeds 2101 / 2097.

Taking the maximum of the three odd-part bounds yields the target bound on n / 2 ^ padicValNat 2 n.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2

def H1 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∃ z ∈ S, z < 128) →
    n / 2 ^ padicValNat 2 n ≤ M

def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z) → 126 ≤ S.card → (∃ z ∈ S, z < S.card + 3) →
    n / 2 ^ padicValNat 2 n ≤ M

def H3 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (2101 / 2097 : ℚ) < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    n / 2 ^ padicValNat 2 n ≤ M

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4.H2 := by
  rintro ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩ ⟨M₃, hM₃⟩
  refine ⟨max M₁ (max M₂ M₃), ?_⟩
  intro n hn hsq S hS hnot
  by_cases hsmall : ∃ z ∈ S, z < 128
  · exact le_trans (hM₁ n hn hsq S hS hsmall) (le_max_left M₁ (max M₂ M₃))
  · have h128 : ∀ z ∈ S, 128 ≤ z := by
      intro z hz
      by_contra hlt
      exact hsmall ⟨z, hz, by omega⟩
    by_cases hwide : ∃ z ∈ S, z < S.card + 3
    · obtain ⟨z₀, hz₀, hlt₀⟩ := hwide
      have h128₀ : 128 ≤ z₀ := h128 z₀ hz₀
      have hcard : 126 ≤ S.card := by omega
      exact le_trans (hM₂ n hn hsq S hS h128 hcard ⟨z₀, hz₀, hlt₀⟩)
        (le_trans (le_max_left M₂ M₃) (le_max_right M₁ (max M₂ M₃)))
    · have hdom : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z := by
        intro z hz
        refine ⟨h128 z hz, ?_⟩
        by_contra hlt
        exact hwide ⟨z, hz, by omega⟩
      have hprod_gt : (2101 / 2097 : ℚ) <
          ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
        by_contra hle
        exact hnot ⟨hdom, not_lt.mp hle⟩
      exact le_trans (hM₃ n hn hsq S hS hdom hprod_gt)
        (le_trans (le_max_right M₂ M₃) (le_max_right M₁ (max M₂ M₃)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2
