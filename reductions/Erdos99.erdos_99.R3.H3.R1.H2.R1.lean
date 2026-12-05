import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1

/-!
# Reduction Erdos99.erdos_99.R3.H3.R1.H2.R1: even vs odd cardinalities

The parent is an eventual statement over configuration sizes `n`. That family
splits into even `n` (H1) and odd `n` (H2).
-/

-- Credit: @josephabickel

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R1

def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, Even n → ∀ A : Finset ℝ², A.card = n →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → (∃ p ∈ A, ∃ q ∈ A, dist p q = 1) →
    Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) - 2 / Real.sqrt 3 ≤ diam (A : Set ℝ²) →
    diam (A : Set ℝ²) < Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) →
    ((n : ℝ) - (Real.pi / Real.sqrt 3 * Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) +
        Real.pi / 3) / (Real.pi / 18 - Real.sqrt 3 / 12) ≤
      ((A.filter (fun p =>
        6 ≤ ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card : ℝ)) →
    (∑ p ∈ A, ∑ q ∈ (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3), (dist p q - 1) ≤
      12 * (Real.pi / Real.sqrt 3 * Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) +
        Real.pi / 3)) →
    (∀ p ∈ A, (A.filter (fun q => dist p q = 1)).card ≤ 5) →
    (∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, ∀ s ∈ A, dist p q = 1 → dist r s = 1 →
      p ≠ r → p ≠ s → q ≠ r → q ≠ s → Disjoint (segment ℝ p q) (segment ℝ r s)) →
    ((A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set ℝ²))).card ≤ 2 * n →
    (∀ v : ℝ² → ℝ²,
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
      ∃ p ∈ A, ∃ q ∈ A, (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1) ∧
        dist p q = diam (A : Set ℝ²) ∧ 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
    (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    3 * n ≤ ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).card →
    ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).card ≤ 4 * n - 8 →
    ∃ B : Finset ℝ², B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      diam (B : Set ℝ²) < diam (A : Set ℝ²)


def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, Odd n → ∀ A : Finset ℝ², A.card = n →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → (∃ p ∈ A, ∃ q ∈ A, dist p q = 1) →
    Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) - 2 / Real.sqrt 3 ≤ diam (A : Set ℝ²) →
    diam (A : Set ℝ²) < Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) →
    ((n : ℝ) - (Real.pi / Real.sqrt 3 * Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) +
        Real.pi / 3) / (Real.pi / 18 - Real.sqrt 3 / 12) ≤
      ((A.filter (fun p =>
        6 ≤ ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card : ℝ)) →
    (∑ p ∈ A, ∑ q ∈ (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3), (dist p q - 1) ≤
      12 * (Real.pi / Real.sqrt 3 * Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) +
        Real.pi / 3)) →
    (∀ p ∈ A, (A.filter (fun q => dist p q = 1)).card ≤ 5) →
    (∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, ∀ s ∈ A, dist p q = 1 → dist r s = 1 →
      p ≠ r → p ≠ s → q ≠ r → q ≠ s → Disjoint (segment ℝ p q) (segment ℝ r s)) →
    ((A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set ℝ²))).card ≤ 2 * n →
    (∀ v : ℝ² → ℝ²,
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
      ∃ p ∈ A, ∃ q ∈ A, (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1) ∧
        dist p q = diam (A : Set ℝ²) ∧ 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
    (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    3 * n ≤ ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).card →
    ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).card ≤ 4 * n - 8 →
    ∃ B : Finset ℝ², B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      diam (B : Set ℝ²) < diam (A : Set ℝ²)


theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R3_H3_R1.H2 := by
  intro heven hodd
  filter_upwards [heven, hodd] with n hE hO
  rcases Nat.even_or_odd n with h | h
  · exact hE h
  · exact hO h

end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R1
