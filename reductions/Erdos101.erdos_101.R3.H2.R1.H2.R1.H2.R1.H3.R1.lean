import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 = c) → Collinear ℝ S

def H2 : Prop :=
  ∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 1 = c) → Collinear ℝ S

def H3 : Prop :=
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 = c) → Collinear ℝ S) →
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 1 = c) → Collinear ℝ S) →
  (∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ V B : Finset ℝ², N ≤ V.card → Disjoint V B →
    NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) → B.card ^ 2 ≤ K * V.card →
    ∀ (χ : ℝ² → Fin 4 × Fin 4) (U : Fin 4 → Finset ℝ²),
    (∀ i, U i ⊆ V) → (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
    (∀ i, ∀ p ∈ U i, ∃ w : Fin 4 → ℝ²,
      (∀ j, w j ∈ B ∧ χ (w j) = (i, j)) ∧
      line[ℝ, w 0, w 1] ≠ line[ℝ, w 2, w 3] ∧ p ∈ line[ℝ, w 0, w 1] ∧ p ∈ line[ℝ, w 2, w 3]) →
    ∀ G : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ (∀ i, ∃ p ∈ U i, p ∈ L) ∧
      ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
    (G.card : ℝ) < ε * (V.card : ℝ) ^ 2)

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1.H3
  convert h3 h1 h2

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R1
