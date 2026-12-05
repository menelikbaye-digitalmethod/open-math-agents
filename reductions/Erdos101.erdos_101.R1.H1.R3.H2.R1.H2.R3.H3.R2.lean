import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R3

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R3_H3_R2

open EuclideanGeometry MvPolynomial
open scoped Classical
open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ W1 W2 W3 : Finset ℝ², Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 → (W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card

def H2 : Prop :=
  ∀ S X Y Z : Finset ℝ², X ⊆ S → Y ⊆ S → Z ⊆ S → X.card ≤ S.card ∧ Y.card ≤ S.card ∧ Z.card ≤ S.card

def H3 : Prop :=
  ∀ h1 h2 h3 s1 t : ℝ, h3 = (1 - s1) * h1 + s1 * h2 → t * h3 = s1 * h2 → (1 - t) * h3 = (1 - s1) * h1

def H4 : Prop :=
  (∀ W1 W2 W3 : Finset ℝ², Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 → (W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card) →
  (∀ S X Y Z : Finset ℝ², X ⊆ S → Y ⊆ S → Z ⊆ S → X.card ≤ S.card ∧ Y.card ≤ S.card ∧ Z.card ≤ S.card) →
  (∀ h1 h2 h3 s1 t : ℝ, h3 = (1 - s1) * h1 + s1 * h2 → t * h3 = s1 * h2 → (1 - t) * h3 = (1 - s1) * h1) →
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ S W' : Finset ℝ², N ≤ S.card → W' ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
  η * S.card ≤ W'.card →
  ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S →
  ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
  (∀ p ∈ W', p 0 ≠ q1 0 ∧ p 0 ≠ q2 0 ∧ p 0 ≠ q3 0) →
  (∀ p ∈ W', p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
  line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
  line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
  line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  (∀ p ∈ W', ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
  ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  let P1 := W'.image (fun p => line[ℝ, q1, p])
  let P2 := W'.image (fun p => line[ℝ, q2, p])
  let P3 := W'.image (fun p => line[ℝ, q3, p])
  Disjoint P1 P2 → Disjoint P2 P3 → Disjoint P3 P1 →
  η * S.card ≤ P1.card → η * S.card ≤ P2.card → η * S.card ≤ P3.card →
  (∀ L ∈ P1, (W'.filter (fun p => line[ℝ, q1, p] = L)).card ≤ 3) →
  (∀ L ∈ P2, (W'.filter (fun p => line[ℝ, q2, p] = L)).card ≤ 3) →
  (∀ L ∈ P3, (W'.filter (fun p => line[ℝ, q3, p] = L)).card ≤ 3) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
  c * S.card ≤ (W'.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R3.H3 := by
  intro h1 h2 h3 h4 _ _
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R3_H3_R2
