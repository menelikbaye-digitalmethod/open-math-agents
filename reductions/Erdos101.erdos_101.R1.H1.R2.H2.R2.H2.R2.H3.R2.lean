import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2_H3_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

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
  ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
  W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
  Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
  Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
  NonCollinearFor 5 (S : Set ℝ²) →
  η * S.card ≤ W0.card → η * S.card ≤ W1.card →
  η * S.card ≤ W2.card → η * S.card ≤ W3.card →
  ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B.card →
  (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
  (W0.filter (fun p => p ∈ L)).card = 1 ∧
  (W1.filter (fun p => p ∈ L)).card = 1 ∧
  (W2.filter (fun p => p ∈ L)).card = 1 ∧
  (W3.filter (fun p => p ∈ L)).card = 1) →
  (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, η * S.card ≤ (B.filter (fun L => p ∈ L)).card) →
  ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + t * p 1 ≠ q 0 + t * q 1) →
  (η ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤
  (((B ×ˢ B).filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W0, p ∈ P.1 ∧ p ∈ P.2)).card : ℝ) →
  (∑ p ∈ W0, (B.filter (fun L => p ∈ L)).card) = B.card →
  (∑ p ∈ W1, (B.filter (fun L => p ∈ L)).card) = B.card →
  (∑ p ∈ W2, (B.filter (fun L => p ∈ L)).card) = B.card →
  (η ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤
  (((B ×ˢ B).filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W1, p ∈ P.1 ∧ p ∈ P.2)).card : ℝ) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
  c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2.H3 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2_H3_R2
