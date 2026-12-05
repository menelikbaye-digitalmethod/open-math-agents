import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3_H3_R2

open EuclideanGeometry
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
  ∀ ρ : ℝ, 0 < ρ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ W0 W1 W2 W3 : Finset ℝ²,
  W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
  Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
  Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
  ρ * S.card ≤ W0.card → ρ * S.card ≤ W1.card →
  ρ * S.card ≤ W2.card → ρ * S.card ≤ W3.card →
  ∀ A' : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A'.card →
  (∀ L ∈ A', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
  (W0.filter (fun p => p ∈ L)).card = 1 ∧
  (W1.filter (fun p => p ∈ L)).card = 1 ∧
  (W2.filter (fun p => p ∈ L)).card = 1 ∧
  (W3.filter (fun p => p ∈ L)).card = 1) →
  (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, ρ * S.card ≤ (A'.filter (fun L => p ∈ L)).card) →
  ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + t * p 1 ≠ q 0 + t * q 1) →
  W0.card + W1.card + W2.card + W3.card ≤ S.card → 4 * ρ ≤ 1 →
  ∃ B ⊆ A', η * (S.card : ℝ) ^ 2 ≤ B.card ∧
  ∃ K : Finset ℝˣ, K.card ≤ k ∧
  ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
  ∀ x ∈ W0, ∀ y ∈ W1, ∀ z ∈ W2, ∀ w1 ∈ W2, ∀ w2 ∈ W1, ∀ w3 ∈ W0,
  x ∈ L1 → y ∈ L1 → w1 ∈ L1 →
  x ∈ L2 → w2 ∈ L2 → z ∈ L2 →
  w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
  ∀ t1 t2 t3 : ℝ,
  w1 = (1 - t1) • x + t1 • y →
  z = (1 - t2) • x + t2 • w2 →
  z = (1 - t3) • w3 + t3 • y →
  ∃ u ∈ K, (u : ℝ) = (1 - t2) * (t1 / (1 - t1)) / t3

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3.H3 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3_H3_R2
