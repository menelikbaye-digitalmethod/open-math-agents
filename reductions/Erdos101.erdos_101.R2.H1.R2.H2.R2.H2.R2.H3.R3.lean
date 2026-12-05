import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R3

open EuclideanGeometry
open scoped Classical

def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) → ∀ A : Finset (AffineSubspace ℝ ℝ²), (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) → ∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card + 1 ≤ S.card

def H2 : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℝ, (MvPolynomial.pderiv 1 F).totalDegree ≤ F.totalDegree

def H3 : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℝ, (MvPolynomial.pderiv 0 F).totalDegree ≤ F.totalDegree

def H4 : Prop :=
  (∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) → ∀ A : Finset (AffineSubspace ℝ ℝ²), (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) → ∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card + 1 ≤ S.card) →
  (∀ F : MvPolynomial (Fin 2) ℝ, (MvPolynomial.pderiv 1 F).totalDegree ≤ F.totalDegree) →
  (∀ F : MvPolynomial (Fin 2) ℝ, (MvPolynomial.pderiv 0 F).totalDegree ≤ F.totalDegree) →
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
  (∑ p ∈ W0, (A'.filter (fun L => p ∈ L)).card) = A'.card →
  (∑ p ∈ W1, (A'.filter (fun L => p ∈ L)).card) = A'.card →
  (ρ ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤
  (((A' ×ˢ A').filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W0, p ∈ P.1 ∧ p ∈ P.2)).card : ℝ) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2.H3 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R3
