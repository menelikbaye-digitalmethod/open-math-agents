import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R3

open EuclideanGeometry Finset
open scoped BigOperators Classical
open MvPolynomial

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
  ∀ V0 V1 V2 V3 : Finset ℝ²,
  V0 ⊆ S → V1 ⊆ S → V2 ⊆ S → V3 ⊆ S →
  Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
  Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
  ρ * (S.card : ℝ) ≤ V0.card →
  ρ * (S.card : ℝ) ≤ V1.card →
  ρ * (S.card : ℝ) ≤ V2.card →
  ρ * (S.card : ℝ) ≤ V3.card →
  ∀ A : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A.card →
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
  (V0.filter (fun p => p ∈ L)).card = 1 ∧
  (V1.filter (fun p => p ∈ L)).card = 1 ∧
  (V2.filter (fun p => p ∈ L)).card = 1 ∧
  (V3.filter (fun p => p ∈ L)).card = 1) →
  ρ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ V0, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
  ρ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ V1, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
  ρ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ V2, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
  ρ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ V3, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
  ∃ B ⊆ A, η * (S.card : ℝ) ^ 2 ≤ B.card ∧
  ∃ K : Finset ℝˣ, K.card ≤ k ∧
  ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
  ∀ x ∈ V0, ∀ y ∈ V1, ∀ z ∈ V2, ∀ w1 ∈ V2, ∀ w2 ∈ V1, ∀ w3 ∈ V0,
  x ∈ L1 → y ∈ L1 → w1 ∈ L1 →
  x ∈ L2 → w2 ∈ L2 → z ∈ L2 →
  w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
  ∀ t1 t2 t3 : ℝ,
  w1 = (1 - t1) • x + t1 • y →
  z = (1 - t2) • x + t2 • w2 →
  z = (1 - t3) • w3 + t3 • y →
  ∃ u ∈ K, (u : ℝ) = (1 - t2) * (t1 / (1 - t1)) / t3

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3.H3 := by
  intro h1 h2 h3 h4 _ _
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R3
