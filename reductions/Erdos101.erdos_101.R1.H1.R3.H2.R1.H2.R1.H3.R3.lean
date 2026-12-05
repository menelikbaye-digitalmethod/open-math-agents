import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1_H3_R3

open EuclideanGeometry MvPolynomial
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
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ S W' : Finset ℝ², N ≤ S.card → W' ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
  η * S.card ≤ W'.card →
  ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S →
  ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
  (∀ p ∈ W', (p 0 ≠ q1 0 ∧ p 0 ≠ q2 0 ∧ p 0 ≠ q3 0) ∧
  (p 1 ≠ q1 1 ∧ p 1 ≠ q2 1 ∧ p 1 ≠ q3 1) ∧
  (p 0 - p 1 ≠ q1 0 - q1 1 ∧ p 0 - p 1 ≠ q2 0 - q2 1 ∧ p 0 - p 1 ≠ q3 0 - q3 1)) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1_H3_R3
