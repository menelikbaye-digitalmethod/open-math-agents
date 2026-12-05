import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R1
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R1_H3_R3

open EuclideanGeometry SimpleGraph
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
  ∀ s C : ℕ, 0 < s → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
  NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
  (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
  a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
  p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
  (∀ G ⊆ B,
  let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
  a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
  p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
  (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
  3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
  ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
  T.card ^ 2 ≤ s * U.card ^ 2) →
  ∃ (G : SimpleGraph T) (D : Finset (Finset T)),
  (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), ∃ A ∈ D,
  A ∈ G.cliqueFinset 3 ∧ ∀ p ∈ A, (p : ℝ²) ∈ L) ∧
  D.card ≤ (linesWithPointsFor 4 (T : Set ℝ²)).ncard ∧
  (((G.cliqueFinset 3 \ D).card : ℝ) < η * (T.card : ℝ) ^ 3)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 _ _
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R1_H3_R3
