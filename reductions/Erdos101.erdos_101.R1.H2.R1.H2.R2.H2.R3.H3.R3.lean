import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R3
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R3_H3_R3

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
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ S X Y Z : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
  X ⊆ S → Y ⊆ S → Z ⊆ S →
  η * (n : ℝ) ≤ X.card → η * (n : ℝ) ≤ Y.card → η * (n : ℝ) ≤ Z.card →
  ∀ F G H : MvPolynomial (Fin 2) ℝ,
  Irreducible F → Irreducible G → Irreducible H →
  ¬ Associated F G → ¬ Associated F H → ¬ Associated G H →
  2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
  F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
  (∀ p ∈ X, eval (fun i => p i) F = 0) →
  (∀ p ∈ Y, eval (fun i => p i) G = 0) →
  (∀ p ∈ Z, eval (fun i => p i) H = 0) →
  ∀ B : Finset (AffineSubspace ℝ ℝ²),
  (∀ L ∈ B, ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z,
  x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ line[ℝ, x, y] = L ∧ z ∈ L) →
  (∀ p ∈ X, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) →
  (∀ p ∈ Y, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) →
  (∀ p ∈ Z, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) →
  η * (n : ℝ) ^ 2 < (B.card : ℝ) →
  (∃ x₀ ∈ X, η * (n : ℝ) < ((B.filter (fun L => x₀ ∈ L)).card : ℝ)) →
  (∃ y₀ ∈ Y, η * (n : ℝ) < ((B.filter (fun L => y₀ ∈ L)).card : ℝ)) →
  (∃ z₀ ∈ Z, η * (n : ℝ) < ((B.filter (fun L => z₀ ∈ L)).card : ℝ)) →
  False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R3.H3 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R3_H3_R3
