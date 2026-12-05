import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R2
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R2_H3_R3

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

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
  let Q : Finset ℝ² → ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun T u v =>
  ∃ z ∈ T, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
  line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
  z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ M N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ S S' : Finset ℝ², S.card ≤ n → S' ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
  (∀ p ∈ S, eval (fun i => p i) F = 0) →
  (∀ p ∈ S', eval (fun i => p i) (pderiv 1 F) ≠ 0) →
  let Dom := (S' ×ˢ S').filter (fun v => v.1 ≠ v.2)
  ∃ Bad' : Finset (ℝ² × ℝ²), Bad' ⊆ Dom ∧ (Bad'.card : ℝ) ≤ η * (n : ℝ) ^ 2 ∧
  ∀ v ∈ Dom \ Bad',
  ((Dom \ Bad').filter (fun v' =>
  M < ((S ×ˢ S).filter (fun u => Q S u v ∧ Q S u v')).card)).card ≤ M

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R2.H3 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R2_H3_R3
