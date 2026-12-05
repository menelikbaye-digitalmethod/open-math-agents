import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R3

open EuclideanGeometry Finset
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
  ∀ c C : ℕ, 6 ≤ c →
  ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
  NonCollinearFor 5 (T : Set ℝ²) →
  B ⊆ T → B.card ^ 2 ≤ C * T.card →
  K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
  ∀ W : ℝ² → Finset ℝ²,
  (∀ p ∈ T \ B, (W p).card = 4 ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
  W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
  line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
  let Δ := ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
  ¬ Collinear ℝ (s : Set ℝ²) ∧
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
  line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
  (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
  (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
  p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
  ∀ v ∈ T \ B, 3 * T.card ^ 2 ≤ c * (Δ.filter (fun s => v ∈ s)).card →
  T.card < 2 * ((T \ B).filter (fun p => p ≠ v ∧
  line[ℝ, v, p] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card →
  c ^ 2 * ∑ u ∈ T \ B, (Δ.filter (fun s => u ∈ s)).card ^ 2 < 9 * T.card ^ 5

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R3
