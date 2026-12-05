import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R3
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R3_H3_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 = c) → Collinear ℝ S

def H2 : Prop :=
  ∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 1 = c) → Collinear ℝ S

def H3 : Prop :=
  ∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 - p 1 = c) → Collinear ℝ S

def H4 : Prop :=
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 = c) → Collinear ℝ S) →
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 1 = c) → Collinear ℝ S) →
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 - p 1 = c) → Collinear ℝ S) →
  ((∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
 (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
 (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
 (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)) →
 (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
 ∀ (p₀ v : ℝ²) (t₀ : ℝ), MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
 ∀ R : Finset ℝ, (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
 ∀ c C : ℕ, 0 < c →
 ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
 NonCollinearFor 5 (T : Set ℝ²) →
 B ⊆ T → B.card ^ 2 ≤ C * T.card →
 K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
 ∀ W : ℝ² → Finset ℝ²,
 (∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
 W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
 line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
 let clash (s : Finset ℝ²) : Prop :=
 ∃ v ∈ T, ∃ x ∈ T, ∃ y ∈ T, s = {v, x, y} ∧
 ∃ p ∈ T \ B, ∃ q ∈ T \ B, v ≠ p ∧ v ≠ q ∧ p ≠ q ∧
 p ∈ line[ℝ, v, x] ∧ q ∈ line[ℝ, v, y] ∧ ¬ Disjoint (W p) (W q)
 c * (((T.powersetCard 3).filter (fun s : Finset ℝ² =>
 ¬ Collinear ℝ (s : Set ℝ²) ∧
 ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
 line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
 (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
 (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
 p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))).filter (fun s => ¬ clash s)).card < T.card ^ 3)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R3.H3 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R3.H3
  convert h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R3_H3_R1
