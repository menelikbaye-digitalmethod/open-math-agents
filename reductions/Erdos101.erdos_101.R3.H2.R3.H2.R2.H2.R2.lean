import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2
import Mathlib

/-!
# Auxiliary Structural Decomposition (`R2`) for `Erdos101.erdos_101.R3.H2.R3.H2.R2.H2`
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R2

open EuclideanGeometry
open scoped Classical
open Finset
open MvPolynomial
open scoped BigOperators

/-- First unconditional invariant (`H1`). -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  12 * A.card ≤ S.card * S.card - S.card

/-- Second unconditional invariant (`H2`). -/
def H2 : Prop :=
  ∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
  (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card

/-- Target step equipped with `H1` and `H2` (`H3`). -/
def H3 : Prop :=
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  12 * A.card ≤ S.card * S.card - S.card) →
  (∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
  (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card) →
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
  p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))).filter (fun s => ¬ clash s)).card < T.card ^ 3

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2.H2 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R2
