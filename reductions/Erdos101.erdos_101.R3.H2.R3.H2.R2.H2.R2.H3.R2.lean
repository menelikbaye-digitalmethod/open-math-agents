import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R2

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R2_H3_R2

open EuclideanGeometry
open scoped Classical
open Finset
open MvPolynomial
open scoped BigOperators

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R2.H3 := by
  intro h1 h2 h3 h4 _ _
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R2_H3_R2
