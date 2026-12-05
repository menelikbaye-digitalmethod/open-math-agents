import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R2

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R2_H3_R2

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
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
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ T₁ : Finset (S × S × S), ExplicitDisjoint T₁ → (η₀ / 54) * (S.card : ℝ) ^ 2 ≤ T₁.card →
  (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
  (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
  line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  (∃ c : S → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
  (∀ e ∈ T₁,
  (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
  (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
  (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card) →
  ∀ a b d : S → S → ℝˣ,
  (∀ e ∈ T₁, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
  (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
  d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
  ∃ T : Finset (S × S × S), T ⊆ T₁ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
  ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
  (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R2.H3 := by
  intro h1 h2 h3 h4 _ _
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R2_H3_R2
