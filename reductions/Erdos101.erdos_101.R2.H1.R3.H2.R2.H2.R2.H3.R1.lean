import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R2
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R2_H3_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical
open SimpleGraph.TripartiteFromTriangles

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
 12 * A.card ≤ S.card * S.card - S.card) →
 (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
 (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
 (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
 (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)) →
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
 (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R2.H3 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R2.H3
  convert h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R2_H3_R1
