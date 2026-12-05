import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2
import Mathlib

/-!
# Auxiliary Structural Decomposition (`R2`) for `Erdos101.erdos_101.R1.H1.R1.H1.R2.H2`
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical
open Finset

/-- First unconditional invariant (`H1`). -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * A.card ≤ S.card * S.card - S.card

/-- Second unconditional invariant (`H2`). -/
def H2 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
    (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)

/-- Target step equipped with `H1` and `H2` (`H3`). -/
def H3 : Prop :=
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * A.card ≤ S.card * S.card - S.card) →
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
    (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)) →
  ∀ s C : ℕ, 0 < s → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ n : ℕ, N ≤ n → ∀ T V B : Finset ℝ², T.card ≤ n → B ⊆ V → V ⊆ T →
  NonCollinearFor 5 (T : Set ℝ²) → B.card ^ 2 ≤ C * n →
  ∀ (W : ℝ² → Finset ℝ²) (χ : ℝ² → Fin 4 × Fin 4)
  (G : Finset (AffineSubspace ℝ ℝ²)), n ^ 2 ≤ s * G.card →
  (∀ p ∈ T, p ∉ B → W p ⊆ B ∧ (W p).card = 4 ∧
  ∃ a ∈ W p, ∃ b ∈ W p, ∃ c' ∈ W p, ∃ e ∈ W p,
  a ≠ b ∧ c' ≠ e ∧ line[ℝ,a,b] ≠ line[ℝ,c',e] ∧
  p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c',e]) →
  (∀ L ∈ G, 3 ≤ (V.filter (fun p => p ∈ L)).card) →
  (∀ L ∈ G, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
  (∀ p ∈ T, p ∈ L → p ∉ B) ∧
  (∀ p ∈ T, p ∈ L → ∀ q ∈ T, q ∈ L → p ≠ q →
  ∀ a ∈ W p, ∀ b ∈ W p, ∀ z ∈ W q, z ∉ line[ℝ,a,b]) ∧
  ∃ pts : Fin 4 ↪ ℝ², ∀ i, pts i ∈ T ∧ pts i ∈ L ∧
  ∀ j : Fin 4, ∃ a ∈ W (pts i), χ a = (i,j)) →
  ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
  c * (n : ℝ) ≤ (V.filter (fun p => eval (fun i => p i) P = 0)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2.H2 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2
