import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1
import Mathlib

/-!
# Auxiliary Structural Decomposition (`R2`) for `Erdos101.erdos_101.R3.H2.R1.H2.R1.H2`
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2

open EuclideanGeometry
open scoped Classical
open Erdos101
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
  (
    ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
       ∀ V B : Finset ℝ², N ≤ V.card → Disjoint V B →
       NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) → B.card^2 ≤ K*V.card →
       ∀ (χ : ℝ² → Fin 4 × Fin 4) (U : Fin 4 → Finset ℝ²),
       (∀ i, U i ⊆ V) → (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
       (∀ i, ∀ p ∈ U i, ∃ w : Fin 4 → ℝ²,
         (∀ j, w j ∈ B ∧ χ (w j) = (i,j)) ∧
         line[ℝ,w 0,w 1] ≠ line[ℝ,w 2,w 3] ∧ p ∈ line[ℝ,w 0,w 1] ∧ p ∈ line[ℝ,w 2,w 3]) →
       ∀ G : Finset (AffineSubspace ℝ ℝ²),
       (∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ ∀ i, ∃ p ∈ U i, p ∈ L) →
       (G.card : ℝ) < ε * (V.card : ℝ)^2
  )

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2
