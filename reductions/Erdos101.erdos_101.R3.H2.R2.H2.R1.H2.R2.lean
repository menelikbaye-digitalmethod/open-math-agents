import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1
import Mathlib

/-!
# Auxiliary Structural Decomposition (`R2`) for `Erdos101.erdos_101.R3.H2.R2.H2.R1.H2`
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2

open EuclideanGeometry SimpleGraph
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
    ∀ s C : ℕ, 0 < s → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
      (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
          a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
          p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
      (∀ G ⊆ B,
        let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
          a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
          p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])
        (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ,a,b] = L) →
        T.card ^ 2 ≤ s * U.card ^ 2) →
      ∃ (G : SimpleGraph T) (D : Finset (Finset T)),
        (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), ∃ A ∈ D,
          A ∈ G.cliqueFinset 3 ∧ ∀ p ∈ A, (p : ℝ²) ∈ L) ∧
        D.card ≤ (linesWithPointsFor 4 (T : Set ℝ²)).ncard ∧
        (((G.cliqueFinset 3 \ D).card : ℝ) < η * (T.card : ℝ)^3)
  )

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2
