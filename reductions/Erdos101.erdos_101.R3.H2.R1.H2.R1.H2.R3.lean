import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1
import Mathlib

/-!
# Auxiliary Structural Decomposition (`R3`) for `Erdos101.erdos_101.R3.H2.R1.H2.R1.H2`
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3

open EuclideanGeometry
open scoped Classical
open Erdos101
open Finset
open MvPolynomial
open scoped BigOperators

/-- First unconditional invariant (`H1`). -/
def H1 : Prop :=
  ∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
  (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card

/-- Second unconditional invariant (`H2`). -/
def H2 : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
  ∀ (p₀ v : ℝ²) (t₀ : ℝ), MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
  ∀ R : Finset ℝ, (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d

/-- Target step equipped with `H1` and `H2` (`H3`). -/
def H3 : Prop :=
  (∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
  (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card) →
  (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
  ∀ (p₀ v : ℝ²) (t₀ : ℝ), MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
  ∀ R : Finset ℝ, (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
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

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3
