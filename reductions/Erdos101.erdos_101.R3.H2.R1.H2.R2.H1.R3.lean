import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2
import Mathlib

/-!
# Auxiliary Structural Decomposition (`R3`) for `Erdos101.erdos_101.R3.H2.R1.H2.R2.H1`
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R3

open EuclideanGeometry MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R1 hiding H1 H2 main
open Finset
open scoped BigOperators

/-- First unconditional invariant (`H1`). -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
  (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)

/-- Second unconditional invariant (`H2`). -/
def H2 : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
  ∀ (p₀ v : ℝ²) (t₀ : ℝ), MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
  ∀ R : Finset ℝ, (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d

/-- Target step equipped with `H1` and `H2` (`H3`). -/
def H3 : Prop :=
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
  (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)) →
  (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
  ∀ (p₀ v : ℝ²) (t₀ : ℝ), MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
  ∀ R : Finset ℝ, (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
  ∀ K : ℕ, ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ V B : Finset ℝ²,
  N ≤ V.card → Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
  B.card ^ 2 ≤ K * V.card →
  (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
  (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
  ∀ V0 V1 V2 V3 : Finset ℝ²,
  V0 ⊆ V ∧ V1 ⊆ V ∧ V2 ⊆ V ∧ V3 ⊆ V →
  Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
  Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 →
  ∀ A : Finset (AffineSubspace ℝ ℝ²),
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
  (V0.filter (fun p => p ∈ L)).card = 1 ∧
  (V1.filter (fun p => p ∈ L)).card = 1 ∧
  (V2.filter (fun p => p ∈ L)).card = 1 ∧
  (V3.filter (fun p => p ∈ L)).card = 1) →
  (∀ p ∈ V0, η * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) →
  η * (V.card : ℝ) ^ 2 ≤ (A.card : ℝ) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
  c * (V.card : ℝ) ^ 2 ≤
  (A.filter (fun L => ∀ p ∈ V, p ∈ L → MvPolynomial.eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2.H1 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R3
