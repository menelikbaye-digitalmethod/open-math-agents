import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R2_H3_R1
import Mathlib

/-!
# Reduction of step `Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R2.H3.R1.H2`: bounded versus large regime of the parameter `η`

The target is step `H2` of reduction `Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R2.H3.R1`. It is a statement `… → ∀ η, <premises> → ∃ <constants>, <body>`
with an existential constant block chosen as a function of the parameter `η`.

This reduction splits the target along the parameter `η`:

* `H1` — **bounded regime** `η ≤ 1`: the statement under the additional hypothesis that the
  parameter is bounded by `1`. Being a bounded regime, its quantitative content is the one usually
  proved by compactness/continuity arguments, and the constants are allowed to depend on `η`.
* `H2` — **large regime** `1 ≤ η`: the statement for parameters at least `1`, i.e. the
  asymptotic regime where the constants have to be produced by the actual argument.

`main` proves the target by a case distinction on `η ≤ 1`; in each case the corresponding
hypothesis supplies the existential constants for that particular `η`, so no uniformity across
the two regimes is needed.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R2_H3_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical
open Finset
open scoped BigOperators

/-- The bounded regime `η ≤ 1`. -/
def H1 : Prop :=
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * A.card ≤ S.card * S.card - S.card) →
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
    (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)) →
  ∀ η : ℝ, 0 < η →
  η ≤ 1 →
  ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
  W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
  Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
  Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
  NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
  η * S.card ≤ W0.card → η * S.card ≤ W1.card →
  η * S.card ≤ W2.card → η * S.card ≤ W3.card →
  ∀ B' : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B'.card →
  (∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
  (W0.filter (fun p => p ∈ L)).card = 1 ∧
  (W1.filter (fun p => p ∈ L)).card = 1 ∧
  (W2.filter (fun p => p ∈ L)).card = 1 ∧
  (W3.filter (fun p => p ∈ L)).card = 1) →
  (∀ L ∈ B', ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
  c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

/-- The large regime `1 ≤ η`. -/
def H2 : Prop :=
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * A.card ≤ S.card * S.card - S.card) →
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
    (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)) →
  ∀ η : ℝ, 0 < η →
  1 ≤ η →
  ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
  W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
  Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
  Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
  NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
  η * S.card ≤ W0.card → η * S.card ≤ W1.card →
  η * S.card ≤ W2.card → η * S.card ≤ W3.card →
  ∀ B' : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B'.card →
  (∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
  (W0.filter (fun p => p ∈ L)).card = 1 ∧
  (W1.filter (fun p => p ∈ L)).card = 1 ∧
  (W2.filter (fun p => p ∈ L)).card = 1 ∧
  (W3.filter (fun p => p ∈ L)).card = 1) →
  (∀ L ∈ B', ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
  c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R2_H3_R1.H2 := by
  intro h1 h2
  intro hp0 hp1 η hp3
  by_cases hcase : η ≤ 1
  · exact h1 hp0 hp1 η hp3 hcase
  · exact h2 hp0 hp1 η hp3 (le_of_lt (not_le.mp hcase))

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R2_H3_R1_H2_R1
