import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3
import Mathlib

/-!
# Melchior's inequality as a premise (`Erdos101.R3.H2.R1.H2.R3.H2.R3.H3.R1`)

The step concerns a planar set with no five collinear points.

`H1` is the consequence of Melchior's inequality for such sets: with at least five points and no
five on a line, there are at most as many four-point lines as two-point (ordinary) lines. A dense
family of four-point lines therefore comes with at least as many ordinary lines.

`H2` is the step with that inequality available as a premise; the glue discharges it from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R1

open EuclideanGeometry Finset
open scoped BigOperators Classical
open MvPolynomial

/-- Melchior: with no five collinear points, four-point lines are at most as many as two-point
lines. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard

/-- The step with Melchior's inequality as a premise. -/
def H2 : Prop :=
  (∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
  (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card) →
  (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
  ∀ (p₀ v : ℝ²) (t₀ : ℝ),
  MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
  ∀ R : Finset ℝ,
  (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
  ∀ K : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ V B : Finset ℝ²,
  N ≤ V.card → Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
  (5 ≤ (V ∪ B : Finset ℝ²).card → (linesWithPointsFor 4 ((V ∪ B : Finset ℝ²) : Set ℝ²)).ncard ≤
  (linesWithPointsFor 2 ((V ∪ B : Finset ℝ²) : Set ℝ²)).ncard) →
  B.card ^ 2 ≤ K * V.card →
  (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
  (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
  ∀ V0 V1 V2 V3 : Finset ℝ²,
  V0 ⊆ V ∧ V1 ⊆ V ∧ V2 ⊆ V ∧ V3 ⊆ V →
  Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
  Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 →
  η * (V.card : ℝ) ≤ V0.card →
  η * (V.card : ℝ) ≤ V1.card →
  η * (V.card : ℝ) ≤ V2.card →
  η * (V.card : ℝ) ≤ V3.card →
  ∀ A : Finset (AffineSubspace ℝ ℝ²),
  η * (V.card : ℝ) ^ 2 ≤ A.card →
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
  (V0.filter (fun p => p ∈ L)).card = 1 ∧
  (V1.filter (fun p => p ∈ L)).card = 1 ∧
  (V2.filter (fun p => p ∈ L)).card = 1 ∧
  (V3.filter (fun p => p ∈ L)).card = 1) →
  (∀ p ∈ V0, η * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) →
  η ^ 2 * (V.card : ℝ) ^ 3 ≤ ∑ p ∈ V1, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
  η ^ 2 * (V.card : ℝ) ^ 3 ≤ ∑ p ∈ V2, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
  η ^ 2 * (V.card : ℝ) ^ 3 ≤ ∑ p ∈ V3, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
  False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3.H3 := by
  intro h1 h
  intro hq1
  replace h := h hq1
  intro hq2
  replace h := h hq2
  intro K
  replace h := h K
  intro η
  replace h := h η
  intro hq3
  replace h := h hq3
  obtain ⟨N, h⟩ := h
  refine ⟨N, ?_⟩
  intro V B
  replace h := h V B
  intro hq4
  replace h := h hq4
  intro hq5
  replace h := h hq5
  intro hcap
  exact h hcap (fun h5 => h1 (V ∪ B : Finset ℝ²) h5 hcap)

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R1
