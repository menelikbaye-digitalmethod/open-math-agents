import Mathlib

/-!
# Finite groups acting on uniquely geodesic spaces

Source: https://mathoverflow.net/questions/249258
Question by Maxime Fortier Bourque, September 7, 2016 (CC BY-SA 3.0).
Formalization credit: @momiji555

The question asks whether a finite group acting by isometries on a proper
uniquely geodesic metric space has a common fixed point. We state this
fixed-point assertion, whose proof or refutation would address the question.

The space is nonempty, as usual in fixed-point questions and as implicit
in the source's choice of a point y in X. ProperSpace is Mathlib's condition
that closed metric balls are compact. The action is an arbitrary group
action; no faithfulness, curvature, or dimension assumption is imposed.

A geodesic from x to y is parametrized by distance on [0, dist x y], so
uniqueness does not distinguish reparametrizations of the same segment.
The degenerate case x = y is the unique map from the singleton interval.
The conclusion requires one point fixed by every group element.
-/

namespace OMA.S_mo_249258

/-- Every pair is joined by exactly one distance-parametrized geodesic. -/
def UniquelyGeodesic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃! γ : Set.Icc (0 : ℝ) (dist x y) → X,
    Isometry γ ∧
      γ ⟨0, le_rfl, dist_nonneg⟩ = x ∧
      γ ⟨dist x y, dist_nonneg, le_rfl⟩ = y

theorem main :
    ∀ (G : Type*) [Group G] [Finite G]
      (X : Type*) [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction G X],
      UniquelyGeodesic X → (∀ g : G, Isometry (fun x : X => g • x)) →
        ∃ x : X, ∀ g : G, g • x = x := by
  sorry

end OMA.S_mo_249258