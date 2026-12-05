import Mathlib

/-!
# The completed braid spaces are CAT(0)

Source: https://arxiv.org/abs/2610.27437 (Conjecture 0.1)

The braid space with n strings is the completion of the simply connected
cover of the space of n ordered distinct points in the complex plane, with
the lifted Euclidean length metric. CAT(0) is stated in the equivalent
midpoint form for complete metric spaces.
-/

namespace OMA.S_arxiv_2610_27437

/-- The complement of the collision diagonals in complex Euclidean space. -/
abbrev Configuration (n : ℕ) :=
  {x : EuclideanSpace ℂ (Fin n) | Function.Injective (fun i : Fin n => x i)}

/-- A locally isometric covering is given its intrinsic length metric. -/
def HasLengthMetric (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, edist x y =
    ⨅ p : Path x y, eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => p t) Set.univ

/-- The midpoint form of the CAT(0) condition in a complete space. -/
def HasNonpositiveCurvature (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X, dist x m = dist x y / 2 ∧ dist y m = dist x y / 2 ∧
    ∀ z : X, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∀ (X : Type) [MetricSpace X] [SimplyConnectedSpace X],
      ∀ p : X → Configuration n, Function.Surjective p → IsCoveringMap p →
        (∀ x : X, ∃ ε : ℝ, 0 < ε ∧
          ∀ y ∈ Metric.ball x ε, ∀ z ∈ Metric.ball x ε, dist (p y) (p z) = dist y z) →
        HasLengthMetric X → HasNonpositiveCurvature (UniformSpace.Completion X) := by
  sorry

end OMA.S_arxiv_2610_27437
