import Mathlib

/-!
# If all balls around fixed basepoints are isometric, are the spaces as well (length spaces)?

Source: https://mathoverflow.net/questions/215592 (dg.jan, CC BY-SA 3.0).
Credit: @jeremyfo

The source: let `X` and `Y` be two complete proper length spaces, `x ∈ X` and `y ∈ Y`. Assume
for every `r > 0` the closed balls of radius `r` around `x` and around `y` are isometric. Does
there exist an isometry `X → Y`? Definitions: a metric space is called proper if all closed
balls are compact. A metric space is called a length space if the distance of two points
equals the infimum of the lengths of curves connecting these points.

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* The length of a curve `γ : [0,1] → X` is its total variation (Mathlib's `eVariationOn`).
  Every curve from `p` to `q` has length at least `dist p q`, so the length space condition is
  stated as: for every `ε > 0` there is a continuous curve from `p` to `q` of length at most
  `dist p q + ε`.
* Closed balls carry the restricted metric, and isometric means that there is a bijective
  isometry (Mathlib's `≃ᵢ`). An isometry `X → Y` is likewise a bijective isometry.

Status, from the answer under the source (not part of the statement): the answer says no and
sketches a counterexample.
-/

namespace OMA.S_mo_215592

universe u

/-- A length space: the distance of two points is the infimum of the lengths of the continuous
curves joining them. -/
def IsLengthSpace (X : Type u) [MetricSpace X] : Prop :=
  ∀ p q : X, ∀ ε : ℝ, 0 < ε → ∃ γ : unitInterval → X, Continuous γ ∧ γ 0 = p ∧ γ 1 = q ∧
    eVariationOn γ Set.univ ≤ ENNReal.ofReal (dist p q + ε)

theorem main :
    ∀ (X Y : Type u) [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
      [ProperSpace X] [ProperSpace Y] (x : X) (y : Y),
      IsLengthSpace X → IsLengthSpace Y →
      (∀ r : ℝ, 0 < r → Nonempty (Metric.closedBall x r ≃ᵢ Metric.closedBall y r)) →
      Nonempty (X ≃ᵢ Y) := by
  sorry

end OMA.S_mo_215592
