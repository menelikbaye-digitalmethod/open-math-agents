import Mathlib.Data.Real.Basic

/-!
# Geometry of the metric cone

Source: https://mathoverflow.net/questions/162901 (asked in April 2014).
Credit: @yhay81

Two metrics `d` and `d₀` on a set `X` are called related if there are constants `0 < α ≤ β`
with `α (d₀(x,y) + d₀(y,z) - d₀(x,z)) ≤ d(x,y) + d(y,z) - d(x,z) ≤ β (d₀(x,y) + d₀(y,z) - d₀(x,z))`
for all `x, y, z`. The question states, as "a simple and key remark", the

Proposition. Two related metrics are bi-lipschitz and have exactly the same geodesics,

where having the same geodesics means that `d(x,y) + d(y,z) - d(x,z) = 0` if and only if
`d₀(x,y) + d₀(y,z) - d₀(x,z) = 0`.

Stated here: that Proposition, with explicit constants: if `d` and `d₀` are related with
constants `α, β`, then `α d₀(x,y) ≤ d(x,y) ≤ β d₀(x,y)` for all `x, y`, and the two metrics have
the same geodesics. Metrics are real-valued functions satisfying the usual axioms.

Not stated here: the question itself, a description of all metrics on `ℝ³` related to the
`ℓ∞` metric.
-/

namespace OMA.S_mo_162901

/-- `d` is a metric on `X`. -/
def IsMetric {X : Type} (d : X → X → ℝ) : Prop :=
  (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧ ∀ x y z, d x z ≤ d x y + d y z

/-- The defect of the triangle inequality for `x, y, z`. -/
def defect {X : Type} (d : X → X → ℝ) (x y z : X) : ℝ :=
  d x y + d y z - d x z

/-- `d` and `d₀` are related with constants `α, β`. -/
def Related {X : Type} (d d₀ : X → X → ℝ) (α β : ℝ) : Prop :=
  0 < α ∧ α ≤ β ∧ ∀ x y z, α * defect d₀ x y z ≤ defect d x y z ∧ defect d x y z ≤ β * defect d₀ x y z

/-- Related metrics are bi-Lipschitz (with constants `α, β`) and have the same geodesics. -/
theorem main :
    ∀ (X : Type) (d d₀ : X → X → ℝ) (α β : ℝ), IsMetric d → IsMetric d₀ → Related d d₀ α β →
      (∀ x y, α * d₀ x y ≤ d x y ∧ d x y ≤ β * d₀ x y) ∧
        ∀ x y z, defect d x y z = 0 ↔ defect d₀ x y z = 0 := by
  sorry

end OMA.S_mo_162901
