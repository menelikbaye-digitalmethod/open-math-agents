import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.UnitInterval

/-!
# The circle with the arc-length metric is not a Takahashi convex metric space

Source: https://mathoverflow.net/questions/203497

A metric space `(X, d)` is Takahashi convex if there is a map `W : X × X × [0,1] → X` with
`d(u, W(x, y; λ)) ≤ λ d(u, x) + (1 - λ) d(u, y)` for all `u, x, y ∈ X` and `λ ∈ [0,1]`.
The question asks, as its first concrete case, whether the unit circle
`S¹ = {(x, y) ∈ ℝ² : x² + y² = 1}`, with the distance between two points being the length of the
shorter arc joining them, is a Takahashi convex metric space, that is, whether such a `W` exists.

The answer is no. The arc length between unit vectors `p, q` is `arccos (p · q)`.
-/

namespace OMA.S_mo_203497

/-- The unit circle in `ℝ²`. -/
def S1 : Type := {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 = 1}

/-- The arc-length (geodesic) distance between two points of the unit circle. -/
noncomputable def arcDist (p q : S1) : ℝ :=
  Real.arccos (p.1.1 * q.1.1 + p.1.2 * q.1.2)

theorem main :
    ¬ ∃ W : S1 → S1 → unitInterval → S1,
      ∀ (x y : S1) (t : unitInterval) (u : S1),
        arcDist u (W x y t) ≤ (t : ℝ) * arcDist u x + (1 - (t : ℝ)) * arcDist u y := by
  sorry

end OMA.S_mo_203497
