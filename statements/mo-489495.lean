import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Path

/-!
# Exponential divergence of geodesics in Gromov hyperbolic spaces

Source: https://mathoverflow.net/questions/489495

A geodesic metric space has constant-speed geodesic segments between every two
points. Gromov hyperbolicity is expressed by the Gromov product inequality with
one uniform constant for all basepoints. Rays are isometries from the
nonnegative real half-line with a common initial point.

The divergence at a radius is the infimum of the metric lengths of continuous
paths outside the open ball. Taking the infimum also covers spaces where the
shortest detour is not attained. An infinite value means there is no rectifiable
detour. The doubling condition requires the strict comparison whenever the
outer detour length is finite. An infinite outer detour length already rules out
an outer detour of any finite length, including when the inner length is infinite.
-/

namespace OMA.S_mo_489495

open Set
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X]

/-- Constant-speed segments are parametrized by the unit interval. -/
def HasGeodesicSegments (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ p : Path x y, ∀ u v : unitInterval,
    dist (p u) (p v) = dist x y * dist u v

/-- The Gromov product of two points at a basepoint. -/
noncomputable def gromovProduct (o x y : X) : ℝ :=
  (dist o x + dist o y - dist x y) / 2

/-- The uniform Gromov product inequality. -/
def IsHyperbolic (X : Type*) [MetricSpace X] : Prop :=
  ∃ δ : ℝ, 0 ≤ δ ∧ ∀ o x y z : X,
    min (gromovProduct o x y) (gromovProduct o y z) ≤ gromovProduct o x z + δ

/-- The length of a path, possibly infinite. -/
noncomputable def pathLength {x y : X} (p : Path x y) : ℝ≥0∞ :=
  eVariationOn (p.extend : ℝ → X) (Icc 0 1)

/-- The infimal length of a detour outside the open ball of radius `r` at `o`. -/
noncomputable def detour (o : X) (r : ℝ) (x y : X) : ℝ≥0∞ :=
  ⨅ (p : Path x y) (_ : ∀ u : unitInterval, r ≤ dist o (p u)), pathLength p

/-- Strong exponential divergence with constants uniform over all pairs of rays. -/
theorem main :
    ∀ (X : Type*) [MetricSpace X], HasGeodesicSegments X → IsHyperbolic X →
    ∃ T A : ℝ≥0, ∀ (γ η : ℝ≥0 → X), Isometry γ → Isometry η → γ 0 = η 0 →
    ∀ r t : ℝ≥0, 0 < r → T < t → (A : ℝ) < dist (γ r) (η r) →
      detour (γ 0) (↑(r + t)) (γ (r + t)) (η (r + t)) = ⊤ ∨
      2 * detour (γ 0) r (γ r) (η r) <
        detour (γ 0) (↑(r + t)) (γ (r + t)) (η (r + t)) := by sorry

end OMA.S_mo_489495
