import Mathlib
/-! # Spherical cap is the only compact constant mean curvature surface bounded by a circle
https://mathoverflow.net/questions/207439

We use the arclength-meridian model of a connected regular surface of revolution in Euclidean three-space, taking the rotation axis as the vertical coordinate axis. The orbit space of such a compact surface is a compact connected one-manifold: locally a transverse meridian gives an open interval at an interior positive-radius orbit and a half interval at a boundary orbit. At a pole the tangent plane is horizontal by rotation invariance, and a local graph over that plane gives a half interval parametrized by distance to the axis. Since there is a boundary orbit, the orbit space is a closed interval. Its two endpoints are exactly the poles and the boundary orbits. The endpoint indexed by `L` is the given circle. The set of positive-radius endpoints indexes the boundary circles, and requiring it to equal `{L}` encodes the single boundary circle, without separately assuming that the initial point is a pole.

Here `u,v` are the tangent components of the unit-speed meridian and `k` is its signed curvature; off the axis the two principal curvatures are `k` and `v/r`. The surface itself is the union of the horizontal circles of radius `r t` at height `z t` (including radius-zero orbits). The conclusion identifies the entire surface, not just its containing plane or sphere. -/
namespace OMA.S_mo_207439
open Set
def revolve (L : ℝ) (r z : ℝ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ t ∈ Icc 0 L, p.1 ^ 2 + p.2.1 ^ 2 = r t ^ 2 ∧ p.2.2 = z t}

theorem main : ∀ (L H : ℝ) (r z u v k : ℝ → ℝ),
    0 < L → (∀ t ∈ Icc 0 L, 0 ≤ r t) →
    {t | (t = 0 ∨ t = L) ∧ 0 < r t} = {L} →
    (∀ t ∈ Ioo 0 L, 0 < r t) →
    (∀ t ∈ Icc 0 L, HasDerivAt r (u t) t ∧ HasDerivAt z (v t) t ∧
      HasDerivAt u (-v t * k t) t ∧ HasDerivAt v (u t * k t) t ∧
      u t ^ 2 + v t ^ 2 = 1) →
    (∀ t ∈ Ioo 0 L, r t * k t + v t = 2 * H * r t) →
    ((H = 0 ∧ revolve L r z = {p | p.2.2 = z L ∧ p.1 ^ 2 + p.2.1 ^ 2 ≤ r L ^ 2}) ∨
     (H ≠ 0 ∧ ∃ c : ℝ, revolve L r z =
       {p | p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - c)^2 = (1/H)^2 ∧ H*(p.2.2-z L) ≤ 0})) := by sorry
end OMA.S_mo_207439
