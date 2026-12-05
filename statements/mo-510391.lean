import Mathlib

/-!
# Optimal subway network (toy model): the small-length regime

Source: https://mathoverflow.net/questions/510391
Credit: Sudharsan Rajendiran

A subway network is a connected union of lines of total length `L` in the plane; its cost is
the expected distance from a standard bivariate normal random point to the closest point of
the network. Among the conjectures the question lists (from simulations and heuristics in
arXiv:1902.08786), the first one is: for very small `L` the optimal network is a single
straight line segment of length `L` centered at the origin. We state this one.

Conventions:
* the plane is `EuclideanSpace ℝ (Fin 2)`; the standard bivariate normal law has density
  `exp (-‖x‖^2 / 2) / (2π)` with respect to Lebesgue measure;
* a network of total length at most `L` is a compact connected set `N` with one-dimensional
  Hausdorff measure at most `L` (allowing `≤ L` instead of `= L` does not change the
  minimisation, since enlarging a network cannot increase its cost);
* by rotational symmetry the centered segment is taken along the first coordinate axis;
* very small `L` is read as: for all `L` in some interval `(0, L₀)` with `L₀ > 0`.
-/

namespace OMA.S_mo_510391

open MeasureTheory

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Standard bivariate normal density. -/
noncomputable def gaussDensity (x : Plane) : ℝ :=
  Real.exp (-(‖x‖ ^ 2) / 2) / (2 * Real.pi)

/-- Expected distance from a standard normal point to the network `N`. -/
noncomputable def cost (N : Set Plane) : ℝ :=
  ∫ x, Metric.infDist x N * gaussDensity x

/-- The segment of length `L` centered at the origin along the first axis. -/
noncomputable def centeredSegment (L : ℝ) : Set Plane :=
  segment ℝ (EuclideanSpace.single (0 : Fin 2) (-(L / 2)))
    (EuclideanSpace.single (0 : Fin 2) (L / 2))

/-- For all sufficiently small `L > 0`, the centered segment of length `L` is an optimal
network among compact connected sets of length at most `L`. -/
theorem main :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, 0 < L → L < L₀ →
      ∀ N : Set Plane, IsCompact N → IsConnected N →
        Measure.hausdorffMeasure 1 N ≤ ENNReal.ofReal L →
          cost (centeredSegment L) ≤ cost N := by
  sorry

end OMA.S_mo_510391
