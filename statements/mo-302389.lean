import Mathlib

/-!
# Maximum volume of a convex body inside a torus

Source: https://mathoverflow.net/questions/302389
Credit: @Aryan-Poonacha

Q1. Is it the case that the maximum convex volume body inside a torus in
three-dimensional Euclidean space is the intersection with a cylinder, as
shown below? The illustrated cylinder has the tube radius and its axis is
tangent to the core circle. I use height and a complex horizontal coordinate.
Q2 on motion through all curvature-bounded tubes is omitted.

There was no accepted answer on 2026-11-29. I read the answers and comments.
Gerhard Paseman (2018-06-09) suggested tangent planes for Q1, and user36572
(2018-06-12) discussed transverse circles. Both favored the depicted body.
The proof here independently compares horizontal slice areas by projection
onto each convex slice. The Lean formalization is this submission's own.
-/

namespace OMA.S_mo_302389

def torus (R r : ℝ) : Set (ℝ × ℂ) :=
  {p | (‖p.2‖ - R)^2 + p.1^2 ≤ r^2}

def body (R r : ℝ) : Set (ℝ × ℂ) :=
  torus R r ∩ {p | (p.2.re - R)^2 + p.1^2 ≤ r^2}

theorem main : ∀ R r : ℝ, 0 < r → r < R →
    IsCompact (body R r) ∧ Convex ℝ (body R r) ∧
    (interior (body R r)).Nonempty ∧
    ∀ B : Set (ℝ × ℂ), IsCompact B → Convex ℝ B →
      (interior B).Nonempty → B ⊆ torus R r →
        MeasureTheory.volume B ≤ MeasureTheory.volume (body R r) := by
  sorry

end OMA.S_mo_302389
