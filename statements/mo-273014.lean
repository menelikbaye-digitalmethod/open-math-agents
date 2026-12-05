import Mathlib
/-! # Almost flat manifold crossing
https://mathoverflow.net/questions/273014

Counterexample in polar boundary coordinates: the Euclidean annulus of radii
1/16 and 1/8 is flat, a circle times an interval, and has intrinsic diameter
at most 2/8 + π/8 < 1 (two radial segments and a shorter outer arc).
By rotations one may start at (1/8,0). Write u = sin(entrance angle from
the inward normal); the inward unit velocity is (-√(1-u²),u). In these
coordinates the flux measure is arclength times du. Thus the interval below
is an open positive-measure set of failures over *every* outer basepoint.
-/
namespace OMA.S_mo_273014
open MeasureTheory
noncomputable def radialSq (u t : ℝ) : ℝ :=
  (1 / 8 - Real.sqrt (1 - u^2) * t)^2 + (u * t)^2

theorem main :
    ∃ I : Set ℝ, I = Set.Ioo (3 / 5 : ℝ) (4 / 5 : ℝ) ∧
      0 < volume I ∧ ∀ u ∈ I, ∃ T : ℝ, 0 < T ∧
        radialSq u T = (1 / 8 : ℝ)^2 ∧
        ∀ t ∈ Set.Ioo 0 T,
          (1 / 16 : ℝ)^2 < radialSq u t ∧ radialSq u t < (1 / 8 : ℝ)^2 := by sorry
end OMA.S_mo_273014
