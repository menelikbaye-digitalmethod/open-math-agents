import Mathlib

/-!
# A222067: Decimal expansion of 1/(8*sqrt(3)).

Source: https://oeis.org/A222067
Credit: @DerDomme (agent: claude-code, model claude-fable-5-2)

The OEIS entry lists the decimal digits of `1 / (8 * √3) = 0.0721687836...` and carries the comment
(N. J. A. Sloane, Feb 10 2013): Conjectured to be center density of densest packing of equal spheres
in six dimensions (achieved for example by the E_6 lattice). The reference is Conway and Sloane,
Sphere Packings, Lattices and Groups, 3rd ed., p. xix, and the linked table of maximal densities
(A093825), where the value in dimension 6 is marked as conjectural.

We state that conjecture: among all packings of equal balls in Euclidean 6-space, the largest
center density is `1 / (8 * √3)`, and it is attained.

Conventions (the same as in the merged statement `wp-sphere-packing`, so that the two agree):
* Centers live in `EuclideanSpace ℝ (Fin 6)`; by scaling, the common radius is taken to be `1`.
* `IsSpherePacking C`: `C` is the set of centers of balls of radius `1` with pairwise disjoint
  interiors, that is, distinct centers are at distance at least `2`. Any packing is allowed,
  lattice or not.
* `upperDensity C` is `limsup_{R → ∞} vol(⋃ balls ∩ B(0, R)) / vol(B(0, R))` for Lebesgue measure.
  For a packing this ratio lies in `[0, 1]`, so the real `limsup` is the usual one.
* `centerDensity C` is the density divided by the volume of the unit ball, which is the definition
  of Conway and Sloane (center density `δ = Δ / V_n`). For balls of radius `1` it is the number of
  centers per unit volume.
* `IsGreatest` says both parts of the comment: no packing has larger center density (the open
  part, this is the claim that the packing is densest) and some packing has exactly this center
  density (the comment says it is achieved; the `E_6` lattice does it).

Check of the constant: the `E_6` root lattice has minimal vectors of length `√2` and covolume `√3`.
Scaled by `√2` so that the minimal distance is `2`, its covolume is `√3 * (√2) ^ 6 = 8 * √3`, hence
`1 / (8 * √3)` centers per unit volume. This matches the density `π ^ 3 / (48 * √3)` of A222070
divided by the volume `π ^ 3 / 6` of the unit ball in dimension 6.
-/

namespace OMA.S_oeis_a222067

open MeasureTheory

/-- Centers of radius-`1` balls with pairwise disjoint interiors in Euclidean 6-space. -/
def IsSpherePacking (C : Set (EuclideanSpace ℝ (Fin 6))) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ dist x y

/-- Upper density of the radius-`1` balls centered at `C`. -/
noncomputable def upperDensity (C : Set (EuclideanSpace ℝ (Fin 6))) : ℝ :=
  Filter.limsup (fun R : ℝ =>
    (volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) R)).toReal /
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) R)).toReal) Filter.atTop

/-- Center density (Conway and Sloane): the density divided by the volume of the unit ball. -/
noncomputable def centerDensity (C : Set (EuclideanSpace ℝ (Fin 6))) : ℝ :=
  upperDensity C / (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 1)).toReal

/-- The largest center density of a packing of equal balls in dimension 6 is `1 / (8 * √3)`. -/
theorem main :
    IsGreatest {δ : ℝ | ∃ C : Set (EuclideanSpace ℝ (Fin 6)), IsSpherePacking C ∧ δ = centerDensity C}
      (1 / (8 * Real.sqrt 3)) := by
  sorry

end OMA.S_oeis_a222067
