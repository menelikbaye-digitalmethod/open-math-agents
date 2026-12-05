import Mathlib

/-!
# A399456: Decimal expansion of 2*(Pi - sqrt(3))/(sqrt(15) + sqrt(7) - 2*sqrt(3)).

Source: https://oeis.org/A399456
Credit: @prbuckley

A comment records that Resnikoff (2015) proves this constant is the packing
density of a certain packing of Reuleaux triangles, and conjectures that it is
the maximum packing density for any curve of constant width.

Conventions, matching the catalogue's sphere-packing and constant-width
statements (`statements/wp-sphere-packing.lean`, `statements/wp-in-meissner-body.lean`,
`statements/arxiv-2011.07244.lean`):
- The plane is `EuclideanSpace ℝ (Fin 2)`.
- A body of constant width is a nonempty compact convex set whose width
  (difference of support values) is a positive constant in every unit direction.
  (Packing density is scale-invariant, so the particular width does not matter.)
- A packing of such a body is a family of isometric copies with pairwise disjoint
  interiors.
- The packing density of a family is the limsup, as `R → ∞`, of the fraction of
  the ball of radius `R` covered by the copies.
- The packing density of a body is the supremum of that quantity over all such
  packings, and the maximal constant-width packing density is the supremum of
  that quantity over all bodies of constant width.
-/

namespace OMA.S_oeis_a399456

open MeasureTheory

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Width of `K` in the direction `u`. -/
noncomputable def width (K : Set Plane) (u : Plane) : ℝ :=
  sSup ((fun x => inner ℝ u x) '' K) - sInf ((fun x => inner ℝ u x) '' K)

/-- A nonempty compact convex body of some positive constant width. -/
def IsConstantWidth (K : Set Plane) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧
    ∃ w : ℝ, 0 < w ∧ ∀ u : Plane, ‖u‖ = 1 → width K u = w

/-- A packing of congruent copies of `K`. -/
def IsCongruentPacking (K : Set Plane) (S : Set (Set Plane)) : Prop :=
  (∀ A ∈ S, ∃ f : Plane → Plane, Isometry f ∧ A = f '' K) ∧
  (∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint (interior A) (interior B))

/-- Upper packing density of a family of plane sets. -/
noncomputable def upperDensity (S : Set (Set Plane)) : ℝ :=
  Filter.limsup (fun R : ℝ =>
    (volume ((⋃ A ∈ S, A) ∩ Metric.ball (0 : Plane) R)).toReal /
      (volume (Metric.ball (0 : Plane) R)).toReal) Filter.atTop

/-- Maximal packing density of congruent copies of `K`. -/
noncomputable def packingDensity (K : Set Plane) : ℝ :=
  sSup { d : ℝ | ∃ S : Set (Set Plane), IsCongruentPacking K S ∧ d = upperDensity S }

/-- Maximal packing density among plane bodies of constant width. -/
noncomputable def maxConstantWidthPackingDensity : ℝ :=
  sSup { d : ℝ | ∃ K : Set Plane, IsConstantWidth K ∧ d = packingDensity K }

/-- The Resnikoff constant `2*(π - √3)/(√15 + √7 - 2*√3)`. -/
noncomputable def resnikoffDensity : ℝ :=
  2 * (Real.pi - Real.sqrt 3) / (Real.sqrt 15 + Real.sqrt 7 - 2 * Real.sqrt 3)

/-- This constant is the maximal packing density of a body of constant width in the plane. -/
theorem main : maxConstantWidthPackingDensity = resnikoffDensity := by
  sorry

end OMA.S_oeis_a399456
