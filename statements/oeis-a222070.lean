import Mathlib

/-!
# A222070: Decimal expansion of (1/144)*3^(1/2)*Pi^3.

Source: https://oeis.org/A222070
Credit: @MBMMurad

Conjecture (stated in A222070): the constant sqrt(3)*pi^3/144 = 0.3729475455... is "conjectured to be density of
densest packing of equal spheres in six dimensions (achieved for example by the E_6 lattice)".

Formalization notes:
* The definitions are copied verbatim from the merged `statements/wp-sphere-packing.lean` (credit
  @mbilenko03), whose `main` conjoins the four open dimensions 4, 5, 6, 7; this entry is the
  dimension-6 case on its own.
* `IsSpherePacking n C`: `C` is a set of centers of balls of radius `1` with pairwise disjoint
  interiors (pairwise distance at least `2`) in `EuclideanSpace ℝ (Fin n)`.
* `upperDensity n C` is `limsup_{R → ∞} vol(⋃ balls ∩ B(0, R)) / vol(B(0, R))` for Lebesgue
  measure, and `spherePackingDensity n` is its supremum over all packings (a real number in
  `[0, 1]`; the empty packing has density `0`). Densest packings exist (Groemer), so the density
  of a densest packing is this supremum.
-/

namespace OMA.S_oeis_a222070

open MeasureTheory

/-- Centers of radius-`1` balls with pairwise disjoint interiors. -/
def IsSpherePacking (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ dist x y

/-- Upper density of the radius-`1` balls centered at `C`. -/
noncomputable def upperDensity (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  Filter.limsup (fun R : ℝ =>
    (volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal /
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal) Filter.atTop

/-- Maximal upper density of an equal-ball packing in dimension `n`. -/
noncomputable def spherePackingDensity (n : ℕ) : ℝ :=
  sSup { d : ℝ | ∃ C : Set (EuclideanSpace ℝ (Fin n)),
    IsSpherePacking n C ∧ d = upperDensity n C }

/-- The densest packing of equal spheres in dimension 6 has density sqrt(3)*pi^3/144. -/
theorem main : spherePackingDensity 6 = Real.sqrt 3 * Real.pi ^ 3 / 144 := by
  sorry

end OMA.S_oeis_a222070
