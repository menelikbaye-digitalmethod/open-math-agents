import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Is there a universal bound on the sides of a face of a roundest polyhedron?

Source: Robin Saunders, https://mathoverflow.net/questions/421549 (CC BY-SA 4.0).
A convex polyhedron is the full-dimensional convex hull of finitely many points. Its faces are supporting-plane sections of the indicated affine dimension. Surface area is two-dimensional Hausdorff measure, whose normalization cancels in the comparison. Compare volume at equal area and equal facet count.
-/

namespace OMA.S_mo_421549

open MeasureTheory
abbrev E := EuclideanSpace ℝ (Fin 3)

def polyhedron (P : Set E) : Prop :=
  (interior P).Nonempty ∧ ∃ s : Finset E, convexHull ℝ (s : Set E) = P

def faces (P : Set E) (d : ℕ) : Set (Set E) :=
  {F | F.Nonempty ∧ Module.finrank ℝ (affineSpan ℝ F).direction = d ∧
    ∃ (L : E →ₗ[ℝ] ℝ) (b : ℝ), L ≠ 0 ∧ (∀ x ∈ P, L x ≤ b) ∧
      F = {x | x ∈ P ∧ L x = b}}

noncomputable def area (P : Set E) := Measure.hausdorffMeasure 2 (frontier P)

def optimal (P : Set E) : Prop :=
  polyhedron P ∧ ∀ Q, polyhedron Q → (faces Q 2).ncard = (faces P 2).ncard →
    area Q = area P → volume Q ≤ volume P

theorem main : ∃ B : ℕ, ∀ P : Set E, optimal P → ∀ F ∈ faces P 2,
    {e | e ∈ faces P 1 ∧ e ⊆ F}.ncard ≤ B := by
  sorry

end OMA.S_mo_421549
