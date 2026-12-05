import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.UnitDistance.Basic
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Minimal algebraic degree of symmetric unit distance embedding of Heawood graph

Source: https://mathoverflow.net/questions/244604 (Moritz Firsching)
Credit: @max-x-x

The question asks whether the degree-21 bound for a faithful symmetric unit-distance
drawing can be improved. The degree is the maximum of the individual coordinate
degrees over ℚ. A drawing may have edge crossings, but its vertices cannot lie in
the interiors of edges.
-/

namespace OMA.S_mo_244604

/-- The cycle-and-chords numbering used by `Counterexamples.HeawoodUnitDistance`. -/
def heawoodGraph : SimpleGraph (Fin 14) :=
  SimpleGraph.cycleGraph 14 ⊔ SimpleGraph.fromEdgeSet
    (Set.range fun u : {v : Fin 14 // Even v.val} ↦ s(u.val, u.val + 5))

abbrev Plane := EuclideanSpace ℝ (Fin 2)

abbrev Drawing := heawoodGraph.UnitDistEmbedding Plane

def AvoidsEdgeInteriors (drawing : Drawing) : Prop :=
  ∀ u v, heawoodGraph.Adj u v → ∀ w,
    drawing.p w ∉ openSegment ℝ (drawing.p u) (drawing.p v)

def IsFaithful (drawing : Drawing) : Prop :=
  ∀ u v, dist (drawing.p u) (drawing.p v) = 1 → heawoodGraph.Adj u v

def RealizesSymmetry (drawing : Drawing) : Prop :=
  ∃ (symmetry : heawoodGraph ≃g heawoodGraph) (isometry : Plane ≃ᵢ Plane),
    (∃ v, symmetry v ≠ v) ∧ ∀ v, isometry (drawing.p v) = drawing.p (symmetry v)

def AlgebraicDegreeAtMost (drawing : Drawing) (degree : ℕ) : Prop :=
  ∀ (v : Fin 14) (i : Fin 2), IsAlgebraic ℚ (drawing.p v i) ∧
    (minpoly ℚ (drawing.p v i)).natDegree ≤ degree

theorem main : ∃ (drawing : Drawing) (degree : ℕ), degree < 21 ∧
    AvoidsEdgeInteriors drawing ∧ IsFaithful drawing ∧ RealizesSymmetry drawing ∧
      AlgebraicDegreeAtMost drawing degree := by
  sorry

end OMA.S_mo_244604

