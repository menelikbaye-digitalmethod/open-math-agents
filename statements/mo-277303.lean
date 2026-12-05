import Mathlib

/-!
# 0-cells in CW complexes

Source: https://mathoverflow.net/questions/277303 (Izael do Nascimento, 26 July 2017)
Credit: @sobrien032

Question (MathOverflow 277303).

If X is a CW complex, then for each fixed point x, is it possible adapt the cellular decomposution of X such that x be a 0-cell?

Actulally, my real interest: is any point in X nondegenerated?

`main` states the affirmative answer to both questions.

Conventions:
* A CW structure is Mathlib's classical `Topology.CWComplex` on the whole underlying
  Hausdorff space. There are no finiteness, connectedness, or regularity assumptions.
* For each chosen point of the original CW complex, the first conjunct asks for a CW
  structure on the very same topological space in which the point belongs to an open
  cell of dimension zero. The new structure may depend on the chosen point.
* The question's author defines a nondegenerated point in the comments as one whose
  singleton inclusion is a Hurewicz cofibration, meaning it has the homotopy extension
  property for every target space. A map from the singleton times the unit interval
  is represented by a path. The homotopy starts at the given map and restricts
  to the prescribed path along the singleton.
* Both mathematical questions are stated.
-/

namespace OMA.S_mo_277303

open Set Topology Topology.CWComplex

universe u v

/-- The specified CW structure has a zero-dimensional cell containing the point. -/
def HasZeroCell {X : Type u} [TopologicalSpace X]
    (C : CWComplex (univ : Set X)) (x : X) : Prop :=
  letI := C
  ∃ i : cell (univ : Set X) 0, x ∈ openCell 0 i

/-- The singleton inclusion at the point has the Hurewicz homotopy extension property. -/
def NondegeneratePoint {X : Type u} [TopologicalSpace X] (x : X) : Prop :=
  ∀ (Y : Type v) [TopologicalSpace Y] (f : C(X, Y)) (p : C(unitInterval, Y)),
    p 0 = f x → ∃ H : C(X × unitInterval, Y),
      (∀ z : X, H (z, 0) = f z) ∧ (∀ t : unitInterval, H (x, t) = p t)

/-- Every point can be made a vertex and is nondegenerate in the sense of Hurewicz. -/
theorem main : ∀ (X : Type u) [TopologicalSpace X] [T2Space X]
    (_ : CWComplex (univ : Set X)) (x : X),
    (∃ C : CWComplex (univ : Set X), HasZeroCell C x) ∧ NondegeneratePoint.{u,v} x := by
  sorry

end OMA.S_mo_277303
