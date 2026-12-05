import Mathlib

/-!
# Components of the complement of a finite union of open disks on the 2-sphere

Source: https://mathoverflow.net/questions/430056
Credit: Sudharsan Rajendiran

Question (MathOverflow 430056): let X be a topological 2-sphere and D₁, ..., Dₙ ⊆ X closed
topological disks, and let U be the union of their interiors. The asker states that the
following should be equivalent and asks for a rigorous proof:
(a) x and y lie in the same connected component of the complement of U;
(b) U contains no Jordan curve separating x and y.
We state this equivalence.

Formalization conventions:
* X is the unit sphere in Euclidean 3-space (any topological 2-sphere is homeomorphic to it).
* A closed topological disk is the image of a continuous injective map from the closed unit
  disk of the Euclidean plane (such a map is an embedding, the domain being compact).
* A Jordan curve is the image of a continuous injective map from `Circle`.
* A curve C separates x and y if neither lies on C and they lie in different connected
  components of the complement of C.
* Interiors are taken in X; (a) only makes sense for x, y outside U, which we assume.
-/

namespace OMA.S_mo_430056

/-- The 2-sphere, as the unit sphere of Euclidean 3-space. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The closed unit disk of the Euclidean plane. -/
abbrev Disk : Type := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- `D` is a closed topological disk in the sphere. -/
def IsClosedDisk (D : Set S2) : Prop :=
  ∃ f : Disk → S2, Continuous f ∧ Function.Injective f ∧ Set.range f = D

/-- `C` is a Jordan curve in the sphere. -/
def IsJordanCurve (C : Set S2) : Prop :=
  ∃ γ : Circle → S2, Continuous γ ∧ Function.Injective γ ∧ Set.range γ = C

/-- The set `C` separates the points `x` and `y`. -/
def Separates (C : Set S2) (x y : S2) : Prop :=
  x ∉ C ∧ y ∉ C ∧ connectedComponentIn Cᶜ x ≠ connectedComponentIn Cᶜ y

theorem main :
    ∀ (n : ℕ) (D : Fin n → Set S2), (∀ i, IsClosedDisk (D i)) →
      ∀ x y : S2, x ∉ (⋃ i, interior (D i)) → y ∉ (⋃ i, interior (D i)) →
        (connectedComponentIn (⋃ i, interior (D i))ᶜ x =
            connectedComponentIn (⋃ i, interior (D i))ᶜ y ↔
          ¬ ∃ C : Set S2, IsJordanCurve C ∧ C ⊆ (⋃ i, interior (D i)) ∧ Separates C x y) := by
  sorry

end OMA.S_mo_430056
