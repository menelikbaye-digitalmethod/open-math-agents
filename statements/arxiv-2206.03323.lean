import Mathlib

/-!
# Full reducibility of simple Venn diagrams

Farrokhi, "Fully reducible simple Venn diagrams", Conjecture 1,
https://arxiv.org/abs/2206.03323.

The ambient space may be modeled on Euclidean space or a rectangle.
Definitions 2.1–2.3 describe the signed regions, the finite unions of
spheres in intersections, and the Venn property of each subfamily.
-/

namespace OMA.S_arxiv_2206_03323

universe u

abbrev Euclidean (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- A full-dimensional closed rectangle, with its subspace topology. -/
abbrev Cube (m : ℕ) := {x : Euclidean m // ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

def IsAmbient (m : ℕ) (X : Type u) [TopologicalSpace X] : Prop :=
  Nonempty (X ≃ₜ Euclidean m) ∨ Nonempty (X ≃ₜ Cube m)

/-- An m-surface is a copy of the sphere of dimension m - 1. -/
def IsSurface {X : Type u} [TopologicalSpace X] (m : ℕ) (S : Set X) : Prop :=
  0 < m ∧ Nonempty (S ≃ₜ (Metric.sphere (0 : Euclidean m) 1 : Set (Euclidean m)))

/-- The two connected components of the complement, in either order. -/
def TwoSides {X : Type u} [TopologicalSpace X] (S U W : Set X) : Prop :=
  IsOpen U ∧ IsOpen W ∧ IsConnected U ∧ IsConnected W ∧ Disjoint U W ∧ U ∪ W = Sᶜ

def IsSideOfSurface {X : Type u} [TopologicalSpace X] (m : ℕ) (U : Set X) : Prop :=
  ∃ S W : Set X, IsSurface m S ∧ TwoSides S U W

def IsRegionShape {X : Type u} [TopologicalSpace X] (m : ℕ) (R : Set X) : Prop :=
  (∃ U : Set (Euclidean m), IsSideOfSurface m U ∧ Nonempty (R ≃ₜ U)) ∨
  (∃ U : Set (Cube m), IsSideOfSurface m U ∧ Nonempty (R ≃ₜ U))

def IsFiniteUnionOfSurfaces {X : Type u} [TopologicalSpace X] (m : ℕ)
    (S : Set X) : Prop :=
  ∃ pieces : Finset (Set X), (∀ P ∈ pieces, IsSurface m P) ∧ S = ⋃ P ∈ pieces, P

/-- Connected nonempty regions of the specified topological type,
one for every choice of sides of the selected surfaces. -/
def HasVennRegions {X : Type u} [TopologicalSpace X] {n : ℕ}
    (m : ℕ) (sides : Fin n → Bool → Set X) (selected : Finset (Fin n)) : Prop :=
  ∀ signs : Fin n → Bool,
    let R := ⋂ i ∈ selected, sides i (signs i)
    IsConnected R ∧ IsRegionShape m R

theorem main : ∀ (m n : ℕ) (X : Type u) [TopologicalSpace X]
    (surfaces : Fin n → Set X) (sides : Fin n → Bool → Set X),
    2 ≤ m → 0 < n → n ≤ m + 1 → IsAmbient m X →
    (∀ i, IsSurface m (surfaces i) ∧ TwoSides (surfaces i) (sides i false) (sides i true)) →
    (∀ selected : Finset (Fin n), 2 ≤ selected.card →
      IsFiniteUnionOfSurfaces (m + 1 - selected.card) (⋂ i ∈ selected, surfaces i)) →
    HasVennRegions m sides Finset.univ →
    ∀ selected : Finset (Fin n), selected.Nonempty → HasVennRegions m sides selected := by
  sorry

end OMA.S_arxiv_2206_03323
