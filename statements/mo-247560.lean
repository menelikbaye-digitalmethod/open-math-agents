import Mathlib

/-!
# Continuous image subsets of a square
Source: https://mathoverflow.net/questions/247560

We use the interpretation in the discussion on the question. Two topologies on
the same set can have the same family of continuous image subsets but different
families on their product squares. A subset with the subspace topology admits a
continuous surjection from the space precisely when it is the range of a
continuous self-map.
-/

namespace OMA.S_mo_247560

def images {X : Type} (t : TopologicalSpace X) : Set (Set X) :=
  {A | ∃ f : X → X, @Continuous X X t t f ∧ Set.range f = A}

def square {X : Type} (t : TopologicalSpace X) : TopologicalSpace (X × X) :=
  letI := t
  inferInstance

theorem main : ∃ (X : Type) (t u : TopologicalSpace X),
    images t = images u ∧ images (square t) ≠ images (square u) := by sorry

end OMA.S_mo_247560
