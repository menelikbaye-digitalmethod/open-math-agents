import Mathlib

/-!
# Is there a universal totally disconnected Polish space?

Source: https://mathoverflow.net/questions/427041 (Taras Banakh, CC BY-SA 4.0).
Credit: @jeremyfo

The source: a topological space `X` is called totally disconnected if for any distinct points
`x, y ∈ X` there exists a clopen set `U ⊆ X` such that `x ∈ U` and `y ∉ U`. Problem: is there
a totally disconnected Polish space containing a topological copy of each totally disconnected
Polish space?

`main` states that such a space exists, as the question is asked. A negative answer is a proof
of the negation of `main`.

Reading choices, where the source leaves something implicit:
* Totally disconnected is taken exactly as the source defines it (separation of points by
  clopen sets). This is the property Mathlib calls totally separated; it is stronger than
  Mathlib's `TotallyDisconnectedSpace`.
* A topological copy of `X` in `U` is the image of a topological embedding `X → U`.
* The spaces are taken in `Type`. A Polish space has at most continuum many points, so every
  Polish space is homeomorphic to one in `Type`.
-/

namespace OMA.S_mo_427041

/-- Totally disconnected, in the sense of the source: any two distinct points are separated by
a clopen set. -/
def TotallyDisconnected (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x y : X, x ≠ y → ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ y ∉ U

theorem main :
    ∃ (U : Type) (_ : TopologicalSpace U), PolishSpace U ∧ TotallyDisconnected U ∧
      ∀ (X : Type) [TopologicalSpace X], PolishSpace X → TotallyDisconnected X →
        ∃ f : X → U, Topology.IsEmbedding f := by
  sorry

end OMA.S_mo_427041
