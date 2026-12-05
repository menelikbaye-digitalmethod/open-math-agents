import Mathlib

/-!
# Is each zero-dimensional cometrizable space zero-cometrizable?

Source: https://mathoverflow.net/questions/356675 (Taras Banakh, CC BY-SA 4.0).
Credit: @jeremyfo

The source: a topological space `X` is defined to be
* cometrizable if `X` admits a weaker metrizable topology `τ` such that for every point
  `x ∈ X` and a neighbourhood `U` of `x` there exists a neighbourhood `V ⊆ U` of `x` whose
  closure in the metrizable topology is contained in `U`;
* zero-cometrizable if `X` admits a weaker metrizable topology `τ` such that `X` has a base of
  the topology consisting of open `τ`-closed subsets of `X`.
Problem. Is each zero-dimensional cometrizable space (with a countable network)
zero-cometrizable?

`main` states the positive answer for all zero-dimensional cometrizable spaces, the question
of the title. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* Zero-dimensional means that the clopen sets form a base of the topology.
* A weaker topology is a coarser one. In Mathlib's order on topologies the coarser topology is
  the larger one, hence `t ≤ τ`.
* A neighbourhood of `x` is a set containing an open set which contains `x` (Mathlib's
  `nhds`).

Not stated here: the variant of the source restricted to spaces with a countable network. It
is the special case of `main` for such spaces.
-/

namespace OMA.S_mo_356675

universe u

/-- Zero-dimensional: the clopen sets form a base of the topology. -/
def ZeroDimensional (X : Type u) [TopologicalSpace X] : Prop :=
  TopologicalSpace.IsTopologicalBasis {s : Set X | IsClopen s}

/-- Cometrizable, in the sense of the source. -/
def Cometrizable (X : Type u) [t : TopologicalSpace X] : Prop :=
  ∃ τ : TopologicalSpace X, t ≤ τ ∧ @TopologicalSpace.MetrizableSpace X τ ∧
    ∀ x : X, ∀ U ∈ nhds x, ∃ V ∈ nhds x, V ⊆ U ∧ @closure X τ V ⊆ U

/-- Zero-cometrizable, in the sense of the source. -/
def ZeroCometrizable (X : Type u) [t : TopologicalSpace X] : Prop :=
  ∃ τ : TopologicalSpace X, t ≤ τ ∧ @TopologicalSpace.MetrizableSpace X τ ∧
    ∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧
      ∀ s ∈ B, IsOpen s ∧ @IsClosed X τ s

theorem main :
    ∀ (X : Type u) [TopologicalSpace X],
      ZeroDimensional X → Cometrizable X → ZeroCometrizable X := by
  sorry

end OMA.S_mo_356675
