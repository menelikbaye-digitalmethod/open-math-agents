import Mathlib

/-!
# A class of spaces whose weight is at most their cardinality

Source: https://mathoverflow.net/questions/463090
Credit: @t1c1

Metric spaces and locally compact spaces satisfy w(X) <= |X|, where w is the weight, and this
fails in general (Arens space). The asker asks for a natural family of spaces that contains all
metric and all locally compact spaces and on which w(X) <= |X| still holds. `main` proposes the
Hausdorff spaces of point-countable type (every point lies in a compact set with a countable outer
base) and states three facts: every metric space is of point-countable type, every locally compact
Hausdorff space is of point-countable type, and every Hausdorff space of point-countable type has a
topological basis of cardinality at most that of the space. Spaces live in `Type`; locally compact
is Mathlib's `LocallyCompactSpace` together with `T2Space`.
-/

namespace OMA.S_mo_463090

open TopologicalSpace

/-- The weight of `X` is at most its cardinality: some topological basis of `X` has cardinality at
most the cardinality of `X`. -/
def WeightLeCard (X : Type) [TopologicalSpace X] : Prop :=
  ∃ B : Set (Set X), IsTopologicalBasis B ∧ Cardinal.mk B ≤ Cardinal.mk X

/-- `X` is of point-countable type: every point lies in a compact set `K` with a countable outer
base, a sequence of open sets containing `K` such that every open set containing `K` contains one
of them. -/
def PointCountableType (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ K : Set X, IsCompact K ∧ x ∈ K ∧ ∃ W : ℕ → Set X,
    (∀ n, IsOpen (W n) ∧ K ⊆ W n) ∧ ∀ U : Set X, IsOpen U → K ⊆ U → ∃ n, W n ⊆ U

theorem main :
    (∀ (X : Type) [MetricSpace X], PointCountableType X) ∧
    (∀ (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X],
      PointCountableType X) ∧
    (∀ (X : Type) [TopologicalSpace X] [T2Space X], PointCountableType X → WeightLeCard X) := by
  sorry

end OMA.S_mo_463090
