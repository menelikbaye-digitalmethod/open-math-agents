import Mathlib

/-!
# Cellular-Lindelöf: a common generalization of the Lindelöf property and the CCC

Source: https://mathoverflow.net/questions/286136 (Santi Spadaro, CC BY-SA 3.0).
Credit: @jeremyfo

The source: all spaces are assumed to be Hausdorff. A cellular family in the space `X` is a
family of pairwise disjoint non-empty open subspaces of `X`. A topological space `X` is
cellular-Lindelöf if for every cellular family `𝒞` there is a Lindelöf subspace `Y` of `X`
such that `U ∩ Y ≠ ∅` for every `U ∈ 𝒞`. QUESTION: let `X` be a first-countable
cellular-Lindelöf space. Is `|X| ≤ 𝔠`?

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* A Lindelöf subspace is a subset which is Lindelöf in the subspace topology (Mathlib's
  `IsLindelof`).
-/

namespace OMA.S_mo_286136

universe u

/-- Cellular-Lindelöf: for every family of pairwise disjoint nonempty open sets there is a
Lindelöf subspace which meets every member of the family. -/
def CellularLindelof (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ 𝒞 : Set (Set X), (∀ U ∈ 𝒞, IsOpen U ∧ U.Nonempty) → 𝒞.PairwiseDisjoint id →
    ∃ Y : Set X, IsLindelof Y ∧ ∀ U ∈ 𝒞, (U ∩ Y).Nonempty

theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [FirstCountableTopology X],
      CellularLindelof X → Cardinal.mk X ≤ Cardinal.continuum := by
  sorry

end OMA.S_mo_286136
