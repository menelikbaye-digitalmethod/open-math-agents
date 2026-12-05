import Mathlib

/-!
# Is the product of a discretely Lindelöf space with [0,1] discretely Lindelöf?

Source: https://mathoverflow.net/questions/117103 (Mathieu Baillif, CC BY-SA 3.0).
Credit: @jeremyfo

The source: a space `X` is discretely Lindelöf iff given any discrete subset `D` of `X`, its
closure in `X` is Lindelöf. Is it known whether the product of a discretely Lindelöf space
with `[0,1]` (or with `ω + 1`) is discretely Lindelöf?

`main` states the positive answer for the product with `[0,1]`, the question of the title. A
counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* No separation axiom is assumed, as none is stated.
* A discrete subset is a subset whose subspace topology is discrete.
* A subset is Lindelöf when it is Lindelöf as a subspace (Mathlib's `IsLindelof`).
* The product carries the product topology.

Not stated here: the variant of the source for the product with `ω + 1`.
-/

namespace OMA.S_mo_117103

universe u

/-- `X` is discretely Lindelöf: the closure of every discrete subset is Lindelöf. -/
def DiscretelyLindelof (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ D : Set X, DiscreteTopology D → IsLindelof (closure D)

theorem main :
    ∀ (X : Type u) [TopologicalSpace X],
      DiscretelyLindelof X → DiscretelyLindelof (X × unitInterval) := by
  sorry

end OMA.S_mo_117103
