import Mathlib

/-!
# Is there a ccc but not separable space X with a zeroset-diagonal, that isn't submetrizable?

Source: https://math.stackexchange.com/questions/74502 (Paul, CC BY-SA 3.0).
Credit: @jeremyfo

The source: is there a ccc but not separable space `X` with a zeroset-diagonal, that is not
submetrizable? It fixes the terms:
* separable: `X` has a countable dense subset;
* zeroset-diagonal: there is a continuous function `f : X² → [0,1]` with `Δ = f⁻¹(0)`, where
  `Δ` is the diagonal;
* ccc (countable chain condition): every family of disjoint nonempty open sets is countable;
* submetrizable: one can choose a coarser topology on `X` which makes it a metrizable space.

`main` states that such a space exists, as the question is asked. A negative answer is a proof
of the negation of `main`.

Reading choices, where the source leaves something implicit:
* No separation axiom is assumed, as none is stated. A space with a zeroset-diagonal is
  automatically Hausdorff.
* `X²` carries the product topology.
* In Mathlib's order on topologies the coarser topology is the larger one, hence `t ≤ t'`.
* The space is taken in `Type`. All four properties are invariant under homeomorphism, so the
  universe does not matter.
-/

namespace OMA.S_mse_74502

/-- The countable chain condition: every family of pairwise disjoint nonempty open sets is
countable. -/
def CCC (X : Type) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) → 𝒰.PairwiseDisjoint id → 𝒰.Countable

/-- `X` has a zeroset-diagonal: the diagonal of `X × X` is the zero set of a continuous
function `X × X → [0,1]`. -/
def HasZerosetDiagonal (X : Type) [TopologicalSpace X] : Prop :=
  ∃ f : C(X × X, unitInterval), Set.diagonal X = f ⁻¹' {0}

/-- `X` is submetrizable: there is a coarser topology on `X` which is metrizable. -/
def Submetrizable (X : Type) [t : TopologicalSpace X] : Prop :=
  ∃ t' : TopologicalSpace X, t ≤ t' ∧ @TopologicalSpace.MetrizableSpace X t'

theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X),
      CCC X ∧ ¬ TopologicalSpace.SeparableSpace X ∧ HasZerosetDiagonal X ∧
        ¬ Submetrizable X := by
  sorry

end OMA.S_mse_74502
