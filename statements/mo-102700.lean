import Mathlib

/-!
# Does local strict contractibility imply ANR?

Source: https://mathoverflow.net/questions/102700
Credit: @stoyanov-x

The source works with compact metrizable spaces.  We represent an absolute neighborhood
retract in the usual metric-space form: under every embedding into a metric space, a
neighborhood of the image admits a continuous retraction onto the image.

Neighborhoods are encoded as open sets.  The source assumes the ambient space is compact
metrizable, so this gives a neighborhood basis.
-/

namespace OMA.S_mo_102700

/-- `V` is a neighborhood of `p` inside `U`, and `V` contracts to `p` inside `U`, with
`p` fixed throughout the homotopy. -/
def ContractedToWithin (X : Type*) [TopologicalSpace X]
    (p : X) (U V : Set X) : Prop :=
  p ∈ V ∧ V ⊆ U ∧
    ∃ H : C(unitInterval × X, X),
      (∀ x : X, H (0, x) = x) ∧
      (∀ x ∈ V, H (1, x) = p) ∧
      (∀ t : unitInterval, H (t, p) = p) ∧
      (∀ (t : unitInterval) (x : X), x ∈ V → H (t, x) ∈ U)

/-- Every point has arbitrarily small neighborhoods which contract to that point inside
any prescribed neighborhood. -/
def LocallyStrictlyContractible (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (p : X) (U : Set X), IsOpen U → p ∈ U →
    ∃ V : Set X, IsOpen V ∧ ContractedToWithin X p U V

/-- A compact metric absolute neighborhood retract, formulated using retractions from open
neighborhoods of embedded copies. -/
def IsANR (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (Y : Type*) [MetricSpace Y] (i : X → Y), Topology.IsEmbedding i →
    ∃ U : Set Y, IsOpen U ∧ Set.range i ⊆ U ∧
      ∃ r : Y → X, ContinuousOn r U ∧ ∀ x : X, r (i x) = x

/-- Compact metric spaces which are locally strictly contractible are absolute
neighborhood retracts. -/
theorem main : ∀ (X : Type*) [MetricSpace X] [CompactSpace X],
    LocallyStrictlyContractible X → IsANR X := by
  sorry

end OMA.S_mo_102700

