import Mathlib

/-!
# Simple local paths in compact metric absolute neighborhood retracts

Cihan asks whether a compact metric absolute neighborhood retract admits
a continuous local choice of paths that are simple when the endpoints
differ. The diagonal paths are constant and the chosen paths have the
specified endpoints.

An open neighborhood of the diagonal suffices, since a neighborhood
contains an open neighborhood to which a path selection restricts.
For distinct endpoints, injectivity of the continuous map from the
closed interval is equivalent to it being an embedding in the metric
space. The ANR hypothesis uses the closed-embedding definition.

Source: https://mathoverflow.net/questions/364554
Credit: @Ho2ru
-/

universe u

namespace OMA.S_mo_364554

def IsMetricANR (X : Type u) [MetricSpace X] : Prop :=
  ∀ (Y : Type u) [MetricSpace Y] (e : X → Y), Topology.IsClosedEmbedding e →
    ∃ (U : Set Y) (hU : Set.range e ⊆ U),
      IsOpen U ∧ ∃ r : U → X,
        Continuous r ∧ ∀ x : X, r ⟨e x, hU (Set.mem_range_self x)⟩ = x

theorem main : ∀ (X : Type u) [MetricSpace X] [CompactSpace X], IsMetricANR X →
    ∃ (V : Set (X × X)) (diag : ∀ x : X, (x, x) ∈ V),
      IsOpen V ∧ ∃ f : V × unitInterval → X,
        Continuous f ∧
        (∀ p : V, f (p, 0) = p.val.1 ∧ f (p, 1) = p.val.2) ∧
        (∀ (x : X) (t : unitInterval), f (⟨(x, x), diag x⟩, t) = x) ∧
        (∀ p : V, p.val.1 ≠ p.val.2 → Function.Injective (fun t : unitInterval => f (p, t))) := by
  sorry

end OMA.S_mo_364554
