import Mathlib

/-!
# Infinite connected Hausdorff space `X` with `Cont(X) ≅ X`

Source: https://mathoverflow.net/questions/492129

For a topological space `X`, let `Cont(X)` be the set of continuous maps `X → X` with the
topology inherited from the product topology on `X^X` (the topology of pointwise
convergence). The question asks for an example of an infinite connected Hausdorff space
`X` homeomorphic to `Cont(X)`. This statement records that such a space exists.

`Cont(X)` is the subtype `{f : X → X // Continuous f}` of the product space `X → X`, with
the subspace topology. Mathlib's `C(X, X)` is not used, because it carries the
compact-open topology.
-/

namespace OMA.S_mo_492129

theorem main : ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧ ConnectedSpace X ∧
    Infinite X ∧ Nonempty (X ≃ₜ {f : X → X // Continuous f}) := by
  sorry

end OMA.S_mo_492129
