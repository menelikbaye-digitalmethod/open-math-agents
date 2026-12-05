import Mathlib

/-!
# Metric completion of an algebraically closed field is algebraically closed?

Source: https://mathoverflow.net/questions/389220 (Gerald Edgar, CC BY-SA 4.0).
Credit: @jeremyfo

The source: let `F` be a complete metric topological field. Suppose there is a subfield
`F₁ ⊆ F`, algebraically closed and topologically dense in `F`. Must `F` itself be
algebraically closed? In the comments the author adds that the metric is assumed
translation-invariant, so that the metric topology is the uniform topology.

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* A metric topological field is a field with a metric whose topology makes it a topological
  field: addition, negation and multiplication are continuous, and inversion is continuous
  away from `0` (Mathlib's `IsTopologicalDivisionRing`).
* The metric is complete and translation-invariant, as the author states in the comments.
-/

namespace OMA.S_mo_389220

universe u

theorem main :
    ∀ (F : Type u) [Field F] [MetricSpace F] [CompleteSpace F] [IsTopologicalDivisionRing F],
      (∀ x y z : F, dist (x + z) (y + z) = dist x y) →
      ∀ F₁ : Subfield F, IsAlgClosed F₁ → Dense (F₁ : Set F) → IsAlgClosed F := by
  sorry

end OMA.S_mo_389220
