import Mathlib

/-!
# Infinite connected T₂-space with fixed-cardinality fibers

Source: https://mathoverflow.net/questions/350003 (Dominic van der Zypen, CC BY-SA 4.0).
Credit: @jeremyfo

The source: what is an example of a connected T₂-space `(X, τ)` with `X` infinite and the
following property? If `α ≤ |X|` is a non-empty cardinal, then there is a continuous map
`f : X → X` such that `|f⁻¹({y})| = α` for all `y ∈ X`.

`main` states that such a space exists. A proof that there is none is a proof of the negation
of `main`.

Reading choices, where the source leaves something implicit:
* A non-empty cardinal is a nonzero cardinal.
* The space is taken in `Type`, and `α` ranges over the cardinals of `Type`. The property is
  invariant under homeomorphism.

Status, from the comments under the source (not part of the statement): a commenter notes
that the circle is such a space if and only if the continuum hypothesis holds. `main` is the
existence statement itself, with no set-theoretic assumption added.
-/

namespace OMA.S_mo_350003

theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X),
      ConnectedSpace X ∧ T2Space X ∧ Infinite X ∧
      ∀ α : Cardinal.{0}, α ≠ 0 → α ≤ Cardinal.mk X →
        ∃ f : X → X, Continuous f ∧ ∀ y : X, Cardinal.mk (f ⁻¹' {y}) = α := by
  sorry

end OMA.S_mo_350003
