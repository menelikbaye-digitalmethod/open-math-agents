import Mathlib

/-!
# The role of the index set in the product of uncountably many topological spaces

Source: https://mathoverflow.net/questions/223262
Credit: @yhay81

The question asks for a topological property that a product `∏_{i ∈ I} X_i` has when
`|I| = ℵ_β` but not when `|I| = ℵ_α` for some `0 < α < β`. A comment proposes: "if `X` is any
separable space with at least 2 points, then `∏_I X` is separable iff `I` is countable". Other
comments recall the Hewitt–Marczewski–Pondiczery theorem (a product of at most continuum many
separable spaces is separable), which contradicts the "only if" direction.

Stated here: the comment's claim, for an arbitrary index type `I` and an arbitrary separable
topological space `X` with two distinct points, with the product `I → X` carrying the product
topology.

Not stated here: the question's request for properties distinguishing cardinals `ℵ_α < ℵ_β`, and
the answers about the splitting number and cardinal functions of Cantor cubes.
-/

namespace OMA.S_mo_223262

/-- If `X` is separable with at least two points, then `X ^ I` is separable iff `I` is
countable. -/
theorem main :
    ∀ (I X : Type) [TopologicalSpace X], TopologicalSpace.SeparableSpace X →
      (∃ a b : X, a ≠ b) →
      (TopologicalSpace.SeparableSpace (I → X) ↔ Countable I) := by
  sorry

end OMA.S_mo_223262
