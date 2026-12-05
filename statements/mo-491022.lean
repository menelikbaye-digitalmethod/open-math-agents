import Mathlib

/-!
# MathOverflow 491022: Nonempty proper subset of reals with countably many affine transforms?

Source: https://mathoverflow.net/questions/491022
Credit: @YevhenDiachenko0

The question asks whether there is a nonempty proper subset `A` of `ℝ` that has only countably
many non-degenerate affine transforms, i.e. such that the family of sets
`{x + y A : x, y ∈ ℝ, y ≠ 0}` is countable.

Conventions: `x + y A` is the image of `A` under `t ↦ x + y * t`; the family is the set of
subsets of `ℝ` of this form, and countable means `Set.Countable` (finite or countably infinite).
-/

namespace OMA.S_mo_491022

theorem main : ∃ A : Set ℝ, A.Nonempty ∧ A ≠ Set.univ ∧
    {S : Set ℝ | ∃ x y : ℝ, y ≠ 0 ∧ S = (fun t : ℝ => x + y * t) '' A}.Countable := by
  sorry

end OMA.S_mo_491022
