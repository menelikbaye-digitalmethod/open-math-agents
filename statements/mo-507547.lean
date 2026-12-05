import Mathlib

/-!
# Five integers which sum in pairs to squares

Source: https://mathoverflow.net/questions/507547
Credit: @yhay81

A finite set `A` of integers is called square-summed if `a₁ + a₂` is a perfect square for all
distinct `a₁, a₂ ∈ A`. The question asks about the geometry of such sets (a complete
parametrization of the `5`-element ones). Along the way it quotes Jean Lagrange's example
`{7442, 28658, 148583, 177458, 763442}` of a `5`-element square-summed set, and notes that a
square-summed set contains at most one negative integer.

Those two facts are stated here.

Not stated here: the parametrization of square-summed sets, which is what the question asks
for and which the comments leave open.
-/

namespace OMA.S_mo_507547

/-- `A` is square-summed: the sum of any two distinct elements is a perfect square. -/
def SquareSummed (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → IsSquare (a + b)

/-- Lagrange's set is square-summed, and a square-summed set has at most one negative element. -/
theorem main :
    SquareSummed {7442, 28658, 148583, 177458, 763442} ∧
      ∀ A : Finset ℤ, SquareSummed A → (A.filter fun a => a < 0).card ≤ 1 := by
  sorry

end OMA.S_mo_507547
