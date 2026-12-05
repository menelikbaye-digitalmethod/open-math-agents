import Mathlib

/-!
# The two-variable coset polynomial
For n = 2, the identity permutation has two singleton cosets and the
transposition has one two-element coset. Substituting these into the
question's definition gives the expression on the left; the right is an
explicit symmetric polynomial in x and y.

Source: https://mathoverflow.net/questions/432337
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_432337

theorem main : ∀ x y : ℚ,
    ((1 + x*y^2)*(1+x^2*y) + (1+x^3*y^3))/2 =
      1 + (x*y^2+x^2*y)/2 + x^3*y^3 := by sorry

end OMA.S_mo_432337