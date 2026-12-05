import Mathlib

/-!
# Weak positivity of the rank-three Boolean incidence Tits form

Junbin Dong, *The Principal Representations of Reductive Algebraic Groups with
Frobenius Maps*, Section 4, calculation for the incidence algebra A₃.
https://arxiv.org/abs/1907.03271

The Tits quadratic form for the three-element Boolean lattice is weakly positive:
it is nonnegative on every vector with nonnegative integer coordinates. Coordinates
follow the eight vertices of the quiver in the paper.
-/

namespace OMA.S_arxiv_1907_03271

def titsThree (a b c d e f g h : ℤ) : ℤ :=
  a^2 + b^2 + c^2 + d^2 + e^2 + f^2 + g^2 + h^2 +
    a*e + a*f + a*g + b*h + c*h + d*h -
    a*b - a*c - a*d - b*e - b*f - c*e - c*g - d*f - d*g - e*h - f*h - g*h

theorem main : ∀ (a b c d e f g h : ℤ),
    0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ f → 0 ≤ g → 0 ≤ h →
    0 ≤ titsThree a b c d e f g h := by
  sorry

end OMA.S_arxiv_1907_03271
