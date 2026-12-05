import Mathlib
/-! # Two samples determine a two-term Dirichlet polynomial
For a Dirichlet polynomial supported at 1 and 2, absorb the nonzero factor
2⁻¹ᐟ² into its second coefficient. The values at 1/2 and 1/2-i then have the
form A+B and A+B exp(i log 2), and determine A and B uniquely. This is a
finite-support special case of the coefficient-recovery question.
Source: https://mathoverflow.net/questions/220107
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_220107
theorem main : ∀ A B C D : ℂ,
  A+B=C+D → A+B*Complex.exp ((Real.log 2 : ℂ)*Complex.I) =
    C+D*Complex.exp ((Real.log 2 : ℂ)*Complex.I) → A=C ∧ B=D := by sorry
end OMA.S_mo_220107