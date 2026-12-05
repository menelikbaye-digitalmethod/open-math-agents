import Mathlib

/-!
# Integral isometries of the hyperbolic intersection form

The intersection form on H₂(S²×S²;ℤ) is twice the product of the two
coordinates. Any integer linear map preserving this form either preserves the
two coordinate axes or swaps them, with the product of its nonzero entries 1.
This justifies the homological observation in the question, with the usual
primitive-class qualification; it does not prove the proposed isotopy claim.

Source: https://mathoverflow.net/questions/350703
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_350703

theorem main : ∀ a b c d : ℤ,
    (∀ x y : ℤ, (a*x+b*y)*(c*x+d*y)=x*y) →
    (b=0 ∧ c=0 ∧ a*d=1) ∨ (a=0 ∧ d=0 ∧ b*c=1) := by sorry

end OMA.S_mo_350703