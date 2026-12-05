import Mathlib

/-!
# Critical points of monomials

For the one-dimensional analytic functions g(x)=xⁿ with n ≥ 2, as a
special case of the question, every zero of the derivative is a zero of g.
The conclusion holds globally for this family.

Source: https://mathoverflow.net/questions/350690
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_350690

theorem main : ∀ n : ℕ, 2 ≤ n → ∀ x : ℝ,
    HasDerivAt (fun t : ℝ => t ^ n) 0 x → x ^ n = 0 := by sorry

end OMA.S_mo_350690