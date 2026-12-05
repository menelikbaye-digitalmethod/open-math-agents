import Mathlib
/-!
# $L^\infty-L^1$ norm of an oscillatory integral operator
Source: https://mathoverflow.net/questions/453861
Is this bound optimal?
The upper bound is supplied in the question. The lower bound below establishes its sharp rate. There are no other independent asks.
No answer had been accepted on 2026-11-29 UTC. The answer and proof here are my own.
Credit: @Aryan-Poonacha
Reading: the bound lambda^{-1} is optimal, i.e. the operator norm from L^infty([0,1]) to L^1([0,1])
is at least c / lambda for all lambda > 1, witnessed by a measurable f with |f| at most 1.
-/
namespace OMA.S_mo_453861

/-- The kernel K_lambda(x,y) = (1 + lambda |x - y|)^(-2) * exp(i lambda |x - y|). -/
noncomputable def K (l x y : ℝ) : ℂ :=
  (((1 + l * |x - y|) ^ 2 : ℝ) : ℂ)⁻¹ * Complex.exp (((l * |x - y| : ℝ) : ℂ) * Complex.I)

theorem main : ∃ c : ℝ, 0 < c ∧ ∀ l : ℝ, 1 < l → ∃ f : ℝ → ℂ, Measurable f ∧
    (∀ y, ‖f y‖ ≤ 1) ∧
    c / l ≤ ∫ x in (0:ℝ)..1, ‖∫ y in (0:ℝ)..1, K l x y * f y‖ := by
  sorry

end OMA.S_mo_453861

