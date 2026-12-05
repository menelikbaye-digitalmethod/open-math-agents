import Mathlib
/-!
# Growth of a modified Zeta function appearing in the non-holomorphic Siegel Eisenstein series
Source: https://mathoverflow.net/questions/287800
Credit: @Aryan-Poonacha
“Can we deduce anything that looks like ζ₁⁽²⁾(g,s) ≤ c det(g)^α for some constants c,α not depending on g?”
No other decidable ask appears in the question. On 2026-11-29 UTC it had no accepted answer.
The answer and proof here are this submission's own. The domain in the question is all symmetric
positive definite matrices. A comment mentions the narrower setting of a Siegel fundamental domain.

zetaOne g s is the sum over coprime (c,d) in Z^2 modulo ±1 of ((c d) g (c d)^T)^(-s), written as half the sum
over all coprime pairs; s ranges over the convergence region Re s > 1 and the bound is on the norm.
-/
namespace OMA.S_mo_287800

noncomputable def zetaOne (g : Matrix (Fin 2) (Fin 2) ℝ) (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∑' v : {v : Fin 2 → ℤ // Int.gcd (v 0) (v 1) = 1},
    ((∑ i : Fin 2, ∑ j : Fin 2, (v.1 i : ℝ) * g i j * (v.1 j : ℝ) : ℝ) : ℂ) ^ (-s)

theorem main : ∀ s : ℂ, 1 < s.re → ∃ c α : ℝ, ∀ g : Matrix (Fin 2) (Fin 2) ℝ,
    g.PosDef → ‖zetaOne g s‖ ≤ c * g.det ^ α := by
  sorry

end OMA.S_mo_287800
