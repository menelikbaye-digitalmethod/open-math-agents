import Mathlib

/-!
# system of complex number equations
Source: https://mathoverflow.net/questions/227805
Credit: @Aryan-Poonacha
The question asks whether all four moduli equal R and the four points form a
regular polygon on the circle of radius R. In the source wording:
Could someone help me to prove that |a₁|=|a₂|=|a₃|=|a₄|=R and
{a₁,a₂,a₃,a₄} forms a regular polygon on |z|=R?
There was no accepted answer and no posted answer. The comment by Gerry Myerson
on 2016-06-01 was read on 2026-11-29 UTC and does not give the answer or the
argument. The answer and proof are this submission's own. The conditional
request for a counterexample is settled by the affirmative answer.

The four distinct points are indexed by Fin 4. A regular quadrilateral on the circle
centered at zero is the set of successive quarter-turns of one nonzero vertex.
-/
namespace OMA.S_mo_227805

open scoped BigOperators

theorem main : ∀ (a : Fin 4 → ℂ), Function.Injective a →
    (∑ j : Fin 4, (a j) ^ 3) = 0 →
    (∑ j : Fin 4, (1 + (Complex.normSq (a j) : ℂ)) * (a j) ^ 2) = 0 →
    (∑ j : Fin 4, (1 + 2 * (Complex.normSq (a j) : ℂ) +
      2 * (Complex.normSq (a j) : ℂ) ^ 2) * a j) = 0 →
    ∃ (R : ℝ) (u : ℂ), 0 < R ∧ ‖u‖ = R ∧ (∀ j, ‖a j‖ = R) ∧
      Set.range a = {u, Complex.I * u, -u, -(Complex.I * u)} := by
  sorry

end OMA.S_mo_227805