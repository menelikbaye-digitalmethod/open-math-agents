import Mathlib

/-!
Title: Adjoint of the Hodge de Rham star operator under the integral pairing.
Source: https://mathoverflow.net/questions/319506

Nonexistence of the proposed geometric adjoint, already on the oriented Euclidean
real line with k = 0 and S = [0,1]. A smooth zero-form is a smooth real function
f, its Hodge star is f dx, and integration over a finite real singular zero-chain
is a finite weighted sum of point evaluations. Even allowing arbitrary real
coefficients, no such chain represents the integral for every smooth zero-form.
-/
namespace OMA.S_mo_319506

open scoped ContDiff

theorem main : ¬ ∃ (m : ℕ) (p w : Fin m → ℝ),
    ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      (∫ x in (0 : ℝ)..1, f x) = ∑ i, w i * f (p i) := by
  sorry

end OMA.S_mo_319506
