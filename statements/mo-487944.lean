import Mathlib

/-!
# Derivative of the exponential of a differentiable family of bounded operators

Source: https://mathoverflow.net/questions/487944
Credit: @t1c1

The asker has bounded operators A(t) on a Banach space T depending differentiably on a real t,
sets C(t) = exp(A(t)), and asks whether dC/dt = integral over s in [0,1] of
exp((1-s)A(t)) A'(t) exp(sA(t)) ds holds in infinite dimensions. main states this first formula
(the second, series formula is not stated) for a real Banach space E: A maps the reals to
E →L[ℝ] E and is differentiable in the operator norm, exp is the power series exponential, and
the integral is the Bochner interval integral in E →L[ℝ] E.
-/

namespace OMA.S_mo_487944

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : ℝ → (E →L[ℝ] E)), Differentiable ℝ A → ∀ t : ℝ,
      HasDerivAt (fun u => NormedSpace.exp (A u))
        (∫ s in (0:ℝ)..1,
          NormedSpace.exp ((1 - s) • A t) * deriv A t * NormedSpace.exp (s • A t)) t := by
  sorry

end OMA.S_mo_487944
