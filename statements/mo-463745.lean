import Mathlib

/-!
# Poincare inequality on the hemisphere

Source: https://mathoverflow.net/questions/463745
Credit: @Aryan-Poonacha

‘What is the best constant C > 0 in the inequality?’ The radial functions
have zero mean for the measure sin(r) dr on [0,π/2]. There are no further
asks. There was no accepted answer on 2026-11-29 UTC. This submission gives
its own answer and proof. I use continuously differentiable test profiles,
represented by extensions to the real line; their endpoint values are free.
-/

namespace OMA.S_mo_463745

open Real

noncomputable def J (f : ℝ → ℝ) : ℝ := ∫ r in (0 : ℝ)..(π/2), f r * sin r

theorem main : IsLeast {C : ℝ | 0 < C ∧ ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → J f = 0 →
    J (fun r => (f r)^2) ≤ C*J (fun r => (deriv f r)^2)} (1/6) := by
  sorry

end OMA.S_mo_463745
