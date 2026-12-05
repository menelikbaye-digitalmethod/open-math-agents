import Mathlib

/-!
# When does the sine transform result in a positive function?

Source: https://mathoverflow.net/questions/432958
Credit: @Aryan-Poonacha

For each x>0 is ∫₀^∞ tanh(t) exp(-cosh(t)) sin(xt) dt > 0?
The request for references and the exploratory follow-up about related
kernels are left out. The question had no accepted answer when read on
2026-11-29 UTC. The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_432958

open MeasureTheory Real

theorem main : ∀ x : ℝ, 0 < x →
    0 < ∫ t : ℝ in Set.Ioi 0, tanh t * exp (-cosh t) * sin (x*t) := by
  sorry

end OMA.S_mo_432958
