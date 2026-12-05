import Mathlib

/-!
# Is the inverse of a measurably parametrised family of bijections between standard Borel spaces measurably parametrised?

Source: https://mathoverflow.net/questions/343913
Credit: @Aryan-Poonacha

Is it necessarily the case that the map $(\omega,x) \mapsto f_\omega^{-1}(x)$ is $(\mathcal{F}\otimes\mathcal{B}([0,1]),\mathcal{B}([0,1]))$-measurable?

The real unit interval has its Borel sigma-algebra and the product carries the
product sigma-algebra. The parameter space is arbitrary. This is the only ask.
There was no accepted answer on 2026-11-29. The negative answer and the
counterexample here are this submission's own.
-/

namespace OMA.S_mo_343913

theorem main : ¬ (∀ (Ω : Type) [MeasurableSpace Ω]
    (f : Ω → (Set.Icc (0 : ℝ) 1 ≃ Set.Icc (0 : ℝ) 1)),
    Measurable (fun q : Ω × Set.Icc (0 : ℝ) 1 => f q.1 q.2) →
    Measurable (fun q : Ω × Set.Icc (0 : ℝ) 1 => (f q.1).symm q.2)) := by
  sorry

end OMA.S_mo_343913
