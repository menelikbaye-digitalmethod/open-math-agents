import Mathlib

/-!
# Are the paths of the Brownian motion contained in a suitable RKHS?

Source: https://mathoverflow.net/questions/461635

An RKHS `H` on `[0, 1]` is a real Hilbert space of functions `[0, 1] → ℝ` (modeled by a real
Hilbert space `H` with an injective linear embedding `ι : H →ₗ[ℝ] (Set.Icc (0 : ℝ≥0) 1 → ℝ)`)
such that every point evaluation `f ↦ ι f t` is continuous on `H`.

This statement asserts the negative answer: for any real Brownian motion `B` on `[0, ∞)` (in the
sense of Mathlib's `ProbabilityTheory.IsBrownianReal`), there is no RKHS `H` on `[0, 1]` that
contains the restricted sample paths `t ↦ B t ω` with probability `1`.
-/

namespace OMA.S_mo_461635

open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {B : ℝ≥0 → Ω → ℝ}, ProbabilityTheory.IsBrownianReal B P →
      ¬ ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
          (_ : CompleteSpace H) (ι : H →ₗ[ℝ] (Set.Icc (0 : ℝ≥0) 1 → ℝ)),
        Function.Injective ι ∧
        (∀ t : Set.Icc (0 : ℝ≥0) 1, Continuous (fun f : H => ι f t)) ∧
        (∀ᵐ ω ∂P, ∃ f : H, ι f = fun t : Set.Icc (0 : ℝ≥0) 1 => B t.1 ω) := by
  sorry

end OMA.S_mo_461635
