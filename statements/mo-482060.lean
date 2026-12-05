import Mathlib

/-! # Can an SDE be made to follow the flow lines of a vector field?
https://mathoverflow.net/questions/482060

For an explicit solution of the form `F t (W t)`, the two Itô coefficients
are `F_t + F_ww / 2` and `F_w`. We certify the solution by these derivative
identities, and exhibit the complete ODE trajectory through its initial point.
-/
namespace OMA.S_mo_482060
open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable def V (p : ℝ × ℝ) : ℝ × ℝ := (1, p.1)

noncomputable def F (t w : ℝ) : ℝ × ℝ := (w, (w ^ 2 - t) / 2)

noncomputable def curve (s : ℝ) : ℝ × ℝ := (s, s ^ 2 / 2)

theorem main : LipschitzWith 1 V ∧ curve 0 = 0 ∧ (∀ s, HasDerivAt curve (V (curve s)) s) ∧
    ContDiff ℝ ⊤ (Function.uncurry F) ∧
    (∀ t w, HasDerivAt (F t) (V (F t w)) w ∧
      deriv (fun u => F u w) t + (1 / 2 : ℝ) • deriv (deriv (F t)) w = 0) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P → ∀ᵐ ω ∂P,
        F 0 (W 0 ω) = curve 0 ∧ ∀ t : ℝ≥0, 0 < t → F t (W t ω) ∉ Set.range curve := by sorry

end OMA.S_mo_482060
