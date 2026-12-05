import Mathlib
/-! # Try to extend the averaging theory to stochastic case
https://mathoverflow.net/questions/146710

Scalar deterministic continuous coefficients, with asymptotic stability in mean square.
For a scalar linear Itô equation the log second moment from unit initial data is
`∫ (2*A + B^2)` (the scalar second moment equation is m' = (2*A+B^2)*m).
Thus decay to zero is equivalent to this integral tending to minus infinity.
-/
namespace OMA.S_mo_146710
open Filter MeasureTheory Topology

def Average (f : ℝ → ℝ) (c : ℝ) : Prop := Tendsto (fun t => (∫ s in 0..t, f s) / t) atTop (𝓝 c)

theorem main : ∀ A B : ℝ → ℝ, Continuous A → Continuous B → ∀ a b : ℝ,
    Average A a → Average B b → 2*a+b^2 < 0 →
    ∃ d : ℝ, 0 < d ∧ ∀ e ∈ Set.Ioo 0 d,
    Tendsto (fun t : ℝ => ∫ s in 0..t, (2*A (s/e) + B (s/e)^2)) atTop atBot := by sorry
end OMA.S_mo_146710
