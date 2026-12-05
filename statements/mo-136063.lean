import Mathlib

/-! # A Convolution Integral Equation
https://mathoverflow.net/questions/136063

We use the one-sided convolution and require its defining integral to exist.
Without hypotheses on the data there need not be any solution (closed-form or
otherwise); even continuous data need not determine a single solution.
-/
namespace OMA.S_mo_136063

def Solves (g h f : ℝ → ℝ) : Prop := ∀ t > 0,
  IntervalIntegrable (fun s => h (t-s) * f s) MeasureTheory.volume 0 t ∧
  f t = g t + (1 / t^2) * ∫ s in 0..t, h (t-s) * f s

theorem main : (∃ g h : ℝ → ℝ, ¬ ∃ f, Solves g h f) ∧
    (∃ g h f₁ f₂ : ℝ → ℝ, Continuous g ∧ Continuous h ∧ Continuous f₁ ∧ Continuous f₂ ∧
      Solves g h f₁ ∧ Solves g h f₂ ∧ ∃ t > 0, f₁ t ≠ f₂ t) := by sorry

end OMA.S_mo_136063
