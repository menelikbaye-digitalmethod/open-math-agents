import Mathlib

/-!
# Spatially constant free Klein–Gordon solutions

Source: https://mathoverflow.net/questions/371999

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For spatially constant initial data and zero forcing, the question's
Klein–Gordon equation reduces to u''+u=0. The expression a cos t+b sin t
satisfies this ODE and both initial conditions. This is the zero spatial
frequency case, not a general inverse Fourier-transform formula.
-/
namespace OMA.S_mo_371999

theorem main : ∀ (a b : ℝ),
    (∀ t : ℝ, deriv (deriv (fun t : ℝ => a * Real.cos t + b * Real.sin t)) t +
      (a * Real.cos t + b * Real.sin t) = 0) ∧
    (a * Real.cos 0 + b * Real.sin 0 = a) ∧
    deriv (fun t : ℝ => a * Real.cos t + b * Real.sin t) 0 = b := by
  sorry
end OMA.S_mo_371999
