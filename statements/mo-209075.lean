import Mathlib

/-!
Source: https://mathoverflow.net/questions/209075
Formalization: AI-generated with Codex, submitted by @Genbox.

For θ=1, initial mean zero, and periodic forcing sin(t), the displayed
mean solves m'=sin(t)−m and approaches a nonconstant 2π-periodic function.
This establishes the deterministic mean equation example; the SDE and
expectation identity are not formalized.
-/

open Filter
open scoped Topology

namespace OMA.S_mo_209075

theorem main :
    let m : ℝ → ℝ := fun t => (Real.sin t - Real.cos t + Real.exp (-t))/2
    let q : ℝ → ℝ := fun t => (Real.sin t - Real.cos t)/2
    (∀ t, HasDerivAt m (Real.sin t - m t) t) ∧ m 0 = 0 ∧
    Function.Periodic q (2*Real.pi) ∧ q 0 ≠ q Real.pi ∧
    Tendsto (fun t => m t - q t) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_209075