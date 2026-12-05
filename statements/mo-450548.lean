import Mathlib

/-!
# An outward deterministic trajectory

Source: https://mathoverflow.net/questions/450548

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

With b(x)=1, a(x)=0, and initial value X₀=1, the equation reduces to
X'=X and has the trajectory X(t)=exp(t). It never enters (-r,r) for
0<r<1 at nonnegative times, so recurrence is not automatic under the
stated bounded Lipschitz coefficient assumptions. No stochastic
integral is needed in this zero-noise case.
-/
namespace OMA.S_mo_450548

theorem main : ∀ (r : ℝ), 0 < r → r < 1 →
    Real.exp 0 = 1 ∧
    (∀ t, HasDerivAt Real.exp (Real.exp t) t) ∧
    (∀ t, 0 ≤ t → r ≤ |Real.exp t|) := by
  sorry
end OMA.S_mo_450548