import Mathlib

/-!
# MathOverflow 260860: finitely many bound states for a compactly supported potential

Source: https://mathoverflow.net/questions/260860
Credit: Sudharsan Rajendiran

Let `u` be a smooth compactly supported potential on `ℝ` and `L = -d²/dx² + u`. For `κ > 0`, outside
the support of `u` the equation `L ψ = -κ² ψ` has the solutions `e^(±κx)`. The asker considers the
solution that equals `e^(-κx)` to the right of the support, which to the left of the support is
`α(κ) e^(κx) + β(κ) e^(-κx)`, and asks for the values of `κ` with `β(κ) = 0`; the asker expects that
there are only finitely many such `κ`. We state this expectation.

Conventions: the potential is real-valued, smooth (`ContDiff ℝ (⊤ : ℕ∞)`) and has compact support.
A value `κ > 0` is admissible when there is a `C²` solution `ψ` of `-ψ'' + u ψ = -κ² ψ` on `ℝ` with
`ψ(x) = e^(-κx)` for all sufficiently large `x` and `ψ(x) = α e^(κx)` for all sufficiently negative
`x`, for some constant `α` (this is the condition `β(κ) = 0`).
-/

namespace OMA.S_mo_260860

/-- `κ` is admissible for the potential `u`: the solution decaying like `e^(-κx)` at `+∞` is a
multiple of `e^(κx)` near `-∞`. -/
def Admissible (u : ℝ → ℝ) (κ : ℝ) : Prop :=
  0 < κ ∧ ∃ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ ∧
    (∀ x, -(deriv (deriv ψ) x) + u x * ψ x = -κ ^ 2 * ψ x) ∧
    (∃ R : ℝ, ∀ x, R ≤ x → ψ x = Real.exp (-κ * x)) ∧
    (∃ R α : ℝ, ∀ x, x ≤ R → ψ x = α * Real.exp (κ * x))

theorem main :
    ∀ u : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
      {κ : ℝ | Admissible u κ}.Finite := by
  sorry

end OMA.S_mo_260860
