import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Is a Riccati BSDE explicitly solvable?

Source: https://mathoverflow.net/questions/421001
Credit: @yhay81

For a Brownian filtration, `C > 0` and a bounded adapted process `a`, with `A_t = ∫₀ᵗ a_s ds`,
the question asks whether the backward SDE `dX_t = C X_t (a_t + X_t) dt + Z_t dW_t`,
`lim_{t → T} X_t = ∞`, is explicitly solvable. It remarks that if `a` were deterministic, then

  `X_t = exp(C A_t) / (C ∫_t^T exp(C A_s) ds)`

would be a solution (with `Z = 0`).

Stated here is that deterministic remark, for a continuous function `a : ℝ → ℝ` (so that the
equation holds pointwise): with `A t = ∫₀ᵗ a`, `F t = ∫_t^T exp(C A s) ds` and
`X t = exp(C A t) / (C F t)`, the function `X` satisfies `X'(t) = C X(t) (a(t) + X(t))` for
every `t < T`, and `X(t) → ∞` as `t → T` from the left.

Not stated here: the stochastic question for random adapted `a`.
-/

namespace OMA.S_mo_421001

open MeasureTheory Filter Topology

/-- `A t = ∫₀ᵗ a s ds`. -/
noncomputable def A (a : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, a s

/-- `F t = ∫_t^T exp(C A s) ds`. -/
noncomputable def F (C T : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in t..T, Real.exp (C * A a s)

/-- The question's candidate `X t = exp(C A t) / (C F t)`. -/
noncomputable def X (C T : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (C * A a t) / (C * F C T a t)

theorem main :
    ∀ (C T : ℝ) (a : ℝ → ℝ), 0 < C → Continuous a →
      (∀ t : ℝ, t < T → HasDerivAt (X C T a) (C * X C T a t * (a t + X C T a t)) t) ∧
      Tendsto (X C T a) (𝓝[<] T) atTop := by
  sorry

end OMA.S_mo_421001
