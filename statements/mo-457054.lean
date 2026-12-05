import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A few questions on Feller processes

Source: https://mathoverflow.net/questions/457054 (tsnao, 2023).
Credit: @yhay81

Question 3 asks whether processes that stay bounded uniformly in the initial point
`X_x(0) = x` fail to be `C₀`-Feller (Feller–Dynkin): the semigroup `P_t f (x) = 𝔼 f (X_x(t))`
should not map `C₀` (continuous functions vanishing at infinity) into `C₀`, since `X_x(t)` does
not go to infinity as `x → ∞`. In a comment Martin Hairer gives the deterministic example
`ẋ = -x³` on `ℝ`, which satisfies the `C_b`-Feller condition but not the `C₀`-Feller one.

Stated here: the `C₀` part of that example. For the deterministic flow `X x t` of `ẋ = -x³`
(`X x 0 = x`, solving the equation for `t ≥ 0`), the semigroup is `P_t f (x) = f (X x t)`; the
statement is that for every `t > 0` some continuous `f` vanishing at infinity has
`P_t f` not vanishing at infinity. The flow is assumed to exist for all `t ≥ 0` and is any
such solution (no uniqueness is assumed).

Not stated here: that `P_t` maps `C_b` into `C_b`, the stochastic version
`dx = -x³ dt + dW`, and the other questions of the post (càdlàg paths, strong Feller).
-/

namespace OMA.S_mo_457054

/-- For any flow of `ẋ = -x³` on `ℝ` and every `t > 0`, `P_t f = f ∘ X(·, t)` does not map
`C₀(ℝ)` into `C₀(ℝ)`. -/
theorem main :
    ∀ X : ℝ → ℝ → ℝ, (∀ x, X x 0 = x) →
      (∀ x t, 0 ≤ t → HasDerivWithinAt (X x) (-(X x t) ^ 3) (Set.Ici 0) t) →
        ∀ t : ℝ, 0 < t → ∃ f : ℝ → ℝ, Continuous f ∧
          Filter.Tendsto f (Filter.cocompact ℝ) (nhds 0) ∧
            ¬ Filter.Tendsto (fun x => f (X x t)) (Filter.cocompact ℝ) (nhds 0) := by
  sorry

end OMA.S_mo_457054
