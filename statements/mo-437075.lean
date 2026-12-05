import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace OMA.S_mo_437075

/-- `π` is a coupling of the measures `μ` and `ν` on `ℝ`: its marginals are `μ` and `ν`. -/
def IsCoupling (μ ν : Measure ℝ) (π : Measure (ℝ × ℝ)) : Prop :=
  π.map Prod.fst = μ ∧ π.map Prod.snd = ν

/-- The `1`-Wasserstein distance `W₁(μ, ν) = inf_π ∫ |a - b| dπ(a, b)` over all couplings `π`
of `μ` and `ν` (valued in `ℝ≥0∞`). -/
noncomputable def W1 (μ ν : Measure ℝ) : ℝ≥0∞ :=
  ⨅ (π : Measure (ℝ × ℝ)) (_ : IsCoupling μ ν π), ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂π

/-- MO 437075 asks under which conditions on the Lipschitz coefficients `μ, σ, α, β` of
`dX = μ(t,X) dt + σ(t,X) dW`, `dY = α(X,Y) dt + β(t,X,Y) dB` (`W, B` independent Brownian
motions) the conditional law `f(t, y') = P(X_t ∈ · | Y_t = y')` is, for every `T > 0`,
Lipschitz on `[0,T] × ℝ^m` for the `1`-Wasserstein distance.

Answer (negative): this fails already for the simplest admissible dynamics `n = m = 1`,
`μ = 0`, `σ = 1`, `α = 0`, `β = 1`, whose unique strong solution is `X_t = x + W_t`,
`Y_t = y + B_t`. For every `T > 0`, no version `f` of the conditional law of `X_t` given `Y_t`
(i.e. `f t = condDistrib X_t Y_t` almost everywhere for the law of `Y_t`, for every `t ≤ T`) is
`W₁`-Lipschitz on `[0,T] × ℝ`: in time one only gets `1/2`-Hölder regularity, so no condition
allowing a non-degenerate diffusion coefficient can give the Lipschitz property. -/
theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W B : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (hB : IsBrownianReal B P) (hWB : IndepFun (fun ω t => W t ω) (fun ω t => B t ω) P) (x y : ℝ) (T : ℝ≥0) (hT : 0 < T),
     
    ¬ ∃ (f : ℝ≥0 → ℝ → Measure ℝ) (L : ℝ),
      (∀ t ≤ T, (fun y' => f t y') =ᵐ[P.map (fun ω => y + B t ω)]
          ⇑(condDistrib (fun ω => x + W t ω) (fun ω => y + B t ω) P)) ∧
      ∀ t ≤ T, ∀ s ≤ T, ∀ y₁ y₂ : ℝ,
        W1 (f t y₁) (f s y₂) ≤ ENNReal.ofReal (L * (|(t : ℝ) - s| + |y₁ - y₂|)) := by
  sorry

end OMA.S_mo_437075
