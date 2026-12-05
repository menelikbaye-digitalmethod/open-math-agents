import Mathlib

/-!
# Growth of inner functions on the disk

Source: https://mathoverflow.net/questions/120742
Credit: ＠StanislavHronek94
Problem by Yanqi QIU (MathOverflow; CC BY-SA 3.0).

The question: *Recall that an inner function on the disk D is a bounded analytic function on D
having radial limits of modulus one almost everywhere. ... Question: Does there exists an inner
function θ on D such that θ(0) = 0, and |θ(w)|² ≤ 1 − (1 − |w|²)^{1/2}, ∀ w ∈ D?* This file
states the affirmative answer.

Conventions: `D` is the open unit disk `Metric.ball (0 : ℂ) 1`, and `θ : ℂ → ℂ` (its values
outside `D` are irrelevant). Analytic on `D` is `DifferentiableOn ℂ θ D`; bounded is a bound
`‖θ w‖ ≤ C` on `D`. Radial limits of modulus one almost everywhere: for Lebesgue-almost every
angle `t : ℝ`, the limit of `θ (r e^{it})` as `r → 1` from below exists and has norm `1`. The
square root is `Real.sqrt`.
-/

namespace OMA.S_mo_120742

theorem main : ∃ θ : ℂ → ℂ, DifferentiableOn ℂ θ (Metric.ball 0 1) ∧
    (∃ C : ℝ, ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖θ w‖ ≤ C) ∧
    (∀ᵐ t : ℝ, ∃ l : ℂ, ‖l‖ = 1 ∧
      Filter.Tendsto (fun r : ℝ => θ (r * Complex.exp (t * Complex.I)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds l)) ∧
    θ 0 = 0 ∧
    ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖θ w‖ ^ 2 ≤ 1 - Real.sqrt (1 - ‖w‖ ^ 2) := by
  sorry

end OMA.S_mo_120742
