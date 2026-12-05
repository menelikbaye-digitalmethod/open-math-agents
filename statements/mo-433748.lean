import Mathlib

/-!
# Riemann uniformization theorem (limit case)

Source: https://mathoverflow.net/questions/433748
-- Credit: @max-otc

Claim (the convexity question): let `D ⊆ 𝔻₁` be a closed simply connected set with smooth
boundary such that `∂D ∩ ∂𝔻₁ ≠ ∅`. For `r > 1` let `A_r = 𝔻_r \ int D`, and let
`f_r : A_r → {1 ≤ |z| ≤ r'}` be a diffeomorphism (for some `r' > 1`), holomorphic in the
interior, sending `∂D` to the inner circle. Then for `r` sufficiently close to `1`, the domain
enclosed by `f_r(∂𝔻₁)` is convex.

Conventions: `D` is given as the closed region enclosed by a smooth regular Jordan curve `γ`
(1-periodic, injective on `[0,1)`, nowhere vanishing derivative), so `∂D = range γ`.
`enclosed c` is `c` together with the bounded components of `cᶜ`.
-/

namespace OMA.S_mo_433748

/-- The closed region enclosed by a curve `c`: `c` together with the bounded components of `cᶜ`. -/
def enclosed (c : Set ℂ) : Set ℂ :=
  c ∪ {z | z ∈ cᶜ ∧ Bornology.IsBounded (connectedComponentIn cᶜ z)}

theorem main :
    ∀ γ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) γ → Function.Periodic γ 1 →
      Set.InjOn γ (Set.Ico 0 1) → (∀ t, deriv γ t ≠ 0) →
      enclosed (Set.range γ) ⊆ Metric.closedBall 0 1 →
      (Set.range γ ∩ Metric.sphere 0 1).Nonempty →
      ∃ r₀ : ℝ, 1 < r₀ ∧ ∀ r : ℝ, 1 < r → r < r₀ →
        ∀ (r' : ℝ) (f : ℂ → ℂ), 1 < r' →
          let A : Set ℂ := Metric.closedBall 0 r \ interior (enclosed (Set.range γ))
          Set.InjOn f A →
          ContDiffOn ℝ (⊤ : ℕ∞) f A →
          DifferentiableOn ℂ f (interior A) →
          f '' A = {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ r'} →
          f '' (Set.range γ) = Metric.sphere 0 1 →
          Convex ℝ (enclosed (f '' Metric.sphere 0 1)) := by
  sorry

end OMA.S_mo_433748
