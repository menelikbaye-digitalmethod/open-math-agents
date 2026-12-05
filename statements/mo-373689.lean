import Mathlib

/-!
# Sobolev inequality on the circle S^1 with explicit dependence on the length

Source: https://mathoverflow.net/questions/373689
-- Credit: @max-otc

The question states that for the circle `S^1` with a metric of total length `ℓ_g`
(the only intrinsic invariant of the metric), one has
`‖f‖_{L^∞}^2 ≤ (ℓ_g / 2 + 2 / ℓ_g) ‖f‖_{W^{1,2}(g)}^2`,
where `‖f‖_{W^{1,2}(g)}^2 = ∫ |f|^2 + |f'|^2` with respect to arclength.

Conventions: the circle of length `ℓ` is `ℝ / ℓℤ` with arclength coordinate, so functions on it are
smooth `ℓ`-periodic functions `f : ℝ → ℝ`. The integral is over one period `[0, ℓ]`, and
`‖f‖_{L^∞}^2` is bounded pointwise: `(f x)^2 ≤ ...` for every `x`.
-/

namespace OMA.S_mo_373689

theorem main :
    ∀ ℓ : ℝ, 0 < ℓ → ∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → Function.Periodic f ℓ →
      ∀ x : ℝ, (f x) ^ 2 ≤
        (ℓ / 2 + 2 / ℓ) * ∫ t in (0 : ℝ)..ℓ, ((f t) ^ 2 + (deriv f t) ^ 2) := by
  sorry

end OMA.S_mo_373689
