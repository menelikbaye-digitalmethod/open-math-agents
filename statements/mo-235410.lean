import Mathlib

/-!
# No finite-time blow-up for `u_t = u_xx + g(t) (u_x)^2` with periodic boundary conditions

Source: MathOverflow question 235410, https://mathoverflow.net/questions/235410

The question asks whether `u_t = u_xx + g(t) (u_x)^2` on `(-L, L)`, with periodic
boundary conditions and `0 < g(t) < 1`, develops blow-ups. The claim formalized here is
the negative answer indicated in Michael Renardy's comment: `u_x` satisfies a maximum
principle, which rules out blow-up. So for every smooth `2L`-periodic initial datum
there is a classical solution, `2L`-periodic in space, for all times `t ≥ 0`.

Conventions:
* The periodic problem on `(-L, L)` is posed for functions on `ℝ` with period `2L`.
* `g` is assumed continuous and satisfies `0 < g t < 1` for all `t ≥ 0`. The source
  does not specify the regularity of `g`.
* The source's example `g(t) = Φ((β - t)/β)`, with `Φ` the integral of `exp (-s^2)`
  without normalization, exceeds `1` at some times `t ≥ 0`. The statement therefore
  covers the general class `0 < g < 1`, not that unnormalized formula.
* `u x t` is the value at position `x` and time `t`. It is continuous up to `t = 0`.
  For `t > 0`, the derivatives `u_t`, `u_x` and `u_xx` exist and are jointly
  continuous, and the equation holds pointwise.

-- Credit: @max-otc
-/

namespace OMA.S_mo_235410

open Set

theorem main :
    ∀ (L : ℝ), 0 < L →
    ∀ (g : ℝ → ℝ), ContinuousOn g (Ici 0) → (∀ t : ℝ, 0 ≤ t → 0 < g t ∧ g t < 1) →
    ∀ (u₀ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) u₀ → Function.Periodic u₀ (2 * L) →
    ∃ u : ℝ → ℝ → ℝ,
      ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (univ ×ˢ Ici 0) ∧
      (∀ x : ℝ, u x 0 = u₀ x) ∧
      (∀ t : ℝ, 0 ≤ t → Function.Periodic (fun x ↦ u x t) (2 * L)) ∧
      (∀ t : ℝ, 0 < t → ContDiff ℝ 2 (fun x ↦ u x t)) ∧
      (∀ x t : ℝ, 0 < t → DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u p.1 s) p.2) (univ ×ˢ Ioi 0) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (univ ×ˢ Ioi 0) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun y ↦ u y p.2) p.1)
        (univ ×ˢ Ioi 0) ∧
      (∀ x t : ℝ, 0 < t →
        deriv (fun s ↦ u x s) t =
          iteratedDeriv 2 (fun y ↦ u y t) x + g t * (deriv (fun y ↦ u y t) x) ^ 2) := by
  sorry

end OMA.S_mo_235410
