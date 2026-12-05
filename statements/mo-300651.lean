import Mathlib

/-!
# An upper bound for the solution of an integro-differential equation

Source: https://mathoverflow.net/questions/300651
Credit: Sudharsan Rajendiran

Let `f` be a non-negative increasing convex function on `ℝ` that grows faster than any linear
function at `+∞`. Suppose `u` is a positive solution on `[0, 1]`, differentiable there, of
`u(0) = u₀ > 0`, `u'(x) = -(1/x) ∫₀ˣ f(u(s)) ds` (at `x = 0` the right-hand side is understood
as `-f(u₀)`). The asker asks whether one can show that `u₀` cannot be arbitrarily large (the
bound may depend on `f`). We state that it cannot: there is a bound `M` depending only on `f`.

Conventions: grows faster than any linear function at `+∞` is `f t / t → ∞` as `t → ∞`.
Differentiability on `[0, 1]` and the derivative are taken within `[0, 1]` (one-sided at the
endpoints). Positivity of the solution is required on all of `[0, 1]`.
-/

namespace OMA.S_mo_300651

theorem main :
    ∀ f : ℝ → ℝ, (∀ t, 0 ≤ f t) → Monotone f → ConvexOn ℝ Set.univ f →
      Filter.Tendsto (fun t => f t / t) Filter.atTop Filter.atTop →
      ∃ M : ℝ, ∀ u : ℝ → ℝ,
        (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < u x) →
        DifferentiableOn ℝ u (Set.Icc 0 1) →
        derivWithin u (Set.Icc 0 1) 0 = -f (u 0) →
        (∀ x ∈ Set.Ioc (0 : ℝ) 1,
          derivWithin u (Set.Icc 0 1) x = -(1 / x) * ∫ s in (0 : ℝ)..x, f (u s)) →
        u 0 ≤ M := by
  sorry

end OMA.S_mo_300651
