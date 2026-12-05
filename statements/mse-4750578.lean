import Mathlib

/-!
# Integral bounds for a recurrence with positive monotone denominator

Source: https://math.stackexchange.com/questions/4750578

The question asks for an upper bound to complement the lower Riemann
sum for a(n+1) = a(n) + f(n)/g(a(n)). The mesh H bounds the length
of every step up to N. The difference between the upper and lower
estimates is bounded by H times the total increase in g.
-/

namespace OMA.S_mse_4750578

open MeasureTheory

theorem main : ∀ (a f : ℕ → ℝ) (g : ℝ → ℝ),
    Monotone g → (∀ x, 0 < g x) → (∀ i, 0 ≤ f i) →
    (∀ i, a (i+1) = a i + f i / g (a i)) →
    ∀ (N : ℕ) (H : ℝ), (∀ i < N, a (i+1) - a i ≤ H) →
    (∑ i ∈ Finset.range N, f i) ≤ (∫ x in a 0..a N, g x) ∧
    (∫ x in a 0..a N, g x) ≤
      (∑ i ∈ Finset.range N, f i) + H * (g (a N) - g (a 0)) := by
  sorry

end OMA.S_mse_4750578
