import Mathlib

/-!
# Gronwall type inequality involving iterated integrals

Source: https://mathoverflow.net/questions/299520
-/

open MeasureTheory Set

namespace OMA.S_mo_299520

noncomputable def dampedIntegral (κ : ℝ) (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in 0..t, Real.exp (-(κ * (t - u))) * p u

noncomputable def iteratedTerm (κ : ℝ) (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in 0..t, Real.exp (-(κ * (t - u))) * p u * dampedIntegral κ p u

/-- A short-time bound in terms of any positive upper bound for the
forcing function on the interval. -/
theorem main :
    ∀ (T C κ : ℝ) (p a : ℝ → ℝ),
      0 ≤ T → 0 < C → 0 < κ →
      ContinuousOn p (Icc 0 T) → ContinuousOn a (Icc 0 T) →
      (∀ t ∈ Icc 0 T, 0 ≤ p t) → (∀ t ∈ Icc 0 T, 0 ≤ a t) →
      (∀ t ∈ Icc 0 T, p t ≤ a t + C * iteratedTerm κ p t) →
      ∀ M : ℝ, 0 < M → (∀ t ∈ Icc 0 T, a t ≤ M) →
        ∀ t ∈ Icc 0 T, 4 * C * M * t ^ 2 < 1 →
          p t ≤ a t + 4 * C * M ^ 2 * t ^ 2 := by
  sorry

end OMA.S_mo_299520
