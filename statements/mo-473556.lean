import Mathlib

/-!
# Positivity of a Bessel-Gaussian-cosine integral above the origin threshold

Source: https://mathoverflow.net/questions/473556 (Ralph Sabbagh, 20 June 2024).

For `a > 0` and `r ≥ 0`, define
`f a r = ∫ x in Set.Ioi 0, J0 (r * x) * Real.exp (-a * x ^ 2) * Real.cos x * x`,
where `J0 z = Real.pi⁻¹ * ∫ θ in 0..Real.pi, Real.cos (z * Real.cos θ)` is the Bessel
function of the first kind of order zero.

We state that there exists a threshold `a₀ > 0` — precisely the threshold needed to ensure
positivity at the origin (`0 < f a 0 ↔ a₀ < a` for all `a > 0`) — such that `0 < f a r`
for all `a > a₀` and all `r ≥ 0`.
-/

namespace OMA.S_mo_473556

open MeasureTheory intervalIntegral

/-- Bessel function `J_0` of the first kind of order zero. -/
noncomputable def J0 (z : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (z * Real.cos θ)

/-- The integral `f_a(r) = ∫_0^∞ J_0(rx) exp(-a x^2) cos(x) x dx`. -/
noncomputable def f (a r : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), J0 (r * x) * Real.exp (-a * x ^ 2) * Real.cos x * x

theorem main :
    ∃ a₀ : ℝ, 0 < a₀ ∧
      (∀ a : ℝ, 0 < a → (0 < f a 0 ↔ a₀ < a)) ∧
      (∀ a : ℝ, a₀ < a → ∀ r : ℝ, 0 ≤ r → 0 < f a r) := by
  sorry

end OMA.S_mo_473556
