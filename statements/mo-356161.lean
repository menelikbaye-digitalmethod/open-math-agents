import Mathlib

open MeasureTheory

namespace OMA.S_mo_356161

/-- The complex Fourier-series coefficient on the period interval `[-π, π]`. -/
noncomputable def coeff (F : ℝ → ℂ) (n : ℕ) : ℂ :=
  (∫ θ in (-Real.pi)..Real.pi, F θ * Complex.exp (-((n : ℝ) : ℂ) * (θ : ℂ) * Complex.I)) /
    ((2 * Real.pi : ℝ) : ℂ)

/-- On Pitt's inequality (weighted Fourier inequality).
Source: https://mathoverflow.net/questions/356161

The Fourier-series conclusion proposed in the question, with its exponents as
printed. We state the finite-right-hand-side case; an infinite right-hand side
would give no constraint. The sum starts at frequency one. -/
theorem main :
    ∀ p q p' α lam : ℝ,
      1 < p → p ≤ q → 1 / p + 1 / p' = 1 → 0 ≤ α → α < 1 / p' →
      lam = 1 / p + 1 / q + α - 1 → 0 ≤ lam →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ F : ℝ → ℂ,
        Function.Periodic F (2 * Real.pi) →
        IntervalIntegrable F volume (-Real.pi) Real.pi →
        IntervalIntegrable (fun θ => ‖F θ‖ ^ p * |θ| ^ (p * α)) volume (-Real.pi) Real.pi →
        (∑' n : ℕ, ENNReal.ofReal (‖coeff F (n + 1)‖ ^ q * ((n + 1 : ℕ) : ℝ) ^ (-q * lam))) ≤
          ENNReal.ofReal (K * ∫ θ in (-Real.pi)..Real.pi, ‖F θ‖ ^ p * |θ| ^ (p * α)) := by sorry

end OMA.S_mo_356161
