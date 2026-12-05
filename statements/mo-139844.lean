import Mathlib

namespace OMA.S_mo_139844

open MeasureTheory Filter
open scoped FourierTransform Topology

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Fourier multiplier of the free Schrödinger propagator averaged from zero to T. -/
noncomputable def meanMultiplier {n : ℕ} (T : ℝ) (ξ : Space n) : ℂ :=
  let θ := 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * T
  Complex.exp ((-θ : ℝ) * Complex.I) * (Real.sinc θ : ℂ)

/-- By Plancherel, this integral is the squared L² norm of the time average. -/
noncomputable def meanNormSq {n : ℕ} (T : ℝ) (f : Lp (α := Space n) ℂ 2) : ℝ :=
  ∫ ξ, ‖meanMultiplier T ξ * (𝓕 f) ξ‖ ^ 2

theorem main : ∀ (N : ℕ) (_ : 0 < N) (f : Lp (α := Space N) ℂ 2),
    Tendsto (fun T : ℝ => meanNormSq T f) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_139844
