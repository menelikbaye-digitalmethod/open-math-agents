import Mathlib

/-! # Arc length of a finite Fourier light curve

Source: https://mathoverflow.net/questions/372266 . The asker requests a compact numerical
formula on the full phase interval [0,1]. The period may be any positive real number.
The trapezoidal approximation below uses a single harmonic sum at each quadrature node.
Its absolute error certificate depends only on the supplied amplitudes, period and mesh.
At equally spaced nodes the complex phase of harmonic k advances by the fixed multiplier
exp(i * freq(k) / m). Precomputing these multipliers permits O(N m) real operations and only
O(N) trigonometric evaluations in exact arithmetic. One can periodically recompute the
phases when using floating point. The error certificate below concerns quadrature error.
The constant offset of the light curve does not affect the answer.
This applies the classical composite trapezoidal error estimate. -/
namespace OMA.S_mo_372266
open scoped Interval
open intervalIntegral

noncomputable def freq (P : ℝ) (k : ℕ) : ℝ := 2 * Real.pi * (k+1) / P

noncomputable def light {N : ℕ} (c P : ℝ) (A φ : Fin N → ℝ) (t : ℝ) : ℝ :=
  c + ∑ k, A k * Real.sin (freq P k * t + φ k)

noncomputable def harmonicSlope {N : ℕ} (P : ℝ) (A φ : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ k, A k * freq P k * Real.cos (freq P k * t + φ k)

noncomputable def size {N : ℕ} (P : ℝ) (A : Fin N → ℝ) (p : ℕ) : ℝ :=
  ∑ k, |A k| * |freq P k|^p

theorem main : ∀ {N : ℕ} (c P : ℝ), 0 < P → ∀ (A φ : Fin N → ℝ) (m : ℕ), 0 < m →
    let v := fun t => Real.sqrt (1 + harmonicSlope P A φ t ^ 2)
    let length := ∫ t in (0:ℝ)..1, Real.sqrt (1 + deriv (light c P A φ) t ^ 2)
    |trapezoidal_integral v m 0 1 - length| ≤ (size P A 2 ^ 2 + size P A 3) / (12 * (m:ℝ)^2) := by
  sorry
end OMA.S_mo_372266
