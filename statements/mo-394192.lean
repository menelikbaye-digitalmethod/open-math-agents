import Mathlib

/-! # Harmonic interpolation with analytic initial condition
Source: https://mathoverflow.net/questions/394192 -/

namespace OMA.S_mo_394192

open InnerProductSpace

/-- The question in the planar case, for compact analytic curves presented as
regular zero sets of real analytic functions. We identify the Euclidean plane
with `ℂ` as a real inner product space. -/
theorem main :
    ∀ (g : ℂ → ℝ), AnalyticOnNhd ℝ g Set.univ →
      (∀ z, g z = 0 → fderiv ℝ g z ≠ 0) →
      IsCompact (g ⁻¹' {0}) →
      ∀ f : ℂ → ℝ, AnalyticOnNhd ℝ f Set.univ →
        ∃ u : ℂ → ℝ, HarmonicOnNhd u Set.univ ∧ Set.EqOn u f (g ⁻¹' {0}) := by
  sorry

end OMA.S_mo_394192
