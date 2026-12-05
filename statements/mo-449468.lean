import Mathlib
/-! # Mathematical justification for the use of an energy shell in the microcanonical ensemble
https://mathoverflow.net/questions/449468

The displayed shell limit is not valid as stated without an energy-dependent normalization: its limit is generally an unnormalised surface measure, not a probability measure.
-/
namespace OMA.S_mo_449468
open MeasureTheory Filter Set Topology
abbrev Phase (d N : ℕ) := EuclideanSpace ℝ (Fin (2*d*N))
theorem main : ∀ (d N : ℕ), 0 < d → 0 < N → ∀ (H : Phase d N → ℝ) (E : ℝ),
  ContDiff ℝ ⊤ H → (H ⁻¹' {E}).Nonempty →
  (∀ x, H x = E → fderiv ℝ H x ≠ 0) →
  (∃ a > (0:ℝ), IsCompact (H ⁻¹' Icc (E-a) (E+a))) →
  ∃ μ : Measure (Phase d N), IsProbabilityMeasure μ ∧ μ (H ⁻¹' {E})ᶜ = 0 ∧
    ∀ f : Phase d N → ℝ, Continuous f → (∃ M : ℝ, ∀ x, |f x| ≤ M) →
    Tendsto (fun δ : ℝ => (∫ x in H ⁻¹' Icc E (E+δ), f x ∂volume) / δ)
      (𝓝[>] 0) (𝓝 (∫ x, f x ∂μ)) := by sorry
end OMA.S_mo_449468
