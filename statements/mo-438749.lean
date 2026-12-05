import Mathlib

/-! # Power series of the modified Bessel function of the second kind
Source: https://mathoverflow.net/questions/438749

We interpret a power series as an ordinary power series in x centered at zero.
The integral below is the standard integral representation of K on x > 0,
ν > -1/2. Values of the defining expression outside that domain are not used.
-/
namespace OMA.S_mo_438749

noncomputable def besselK (ν x : ℝ) : ℝ :=
  Real.sqrt Real.pi * (x / 2) ^ ν / Real.Gamma (ν + 1 / 2) *
    ∫ t in Set.Ioi (1 : ℝ), Real.exp (-x * t) * (t ^ 2 - 1) ^ (ν - 1 / 2)

theorem main :
    ∀ ν : ℝ, -(1 / 2) < ν → (∀ k : ℤ, ν ≠ (k : ℝ)) →
      ∃ (f : ℝ → ℝ) (a : ℕ → ℝ) (r : ENNReal),
        HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 r ∧
        ∀ x : ℝ, 0 < x → x ∈ Metric.eball (0 : ℝ) r → f x = (besselK ν x)⁻¹ := by
  sorry

end OMA.S_mo_438749
