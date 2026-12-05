import Mathlib

namespace OMA.S_mo_392289

open MeasureTheory TemperedDistribution FourierTransform
open scoped SchwartzMap Topology ENNReal

noncomputable def pvKernel (m : ℕ) (y : ℝ) : ℂ :=
  ((Real.log |y|) ^ m / y : ℝ)

noncomputable def tmIntegral (m : ℕ) (f : ℝ → ℂ) (x ε : ℝ) : ℂ :=
  ∫ y in {y : ℝ | ε ≤ |y|}, f (x - y) * pvKernel m y

/-- T_m acts as a bounded operator on H^s(ℝ) on Schwartz test functions if there exists C : ℝ
such that for every  : 𝓢(ℝ, ℂ), T_m(f) is represented by an L^2 function g in H^s(ℝ)
whose H^s norm is at most C times the H^s norm of . -/
def IsBoundedOnSobolev (m : ℕ) (s : ℝ) : Prop :=
  ∃ C : ℝ, ∀ f : 𝓢(ℝ, ℂ),
    ∃ (g g_s f_s : Lp ℂ 2 (volume : Measure ℝ)),
      (∀ᵐ x ∂volume, Filter.Tendsto (tmIntegral m f x) (𝓝[>] 0) (𝓝 (g x))) ∧
      besselPotential ℝ ℂ s (g : 𝓢'(ℝ, ℂ)) = (g_s : 𝓢'(ℝ, ℂ)) ∧
      besselPotential ℝ ℂ s (f : 𝓢'(ℝ, ℂ)) = (f_s : 𝓢'(ℝ, ℂ)) ∧
      ‖g_s‖ ≤ C * ‖f_s‖

/-- For m ≥ 1 and s > 0, the singular convolution operator T_m is not bounded on H^s(ℝ). -/
theorem main : ∀ (m : ℕ) (s : ℝ), 1 ≤ m → 0 < s → ¬ IsBoundedOnSobolev m s := by
  sorry

end OMA.S_mo_392289
