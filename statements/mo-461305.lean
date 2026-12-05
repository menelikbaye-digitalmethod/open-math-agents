import Mathlib

/-! Source: https://mathoverflow.net/questions/461305 -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_461305

noncomputable def mixture {n : ℕ} (w : Fin n → ℝ) (v : Fin n → ℝ≥0) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (w i) • gaussianReal 0 (v i)

/-- A sufficient distributional condition for monotonicity of the characteristic
function on the positive half-line is being a finite mixture of nondegenerate
centered Gaussians. -/
theorem main : ∀ (n : ℕ) (w : Fin n → ℝ) (v : Fin n → ℝ≥0),
    (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → (∀ i, 0 < v i) →
    (∀ t : ℝ, (charFun (mixture w v) t).im = 0) ∧
    StrictAntiOn (fun t => (charFun (mixture w v) t).re) (Ioi 0) ∧
    Tendsto (charFun (mixture w v)) atTop (𝓝 0) := by sorry

end OMA.S_mo_461305
