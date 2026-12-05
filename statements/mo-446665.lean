import Mathlib
/-! # How to determine speed (rate) in large deviation principle for geometric Brownian motion
https://mathoverflow.net/questions/446665
-/
namespace OMA.S_mo_446665
open MeasureTheory Filter Set Topology
noncomputable def tail (x : ℝ) : ℝ := (1 / Real.sqrt (2 * Real.pi)) * ∫ y in Ioi x, Real.exp (-y^2/2)
theorem main : ∀ (s K ξ b : ℝ), 0 < s → s < K → 0 < ξ →
 Tendsto (fun t : ℝ => ξ^2*t * Real.log (tail ((Real.log (K/s) - b*t)/(ξ*Real.sqrt t)))) (𝓝[>] 0) (𝓝 (-(Real.log (K/s))^2/2)) := by sorry
end OMA.S_mo_446665
