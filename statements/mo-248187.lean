import Mathlib

/-!
Short-wavelength limit of the shifted chirp autocorrelation.
Source: https://mathoverflow.net/questions/248187
Credit: @RGerhardt-Pressmind

Put t=2π/λ and shift a/t. For normalized sinc, the conjectured profile at this shift is 2 sinc(a/π), equivalently 2 Real.sinc(a) with the unnormalized convention. The limit below uses the complex autocorrelation, including its phase.
-/
namespace OMA.S_mo_248187

open MeasureTheory Filter
open scoped Topology
noncomputable def amp (x : ℝ) := (1+x^2)^(-(3:ℝ)/4)
noncomputable def phase (x : ℝ) := Real.sqrt (1+x^2)
noncomputable def vel (x : ℝ) := x / phase x
noncomputable def osc (t a x : ℝ) : ℂ :=
  ((amp x * amp (x+a/t) : ℝ) : ℂ) * Complex.exp (Complex.I * (t*(phase (x+a/t)-phase x) : ℝ))
noncomputable def model (a x : ℝ) : ℂ :=
  ((amp x)^2 : ℝ) * Complex.exp (Complex.I * (a*vel x : ℝ))

theorem main : ∀ a : ℝ, Tendsto (fun t : ℝ => ∫ x : ℝ, osc t a x) atTop (𝓝 ((2*Real.sinc a : ℝ) : ℂ)) := by
  sorry

end OMA.S_mo_248187
