import Mathlib
/-! # A particular contour integral
https://mathoverflow.net/questions/143300
-/
namespace OMA.S_mo_143300
open Complex Filter MeasureTheory
open scoped Topology Interval
/-- Cartesian formula for the principal square root of `-i*x`. -/
noncomputable def root (x : ℝ) : ℂ := (Real.sqrt (|x| / 2) : ℂ) * (if 0 ≤ x then 1 - I else 1 + I)
/-- Nonoscillatory factor, using the exponential formula for coth. -/
noncomputable def amp (x : ℝ) : ℂ := let z := root x; (-I * x) / (1 - z * ((1 + exp (-2*z)) / (1 - exp (-2*z))))
noncomputable def integrand (t x : ℝ) : ℂ := amp x * exp ((x*t : ℝ) * I)
/-- There is no ordinary two-sided improper integral, for any real time. -/
theorem main : ∀ t : ℝ, ¬ (∃ a b : ℂ, (∀ R : ℝ, IntervalIntegrable (integrand t) volume 0 R) ∧ Tendsto (fun R => ∫ x in (0:ℝ)..R, integrand t x) atTop (𝓝 a) ∧ Tendsto (fun R => ∫ x in R..(0:ℝ), integrand t x) atBot (𝓝 b)) := by sorry
end OMA.S_mo_143300
