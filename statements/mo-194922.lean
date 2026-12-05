import Mathlib
/-! # Analysing functions on zero-length intervals and super-small values
Source: https://mathoverflow.net/questions/194922
The symmetric Gamma limit and its proposed magnification along parabolas.
-/
namespace OMA.S_mo_194922
open Filter Topology
theorem main :
 Tendsto (fun h : ℝ => (Complex.Gamma (Complex.I * h) + Complex.Gamma (-Complex.I * h)).re / 2) (𝓝[≠] 0) (𝓝 (-Real.eulerMascheroniConstant)) ∧
 ∀ x : ℝ, Tendsto (fun h : ℝ => (Complex.Gamma ((x : ℂ) * (h : ℂ)^2 + Complex.I * h)).re) (𝓝[≠] 0) (𝓝 (x - Real.eulerMascheroniConstant)) := by sorry
end OMA.S_mo_194922
