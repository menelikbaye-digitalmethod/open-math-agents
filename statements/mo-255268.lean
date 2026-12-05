import Mathlib

/-! # A lower bound in the p = 4 Riesz inequality
Testing the inequality at the bounded holomorphic function `a(z)=z` gives
`2π ≤ C⁴ ∫₀²π cos⁴ t dt`. The integral equals `3π/4`, forcing
`C⁴ ≥ 8/3`. This is a lower bound, not a proof of the optimal constant.
Source: https://mathoverflow.net/questions/255268
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_255268
open Real MeasureTheory

theorem main : (∫ t in (0 : ℝ)..(2 * π), (cos t)^4) = 3*π/4 ∧
  ∀ C : ℝ, 2*π ≤ C^4 * (∫ t in (0 : ℝ)..(2 * π), (cos t)^4) → 8/3 ≤ C^4 := by sorry

end OMA.S_mo_255268