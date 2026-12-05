import Mathlib
/-! # A question about strong slopes (nonsmooth analysis)
Source: https://mathoverflow.net/questions/377385
A sufficient condition is that the function is continuous affine on a real Banach
space. We use the nonnegative extended-real limsup; the quotient at the center
is zero, which does not change the strong slope (and gives zero at isolated points).
-/
namespace OMA.S_mo_377385
open Filter Topology ENNReal
noncomputable def strongSlope {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) (x : E) : ℝ≥0∞ :=
  Filter.limsup (fun y => ENNReal.ofReal (max (f x - f y) 0 / dist x y)) (𝓝 x)
theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (L : E →L[ℝ] ℝ) (c : ℝ) (x : E),
    strongSlope (fun y => L y + c) x =
      strongSlope (fun y => -(L y + c)) x := by sorry
end OMA.S_mo_377385
