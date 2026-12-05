import Mathlib
/-! # Difficult integral - speed up numerical integration using a trick?
https://mathoverflow.net/questions/247840
-/
namespace OMA.S_mo_247840
open MeasureTheory Set
noncomputable def kernel (d e p q l x y : ℝ) : ℂ :=
  let a := d+x^2+y^2
  let b := e+(x-p)^2+(y-q)^2
  ((1/a^(3/4:ℝ)/b^(3/4:ℝ):ℝ):ℂ)*Complex.exp ((2*Real.pi*(Real.sqrt a-Real.sqrt b)/l:ℝ)*Complex.I)
/-- Finite-rectangle quadrature formula with no tangent poles or subtractive cancellation in the phase. -/
noncomputable def compactKernel (d e p q l t y : ℝ) : ℂ :=
  let c := Real.cos t
  let s := Real.sin t
  let a := (d+y^2)*c^2+s^2
  let b := (e+(y-q)^2)*c^2+(s-p*c)^2
  let h := ((d+y^2-e-(y-q)^2-p^2)*c+2*p*s)/(Real.sqrt a+Real.sqrt b)
  ((c/a^(3/4:ℝ)/b^(3/4:ℝ):ℝ):ℂ)*Complex.exp ((2*Real.pi*h/l:ℝ)*Complex.I)
theorem main : ∀ d e p q l B : ℝ, 0 < d → 0 < e → 0 < p → 0 < q → 0 < l → 0 < B →
  (∫ y in -B..B, ∫ x, kernel d e p q l x y) = ∫ y in -B..B, ∫ t in -(Real.pi/2)..Real.pi/2, compactKernel d e p q l t y := by sorry
end OMA.S_mo_247840
