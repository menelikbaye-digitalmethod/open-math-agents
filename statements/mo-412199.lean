import Mathlib

/-! Source: https://mathoverflow.net/questions/412199/double-integral-int-int-log-x-log-y-fx-y-dx-dy-elegant-way
The four source integrals are represented as nonnegative Lebesgue integrals.
On the half-plane `x > y`, put `y = t*x`. The Jacobian contributes the factor `x`.
The radial integrals are evaluated explicitly with `tailPrimitive`. The clipped
absolute difference needs two radial pieces, separated at `x = 1/(1-t)`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_412199

/-- Tail integral of `x^(-α-1) * log x * (log x + b)` once both logs are nonnegative. -/
noncomputable def tailPrimitive (α b x : ℝ) : ℝ :=
  x ^ (-α) / α * ((Real.log x)^2+(b+2/α)*Real.log x+b/α+2/α^2)

/-- Exact evaluation of the radial piece, including the empty bounded interval. -/
noncomputable def pieceValue (α b c L : ℝ) (U : Option ℝ) : ℝ≥0∞ :=
  match U with
  | none => ENNReal.ofReal (tailPrimitive α b L / c)
  | some u => if L < u then ENNReal.ofReal ((tailPrimitive α b L-tailPrimitive α b u)/c) else 0

/-- The four factors multiplying `(x*y)^(5/3)` in the source. -/
inductive Shape where
  | maximum | sum | difference | clippedDifference

noncomputable def factor (shape : Shape) (x y : ℝ) : ℝ :=
  match shape with
  | .maximum => max x y
  | .sum => x+y
  | .difference => |x-y|
  | .clippedDifference => max |x-y| 1

noncomputable def denominator (shape : Shape) (x y : ℝ) : ℝ :=
  x^((5:ℝ)/3) * y^((5:ℝ)/3) * factor shape x y

noncomputable def integrand (shape : Shape) (R : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  if 1 ≤ z.1 ∧ 1 ≤ z.2 ∧ R < denominator shape z.1 z.2 then
    ENNReal.ofReal (Real.log z.1 * Real.log z.2 / denominator shape z.1 z.2)
  else 0

noncomputable def integral (shape : Shape) (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, integrand shape R z ∂((volume : Measure ℝ).prod volume)

noncomputable def threshold (d c R L : ℝ) : ℝ := max L ((R/c)^(d⁻¹))

noncomputable def contribution (t R d c L : ℝ) (U : Option ℝ) : ℝ≥0∞ :=
  pieceValue (d-2) (Real.log t) c (threshold d c R L) U

noncomputable def angular (shape : Shape) (R t : ℝ) : ℝ≥0∞ :=
  let c := t^((5:ℝ)/3)
  let L := t⁻¹
  let d : ℝ := 13/3
  match shape with
  | .maximum => contribution t R d c L none
  | .sum => contribution t R d (c*(1+t)) L none
  | .difference => contribution t R d (c*(1-t)) L none
  | .clippedDifference =>
    let U := (1-t)⁻¹
    contribution t R (10/3) c L (some U) + contribution t R d (c*(1-t)) (max L U) none

theorem main : ∀ (shape : Shape) (R : ℝ), 0 < R →
    integral shape R = (2:ℝ≥0∞) * (∫⁻ t in Ioo (0:ℝ) 1, angular shape R t) ∧
    integral shape R < ⊤ := by sorry

end OMA.S_mo_412199
