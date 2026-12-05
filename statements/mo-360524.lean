import Mathlib
/-! # How does Conway's proposed compromise for constructing the real numbers in ONAG actually work?
https://mathoverflow.net/questions/360524

We use ℝ as the complete ordered additive space of rational sections. The new
multiplication below is constructed using only rational scalar multiplication,
addition, order and supremum. In particular it does not use real multiplication.
The theorem establishes that its two rational sections are exactly the sections
specified by Conway's options, and that this constructed operation is associative.
-/
namespace OMA.S_mo_360524
noncomputable def opt (x y : ℝ) (a b : ℚ) : ℝ := a • y + b • x - ((a*b : ℚ) : ℝ)
def lower (x y t : ℝ) : Prop := ∃ a b : ℚ, (((a:ℝ)<x ∧ (b:ℝ)<y) ∨ (x<a ∧ y<b)) ∧ t = opt x y a b
def upper (x y t : ℝ) : Prop := ∃ a b : ℚ, (((a:ℝ)<x ∧ y<b) ∨ (x<a ∧ (b:ℝ)<y)) ∧ t = opt x y a b
noncomputable def conwayMul (x y : ℝ) : ℝ := sSup {t | lower x y t}
def Represents (x y z : ℝ) : Prop := ∀ q : ℚ, ((q < z) ↔ ∃ t, lower x y t ∧ (q:ℝ)<t) ∧ ((z < q) ↔ ∃ t, upper x y t ∧ t<(q:ℝ))
theorem main : (∀ x y, Represents x y (conwayMul x y)) ∧ (∀ x y z, Represents x y z ↔ z = conwayMul x y) ∧ (∀ x y z, conwayMul (conwayMul x y) z = conwayMul x (conwayMul y z)) := by sorry
end OMA.S_mo_360524
