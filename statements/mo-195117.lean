import Mathlib
/-! # The level set of convolution
https://mathoverflow.net/questions/195117 -/
namespace OMA.S_mo_195117
open MeasureTheory
abbrev E := ℝ × ℝ × ℝ
def Q (a b c : ℝ) (x : E) := a*x.1^2+b*x.2.1^2+c*x.2.2^2
def D (x y : E) := (x.1-y.1)^2+(x.2.1-y.2.1)^2+(x.2.2-y.2.2)^2
noncomputable def V (u : E → ℝ) (x : E) := ∫ y, u y / Real.sqrt (D x y)
def Admissible (a b c : ℝ) (f : ℝ → ℝ) (u : E → ℝ) := 0<a ∧ 0<b ∧ 0<c ∧ u = f ∘ Q a b c ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) u ∧ HasCompactSupport u ∧ tsupport u ⊆ {x | Q a b c x < 1}
theorem main : ∃ a b c f u, Admissible a b c f u ∧ (∃ x y, Q a b c x = Q a b c y ∧ V u x ≠ V u y) ∧ ∃ t, ¬ Convex ℝ {x : E | t ≤ V u x} := by sorry
end OMA.S_mo_195117
