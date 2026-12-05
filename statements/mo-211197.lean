import Mathlib
/-! # Lie algebra cohomology with values in smooth functions
https://mathoverflow.net/questions/211197

For circle translations a 1-cochain is specified by its value at the unit generator,
a smooth periodic function. Alternation in dimension one makes it a cocycle.
The following gives the unique constant representative modulo coboundaries.
-/
namespace OMA.S_mo_211197
open scoped ContDiff Interval

def CircleFun (f : ℝ → ℝ) : Prop := ContDiff ℝ ∞ f ∧ Function.Periodic f 1

theorem main : ∀ f : ℝ → ℝ, CircleFun f → ∀ c : ℝ,
  (∃ u : ℝ → ℝ, CircleFun u ∧ ∀ x, deriv u x = f x - c) ↔ c = ∫ x in (0:ℝ)..1, f x := by sorry
end OMA.S_mo_211197
