import Mathlib

/-! # Simple geodesics in the modular torus (a precise "geometric" quantity)
https://mathoverflow.net/questions/511051

In the periodic case the proposed recovery of a class is impossible already at the level of the full cutting word. We use the lower mechanical coding (successive differences of floors). At rational rotation number, *every* intercept has another, inequivalent modulo the indicated period group, giving exactly the same indexed word. Thus even fixing the geometric curve and its entire code cannot determine its mechanical intercept class in the generality asked.
-/
namespace OMA.S_mo_511051

noncomputable def word (s t : ℝ) (n : ℤ) : ℤ :=
  ⌊((n:ℝ)+1)*s+t⌋ - ⌊(n:ℝ)*s+t⌋

theorem main : ∀ (p q : ℕ), 0 < p → p < q → ∀ t : ℝ,
  let s : ℝ := (p:ℝ)/q
  ∃ u : ℝ, word s u = word s t ∧ ¬ ∃ a b : ℤ, u-t = a+b*s := by sorry

end OMA.S_mo_511051
