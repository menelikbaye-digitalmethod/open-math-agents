import Mathlib

/-!
Source: https://mathoverflow.net/questions/364992
Formalization: AI-generated with Codex, submitted by @Genbox.

For n=1, two unit circles with centers (0,0) and (d,0), 0<d<2,
intersect at exactly (d/2,±sqrt(1−d²/4)). This gives a concrete
one-dimensional example of a shift with two intersections. The general
perturbation theorem and the Lagrangian structures are not formalized.
-/
namespace OMA.S_mo_364992

theorem main : ∀ (d x y : ℝ) (hd : 0 < d) (hd' : d < 2),
    0 < Real.sqrt (1-d^2/4) ∧
    ((x^2+y^2=1 ∧ (x-d)^2+y^2=1) ↔
      x=d/2 ∧ (y=Real.sqrt (1-d^2/4) ∨ y= -Real.sqrt (1-d^2/4))) := by
  sorry

end OMA.S_mo_364992
