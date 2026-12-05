import Mathlib

/-!
# A degree-one circle map with two prescribed antipodal fixed points

Reflection (x,y)↦(x,−y) is injective, preserves the unit circle, and fixes
exactly (1,0) and (−1,0). This settles that explicit antipodal two-point
example; arbitrary configurations and dimensions are not addressed.

Source: https://mathoverflow.net/questions/198156
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_198156

theorem main : Function.Injective (fun p : ℝ × ℝ => (p.1,-p.2)) ∧
  ∀ x y : ℝ, x^2+y^2=1 → x^2+(-y)^2=1 ∧
    ((-y=y) ↔ (x=1 ∨ x= -1) ∧ y=0) := by sorry

end OMA.S_mo_198156