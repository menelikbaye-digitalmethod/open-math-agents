import Mathlib
/-!
# A nontrivial circle flow with identity time-one map
Rotation by angle 2πt preserves the unit circle, starts at the identity,
and returns to the identity at t=1. Its infinitesimal velocity is nonzero
at (1,0), so the circle already exhibits noninjectivity of the time-one
map from vector fields to diffeomorphisms.
Source: https://mathoverflow.net/questions/413328
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_413328

noncomputable def flow (t x y : ℝ) : ℝ × ℝ :=
  (Real.cos (2*Real.pi*t)*x - Real.sin (2*Real.pi*t)*y,
   Real.sin (2*Real.pi*t)*x + Real.cos (2*Real.pi*t)*y)

theorem main :
  (∀ t x y, (flow t x y).1^2 + (flow t x y).2^2 = x^2+y^2) ∧
  (∀ x y, flow 0 x y = (x,y) ∧ flow 1 x y = (x,y)) ∧
  HasDerivAt (fun t => (flow t 1 0).2) (2*Real.pi) 0 ∧
  2*Real.pi ≠ 0 := by sorry
end OMA.S_mo_413328