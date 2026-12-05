import Mathlib
/-! # Ball-box estimate for the Martinet metric
https://mathoverflow.net/questions/250360 -/
namespace OMA.S_mo_250360
open MeasureTheory
structure Pt where
  x : ℝ
  y : ℝ
  z : ℝ
-- Integrated control equations, in the coordinates x,y,z-c*y for arbitrary c.
def Arc (p q : Pt) (t : ℝ) : Prop := 0 ≤ t ∧ ∃ u v : ℝ → ℝ,
  Measurable u ∧ Measurable v ∧ (∀ s, u s ^ 2 + v s ^ 2 ≤ 1) ∧
  q.x-p.x = ∫ s in (0 : ℝ)..t, u s ∧ q.y-p.y = ∫ s in (0 : ℝ)..t, v s ∧
  ∀ c : ℝ, q.z-p.z-c*(q.y-p.y) = ∫ s in (0 : ℝ)..t, ((p.x + ∫ a in (0 : ℝ)..s, u a)^2-c) * v s
inductive Travel : Pt → Pt → ℝ → Prop
| arc {p q t} : Arc p q t → Travel p q t
| join {p q w t s} : Travel p q t → Travel q w s → Travel p w (t+s)
def Box (p q : Pt) (r : ℝ) := |q.x-p.x| ≤ r ∧ |q.y-p.y| ≤ r ∧ |q.z-p.z-p.x^2*(q.y-p.y)| ≤ r^2*(2*|p.x|+r)
theorem main : ∀ p q : Pt, ∀ r : ℝ, 0 < r → (Travel p q r → Box p q r) ∧ (Box p q r → ∃ t ≤ 6*r, Travel p q t) := by sorry
end OMA.S_mo_250360
