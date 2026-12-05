import Mathlib

/-! # Vafa's semi-Ricci flat metric
Source: https://mathoverflow.net/questions/208993

We construct an example on the holomorphic product projection ℂ² × ℂ → ℂ²,
using real Cartesian coordinates. The last plane carries the standard flat Kähler metric on every fiber (in particular the fiber Ricci tensor vanishes).
The blocks are orthogonal, so the tangent planes to the base slices are the metric horizontal spaces. Closedness is tested by the coordinate formula for
dω on constant horizontal vector fields, where ω(u,v) = g(Ju,v).
-/
namespace OMA.S_mo_208993
open scoped ContDiff
abbrev Plane := ℝ × ℝ
abbrev Base := Plane × Plane
abbrev Total := Base × Plane

def rot (u : Plane) : Plane := (-u.2, u.1)
def J (u : Total) : Total := ((rot u.1.1, rot u.1.2), rot u.2)
def hor (u : Base) : Total := (u, 0)
def vert (u : Plane) : Total := (0, u)
def dot (u v : Plane) : ℝ := u.1*v.1 + u.2*v.2

/-- Exterior derivative on three constant fields in a horizontal slice. -/
noncomputable def dHorizontal (g : Total → Total → Total → ℝ) (p : Total) (u v w : Base) : ℝ :=
  deriv (fun t : ℝ => g (p + t • hor u) (J (hor v)) (hor w)) 0 +
  deriv (fun t : ℝ => g (p + t • hor v) (J (hor w)) (hor u)) 0 +
  deriv (fun t : ℝ => g (p + t • hor w) (J (hor u)) (hor v)) 0

theorem main : ∃ g : Total → Total → Total → ℝ,
    (∀ u v, ContDiff ℝ ∞ (fun p => g p u v)) ∧
    (∀ p u v, g p u v = g p v u) ∧
    (∀ p u v w, g p (u + v) w = g p u w + g p v w) ∧
    (∀ p (t : ℝ) u v, g p (t • u) v = t * g p u v) ∧
    (∀ p u, u ≠ 0 → 0 < g p u u) ∧
    (∀ p u v, g p (J u) (J v) = g p u v) ∧
    (∀ p u v, g p (vert u) (vert v) = dot u v) ∧
    (∀ p u v, g p (hor u) (vert v) = 0) ∧
    (∃ p u v w, dHorizontal g p u v w ≠ 0) := by sorry
end OMA.S_mo_208993
