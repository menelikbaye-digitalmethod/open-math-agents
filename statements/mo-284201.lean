import Mathlib

/-! # On triangle comparison in Riemannian manifolds with upper sectional curvature bound
https://mathoverflow.net/questions/284201

The necessary model-space case: the complete round two-sphere of curvature one,
with its intrinsic (angular) distance. Balls of radius strictly below a hemisphere
are geodesically convex and the two distance equalities specify the unique
fractional point of the short great-circle arc.
-/
namespace OMA.S_mo_284201
abbrev V := ℝ × ℝ × ℝ
def dot (p q : V) : ℝ := p.1*q.1 + p.2.1*q.2.1 + p.2.2*q.2.2
abbrev Sphere := {p : V // dot p p = 1}
noncomputable def d (p q : Sphere) : ℝ := Real.arccos (dot p.val q.val)
theorem main : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ c : ℝ, 0 < c ∧
  ∀ (o p q r u v : Sphere) (b : ℝ), 0 < b → b < Real.pi/2 →
  d o p < b → d o q < b → d o r < b → d o u < b → d o v < b →
  d p u = t*d p q → d u q = (1-t)*d p q →
  d p v = t*d p r → d v r = (1-t)*d p r → d u v ≤ c*d r q := by sorry
end OMA.S_mo_284201
