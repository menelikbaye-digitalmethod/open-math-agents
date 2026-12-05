import Mathlib
/-! # Elkies points in the plane of a triangle ABC
https://mathoverflow.net/questions/311013

A countable extremum formula (not a radical expression). Use A as origin and B,C as basis; g is their Gram form. Area fractions u,v,1-u-v correspond to B,C,A. Clearing the positive perimeters cancels the common twice-area factor in the inradius equations. The unique interior solution is given by Elkies' cited theorem. -/
namespace OMA.S_mo_311013
abbrev Plane := ℝ × ℝ
def tri : Set Plane := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1}
noncomputable def len (g : ℝ × ℝ × ℝ) (u v : ℝ) := Real.sqrt (g.1*u^2+2*g.2.1*u*v+g.2.2*v^2)
noncomputable def err (g : ℝ × ℝ × ℝ) (x y z : ℝ) (p : Plane) :=
  let L := len g p.1 p.2
  let M := len g (p.1-1) p.2
  let N := len g p.1 (p.2-1)
  let a := len g 1 (-1) + M + N
  let b := len g 0 1 + N + L
  let c := len g 1 0 + L + M
  |(1-p.1-p.2)*y*b-p.1*x*a| + |p.1*z*c-p.2*y*b|
noncomputable def coord (f h : Plane → ℝ) :=
  ⨅ n : ℕ, ⨆ q : ℚ × ℚ, h ((q.1:ℝ),(q.2:ℝ)) - n * (f ((q.1:ℝ),(q.2:ℝ)) + max 0 (-(q.1:ℝ)) + max 0 (-(q.2:ℝ)) + max 0 ((q.1:ℝ)+(q.2:ℝ)-1))
theorem main : ∀ (g : ℝ × ℝ × ℝ) (x y z : ℝ), 0 < g.1 → g.2.1^2 < g.1*g.2.2 → 0<x → 0<y → 0<z → ∀ p ∈ tri, err g x y z p = 0 → (∀ t ∈ tri, err g x y z t = 0 → t = p) →
  let h : ℝ → ℝ := fun t => max 0 (min 1 t)
  coord (err g x y z) (fun t => h t.1) = p.1 ∧ coord (err g x y z) (fun t => h t.2) = p.2 := by sorry
end OMA.S_mo_311013
