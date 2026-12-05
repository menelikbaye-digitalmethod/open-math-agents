import Mathlib
/-! # Can we foliate the anti-de Sitter space in 3 dimensions by Riemann surfaces?
https://mathoverflow.net/questions/211138 -/
noncomputable section
namespace OMA.S_mo_211138
abbrev Plane := ℝ × ℝ
abbrev Ambient := Plane × Plane
def dot (x y : Plane) : ℝ := x.1 * y.1 + x.2 * y.2
def circle : Set Plane := {a | dot a a = 1}
/-- The unit anti-de Sitter quadric of signature (2,2). -/
def ads : Set Ambient := {p | -dot p.1 p.1 + dot p.2 p.2 = -1}
/-- Time coordinate of the upper hyperboloid model of H² in its global spatial chart. -/
def height (x : Plane) : ℝ := Real.sqrt (1 + dot x x)
/-- The pullback of the Minkowski form by the standard upper hyperboloid chart
`x ↦ (height x, x)`; this is the metric of the hyperbolic plane. -/
def hyperbolicMetric (x v w : Plane) : ℝ := -(fderiv ℝ height x v * fderiv ℝ height x w) + dot v w
def adsForm (v w : Ambient) : ℝ := -dot v.1 w.1 + dot v.2 w.2
/-- A smooth product foliation of AdS by hyperbolic planes. The mutually inverse
smooth maps on the quadric and S¹ × ℝ² give coverage, disjointness and smooth
foliation charts. Each leaf is isometric to the upper hyperboloid model of the
hyperbolic Riemann surface H², and is spacelike. -/
theorem main : ∃ F G : Ambient → Ambient,
    ContDiff ℝ ⊤ F ∧ ContDiff ℝ ⊤ G ∧
    Set.MapsTo F (circle ×ˢ (Set.univ : Set Plane)) ads ∧
    Set.MapsTo G ads (circle ×ˢ (Set.univ : Set Plane)) ∧
    Set.LeftInvOn G F (circle ×ˢ (Set.univ : Set Plane)) ∧
    Set.RightInvOn G F ads ∧
    (∀ a ∈ circle, ∀ x v w : Plane,
      adsForm (fderiv ℝ (fun y : Plane => F (a,y)) x v) (fderiv ℝ (fun y : Plane => F (a,y)) x w) = hyperbolicMetric x v w) ∧
    (∀ x v : Plane, v ≠ 0 → 0 < hyperbolicMetric x v v) := by sorry
end OMA.S_mo_211138
