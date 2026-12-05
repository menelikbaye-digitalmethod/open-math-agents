import Mathlib

/-! # Relationship between Gaussian and bisectional curvature
https://mathoverflow.net/questions/241530

Test the proposed strict comparison on the identity holomorphic embedding of the
Fubini–Study projective line into itself. Both standard affine charts have the
same conformal factor, so ranging over one copy of the coordinate plane gives
the full curvature range (including the value at infinity via the other chart).
The formulas are the conformal-coordinate Gaussian curvature and the normalized
contraction R(v,Jv,Jw,w) of the surface curvature tensor R=K(g ∧ g).
-/
namespace OMA.S_mo_241530
abbrev Plane := ℝ × ℝ
noncomputable def scale (p : Plane) : ℝ := 4 / (1 + p.1^2 + p.2^2)^2
noncomputable def logScale (p : Plane) : ℝ := Real.log (scale p) / 2
noncomputable def gaussian (p : Plane) : ℝ :=
  -(deriv (deriv (fun x => logScale (x,p.2))) p.1 +
    deriv (deriv (fun y => logScale (p.1,y))) p.2) / scale p
noncomputable def g (p v w : Plane) : ℝ := scale p * (v.1*w.1 + v.2*w.2)
def J (v : Plane) : Plane := (-v.2,v.1)
noncomputable def bisec (p v w : Plane) : ℝ := gaussian p *
  (g p v w * g p (J v) (J w) - g p v (J w) * g p (J v) w) / (g p v v * g p w w)

theorem main : sSup (Set.range gaussian) <
    sSup {k : ℝ | ∃ p v w : Plane, 0 < g p v v ∧ 0 < g p w w ∧ k = bisec p v w} := by sorry
end OMA.S_mo_241530
